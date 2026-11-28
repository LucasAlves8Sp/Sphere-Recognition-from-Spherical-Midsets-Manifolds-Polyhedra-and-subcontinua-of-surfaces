#!/usr/bin/env python3
"""Validate formalization.yaml against a local copy of the mathlib-initiative schema.
Usage: python3 scripts/check_yaml.py <schema_dir>  (schema_dir = .../formalization.yaml/schema)"""
import json, pathlib, sys, yaml, jsonschema
from referencing import Registry, Resource
d = pathlib.Path(sys.argv[1])
reg = Registry()
for f in d.glob("*.json"):
    r = Resource.from_contents(json.loads(f.read_text()))
    reg = reg.with_resource(f.name, r).with_resource(
        "https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/" + f.name, r)
data = yaml.safe_load(open("formalization.yaml", encoding="utf-8"))
for name in ("formalization.schema.json", "v0.4.schema.json"):
    s = json.loads((d / name).read_text())
    jsonschema.validators.validator_for(s)(s, registry=reg).validate(data)
    print(f"{name}: valid")
