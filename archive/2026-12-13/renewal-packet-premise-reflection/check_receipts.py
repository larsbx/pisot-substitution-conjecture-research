import pathlib,re,sys
root=pathlib.Path(sys.argv[1])
expected={
"PacketPremiseReflection":["check_sound"],
"Composition":["reflected_length","reflected_enumeration","reflected_selected_hit"],
"FieldInterval":["lower_sound","sign_sound"],
"ClassifierBinding":["classify_sound"],
"ScalingBinding":["exact_scaling"],
"RootCertificate":["root_exists","finite_certificate_length","finite_certificate_enumeration","finite_certificate_selected_hit"],
"replay":["AcceptedProjection.length_sound","AcceptedProjection.enumeration_sound","AcceptedProjection.selected_hit_sound"],
}
allowed={"propext","Classical.choice","Quot.sound"}
for module,names in expected.items():
    text=(root/(module+".log")).read_text()
    rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
    for name in names:
        matching=[a for n,a in rows if n.endswith("."+name) or n==name]
        assert len(matching)==1,(module,name,matching)
        assert set(filter(None,map(str.strip,matching[0].split(","))))<=allowed,(module,name,matching)
    assert "sorryAx" not in text,module
print("Exact named recursive axiom receipts accepted")
