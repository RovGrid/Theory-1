namespace strict.fixtures.ParanoiaControls

theorem good : True := True.intro

axiom forbidden : False

theorem bad_direct : False := forbidden

theorem bad_transitive : False := bad_direct

end strict.fixtures.ParanoiaControls
