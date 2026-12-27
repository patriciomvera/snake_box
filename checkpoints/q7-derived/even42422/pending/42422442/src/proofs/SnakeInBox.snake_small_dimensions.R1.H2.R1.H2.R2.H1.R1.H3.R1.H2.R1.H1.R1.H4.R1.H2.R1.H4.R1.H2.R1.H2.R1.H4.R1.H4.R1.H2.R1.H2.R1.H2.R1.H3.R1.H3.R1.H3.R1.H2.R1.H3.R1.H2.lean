import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s39976 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13724904574675183108148) (lf 1130517868967493702) (lf 57349)) (node (lf 6509797401) (lf 878307490654584856) (lf 9076861015148939018260) (lf 6509797401)) (node (lf 1564861) (lf 9371810764144247308312) (lf 1564861) (lf 1564861)) (node (lf 999917328870719638) (lf 8855401035659521736776) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 13356032135) (lf 9408965512754617893054) (lf 6124985639985762959368) (lf 13356032135)) (node (lf 11611234443) (lf 109964249595934) (lf 891802894763343908) (lf 11611234443)) (node (lf 565315) (lf 9371846795140289593372) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 1130500272888872972) (lf 15101321431) (lf 15101321431))) (node (node (lf 663565) (lf 3408175) (lf 9002902895471056437256) (lf 663565)) (node (lf 1450033) (lf 1144013272338382900) (lf 882802292578353200) (lf 1450033)) (node (lf 110514274869385) (lf 954875276826345502) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 1071941933398343700) (lf 7986815079) (lf 7986815079))) (node (node (lf 963853893275631750) (lf 3195235) (lf 6125057700878335901710) (lf 963853893275631750)) (node (lf 31339772796951) (lf 1080981571400237142) (lf 1044943973791891526) (lf 31339772796951)) (node (lf 1071971074081079438) (lf 9371954891426951331886) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194347) (lf 1130531060959739942) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1335431) (lf 13798732086115580952630) (lf 1130537660848177232) (lf 1335431)) (node (lf 1351717) (lf 1144003925751349272) (lf 8707691947592964833302) (lf 1351717)) (node (lf 1548349) (lf 9371954879332323426328) (lf 1548349) (lf 1548349)) (node (lf 1549291054145634328) (lf 8855446079352376918102) (lf 1549291054145634328) (lf 1549291054145634328))) (node (node (lf 1006739467) (lf 3326211) (lf 9002686722688942260232) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 131954482479134) (lf 6789194543922755797030) (lf 90673421238059478307602444)) (node (lf 117111747322053) (lf 819749693805658142) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101313232) (lf 1130537656284774412) (lf 15101313232) (lf 15101313232))) (node (node (lf 1220629) (lf 3440955) (lf 1098953084459974664) (lf 1220629)) (node (lf 7583834161) (lf 918839882200670272) (lf 1062946277673500720) (lf 7583834161)) (node (lf 1679563) (lf 7379481350381815316524) (lf 1679563) (lf 1679563)) (node (lf 16577781959) (lf 1130517865746268182) (lf 16577781959) (lf 16577781959))) (node (node (lf 3825410069) (lf 3244399) (lf 7674638246268285353998) (lf 3825410069)) (node (lf 101717107957911) (lf 6715317487938654404632) (lf 9076870070726705397868) (lf 101717107957911)) (node (lf 16174948557) (lf 9371900851529957670964) (lf 16174948557) (lf 16174948557)) (node (lf 70926084202605) (lf 1130512369932877872) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 4630683653) (lf 16577798329) (lf 1099008061853302892) (lf 4630683653)) (node (lf 127005875364007) (lf 900805692213452828) (lf 8560036937906308562980) (lf 127005875364007)) (node (lf 1564735) (lf 7379472334386467536924) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 747682759421771784) (lf 1827027) (lf 1827027))) (node (node (lf 95118293049483) (lf 3277079) (lf 8707610875103090622472) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 963864884029186092) (lf 8560172046994641551398) (lf 8707655931444491223180)) (node (lf 14430052551) (lf 1008901980485435422) (lf 14430052551) (lf 14430052551)) (node (lf 1990887) (lf 1130511268139532302) (lf 1990887) (lf 1990887))) (node (node (lf 99516071190661) (lf 3162439) (lf 7674593209172499939340) (lf 99516071190661)) (node (lf 16308936883) (lf 918844288233209928) (lf 936849886153408568) (lf 16308936883)) (node (lf 100344827939109294114947140) (lf 9371846803936382615596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 1130500274499485732) (lf 15906726091) (lf 15906726091))) (node (node (lf 253979) (lf 3309943) (lf 1062927585975828494) (lf 253979)) (node (lf 9076626847213796245654) (lf 954846689523646488) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 8855392018564662329398) (lf 1744981) (lf 1744981)) (node (lf 70926083956785) (lf 882806692436803640) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 4764803079) (lf 1711438234930348092) (lf 6051162634893771505672) (lf 4764803079)) (node (lf 3825606693) (lf 1144000075715338268) (lf 7674674287159932289060) (lf 3825606693)) (node (lf 17114325167) (lf 7379517370382741323804) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 1071941932593037320) (lf 6241820701) (lf 6241820701))) (node (node (lf 11745222791) (lf 3326245) (lf 8560117987306438590472) (lf 11745222791)) (node (lf 97318524510375) (lf 1008901984982138926) (lf 9076861025044543668262) (lf 97318524510375)) (node (lf 7047028807) (lf 1008906378532012062) (lf 7047028807) (lf 7047028807)) (node (lf 7852564549) (lf 1130494775867523092) (lf 7852564549) (lf 7852564549))) (node (node (lf 47832447000599) (lf 3391829) (lf 882782501369053196) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 1080976071694614604) (lf 936856483223175236) (lf 93091568025198314593337364)) (node (lf 8117504253868195217548) (lf 7896071250339426730030) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 1107975678689460260) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563215) (lf 3473791) (lf 7674638249566820237332) (lf 2080563215)) (node (lf 106115288719513) (lf 7379508360984463310872) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002017000365523092) (lf 8855392024062220468288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 891820488761327684) (lf 1085498367919587536) (lf 1085498367919587536))))) (node (node (node (node (lf 548871) (lf 16443547829) (lf 1130533262130511942) (lf 548871)) (node (lf 532505) (lf 918841536568459288) (lf 7674584207470803320854) (lf 532505)) (node (lf 2056381) (lf 8265042148516679974936) (lf 2056381) (lf 2056381)) (node (lf 9076798001593970114710) (lf 8265096220299510841420) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 73733) (lf 70927023743073) (lf 8559955857719852957704) (lf 73733)) (node (lf 8633859947400709554314) (lf 116559171977246) (lf 9002947946860493013028) (lf 8633859947400709554314)) (node (lf 1614019) (lf 8855355975473992138780) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 1130511268005314572) (lf 17114587351) (lf 17114587351))) (node (node (lf 5436219401) (lf 3391797) (lf 8707800026287440527368) (lf 5436219401)) (node (lf 62125695688749) (lf 900827140072210486) (lf 9002902917461288992816) (lf 62125695688749)) (node (lf 128107132035269) (lf 1144026463994478622) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927751) (lf 1107970730417373204) (lf 7449927751) (lf 7449927751))) (node (node (lf 963870385950048390) (lf 3211625) (lf 7305649321597894688782) (lf 963870385950048390)) (node (lf 30239992635415) (lf 1080987063388209219) (lf 9003083073541012045894) (lf 30239992635415)) (node (lf 1712209) (lf 8855256909476329340980) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 1130534359494672422) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1597579) (lf 16577880247) (lf 1062977065811017832) (lf 1597579)) (node (lf 99517413499013) (lf 85766403506204) (lf 8707745990788493377558) (lf 99517413499013)) (node (lf 4094074925) (lf 810733698323562524) (lf 4094074925) (lf 4094074925)) (node (lf 778333) (lf 138002668584987) (lf 778333) (lf 778333))) (node (node (lf 11476770955) (lf 3514795) (lf 6789140484234552836104) (lf 11476770955)) (node (lf 95119232770189) (lf 783720904101576748) (lf 8560081975002093977638) (lf 95119232770189)) (node (lf 117111747289221) (lf 954857684640038942) (lf 117111747289221) (lf 117111747289221)) (node (lf 942181) (lf 137998105575436) (lf 942181) (lf 942181))) (node (node (lf 83418980732527781374738436) (lf 3350935) (lf 7674485122781442850828) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 954870336271843392) (lf 8560172056890246201400) (lf 132503030849709)) (node (lf 1663115) (lf 7822230229749414133804) (lf 1663115) (lf 1663115)) (node (lf 7584161865) (lf 1130533258909286422) (lf 7584161865) (lf 7584161865))) (node (node (lf 84122774184073) (lf 3375473) (lf 7305739393590442262542) (lf 84122774184073)) (node (lf 135802505339063) (lf 7822122132363240767512) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 9371954894725486215220) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 1130531061630828592) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074084997) (lf 16510779576) (lf 138004548026476) (lf 11074084997)) (node (lf 1035927981061849222) (lf 954848888547205148) (lf 6789194542823244169252) (lf 1035927981061849222)) (node (lf 8523358271) (lf 8264916049926136627228) (lf 8523358271) (lf 8523358271)) (node (lf 1728715) (lf 828747552714588168) (lf 1728715) (lf 1728715))) (node (node (lf 112711552835717) (lf 3473693) (lf 6789194527430081380360) (lf 112711552835717)) (node (lf 1433647) (lf 1080958479508570156) (lf 7674737338654227218470) (lf 1433647)) (node (lf 118210990497927) (lf 900818886352863262) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 1044920335231418382) (lf 1925315) (lf 1925315))) (node (node (lf 117108525670533) (lf 3293511) (lf 8560081960708442816524) (lf 117108525670533)) (node (lf 1482805) (lf 963880282359513160) (lf 9076861034940148318264) (lf 1482805)) (node (lf 100344827939107644646129676) (lf 8855355984270085161004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194667) (lf 891802896575283236) (lf 7584194667) (lf 7584194667))) (node (node (lf 1286173) (lf 3219847) (lf 6125057704176870785044) (lf 1286173)) (node (lf 35737953558581) (lf 1143997876691779608) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852433429) (lf 9371909859828724056118) (lf 7852433429) (lf 7852433429)) (node (lf 111225898279995991730552880) (lf 936849887965347896) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 2617434119) (lf 70927023792239) (lf 7674476113383164837896) (lf 2617434119)) (node (lf 7046897701) (lf 107213926793246) (lf 828752499980042276) (lf 7046897701)) (node (lf 70922862534705) (lf 8855256896282189807644) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101305045) (lf 1107970729612066824) (lf 15101305045) (lf 15101305045))) (node (node (lf 3288457229) (lf 3260711) (lf 7305793433487435923464) (lf 3288457229)) (node (lf 105015240155279) (lf 1144009973803499566) (lf 7231952435987167510576) (lf 105015240155279)) (node (lf 57729796874309) (lf 918839882200645662) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 828747553519894548) (lf 16443580645) (lf 16443580645))) (node (node (lf 47832447049751) (lf 3277145) (lf 8707800028486463782924) (lf 47832447049751)) (node (lf 103916265447589) (lf 963886874261880867) (lf 9003074065242245660740) (lf 103916265447589)) (node (lf 8707854109071898083468) (lf 7822320302841473335342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994218401956012) (lf 792724797103849499) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 2080612377) (lf 89620398456856) (lf 7231952420594004721684) (lf 2080612377)) (node (lf 12953526453) (lf 8855247886883911794712) (lf 12953526453) (lf 12953526453)) (node (lf 6376054807) (lf 9371909865326282195008) (lf 6376054807) (lf 6376054807)) (node (lf 1085498367650955440) (lf 1044942876092203076) (lf 1085498367650955440) (lf 1085498367650955440))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826975260759) (lf 108862054072390) (lf 77978150488493595035746308)) (node (lf 303139) (lf 963853888912908312) (lf 8560036930209727168534) (lf 303139)) (node (lf 2056383) (lf 8265060162915189489688) (lf 2056383) (lf 2056383)) (node (lf 6510272585) (lf 9371954907919625748556) (lf 6510272585) (lf 6510272585))) (node (node (lf 110511187370119) (lf 8657838145) (lf 6051207670890045292552) (lf 110511187370119)) (node (lf 26941055082509) (lf 117658683621406) (lf 8781695104366632828964) (lf 26941055082509)) (node (lf 1613893) (lf 9371900838335818137628) (lf 1613893) (lf 1613893)) (node (lf 8657838161) (lf 1130517865075179532) (lf 8657838161) (lf 8657838161))) (node (node (lf 1543675923) (lf 3359031) (lf 8781695088973470040072) (lf 1543675923)) (node (lf 4362477615) (lf 1008906378532118582) (lf 9076734929752535203888) (lf 4362477615)) (node (lf 1044949476249747652) (lf 1144030862041055262) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 6912794663) (lf 747682760361295894) (lf 6912794663) (lf 6912794663))) (node (node (lf 1677910037) (lf 3178861) (lf 8781388847497343172622) (lf 1677910037)) (node (lf 65424633159703) (lf 1144037463741677664) (lf 8707908152260916215888) (lf 65424633159703)) (node (lf 7583965261) (lf 8855301945472603127860) (lf 7583965261) (lf 7583965261)) (node (lf 17114718443) (lf 91268055351323) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1089541) (lf 16577781975) (lf 1099005862830047336) (lf 1089541)) (node (lf 1026919682631049378) (lf 783715955829489692) (lf 936831194455736342) (lf 1026919682631049378)) (node (lf 499757) (lf 918820090991067164) (lf 499757) (lf 499757)) (node (lf 778267) (lf 1130481580922486792) (lf 778267) (lf 778267))) (node (node (lf 7453250302387237781643) (lf 3375377) (lf 9002749773083725561864) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 819749701120606252) (lf 792724802472640550) (lf 130304007577765)) (node (lf 8412670170696942895236) (lf 1144008871808172062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942147) (lf 1130493675953225742) (lf 942147) (lf 942147))) (node (node (lf 86321931657363) (lf 3522881) (lf 7231790286609372577804) (lf 86321931657363)) (node (lf 131953275027628) (lf 1008911876090232867) (lf 7674737348549831868472) (lf 131953275027628)) (node (lf 59928551710789) (lf 8264961094718503436332) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257865) (lf 1107970730551590934) (lf 15638257865) (lf 15638257865))) (node (node (lf 828746454143238280) (lf 3195253) (lf 7674728318260832927758) (lf 828746454143238280)) (node (lf 100617327796375) (lf 9371648634557661675544) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080987069898653896) (lf 8855301946572114755638) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084186217) (lf 1130534360165761072) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 13221601413) (lf 2089211) (lf 1130538762373087342) (lf 13221601413)) (node (lf 2617548809) (lf 963877533110681628) (lf 8560081973902582349860) (lf 2617548809)) (node (lf 4228243487) (lf 7895990175650529263644) (lf 4228243487) (lf 4228243487)) (node (lf 1663131) (lf 891797947497889800) (lf 1663131) (lf 1663131))) (node (node (lf 918828891447050372) (lf 3408159) (lf 8560081958509419560968) (lf 918828891447050372)) (node (lf 61026184060943) (lf 1144021519279570988) (lf 891803994274971686) (lf 61026184060943)) (node (lf 1646665) (lf 1008905279020367902) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1071941932995690510) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7822122132367603810436) (lf 3375437) (lf 7674674273965792755724) (lf 7822122132367603810436)) (node (lf 64324987412517) (lf 1144024264971190339) (lf 1098979472739041336) (lf 64324987412517)) (node (lf 121510062301381) (lf 8265105209906579554348) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722466349) (lf 1130517866685792292) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 85837127663780156267462668) (lf 3441021) (lf 8560027921910960783380) (lf 85837127663780156267462668)) (node (lf 3825655833) (lf 7895981166252251250712) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 8265042170506912530496) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107185) (lf 1062950677531951160) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 10134560903) (lf 14093889002893308969022) (lf 6124958618387998687240) (lf 10134560903)) (node (lf 7046832137) (lf 98960543219742) (lf 8707745998485074772004) (lf 7046832137)) (node (lf 106115691389105) (lf 7896071240443822080028) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832803997) (lf 698136016963354636) (lf 14832803997) (lf 14832803997))) (node (node (lf 5435940873) (lf 3162411) (lf 8781532959386884407304) (lf 5435940873)) (node (lf 131403384938639) (lf 864790088998453300) (lf 9002839867066505691184) (lf 131403384938639)) (node (lf 57729259970569) (lf 1080969471201902622) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 891797948303196180) (lf 15906676933) (lf 15906676933))) (node (node (lf 84023517546404981246148614) (lf 3391835) (lf 8781713105571002810380) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 1008922871206674499) (lf 1071964472044535876) (lf 134702322458773)) (node (lf 16040730823) (lf 8265060175009817395246) (lf 16040730823) (lf 16040730823)) (node (lf 69826572574827) (lf 1130504672680280102) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253977) (lf 783715955561054232) (lf 828743703887020052) (lf 253977)) (node (lf 516157) (lf 7896026202248525037592) (lf 516157) (lf 516157)) (node (lf 65426780905495) (lf 7822338331533634011208) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 1071964473856475204) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1335429) (lf 13798732086116386390102) (lf 1062963871671484496) (lf 1335429)) (node (lf 1351843) (lf 1008913529116033048) (lf 9002803823975835500566) (lf 1351843)) (node (lf 1400987) (lf 8265105198911463276568) (lf 1400987) (lf 1400987)) (node (lf 6510256153) (lf 9371909876321398472788) (lf 6510256153) (lf 6510256153))) (node (node (lf 900803497552822404) (lf 3219847) (lf 7305586267904576503816) (lf 900803497552822404)) (node (lf 90671650296583557193433100) (lf 123151745310750) (lf 9076861023945032040484) (lf 90671650296583557193433100)) (node (lf 97926090784102505085681668) (lf 8855446047466539712540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095056) (lf 1130533258238197772) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 12013707411) (lf 3522871) (lf 9076861008551869251592) (lf 12013707411)) (node (lf 7583703085) (lf 900825489529700416) (lf 9076843016143592292400) (lf 7583703085)) (node (lf 1044949476249747592) (lf 1080987063388209182) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257831) (lf 1130504671606538262) (lf 15638257831) (lf 15638257831))) (node (node (lf 1677893641) (lf 3309933) (lf 6789149494732342476814) (lf 1677893641)) (node (lf 93696104703966975552176150) (lf 702645106767003672) (lf 1098992666878574672) (lf 93696104703966975552176150)) (node (lf 7584096337) (lf 8265060178308352278580) (lf 7584096337) (lf 7584096337)) (node (lf 17114718383) (lf 1130504673351368752) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1409392645) (lf 140204310192311) (lf 127553751744616) (lf 1409392645)) (node (lf 1368103) (lf 864776894657355804) (lf 6789149506826970382372) (lf 1368103)) (node (lf 12953559197) (lf 1080949679992324124) (lf 12953559197) (lf 12953559197)) (node (lf 1810643) (lf 1130485978969063432) (lf 1810643) (lf 1810643))) (node (node (lf 3020136461) (lf 3195157) (lf 7231871349203642138632) (lf 3020136461)) (node (lf 103915460010125) (lf 918828892922937388) (lf 8707691956389057855526) (lf 103915460010125)) (node (lf 12027664485213765386246) (lf 900815587817930782) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990885) (lf 1130500273023090702) (lf 1990885) (lf 1990885))) (node (node (lf 117108525670547) (lf 3227973) (lf 7674584201973245181964) (lf 117108525670547)) (node (lf 1466419) (lf 1080969474624847936) (lf 891813889879621688) (lf 1466419)) (node (lf 44535388872717) (lf 7822320301741961707564) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 747687700647411739) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 101165338640520) (lf 3162487) (lf 8560181040999756775438) (lf 101165338640520)) (node (lf 135801968320663) (lf 819738698689265688) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916691) (lf 8855337975369133785142) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186161) (lf 1130538758212337712) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 1105927) (lf 7852630109) (lf 138005219115126) (lf 1105927)) (node (lf 7046832167) (lf 1080953531236483100) (lf 9076590807967389319204) (lf 7046832167)) (node (lf 12953575599) (lf 7896017197248293535772) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 1044920334828765192) (lf 6510321741) (lf 6510321741))) (node (node (lf 1171471) (lf 3178789) (lf 792708309798223880) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 900827139535339566) (lf 8707908129171172032550) (lf 91277957943850287122169894)) (node (lf 40136939708425) (lf 900819985864507422) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 698140415546802196) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822230220957885309060) (lf 3539277) (lf 828739305840508940) (lf 7822230220957885309060)) (node (lf 64325255864341) (lf 963882476215304259) (lf 9076689904751377694788) (lf 64325255864341)) (node (lf 130306155323533) (lf 9372026947921477763116) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873069) (lf 1130533259848810532) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 990878240020267148) (lf 3359103) (lf 9002758786880050085908) (lf 990878240020267148)) (node (lf 11511056563710617616408) (lf 7895990173451506008088) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1098999269653364932) (lf 8855355995265201438784) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507057856721) (lf 1130537659237564472) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 11208351879) (lf 1148555360443678942) (lf 8707502788712033533960) (lf 11208351879)) (node (lf 1400875) (lf 105557613084702) (lf 8560181053094384680996) (lf 1400875)) (node (lf 106115624304824) (lf 7527172387765978988572) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510338079) (lf 738675560435449868) (lf 6510338079) (lf 6510338079))) (node (node (lf 106505) (lf 3457325) (lf 7674737322161552801800) (lf 106505)) (node (lf 8781442908838841073806) (lf 963869282075697204) (lf 7674728336952530599984) (lf 8781442908838841073806)) (node (lf 7047028745) (lf 963880277192015902) (lf 7047028745) (lf 7047028745)) (node (lf 15369543845) (lf 1044920335634071572) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615582834823) (lf 3539291) (lf 6789068429939049660430) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 1144030866671910996) (lf 936857582734803014) (lf 9002839869819446395028)) (node (lf 14966907023) (lf 8855392014166615818286) (lf 14966907023) (lf 14966907023)) (node (lf 13503521126143666995246) (lf 1130512369261789222) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 794655) (lf 819738699561877528) (lf 882786899415564308) (lf 794655)) (node (lf 516139) (lf 7822284261949826400280) (lf 516139) (lf 516139)) (node (lf 135804653068487) (lf 7896161336625625464904) (lf 135804653068487) (lf 135804653068487)) (node (lf 16309182643) (lf 1130538759554515012) (lf 16309182643) (lf 16309182643)))))) (node (node (node (node (node (lf 155653) (lf 16443662549) (lf 1044943975603830854) (lf 155653)) (node (lf 532509) (lf 900809545872900120) (lf 1062930884510711828) (lf 532509)) (node (lf 1548467) (lf 7527172385566955733016) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951382) (lf 8855446071655795523656) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 7305658333200028598407) (lf 8658083953) (lf 6493920521460625080328) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 112161125400606) (lf 8560226089090658467876) (lf 15772000427)) (node (lf 581699) (lf 7822338307344378200092) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 828747552983023628) (lf 1843423) (lf 1843423))) (node (node (lf 5436219405) (lf 3457327) (lf 9076689871766028861448) (lf 5436219405)) (node (lf 3288719405) (lf 1144013269854871604) (lf 7674737344151785357360) (lf 3288719405)) (node (lf 128107132035271) (lf 963882476215304222) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 1130534358286712852) (lf 7047274567) (lf 7047274567))) (node (node (lf 963870386017198226) (lf 3228003) (lf 6493992582353198022670) (lf 963870386017198226)) (node (lf 31339772698647) (lf 1144031961552699459) (lf 9003074066341757288518) (lf 31339772698647)) (node (lf 1071978771065159822) (lf 7084369478396991160372) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192090799) (lf 1062940781927301158) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 1597575) (lf 113039213249465437307715638) (lf 1130538760359821392) (lf 1597575)) (node (lf 3557138469) (lf 1143997876692082712) (lf 828744803398647830) (lf 3557138469)) (node (lf 4362575925) (lf 9372026936926361485336) (lf 4362575925) (lf 4362575925)) (node (lf 1549285556453179416) (lf 9371954913417183887446) (lf 1549285556453179416) (lf 1549285556453179416))) (node (node (lf 2885804043) (lf 3350935) (lf 675614719486377992) (lf 2885804043)) (node (lf 97318390292645) (lf 139648916504606) (lf 7231916401692590342182) (lf 97318390292645)) (node (lf 125907840344261) (lf 864785690750451742) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101296848) (lf 1107970729880502284) (lf 15101296848) (lf 15101296848))) (node (node (lf 29139004497941) (lf 3473723) (lf 1107960283714732040) (lf 29139004497941)) (node (lf 925745) (lf 918841539252813888) (lf 1098975074692530224) (lf 925745)) (node (lf 15772262603) (lf 7527055302971760164908) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 1044920335768289302) (lf 16577781927) (lf 16577781927))) (node (node (lf 204809) (lf 3260783) (lf 8560081961807954444302) (lf 204809)) (node (lf 135802102669491) (lf 7084252369413516525592) (lf 1071986462277091436) (lf 135802102669491)) (node (lf 15101206729) (lf 8265105214304626065460) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946257) (lf 936845489918836784) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4630814725) (lf 16443580601) (lf 1130537662727225452) (lf 4630814725)) (node (lf 819750800901554310) (lf 900827138327379996) (lf 8707610890496253411364) (lf 819750800901554310)) (node (lf 4362592311) (lf 7527046286976412385308) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 1130494775062216712) (lf 1827019) (lf 1827019))) (node (node (lf 112710479093899) (lf 3326231) (lf 8781397851398063046664) (lf 112710479093899)) (node (lf 8707709976289488486540) (lf 1008900885470511148) (lf 8707745999584586399782) (lf 8707709976289488486540)) (node (lf 15503794375) (lf 1080959575597105182) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 1130512367651176462) (lf 1892547) (lf 1892547))) (node (node (lf 117108257235077) (lf 3211591) (lf 8707610877302113878028) (lf 117108257235077)) (node (lf 12282388627) (lf 954873083104755784) (lf 8707908139066776682552) (lf 12282388627)) (node (lf 100344237589254090412032012) (lf 7822338316140471222316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 828752495148040219) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286299) (lf 3342711) (lf 1071934785230585870) (lf 1286299)) (node (lf 9076653869361651826838) (lf 963853888912605208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5704933445) (lf 9371900852629469298742) (lf 5704933445) (lf 5704933445)) (node (lf 111225898279995991999184976) (lf 1130511270958104632) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 1543626759) (lf 1711438234393477180) (lf 6493884492663606050824) (lf 1543626759)) (node (lf 3288637449) (lf 1144021518205829148) (lf 8560118002699601379364) (lf 3288637449)) (node (lf 1144019871287656622) (lf 7822239228152575868956) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 761933) (lf 1130534357481406472) (lf 761933) (lf 761933))) (node (node (lf 95667109314694) (lf 3162407) (lf 8707691939896383438856) (lf 95667109314694)) (node (lf 105015240155303) (lf 1008901980485607470) (lf 1062940780115361830) (lf 105015240155303)) (node (lf 4899528713) (lf 1080963973643681822) (lf 4899528713) (lf 4899528713)) (node (lf 7852564517) (lf 792714901499109396) (lf 7852564517) (lf 7852564517))) (node (node (lf 30238650327059) (lf 3424597) (lf 8560181039900245147660) (lf 30238650327059)) (node (lf 93091568025196665124454420) (lf 1080976073842098252) (lf 8707908145663846449220) (lf 93091568025196665124454420)) (node (lf 8707800064226900869260) (lf 8265006131814288850990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994218402152652) (lf 90168543707163) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 34636696838159) (lf 3506559) (lf 8560081965106489327636) (lf 34636696838159)) (node (lf 12953526455) (lf 7822230218754297856024) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653250196) (lf 9371900858127027437632) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1085498367919587504) (lf 1130512371275055172) (lf 1085498367919587504) (lf 1085498367919587504))))) (node (node (node (node (lf 155659) (lf 16443416757) (lf 1130534361642156102) (lf 155659)) (node (lf 794649) (lf 954852741401444376) (lf 8560027923010472411158) (lf 794649)) (node (lf 1564851) (lf 8855337958876459368472) (lf 1564851) (lf 1564851)) (node (lf 6510272597) (lf 8855392030659290234956) (lf 6510272597) (lf 6510272597))) (node (node (lf 204809) (lf 70927023743041) (lf 8707529810309797806088) (lf 204809)) (node (lf 1417261) (lf 116553870237726) (lf 9076734923155465437220) (lf 1417261)) (node (lf 1630403) (lf 7896161312436369653788) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 891797947766325260) (lf 2089183) (lf 2089183))) (node (node (lf 663601) (lf 3424565) (lf 9002947931467330224136) (lf 663601)) (node (lf 4362477615) (lf 963870386754863158) (lf 891809491833110576) (lf 4362477615)) (node (lf 114912455598217) (lf 963886874261880862) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 137998642446356) (lf 7449927719) (lf 7449927719))) (node (node (lf 1253401) (lf 3228009) (lf 7674584203072756809742) (lf 1253401)) (node (lf 65424633258023) (lf 1080987068958376032) (lf 1071965571556163654) (lf 65424633258023)) (node (lf 62127843418185) (lf 7822284277342989189172) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 1098969578946330662) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1335443) (lf 17114783975) (lf 1130533264412213352) (lf 1335443)) (node (lf 125906229502117) (lf 107212852936732) (lf 882787998927192086) (lf 125906229502117)) (node (lf 4094074909) (lf 819740897712521244) (lf 4094074909) (lf 4094074909)) (node (lf 761931) (lf 698134917183275016) (lf 761931) (lf 761931))) (node (node (lf 13624254603) (lf 3547567) (lf 7674584199774221926408) (lf 13624254603)) (node (lf 130303739125925) (lf 878297596391964716) (lf 8707655927592038826022) (lf 130303739125925)) (node (lf 8412670172896167502018) (lf 963864884028997662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876647) (lf 698139315632504846) (lf 876647) (lf 876647))) (node (node (lf 83418980840616371656237074) (lf 3375425) (lf 8707502790911056789516) (lf 83418980840616371656237074)) (node (lf 132504104607919) (lf 963875884313002048) (lf 8707746009480191049784) (lf 132504104607919)) (node (lf 1679437) (lf 8264952087519248678956) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 1130534358420930582) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 101715094462613) (lf 3408241) (lf 8560117990604973473806) (lf 101715094462613)) (node (lf 101717107859607) (lf 7895909108658213191704) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 9372026952319524274228) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913457) (lf 1062946279485440048) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13221568645) (lf 135256306679992) (lf 1099009161364930670) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 954870333855924252) (lf 7231916400593078714404) (lf 8486322024707295297670)) (node (lf 4228309039) (lf 8855211860285916020764) (lf 4228309039) (lf 4228309039)) (node (lf 2056403) (lf 1130504670667014152) (lf 2056403) (lf 2056403))) (node (node (lf 112711552966797) (lf 3490077) (lf 7231916385199915925512) (lf 112711552966797)) (node (lf 61026184060971) (lf 1080971124496269356) (lf 8560181054193896308774) (lf 61026184060971)) (node (lf 15503909063) (lf 918833285130780702) (lf 15503909063) (lf 15503909063)) (node (lf 1925283) (lf 1130531059349127182) (lf 1925283) (lf 1925283))) (node (node (lf 117110136348821) (lf 3342663) (lf 8707655913298387664908) (lf 117110136348821)) (node (lf 31339638579237) (lf 963880277192015939) (lf 1062950675720011832) (lf 31339638579237)) (node (lf 100344827939109294114897932) (lf 9371864818334892130348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742797) (lf 1130512369127571492) (lf 7315742797) (lf 7315742797))) (node (node (lf 1946329101) (lf 3375485) (lf 6493992585651732906004) (lf 1946329101)) (node (lf 3825655861) (lf 7084324427007554584600) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 8855446061760190873654) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279994892218925104) (lf 1130517868027969592) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 4764917767) (lf 69826975227999) (lf 8707493781512778776584) (lf 4764917767)) (node (lf 7046733833) (lf 95668450738206) (lf 7305793448880598712356) (lf 7046733833)) (node (lf 8657575993) (lf 7379562406379015110684) (lf 8657575993) (lf 8657575993)) (node (lf 15101305037) (lf 1130538755527983112) (lf 15101305037) (lf 15101305037))) (node (node (lf 5435940877) (lf 3309863) (lf 7674728314962298044424) (lf 5435940877)) (node (lf 131403519221903) (lf 1144021519413788718) (lf 7305739412282139934768) (lf 131403519221903)) (node (lf 44535120437257) (lf 954868679756480542) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1130504671472320532) (lf 15638241477) (lf 15638241477))) (node (node (lf 84022336846697872777953286) (lf 3293529) (lf 8781587004781436207116) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 963886874261880899) (lf 9076861041537218084932) (lf 101716973625493)) (node (lf 14027415751) (lf 8265042160611307880494) (lf 14027415751) (lf 14027415751)) (node (lf 1067481769849749676) (lf 792724804284579878) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 253981) (lf 83567380250648) (lf 7305739396888977145876) (lf 253981)) (node (lf 12416622745) (lf 7084369463003828371480) (lf 12416622745) (lf 12416622745)) (node (lf 7986667591) (lf 8855446067257749012544) (lf 7986667591) (lf 7986667591)) (node (lf 1085497268139327664) (lf 1130531062973005892) (lf 1085497268139327664) (lf 1085497268139327664))))) (node (node (node (node (lf 1106053) (lf 69826975260727) (lf 138001997889606) (lf 1106053)) (node (lf 319523) (lf 963877532842246168) (lf 8707610882799672016918) (lf 319523)) (node (lf 1466539) (lf 8855355973274968883224) (lf 1466539) (lf 1466539)) (node (lf 6510272537) (lf 9372026965513663807564) (lf 6510272537) (lf 6510272537))) (node (node (lf 110511187370117) (lf 3162371) (lf 6124994647185017716744) (lf 110511187370117)) (node (lf 59926672416805) (lf 117653516083230) (lf 9076843009546522525732) (lf 59926672416805)) (node (lf 46734412161093) (lf 8265105201110486532124) (lf 46734412161093) (lf 46734412161093)) (node (lf 794705) (lf 1044920335097200652) (lf 794705) (lf 794705))) (node (node (lf 3422740499) (lf 3408183) (lf 9076842994153359736840) (lf 3422740499)) (node (lf 7583703087) (lf 1008913531129298998) (lf 936845488106897456) (lf 7583703087)) (node (lf 936859236700815496) (lf 1008923970718318622) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040927463) (lf 1130494776001740822) (lf 16040927463) (lf 16040927463))) (node (node (lf 204823) (lf 3195245) (lf 9076536752677232869390) (lf 204823)) (node (lf 93694038668630720082395158) (lf 1144046257687216240) (lf 1044949471350030416) (lf 93694038668630720082395158)) (node (lf 62128917192777) (lf 7822320306140008218676) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 91269868027942) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1409359877) (lf 16577781943) (lf 1130537662458789992) (lf 1409359877)) (node (lf 1026915284114751620) (lf 810737553593761820) (lf 1044917585512824854) (lf 1026915284114751620)) (node (lf 499741) (lf 954848888546902044) (lf 499741) (lf 499741)) (node (lf 614427) (lf 698139315229851656) (lf 614427) (lf 614427))) (node (node (lf 1155085) (lf 3408145) (lf 738665114269679624) (lf 1155085)) (node (lf 103915728511117) (lf 864785697394393132) (lf 7231952430489609371686) (lf 103915728511117)) (node (lf 8412670172895966150788) (lf 810743593928343582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 747682759824424974) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 99516071190675) (lf 3547567) (lf 6493992581253686394892) (lf 99516071190675)) (node (lf 1080969475564880044) (lf 1008911880586788928) (lf 8560181064089500958776) (lf 1080969475564880044)) (node (lf 42336231399437) (lf 8265006130714777223212) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145189) (lf 1130538756467507222) (lf 16175145189) (lf 16175145189))) (node (node (lf 84122707067016) (lf 3277173) (lf 8560172033800502018062) (lf 84122707067016)) (node (lf 135801968418983) (lf 774702701744472088) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839167571) (lf 7527172402059630149686) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695761) (lf 1098975076504469552) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 11074183301) (lf 2056435) (lf 138004682244206) (lf 11074183301)) (node (lf 7046750245) (lf 1008895937198424092) (lf 8707655926492527198244) (lf 7046750245)) (node (lf 8523341871) (lf 8264925057125391384604) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956932425629850) (lf 1130512367248523272) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918828892453707914) (lf 3440927) (lf 8707655911099364409352) (lf 918828892453707914)) (node (lf 61026049810471) (lf 810743601377476654) (lf 8560226090190170095654) (lf 61026049810471)) (node (lf 44535120453701) (lf 1080962874132037662) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1130534357884059662) (lf 1876069) (lf 1876069))) (node (node (lf 7822230220957885309074) (lf 3391821) (lf 8560117989505461846028) (lf 7822230220957885309074)) (node (lf 64324987412501) (lf 1144024269602144328) (lf 7674737355146901635140) (lf 64324987412501)) (node (lf 130306155323589) (lf 8855401020266358947884) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 1044925283906158628) (lf 7315497005) (lf 7315497005))) (node (node (lf 103914386137229) (lf 3473789) (lf 9002749779680795328532) (lf 103914386137229)) (node (lf 4362543157) (lf 8264916047727113371672) (lf 4362543157) (lf 4362543157)) (node (lf 134705007206597) (lf 8855337980866691924032) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192074449) (lf 1130533261190987832) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 11208302727) (lf 14093889002893308837950) (lf 6789041405042750504968) (lf 11208302727)) (node (lf 7046897673) (lf 107214463729694) (lf 9002893903664964468772) (lf 7046897673)) (node (lf 106115557171377) (lf 8265006121918684200988) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832738461) (lf 1130481581190922252) (lf 14832738461) (lf 14832738461))) (node (node (lf 401423) (lf 3375405) (lf 9002893888271801679880) (lf 401423)) (node (lf 131404458745999) (lf 878307492533633076) (lf 9076626843361478115376) (lf 131404458745999)) (node (lf 7047094345) (lf 1144019866924613662) (lf 7047094345) (lf 7047094345)) (node (lf 15906676901) (lf 1130512368053829652) (lf 15906676901) (lf 15906676901))) (node (node (lf 84023517546408279848181766) (lf 3440987) (lf 9076861010750892507148) (lf 84023517546408279848181766)) (node (lf 6936804533563976614036) (lf 1008922877850550356) (lf 1098986069808808004) (lf 6936804533563976614036)) (node (lf 14027382927) (lf 8855355985369596788782) (lf 14027382927) (lf 14027382927)) (node (lf 69826572574823) (lf 882796796832153638) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 4362330137) (lf 810737553325326360) (lf 7305793440084505690132) (lf 4362330137)) (node (lf 499755) (lf 8264961083723387158552) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 8265060189303468556360) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 1130534361507938372) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1597573) (lf 13798732086116386390070) (lf 1130533262801600592) (lf 1597573)) (node (lf 1368227) (lf 1080953530968047640) (lf 9076590800270807924758) (lf 1368227)) (node (lf 2056363) (lf 8855401009271242670104) (lf 2056363) (lf 2056363)) (node (lf 5704851481) (lf 8855446078252865290324) (lf 5704851481) (lf 5704851481))) (node (node (lf 109961364447366) (lf 3260675) (lf 7674521149379438624776) (lf 109961364447366)) (node (lf 90673421238059478307651620) (lf 123158389325854) (lf 1062939680603734052) (lf 90673421238059478307651620)) (node (lf 97926681079912863791333380) (lf 9371954881531346681884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958095056) (lf 1071941932861472780) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 14161191059) (lf 3277113) (lf 1062924287440945160) (lf 14161191059)) (node (lf 4362477613) (lf 900825483422752832) (lf 1044931879163985968) (lf 4362477613)) (node (lf 1044949476249731208) (lf 1144037459110920222) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577847527) (lf 882790749182656534) (lf 16577847527) (lf 16577847527))) (node (node (lf 3825410069) (lf 3342701) (lf 8560036925811680657422) (lf 3825410069)) (node (lf 93696104730989123407757334) (lf 6346382606463792283672) (lf 9076861061328427384936) (lf 93696104730989123407757334)) (node (lf 12396716473473078755400) (lf 8855355988668131672116) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9372026984762366017710) (lf 882802294390292528) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 2483134469) (lf 9372058511608756486326) (lf 138004279591016) (lf 2483134469)) (node (lf 3691372583) (lf 864780749122306076) (lf 7231871364596804927524) (lf 3691372583)) (node (lf 12685058221) (lf 1144000075715035164) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 738675560167014408) (lf 1810635) (lf 1810635))) (node (node (lf 5167620109) (lf 3277077) (lf 7305658325498614562824) (lf 5167620109)) (node (lf 130303739076749) (lf 918841537910636588) (lf 9002839861568947552294) (lf 130303739076749)) (node (lf 12027736542807803314182) (lf 918829986595848222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876163) (lf 828747553117241358) (lf 1876163) (lf 1876163))) (node (node (lf 86321931657349) (lf 3260741) (lf 738667313292935180) (lf 86321931657349)) (node (lf 3691421747) (lf 1144019869408149568) (lf 8560226100085774745656) (lf 3691421747)) (node (lf 59928820162573) (lf 7896107278036934131756) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 747687708499165220) (lf 1925227) (lf 1925227))) (node (node (lf 101165338624136) (lf 3211639) (lf 891790800135438350) (lf 101165338624136)) (node (lf 7010591510958326464662) (lf 864774695634059288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 8265060179407863906358) (lf 16309215443) (lf 16309215443)) (node (lf 62129722499121) (lf 96765613572123) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1006706695) (lf 7852630077) (lf 5239505895649074839560) (lf 1006706695)) (node (lf 3825524745) (lf 1080949679992627228) (lf 792723702961012772) (lf 3825524745)) (node (lf 17114341567) (lf 8264952078723155656732) (lf 17114341567) (lf 17114341567)) (node (lf 794717) (lf 1130531058946473992) (lf 794717) (lf 794717))) (node (node (lf 3154370575) (lf 3195173) (lf 7231952413996934955016) (lf 3154370575)) (node (lf 91277957880799342247591950) (lf 918829992434565166) (lf 9076843010646034153510) (lf 91277957880799342247591950)) (node (lf 5436416071) (lf 918834384642424862) (lf 5436416071) (lf 5436416071)) (node (lf 7047258149) (lf 1130485979774369812) (lf 7047258149) (lf 7047258149))) (node (node (lf 1237015) (lf 3178833) (lf 7305793435686459179020) (lf 1237015)) (node (lf 64324987297813) (lf 963882483530252364) (lf 891820486949388356) (lf 64324987297813)) (node (lf 130306960629957) (lf 8264952088618760306734) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 1071946881670430756) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 990895282651873428) (lf 3383707) (lf 6789194534027151147028) (lf 990895282651873428)) (node (lf 106115288719541) (lf 8264925054926368129048) (lf 106115288719541) (lf 106115288719541)) (node (lf 990909030104334484) (lf 9371864829330008408128) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507057856689) (lf 1130538758749208632) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 13355835527) (lf 1148555360443678910) (lf 639585922467348488) (lf 13355835527)) (node (lf 3154485291) (lf 107215269134366) (lf 8707755005684329529380) (lf 3154485291)) (node (lf 106115624304816) (lf 7896107269240841109532) (lf 106115624304816) (lf 106115624304816)) (node (lf 8523604055) (lf 747682759690207244) (lf 8523604055) (lf 8523604055))) (node (node (lf 3288440841) (lf 3506477) (lf 8560181037701221892104) (lf 3288440841)) (node (lf 8781505959783715651726) (lf 1008905283517022260) (lf 8560172052492199690288) (lf 8781505959783715651726)) (node (lf 99135754491495030974873608) (lf 1008916274136809502) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 9003074085041038983332) (lf 1130531059751780372) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 118207768879239) (lf 3318163) (lf 6051207674188580175886) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 1008923970718318659) (lf 8707908146763358076998) (lf 9002857884217955877012)) (node (lf 16040648847) (lf 9371900848231422787630) (lf 16040648847) (lf 16040648847)) (node (lf 13503584177088541540398) (lf 936839992360697894) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 6510092319) (lf 878301993096364056) (lf 8560181044298291658772) (lf 6510092319)) (node (lf 516123) (lf 7896071238244798824472) (lf 516123) (lf 516123)) (node (lf 122609976533143) (lf 8855392028460266979400) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056519836713138) (lf 107760730013723) (lf 9224480056519836713138) (lf 9224480056519836713138)))))) (node (node (node (node (node (lf 286725) (lf 16443662517) (lf 1130531063107223622) (lf 286725)) (node (lf 794653) (lf 900827138058944536) (lf 6493992586751244533782) (lf 794653)) (node (lf 1548459) (lf 7822320290746845429784) (lf 1548459) (lf 1548459)) (node (lf 1108003719927611542) (lf 9371954905720602493000) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1122313) (lf 8658083937) (lf 7305577260705321746440) (lf 1122313)) (node (lf 11745452171) (lf 112155286855710) (lf 8707800041680603316260) (lf 11745452171)) (node (lf 614467) (lf 7896125283639350624284) (lf 614467) (lf 614467)) (node (lf 17114603743) (lf 1130504670935449612) (lf 17114603743) (lf 17114603743))) (node (node (lf 401417) (lf 3506479) (lf 891787501600555016) (lf 401417)) (node (lf 35737416622125) (lf 1144021519816441908) (lf 8560181059691454447664) (lf 35737416622125)) (node (lf 114912455614601) (lf 1008918473160097822) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 1098963531162615828) (lf 7047274535) (lf 7047274535))) (node (node (lf 7896026202252887867526) (lf 3260771) (lf 6789140487533087719438) (lf 7896026202252887867526)) (node (lf 65424767508519) (lf 1144031966183538774) (lf 9076861042636729712710) (lf 65424767508519)) (node (lf 1071978771065127054) (lf 7822239241346715402292) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 140203907735783) (lf 1130533259983028262) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1204363) (lf 17114783987) (lf 114359612211280) (lf 1204363)) (node (lf 3557072901) (lf 1144021517937393688) (lf 7305793441184017317910) (lf 3557072901)) (node (lf 4362575917) (lf 774704900767727644) (lf 4362575917) (lf 4362575917)) (node (lf 1549291054145536024) (lf 9372026971011221946454) (lf 1549291054145536024) (lf 1549291054145536024))) (node (node (lf 5033287691) (lf 3416479) (lf 6125057697579801018376) (lf 5033287691)) (node (lf 97318390292621) (lf 139646432993310) (lf 7305703377987562766374) (lf 97318390292621)) (node (lf 112713432342661) (lf 900814488306286622) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1130538755796418572) (lf 843877) (lf 843877))) (node (node (lf 46732801155093) (lf 3506491) (lf 6051171644292049518604) (lf 46732801155093)) (node (lf 7583834161) (lf 954868685058244672) (lf 1107982273947287600) (lf 7583834161)) (node (lf 13758980235) (lf 8264925065921484406828) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 1130531059885998102) (lf 15503777959) (lf 15503777959))) (node (node (lf 466969) (lf 3285391) (lf 8707655914397899292686) (lf 466969)) (node (lf 105015777091751) (lf 7379400274593406222360) (lf 9076897092324469669996) (lf 105015777091751)) (node (lf 16174948553) (lf 8855401024664405458996) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946225) (lf 1130517867491098672) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 9463472261) (lf 16510779624) (lf 1108015261108060268) (lf 9463472261)) (node (lf 1035927981531652258) (lf 918820090991370268) (lf 9002758795676143108132) (lf 1035927981531652258)) (node (lf 4362592303) (lf 7822194192156302082076) (lf 4362592303) (lf 4362592303)) (node (lf 2056415) (lf 792718755695558664) (lf 2056415) (lf 2056415))) (node (node (lf 95118293049477) (lf 3375389) (lf 9002758780282980319240) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 1008900880973979692) (lf 9002893904764476096550) (lf 8707709974640019669132)) (node (lf 13490512007) (lf 1144009971319816222) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 936833944174329870) (lf 1892515) (lf 1892515))) (node (node (lf 117110136316053) (lf 3227975) (lf 6789194529629104635916) (lf 117110136316053)) (node (lf 16308953267) (lf 954873077803057219) (lf 1044936277210497080) (lf 16308953267)) (node (lf 100344827885064449117683724) (lf 7896125292435443646508) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 828752501791981604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269907) (lf 3449251) (lf 7674521155976508391444) (lf 1269907)) (node (lf 9076653868811560468630) (lf 1008889885857398808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852433477) (lf 8265105215404137693238) (lf 7852433477) (lf 7852433477)) (node (lf 111225898279995991999184944) (lf 891813891691561016) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 2617368583) (lf 1711431637323710524) (lf 6789032397843495747592) (lf 2617368583)) (node (lf 7046832165) (lf 94568939094046) (lf 8707691955289546227748) (lf 7046832165)) (node (lf 1581121) (lf 7896026204447548293148) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 1098963530357309448) (lf 6241755165) (lf 6241755165))) (node (node (lf 1006739465) (lf 3211559) (lf 9002839845076273135624) (lf 1006739465)) (node (lf 97318524477583) (lf 1008913530592428078) (lf 1071947979370119206) (lf 97318524477583)) (node (lf 57729259986953) (lf 1144014369366392862) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 792718756500865044) (lf 6778560549) (lf 6778560549))) (node (node (lf 47830836371475) (lf 3178841) (lf 891789700623810572) (lf 47830836371475)) (node (lf 101716973740197) (lf 1144026463994478659) (lf 9076843027138708570180) (lf 101716973740197)) (node (lf 8707854109071898132620) (lf 8855301942174068244526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218402152620) (lf 90170356400164) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 52228882882575) (lf 3539327) (lf 8707655917696434176020) (lf 52228882882575)) (node (lf 12416639129) (lf 7896017195049270280216) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 8265105220901695832128) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 936856485035114564) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 286739) (lf 1103514964915290292) (lf 1130537660177088582) (lf 286739)) (node (lf 6510092313) (lf 954846689523949592) (lf 738672810851074070) (lf 6510092313)) (node (lf 1564843) (lf 9371846792941266337816) (lf 1564843) (lf 1564843)) (node (lf 5839167561) (lf 8855401037858544992332) (lf 5839167561) (lf 5839167561))) (node (node (lf 598025) (lf 8657969249) (lf 9002677715489687502856) (lf 598025)) (node (lf 24741897609229) (lf 116561319460894) (lf 936838891037130788) (lf 24741897609229)) (node (lf 1663171) (lf 8265096193911231774748) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 1130512367516958732) (lf 1843297) (lf 1843297))) (node (node (lf 10035389090457404407816) (lf 3473717) (lf 936823497874341896) (lf 10035389090457404407816)) (node (lf 401455) (lf 963877534855512118) (lf 8560226095687728234544) (lf 401455)) (node (lf 128106595131529) (lf 1008922871206674462) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798663) (lf 738675561106538518) (lf 7986798663) (lf 7986798663))) (node (node (lf 13745439023113) (lf 3260777) (lf 8560027918612425900046) (lf 13745439023113)) (node (lf 65424633258007) (lf 1144037461594194016) (lf 1098987169320435782) (lf 65424633258007)) (node (lf 5436448841) (lf 7896071253637961613364) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735727) (lf 1130537658029604902) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 1597587) (lf 17114783959) (lf 1071984265065775208) (lf 1597587)) (node (lf 125905692565637) (lf 774708756574732316) (lf 8560181045397803286550) (lf 125905692565637)) (node (lf 499765) (lf 864776894657314844) (lf 499765) (lf 499765)) (node (lf 761883) (lf 1130480481410842632) (lf 761883) (lf 761883))) (node (node (lf 11476787339) (lf 3162383) (lf 8560027915313891016712) (lf 11476787339)) (node (lf 103915728511141) (lf 810742501865848876) (lf 9002803832771928522790) (lf 103915728511141)) (node (lf 7822338331541218279556) (lf 1008900880973791262) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 1130485979371716622) (lf 942183) (lf 942183))) (node (node (lf 83418980840614172431630340) (lf 3408193) (lf 5534689831825006821388) (lf 83418980840614172431630340)) (node (lf 132504104607917) (lf 963875879145463872) (lf 9002893914660080746552) (lf 132504104607917)) (node (lf 44535388921925) (lf 8855247897879028072492) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145191) (lf 1098963531296833558) (lf 16175145191) (lf 16175145191))) (node (node (lf 101715094462601) (lf 3457393) (lf 828740405352136718) (lf 101715094462601)) (node (lf 135802102669479) (lf 8264843990133075312664) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353741) (lf 7822284278442500816950) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084202545) (lf 1130533260654116912) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 10000375941) (lf 16510681272) (lf 1130537662861443182) (lf 10000375941)) (node (lf 3288653861) (lf 963856087935901724) (lf 7305703376888051138596) (lf 3288653861)) (node (lf 4228309023) (lf 9371720694350722990108) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 882790748243132424) (lf 1728667) (lf 1728667))) (node (node (lf 774704907278172292) (lf 3522845) (lf 7305703361494888349704) (lf 774704907278172292)) (node (lf 26941189316623) (lf 1144008874291871788) (lf 8707755006783841157158) (lf 26941189316623)) (node (lf 14430036103) (lf 954862082686615582) (lf 14430036103) (lf 14430036103)) (node (lf 1990851) (lf 1062934733740933134) (lf 1990851) (lf 1990851))) (node (node (lf 117110136283269) (lf 3424585) (lf 792710508821479436) (lf 117110136283269)) (node (lf 31339638579221) (lf 963880284506996808) (lf 9003083065844430651448) (lf 31339638579221)) (node (lf 114912724082885) (lf 8265096202707324796972) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194637) (lf 936838887815544859) (lf 7584194637) (lf 7584194637))) (node (node (lf 4093878293) (lf 3391869) (lf 7305649324896429572116) (lf 4093878293)) (node (lf 31339772813337) (lf 7379472332187444281368) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726246480931749908) (lf 9371954895824997842998) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 1044936279022436408) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4765048839) (lf 69826975227967) (lf 630578723212591112) (lf 4765048839)) (node (lf 3825606665) (lf 107214061027358) (lf 7674728330355460833316) (lf 3825606665)) (node (lf 8657575985) (lf 7527136358968959959068) (lf 8657575985) (lf 8657575985)) (node (lf 15101304989) (lf 85221279006728) (lf 15101304989) (lf 15101304989))) (node (node (lf 122889) (lf 3408169) (lf 8560172030501967134728) (lf 122889)) (node (lf 96218744414351) (lf 819754099167117364) (lf 7674674293757002055728) (lf 96218744414351)) (node (lf 7047028805) (lf 963875879145439262) (lf 7047028805) (lf 7047028805)) (node (lf 15638241445) (lf 882790749048438804) (lf 15638241445) (lf 15638241445))) (node (node (lf 84023517438318590189256710) (lf 3342681) (lf 936825696897597452) (lf 84023517438318590189256710)) (node (lf 134702591025317) (lf 963886881576763476) (lf 1062957272789778500) (lf 134702591025317)) (node (lf 14027415695) (lf 8855337970971087274030) (lf 14027415695) (lf 14027415695)) (node (lf 1080994217999302828) (lf 1130500274633703462) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 4362330141) (lf 107212584501272) (lf 8560117993903508357140) (lf 4362330141)) (node (lf 12953526425) (lf 7379517368183718068248) (lf 12953526425) (lf 12953526425)) (node (lf 5839052823) (lf 9371954901322555981888) (lf 5839052823) (lf 5839052823)) (node (lf 1990771) (lf 1062957274601717828) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1138821) (lf 69826975162423) (lf 1044949473161969744) (lf 1138821)) (node (lf 352291) (lf 1008895936929988632) (lf 6789194535126662774806) (lf 352291)) (node (lf 1466523) (lf 8265096191712208519192) (lf 1466523) (lf 1466523)) (node (lf 5839069209) (lf 8265105231896812109908) (lf 5839069209) (lf 5839069209))) (node (node (lf 83572078723204) (lf 3187075) (lf 6493929528659879837704) (lf 83572078723204)) (node (lf 59926672416781) (lf 117660831105054) (lf 1044925282094219300) (lf 59926672416781)) (node (lf 55530505183301) (lf 8855401011470265925660) (lf 55530505183301) (lf 55530505183301)) (node (lf 1056865) (lf 1130531059214909452) (lf 1056865) (lf 1056865))) (node (node (lf 5570224147) (lf 3424567) (lf 1044909888931430408) (lf 5570224147)) (node (lf 4362477613) (lf 1144014371850010678) (lf 8707908134668730171440) (lf 4362477613)) (node (lf 8560226109437932765320) (lf 1080981565829988382) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 792718756635082774) (lf 16577798375) (lf 16577798375))) (node (node (lf 1677910025) (lf 3244397) (lf 738668412804562958) (lf 1677910025)) (node (lf 93696104730989123407855654) (lf 1144046255204073539) (lf 9076861048134287851600) (lf 93696104730989123407855654)) (node (lf 6510223433) (lf 8265042163909842763828) (lf 6510223433) (lf 6510223433)) (node (lf 17114718439) (lf 137999850405926) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 2483101701) (lf 16577650871) (lf 1108013062084804712) (lf 2483101701)) (node (lf 1026919682161262724) (lf 810733699330375708) (lf 9076861016248450646038) (lf 1026919682161262724)) (node (lf 12953559221) (lf 963856087935860764) (lf 12953559221) (lf 12953559221)) (node (lf 12765570287955020955674) (lf 1130484879457419272) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 5167489035) (lf 3490065) (lf 6494001586253917896712) (lf 5167489035)) (node (lf 130304812916909) (lf 864785690951942188) (lf 7674674288259443916838) (lf 130304812916909)) (node (lf 1630279) (lf 819750793317302302) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1130494775464869902) (lf 1892581) (lf 1892581))) (node (node (lf 117108257235091) (lf 3178821) (lf 6789140486433576091660) (lf 117108257235091)) (node (lf 131954281685166) (lf 1008911876090257472) (lf 8707755016679445807160) (lf 131954281685166)) (node (lf 59928551710733) (lf 8855301941074556616748) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241481) (lf 85222218530838) (lf 15638241481) (lf 15638241481))) (node (node (lf 101165338640532) (lf 3309941) (lf 8707745986390446866446) (lf 101165338640532)) (node (lf 105015642742935) (lf 783709901133430808) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150867) (lf 7896107283534492270646) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695729) (lf 1130537658700693552) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13221666949) (lf 2056427) (lf 134149009473563) (lf 13221666949)) (node (lf 3825606695) (lf 1008892084880957468) (lf 8781442902787499622436) (lf 3825606695)) (node (lf 8523341855) (lf 7084360458003596869660) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 936833943771676680) (lf 1810525) (lf 1810525))) (node (node (lf 7527046286980775231620) (lf 3473695) (lf 8781442887394336833544) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 819750800632234030) (lf 8707800042780114944038) (lf 61026049777679)) (node (lf 4899528773) (lf 1144013269854748702) (lf 4899528773) (lf 4899528773)) (node (lf 7315726437) (lf 1098963530759962638) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822230218758660702340) (lf 3457357) (lf 8707691942095406694412) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 954875276826345539) (lf 8560181070686570725444) (lf 31339638464533)) (node (lf 114912724033677) (lf 8855446056262632734764) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016382146554406048989228) (lf 1130531060825522212) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 121506572181645) (lf 3506557) (lf 738671711339446292) (lf 121506572181645)) (node (lf 3825639449) (lf 7084333434206809341976) (lf 3825639449) (lf 3825639449)) (node (lf 121510330671253) (lf 7896125303430559924288) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074417) (lf 1071957876786708536) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 13355786375) (lf 14093889002892771967038) (lf 7674485120582419595272) (lf 13355786375)) (node (lf 10920724719606016802824) (lf 100066497314846) (lf 882795695508586532) (lf 10920724719606016802824)) (node (lf 869299194305118384) (lf 8855301932278463594524) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1826911) (lf 698139315498287116) (lf 1826911) (lf 1826911))) (node (node (lf 663567) (lf 3391789) (lf 9076680864566774104072) (lf 663567)) (node (lf 7010555477762724118670) (lf 900818886352986164) (lf 828759097049808944) (lf 7010555477762724118670)) (node (lf 5436416009) (lf 918844280247222302) (lf 5436416009) (lf 5436416009)) (node (lf 16443547845) (lf 936833944576983060) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615582834835) (lf 3473755) (lf 1062926486464200716) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 1080980466318344259) (lf 1107993269063565380) (lf 9002857885867424759972)) (node (lf 16040730767) (lf 7896161322331974303790) (lf 16040730767) (lf 16040730767)) (node (lf 69826572574767) (lf 1130511269750145062) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6509813785) (lf 878300893584719896) (lf 8560172037099036901396) (lf 6509813785)) (node (lf 499739) (lf 8855256894083166552088) (lf 499739) (lf 499739)) (node (lf 118211661586583) (lf 8855355999663247949896) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 1130537660042870852) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1138823) (lf 13798732086116386258998) (lf 1130534362313244752) (lf 1138823)) (node (lf 1400995) (lf 1080947480969371672) (lf 792716006379618326) (lf 1400995)) (node (lf 2056347) (lf 9371909843336049639448) (lf 2056347) (lf 2056347)) (node (lf 6510157849) (lf 9371954912317672259668) (lf 6510157849) (lf 6510157849))) (node (node (lf 109961364447364) (lf 3285391) (lf 8559964864919107715080) (lf 109961364447364)) (node (lf 90673421184014633310388236) (lf 131952334995486) (lf 1071946879858491428) (lf 90673421184014633310388236)) (node (lf 97926681115941660810297348) (lf 783720896249823262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101313244) (lf 1130534357749841932) (lf 15101313244) (lf 15101313244))) (node (node (lf 14161207443) (lf 3359035) (lf 9003083039456151584776) (lf 14161207443)) (node (lf 7583703085) (lf 900827140743299136) (lf 9003074054247129382960) (lf 7583703085)) (node (lf 1663051) (lf 1144046255204073502) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1130511268676403222) (lf 16040911047) (lf 16040911047))) (node (node (lf 204821) (lf 3162479) (lf 747675612059320334) (lf 204821)) (node (lf 93696104730988573316399126) (lf 6420169582758764707864) (lf 1099005861018108008) (lf 93696104730988573316399126)) (node (lf 14027432137) (lf 8265096207105371308084) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 1130511270421233712) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4630618117) (lf 16577896681) (lf 1071986461069115419) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 864776894858919964) (lf 7305658340891777351716) (lf 88859811120685952352403462)) (node (lf 12685058205) (lf 6420241642551826022428) (lf 12685058205) (lf 12685058205)) (node (lf 2056413) (lf 1130493675550572552) (lf 2056413) (lf 2056413))) (node (node (lf 5167751181) (lf 3326229) (lf 7674593206973476683784) (lf 5167751181)) (node (lf 6936768500368374268044) (lf 954857684640227372) (lf 828753599491670054) (lf 6936768500368374268044)) (node (lf 98531217821732469624815622) (lf 954858784151683102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 1130504671069667342) (lf 1876131) (lf 1876131))) (node (node (lf 99516339658901) (lf 3293509) (lf 6494001588452941152268) (lf 99516339658901)) (node (lf 12282405043) (lf 1144019866924638272) (lf 8707800052675719594040) (lf 12282405043)) (node (lf 59929625468997) (lf 8265042159511796252716) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449976939) (lf 1130494776941264932) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269787) (lf 3252619) (lf 936826796409225230) (lf 1269787)) (node (lf 9076653869361651925158) (lf 900803493189894168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 8855355989767643299894) (lf 14430134419) (lf 14430134419)) (node (lf 70926084153393) (lf 96767426166832) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 1543577607) (lf 1711438234930479196) (lf 5460866824533992112136) (lf 1543577607)) (node (lf 7046897703) (lf 1080971123422527516) (lf 7231952429390097743908) (lf 7046897703)) (node (lf 12819292335) (lf 8855247889082935050268) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 1062934733338279944) (lf 6241820749) (lf 6241820749))) (node (node (lf 9961448981879698046982) (lf 3260709) (lf 7305739390291907379208) (lf 9961448981879698046982)) (node (lf 91277957943850287122169870) (lf 954858789453594670) (lf 1044926381605847078) (lf 91277957943850287122169870)) (node (lf 57729796874311) (lf 954863182198259742) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852630117) (lf 738675560972320788) (lf 7852630117) (lf 7852630117))) (node (node (lf 30238650343447) (lf 3244369) (lf 7674728317161321299980) (lf 30238650343447)) (node (lf 93089501971846011145191444) (lf 1008918477656555596) (lf 8560226106682844512324) (lf 93089501971846011145191444)) (node (lf 130305886822541) (lf 7896026214343152943150) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 1130534359360454692) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 990895282651873420) (lf 3408255) (lf 7231916391796985692180) (lf 990895282651873420)) (node (lf 101717107974297) (lf 6715425574329711493144) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098999269653364884) (lf 7896161332227578953792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057660081) (lf 101165472677944) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11208417415) (lf 1148555360443547838) (lf 5534689829625983565832) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 109962102112286) (lf 9002902910864219226148) (lf 90068884478223274941366282)) (node (lf 106115624272048) (lf 8265042150715703230492) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376054815) (lf 1130494775330652172) (lf 6376054815) (lf 6376054815))) (node (node (lf 5435924489) (lf 3522861) (lf 8707754990291166740488) (lf 5435924489)) (node (lf 8781505959783715618958) (lf 1008905279020490804) (lf 8707746005082144538672) (lf 8781505959783715618958)) (node (lf 114912455614661) (lf 1080973869248479262) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1062934734143586324) (lf 1892455) (lf 1892455))) (node (node (lf 118209782161559) (lf 3514795) (lf 6124994650483552600078) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 1008923977362178134) (lf 8781695123058330501190) (lf 9002857885867424645268)) (node (lf 1071978771065159878) (lf 8265105211006091182126) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13503584176538450182190) (lf 1130517866820010022) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 237593) (lf 864780748853870616) (lf 1044916486001197076) (lf 237593)) (node (lf 417835) (lf 8265006119719660945432) (lf 417835) (lf 417835)) (node (lf 135804116066455) (lf 9371900862525073948744) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 107762542444612) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 155655) (lf 16443547861) (lf 1062958374113345606) (lf 155655)) (node (lf 6510092317) (lf 918823944382414872) (lf 6789140491931134230550) (lf 6510092317)) (node (lf 1548443) (lf 7896107267041817853976) (lf 1548443) (lf 1548443)) (node (lf 1108007568553853078) (lf 9372026963314640552008) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 73735) (lf 8658083905) (lf 7674512142180183867400) (lf 73735)) (node (lf 15772016811) (lf 112163272884254) (lf 8781587017975575740452) (lf 15772016811)) (node (lf 680003) (lf 8265060165114212745244) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 882790748511567884) (lf 1827031) (lf 1827031))) (node (node (lf 663561) (lf 3375413) (lf 8560226073697495678984) (lf 663561)) (node (lf 3288719405) (lf 864791194952532022) (lf 8707755012281399296048) (lf 3288719405)) (node (lf 128106595147913) (lf 1080976068271767582) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986864231) (lf 1130537656821645332) (lf 7986864231) (lf 7986864231))) (node (node (lf 963870386017198214) (lf 3178857) (lf 7231862345302922264590) (lf 963870386017198214)) (node (lf 65424767508503) (lf 1080987066810892384) (lf 1062958372301406278) (lf 65424767508503)) (node (lf 1071978770662473870) (lf 8264961099116549947444) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194343) (lf 1071947981182058534) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1335435) (lf 16577880279) (lf 138002668978256) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 89620666892316) (lf 8560172038198548529174) (lf 88255274414894044026257412)) (node (lf 532541) (lf 783712100156686364) (lf 532541) (lf 532541)) (node (lf 1549291054011318296) (lf 9372026976508780085344) (lf 1549291054011318296) (lf 1549291054011318296))) (node (node (lf 9597722763) (lf 3482023) (lf 6493992579054663139336) (lf 9597722763)) (node (lf 130304007577771) (lf 139651063988254) (lf 7674638259462424887334) (lf 130304007577771)) (node (lf 125908377247941) (lf 918828887084204062) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 85221547442188) (lf 876645) (lf 876645))) (node (node (lf 46732801187861) (lf 3522875) (lf 6493893502061884063756) (lf 46732801187861)) (node (lf 106114751783085) (lf 954868679756505152) (lf 7305793459875714990136) (lf 106114751783085)) (node (lf 1925323) (lf 7527082324569524437036) (lf 1925323) (lf 1925323)) (node (lf 1908841) (lf 1062934734277804054) (lf 1908841) (lf 1908841))) (node (node (lf 3825410057) (lf 3309935) (lf 792711608333107214) (lf 3825410057)) (node (lf 105015777091735) (lf 7526974227183351070744) (lf 1099008060041363564) (lf 105015777091735)) (node (lf 16175079633) (lf 8855446060660679245876) (lf 16175079633) (lf 16175079633)) (node (lf 70926084202601) (lf 1044931880975925296) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 10000343173) (lf 135256306679992) (lf 1130538762238869612) (lf 10000343173)) (node (lf 1035923583015338118) (lf 954852741669879836) (lf 747687706687225892) (lf 1035923583015338118)) (node (lf 4362592287) (lf 7895981168451274506268) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 1130500272620437512) (lf 1826971) (lf 1826971))) (node (node (lf 112710479093893) (lf 3391773) (lf 747672313524437000) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 1008913530458210348) (lf 882796795020214310) (lf 8707709976289488437388)) (node (lf 127008023060679) (lf 864790088797028382) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 1130517865209397262) (lf 1990891) (lf 1990891))) (node (node (lf 99516339626117) (lf 3260743) (lf 7674638245168773726220) (lf 99516339626117)) (node (lf 8929043885775664726162) (lf 954873085252239432) (lf 9003074058645175894072) (lf 8929043885775664726162)) (node (lf 100344827939109294114947084) (lf 8265060173910305767468) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 882795697320525860) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 3187075) (lf 675621316556144660) (lf 1269899)) (node (lf 1515577) (lf 1080947480969068568) (lf 1515577) (lf 1515577)) (node (lf 5704818709) (lf 8855401025763917086774) (lf 5704818709) (lf 5704818709)) (node (lf 111225898279995991998988336) (lf 1130512370469748792) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 4764852231) (lf 2089087) (lf 7231754255613330292744) (lf 4764852231)) (node (lf 3825508361) (lf 94562496643102) (lf 9002839860469435924516) (lf 3825508361)) (node (lf 4362543153) (lf 8264961085922410414108) (lf 4362543153) (lf 4362543153)) (node (lf 761885) (lf 1130537656016338952) (lf 761885) (lf 761885))) (node (node (lf 122893) (lf 3227943) (lf 828737106817253384) (lf 122893)) (node (lf 131403519221927) (lf 1080959579020197934) (lf 1098969577134391334) (lf 131403519221927)) (node (lf 5436416069) (lf 900825483422728222) (lf 5436416069) (lf 5436416069)) (node (lf 15906709733) (lf 1130500273425743892) (lf 15906709733) (lf 15906709733))) (node (node (lf 47830836371463) (lf 3211609) (lf 8560226075896518934540) (lf 47830836371463)) (node (lf 101716973740181) (lf 1144026468625399884) (lf 1044942874280263748) (lf 101716973740181)) (node (lf 8707854107422429315212) (lf 9371810776238875213870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855504637150434525356) (lf 137999716188196) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 86441664369572064459407374) (lf 734172511369134104) (lf 792714906867990548) (lf 86441664369572064459407374)) (node (lf 106115288703129) (lf 8264952076524132401176) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839151127) (lf 8855401031261475225664) (lf 5839151127) (lf 5839151127)) (node (lf 1085498367919390896) (lf 1130517868833275972) (lf 1085498367919390896) (lf 1085498367919390896))))) (node (node (node (node (lf 548883) (lf 2023543) (lf 1130538759688732742) (lf 548883)) (node (lf 794689) (lf 954870333587488792) (lf 6494001593950499291158) (lf 794689)) (node (lf 1564827) (lf 7896125281440327368728) (lf 1564827) (lf 1564827)) (node (lf 5839167513) (lf 8855446073854818779212) (lf 5839167513) (lf 5839167513))) (node (node (lf 4899151881) (lf 8657969217) (lf 666607520231620616) (lf 4899151881)) (node (lf 59926403964965) (lf 117653515821086) (lf 8707908128071660404772) (lf 59926403964965)) (node (lf 1728707) (lf 8855392004271011168284) (lf 1728707) (lf 1728707)) (node (lf 794719) (lf 936833944040112140) (lf 794719) (lf 794719))) (node (node (lf 1204243) (lf 3522869) (lf 8707908112678497615880) (lf 1204243)) (node (lf 7583703087) (lf 1008906383028650038) (lf 8707800048277673082928) (lf 7583703087)) (node (lf 128107132035209) (lf 1080980466318344222) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798631) (lf 747680004065943574) (lf 7986798631) (lf 7986798631))) (node (node (lf 31337759301653) (lf 3309929) (lf 8707601871202370748430) (lf 31337759301653)) (node (lf 34638307581975) (lf 1144037459110920259) (lf 1107994368575193158) (lf 34638307581975)) (node (lf 6510223437) (lf 8265006135112823734324) (lf 6510223437) (lf 6510223437)) (node (lf 16175194287) (lf 1130538757541249062) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 7158066364012550996100) (lf 17114783927) (lf 1130534363923857512) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 878296495806578716) (lf 891795198181949462) (lf 810742502000967812)) (node (lf 4094009373) (lf 900805692213149724) (lf 4094009373) (lf 4094009373)) (node (lf 778315) (lf 698136016694919176) (lf 778315) (lf 778315))) (node (node (lf 13624270987) (lf 3244303) (lf 8707601867903835865096) (lf 13624270987)) (node (lf 97318390243469) (lf 810742495423397932) (lf 9076590809066900946982) (lf 97318390243469)) (node (lf 8412634141899923931268) (lf 1080958476085461022) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 738675560569667598) (lf 942187) (lf 942187))) (node (node (lf 83418980840616371656237060) (lf 3473729) (lf 6051198665889813790732) (lf 83418980840616371656237060)) (node (lf 105564995961004) (lf 963877535526600768) (lf 882806690624864312) (lf 105564995961004)) (node (lf 59928820162635) (lf 7379517379178834346028) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789404873) (lf 1130537656955863062) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 101715094446217) (lf 3482023) (lf 7305793436785970806798) (lf 101715094446217)) (node (lf 135802102669463) (lf 8855139800492854706200) (lf 135802102669463) (lf 135802102669463)) (node (lf 132506252353737) (lf 8265006136212335362102) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 1071953478740197424) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 11074117765) (lf 16376463544) (lf 1108016360619688046) (lf 11074117765)) (node (lf 3825524773) (lf 963856087936163868) (lf 7674638258362913259556) (lf 3825524773)) (node (lf 8523341879) (lf 7379481341585722294300) (lf 8523341879) (lf 8523341879)) (node (lf 2056395) (lf 1130511267736879112) (lf 2056395) (lf 2056395))) (node (node (lf 918820095354028164) (lf 3359007) (lf 7674638242969750470664) (lf 918820095354028164)) (node (lf 61026184060967) (lf 1144008871808360492) (lf 9002902911963730853926) (lf 61026184060967)) (node (lf 8486466154191170060422) (lf 963869282075574302) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 1130533258372415502) (lf 1990819) (lf 1990819))) (node (node (lf 6641530511650192507012) (lf 3162443) (lf 7305739392490930634764) (lf 6641530511650192507012)) (node (lf 64325255864371) (lf 1080973869248479267) (lf 1071957874974769208) (lf 64325255864371)) (node (lf 114912724082829) (lf 8855392013067104190508) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 936838892849070116) (lf 7584194605) (lf 7584194605))) (node (node (lf 6241361941) (lf 3416479) (lf 7674584206371291693076) (lf 6241361941)) (node (lf 4362543159) (lf 7527046284777389129752) (lf 4362543159) (lf 4362543159)) (node (lf 134704470319301) (lf 7896107289032050409536) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107217) (lf 1130531062167699512) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 9597689991) (lf 14093889002893308969054) (lf 6051171642093026263048) (lf 9597689991)) (node (lf 7046897713) (lf 98966985670686) (lf 8560172045895129923620) (lf 7046897713)) (node (lf 96718788228421268288241712) (lf 7822284264148849655836) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 14832804045) (lf 137997837139976) (lf 14832804045) (lf 14832804045))) (node (node (lf 3288457225) (lf 3424553) (lf 8707745983091911983112) (lf 3288457225)) (node (lf 105015105872015) (lf 864790095440904244) (lf 8560118009296671146032) (lf 105015105872015)) (node (lf 4899512329) (lf 1008911876090232862) (lf 4899512329) (lf 4899512329)) (node (lf 16443613413) (lf 1130511268542185492) (lf 16443613413) (lf 16443613413))) (node (node (lf 84023517546408279848181778) (lf 3359067) (lf 1044912087954685964) (lf 84023517546408279848181778)) (node (lf 134702591025301) (lf 1008922875703066708) (lf 9003083072441500418116) (lf 134702591025301)) (node (lf 14966988999) (lf 9371846805035894243374) (lf 14966988999) (lf 14966988999)) (node (lf 1957999) (lf 828753601303609382) (lf 1957999) (lf 1957999))) (node (node (lf 6509813789) (lf 774708756306296856) (lf 8707691946493453205524) (lf 6509813789)) (node (lf 864792845495992472) (lf 7822239225953552613400) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7986667543) (lf 9372026958916594040896) (lf 7986667543) (lf 7986667543)) (node (lf 7986913395) (lf 1130533261996294212) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1204357) (lf 69826975031351) (lf 1130531063778312272) (lf 1204357)) (node (lf 417827) (lf 1008889885857701912) (lf 8707655918795945803798) (lf 417827)) (node (lf 2056371) (lf 8855392002071987912728) (lf 2056371) (lf 2056371)) (node (lf 6510256201) (lf 8855401042256591503444) (lf 6510256201) (lf 6510256201))) (node (node (lf 109960357789828) (lf 3195139) (lf 7231799291609604079624) (lf 109960357789828)) (node (lf 59926403915789) (lf 123156241842206) (lf 9003074047650059616292) (lf 59926403915789)) (node (lf 97926681115943860034904130) (lf 9371909845535072895004) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8657838161) (lf 1062934733606715404) (lf 8657838161) (lf 8657838161))) (node (node (lf 10134659219) (lf 3473719) (lf 9003074032256896827400) (lf 10134659219)) (node (lf 401453) (lf 1144021519950659638) (lf 8781695110963702595632) (lf 401453)) (node (lf 1044945627757707400) (lf 1144031961552699422) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257863) (lf 1130500273559961622) (lf 15638257863) (lf 15638257863))) (node (node (lf 3825410071) (lf 3260781) (lf 6494001589552452780046) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 1144046259834699888) (lf 1062963869859545168) (lf 93696104730989123407855638)) (node (lf 7583965257) (lf 8855337974269622157364) (lf 7583965257) (lf 7583965257)) (node (lf 16040911023) (lf 828759098861748272) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4630585349) (lf 140204310323415) (lf 1130538761970434152) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 819744752848519196) (lf 6494001601647080685604) (lf 8412526040113556504708)) (node (lf 12953559213) (lf 1008892084880654364) (lf 12953559213) (lf 12953559213)) (node (lf 1827037) (lf 698140414741495816) (lf 1827037) (lf 1827037))) (node (node (lf 5167489029) (lf 3178773) (lf 6789149491433807593480) (lf 5167489029)) (node (lf 130304007577741) (lf 900827139401121836) (lf 8560118003799113007142) (lf 130304007577741)) (node (lf 12027736550504451858498) (lf 864786790262095902) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925349) (lf 792718756098211854) (lf 1925349) (lf 1925349))) (node (node (lf 99516339626131) (lf 3195205) (lf 7305649320498383061004) (lf 99516339626131)) (node (lf 131954281685164) (lf 1008913531800387648) (lf 9002902921859335503928) (lf 131954281685164)) (node (lf 59928820162629) (lf 7527172396562072010796) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145161) (lf 137998776664086) (lf 16175145161) (lf 16175145161))) (node (node (lf 828746454143238280) (lf 3342709) (lf 882783600880680974) (lf 828746454143238280)) (node (lf 135802505322663) (lf 810731499300306968) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309199059) (lf 8265042165009354391606) (lf 16309199059) (lf 16309199059)) (node (lf 70926084186193) (lf 1107982275759226928) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 13221798021) (lf 8658002029) (lf 138005084897396) (lf 13221798021)) (node (lf 3288653833) (lf 1008913529384468508) (lf 9002803831672416895012) (lf 3288653833)) (node (lf 12953575607) (lf 7822230220953321111580) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 1130517864806744072) (lf 6510321749) (lf 6510321749))) (node (node (lf 918828892453707908) (lf 3490079) (lf 9002803816279254106120) (lf 918828892453707908)) (node (lf 91276186993368266130636814) (lf 864786796906020910) (lf 936839990548758566) (lf 91276186993368266130636814)) (node (lf 57729259987013) (lf 864791188308672542) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 1130537656418992142) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822230220957683957892) (lf 3490125) (lf 9002839847275296391180) (lf 7822230220957683957892)) (node (lf 64325255864357) (lf 954875284275494988) (lf 8707755023276515573828) (lf 64325255864357)) (node (lf 121510062301325) (lf 9371954890327439704108) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057873101) (lf 1062939682415673380) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 846763051944411276) (lf 3539325) (lf 6494001592850987663380) (lf 846763051944411276)) (node (lf 4362543129) (lf 7379481339386699038744) (lf 4362543129) (lf 4362543129)) (node (lf 134704470204565) (lf 8265060184905422045248) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 1130534360702631992) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 10134610055) (lf 14093884494345342271550) (lf 8559928836122088685576) (lf 10134610055)) (node (lf 10920940896786848202760) (lf 105564055535646) (lf 7674737337554715590692) (lf 10920940896786848202760)) (node (lf 869299194305118384) (lf 9371810766343270563868) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523620447) (lf 1130484879725854732) (lf 8523620447) (lf 8523620447))) (node (node (lf 5436219407) (lf 3440941) (lf 882780302345797640) (lf 5436219407)) (node (lf 8781505959783715651750) (lf 954862087988478004) (lf 7305793455477668479024) (lf 8781505959783715651750)) (node (lf 57729796874249) (lf 954873077803057182) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1130517865612050452) (lf 16443547813) (lf 16443547813))) (node (node (lf 118207768879251) (lf 3490139) (lf 6051198666989325418510) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 1144030862041055299) (lf 8560226107782356140102) (lf 9002857885867424759956)) (node (lf 13624729743) (lf 8265096203806836424750) (lf 13624729743) (lf 13624729743)) (node (lf 13503584177088541573222) (lf 891803996086911014) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 532511) (lf 819744752580083736) (lf 8707745989688981749780) (lf 532511)) (node (lf 516147) (lf 7527136356769936703512) (lf 516147) (lf 516147)) (node (lf 135804116164759) (lf 9371864833728054919240) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880243) (lf 1107993270875504708) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1204359) (lf 13798700558169410289718) (lf 1098992668690514000) (lf 1204359)) (node (lf 1466531) (lf 1080971123154092056) (lf 8560117995003019984918) (lf 1466531)) (node (lf 9224227824150015983770) (lf 8855446045267516456984) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1549291054145634376) (lf 9372026969911710318676) (lf 1549291054145634376) (lf 1549291054145634376))) (node (node (lf 1138699) (lf 3318163) (lf 8707538817509052563464) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 131948912074782) (lf 1098968477622763556) (lf 90673421238059478307651596)) (node (lf 97926681115943859833552900) (lf 810742494416699422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709958095056) (lf 1098963530625744908) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7748434236364146507923) (lf 3391803) (lf 1071931486695702536) (lf 7748434236364146507923)) (node (lf 532529) (lf 918839888039215168) (lf 9076861030542101807152) (lf 532529)) (node (lf 12175328511995280900106) (lf 7084333445201925619756) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040911015) (lf 1130512368188047382) (lf 16040911015) (lf 16040911015))) (node (node (lf 1677893641) (lf 3211631) (lf 6789194530728616263694) (lf 1677893641)) (node (lf 101717107957927) (lf 6641530511643681980440) (lf 1108013060272865384) (lf 101717107957927)) (node (lf 15101206733) (lf 8855392017465150701620) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946281) (lf 891809493645049904) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2483200005) (lf 16577896633) (lf 1130534364192292972) (lf 2483200005)) (node (lf 100617059360903) (lf 878307490923020316) (lf 7674593222366639472676) (lf 100617059360903)) (node (lf 12684992669) (lf 7084324429206577840156) (lf 12684992669) (lf 12684992669)) (node (lf 1810587) (lf 747672307484549128) (lf 1810587) (lf 1810587))) (node (node (lf 42334217805837) (lf 3162391) (lf 8560036922513145774088) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 963864884028997667) (lf 7305793449980110340134) (lf 8707709976289488486564)) (node (lf 12027736550504384708614) (lf 963865983540641822) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925351) (lf 882790748645785614) (lf 1925351) (lf 1925351))) (node (node (lf 117108525703317) (lf 3342661) (lf 6789149493632830849036) (lf 117108525703317)) (node (lf 12148170899) (lf 1144021520621748288) (lf 9002947957855609290808) (lf 12148170899)) (node (lf 59928551661581) (lf 8855337969871575646252) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 792723704772952100) (lf 16040960235) (lf 16040960235))) (node (node (lf 237595) (lf 3277175) (lf 9076861011850404134926) (lf 237595)) (node (lf 9076653869361651925142) (lf 918817891967811608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 8265096208204882935862) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129454063665) (lf 138000521494576) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2617319431) (lf 1711438234930479164) (lf 5534653800828964536328) (lf 2617319431)) (node (lf 7046750217) (lf 1144003926019784732) (lf 7305739405685070168100) (lf 7046750217)) (node (lf 17114325175) (lf 7084369465202851627036) (lf 17114325175) (lf 17114325175)) (node (lf 761941) (lf 1130533257969762312) (lf 761941) (lf 761941))) (node (node (lf 11745222795) (lf 3309861) (lf 7674674271766769500168) (lf 11745222795)) (node (lf 91277957943850287122137102) (lf 954870335063883822) (lf 9003074048749571244070) (lf 91277957943850287122137102)) (node (lf 44535120453641) (lf 963870381587218462) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693637) (lf 747682760227078164) (lf 7315693637) (lf 7315693637))) (node (node (lf 47830836387863) (lf 3375445) (lf 8560172032700990390284) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 1008918479804039244) (lf 8707800059272789360708) (lf 93091568025198314593337380)) (node (lf 8707854109071898132676) (lf 8264961095818015064110) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 1098968479434702884) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 8117414155484147122316) (lf 3441023) (lf 7305703368091958116372) (lf 8117414155484147122316)) (node (lf 12416639157) (lf 7084360455804573614104) (lf 12416639157) (lf 12416639157)) (node (lf 1098995421161226388) (lf 8265096213702441074752) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132506789224625) (lf 138001058365496) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 13355901063) (lf 1148555359906676926) (lf 6051198663690790535176) (lf 13355901063)) (node (lf 11745468587) (lf 109955995164702) (lf 9076689887159191650340) (lf 11745468587)) (node (lf 106115490054320) (lf 8855337961075482624028) (lf 106115490054320) (lf 106115490054320)) (node (lf 8523603999) (lf 792718755963994124) (lf 8523603999) (lf 8523603999))) (node (node (lf 401421) (lf 3359023) (lf 8781541966586139164680) (lf 401421)) (node (lf 8781505959233624260750) (lf 1008913530995081268) (lf 9002893910262034235440) (lf 8781505959233624260750)) (node (lf 128106595147973) (lf 1144024264971190302) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 1130533258775068692) (lf 7449944167) (lf 7449944167))) (node (node (lf 819738705199775878) (lf 3162467) (lf 6493929531958414721038) (lf 819738705199775878)) (node (lf 1499191) (lf 1080981569252753494) (lf 9076843028238220197958) (lf 1499191)) (node (lf 999913480043151502) (lf 8855446057362144362542) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 140203907735787) (lf 1044926383417786406) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 4362313753) (lf 864774695835664408) (lf 9003074038853966594068) (lf 4362313753)) (node (lf 11584834534455200006170) (lf 8855301930079440338968) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1108007568553951430) (lf 8265105225299742343240) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852433461) (lf 138001863671876) (lf 7852433461) (lf 7852433461)))))))
set_option maxRecDepth 524288 in
private def p39976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x864027822ea9f70f541e583d317d553e6290857ea9ef045c0a754f58b5e1a823b6c6690d351da63b686b70ed153ce33180bd0c561d4c14f94f193a623e64d788f8815f16142be80af01c523f649988fca9df09ec16e54ed8df208daa75c5d10ca553a605380cca9c7538c5ff81f7178d539e3a793c0a9cb53944fe81f713d153960f8820914ed538e0f8820919e1538622e83baa9bf045c0c054dd8de215743b654dba79a07c41058cc0a79b2f6c964c1f917694686322857ea28f4f3416e51298e061c149645127a24e451c89480ff234153660a58376a9af029c07154d58d0e194aa69c0a701a153469f6841f0fee0d1aa67cbd303e232b2a66c1392971532ea658c1f03f22f1aa65c1f104163462125c723049551c6a3881fd175e07ac5e354c78c6e531aa64c6830d36531e31d857ca97b1224334866b09651a8ea3794bc8d431a8c31b86a0a98b19b406b492793ca0ffc4998926a9870e5ca60c9df122b271448a54bf89121bd425986710bae4eaaa5ed4bb175a07ac5e254bb83e207f461b54b98ce24eaaa5bd4b72972083c0fc8bbaa97352dc5e281f717f952de0f8820b041233ba0eec1c303b951a622c879a974751a4107820b040a2e8aa5ad4b5041207dc1018b98a96b52d45d181eb177552d60f881fd1859451e07980e7228d52ce05380cea963071c0e180cea95f16dc3fd54ad928626c64e489b0a24f03d4080810b224d52ae10e8281005d52a622c8474912b22544a084baa94f008436854a58e2212ee24184baa94701542ee54a1890601b425e49b3934a26caa4fc33d083d23ae10d871f0da1227e475889f129212faa4ec71f00e6091aa4dc06f0159526613f82f4a92f01bc2bf549593a2258e4e28962991f323c0f58d0ea927012c25854918da2214c3fa8652a91f01542584c99993207ac68c540b8422502c113548d888a11baa45c481093512de24184b6a913271c4a0548783de2ed2a42c63f0ca21582a41c0f9020e04148a35481885a217a3e1c5990f8551fe24086d909d2126a60ac19d0b8e3052a3ec5210ac1035e341869a815b09fc05680e281a7034c00a80d6a8f719bc2508560a8f32144344883910f951de22d8851104a21f2315c4310ea6218a2a5c68528e515162a2862b0a9551d6331874d278151ce428845b10fd51c65d781f1187151be105820503f22e62a36cc1f11063082a35d46b1bda220c6f5546b911e221c7135469a8d22eb41018bfca8d307f41048c7282b3149c42a868b0f2221fc206874482a7054c00b815888ff086402486f706da08d223ec47f080211f204ec09d0026026a44cc0710135225e02a84ac8a9f004444c8896815702ac2a780d0a86b2144412887d0c821fea9fac32727e9000600480012869519e2308880a8cb1bac25554638dda1ce2a30c21b048d517610d945ca8bf086c3928246a8bb0eac124545b88be5002a2cc5cf0ba6194aa2bc7190491515610d8719048d514e1a2841ea8a3202c425544f8916140c38b84cea89b01540aa489d913a25a4311488190a2220248dc9a51235512e10d8242a88b1224a2254498912086402b802ea88f16d4329544589661674258455b8de2156c25554438de2156c259490f800e000448748b9939222e24cec9c71339510644f89b49da33b4c7688652a87f1be402b84aea87b25ec49e543b8fbe0cd2a04c5c7000e0004a04490f825a243c31148db92ce272446d54398bca188a470c5c71809228e45188e0a86f228c45e40b1838e02c2171c2e305c2107aa04c6232812259c4e480bb117204a2a1ac623280a1272a19c9a512d150c633585210b3e1582a17c5730ae20beaa16c1df0c7a107aa15c723049150a610d824aa84f045c0bf53ad8cda4eb2a12c43f03b505260a48139005d508e09a8143005d50867d185731f3d076e33881daa83f19bc2ed540f8386503aa0ec8510d161e6443f541b84361c941255419887211eaa06c1c32819505e49d9403934a22ea4cac9bd1329243ea0188b8915722ac4875415939224daa09c725049150464ca89bd127123d64e788f4a81f19cca06c43903b9502e49e897b11bd502600480010932501e3119405926e500e4e48966a75f19cc9d753b18d664ec449a540190a221ea9ffc937139226229fec73f0ec926b64d687c6a7f7242c4e289d093b309fc17b49cd91962752452c9cd0e9e22944d587ca935b27644ed89a8914f229c4d653e7885e4f9a9fcd3b713954fde0f58cfea7eb10dc23a53b587ce4ed29f9c3c527e3104c17f53ef818e07729f6c21d043e107a9eac27f0585238e47189c7126923c622193d4918f273c46348b5a7be11ba454c8a9116909f644a88f104f924264e78908a7d712342478652a77b4ef43e553e98e9e0a7a9f3c66727cb1d3c43153e3867a4f8613f843b083d4f7e9dd892ca7bb30bc5de8cc927b710f49ecc13d27554f5e0ee81d9087a05529eac33b072d4f4e3338860a7a31bd425853cf93ca11bc498c8ab126125fe44a897f0d654f369e48874a79705e40dc53c993c2240e4d78902a78f0b744d488ff93b623fa9e2c117005d4f0e2da85dca7831f1c9dfc863277b26ac9ddc9cf1399233e4ed88cea773278c46bc97d11ad4ede4ed89d8a76b10d423a53b388760afa9d8c9c712fd4ebe0e180cb275b10fc0ee48cb9152232a0edc1c3027e076a9d5c1c303b54ea63a284190ca5) (ReplayFast.packedGroup 6 0x12040d0896a92db49844b687170916141c26785fd251617940c5817d0352473c04b95af009648fc93695430e1e12044b5496d8e2e122c28384cf0bca48249308197012e515c0258047008a49b48e79139281225b22f1c08721564a0c93b84830bc6367404a80172b0654eca93923f00da1c4425e8943139224dcad388432511560e04390ab2506178c6ce8095008e473c93b920900d60644ac14d9da4ee021c85592830bc606b4904806b0316560a2f1d27724c23674ac9920901360254286804724da473c0d095a10bc648faac9c06b01360254a2b850d008e49b48e781970bda25b26ced26124ee062cac9850d24da567c0d491cf0b8e568491f95a3251620f494686a125120de42ef869506b23672ad0c48304361c64124837f07724a2c38685eb12d5567e93b95930316482403585ed0e62567c38492872b421c4491f55a1a51a1a543509277241217b4930821b04925634a9b847d249e11a46f2559f8906567c25e545786fe0e0ca2b55938316564c90481a9012e011489c80ff01ce493c8c59573247e5684ad25593831601ac04b80190096011c93691cf2b2648fc2f6871904920dfc4b655af8436504aad6c835078156ae0d48098ab53221430f55a78062012ca92926ca8af48fc10d94568bc749b493091cf0b8e569c945883d25120de41ac8be30bbf177c31c85e2ab4f1c4424185eb070a25ae2e380410c46259c4b589c912f624dc4e0849d0d52207aad2d28b2b4701b4abf55a1a39e498441e928d0d424a241bc869506b23652acfc941138e2594ab1d563251956764b691cf2b37011c04a559983c22f0aacbc437057925b608885c702e2188c461892912d956560238098ab2749841c1871100d6120c2f684bd128e269446081710222473cac8c047012d563e904918b03c233e2ac6c8350c09562e0ce91ceaa4f17942f5952703095626a989524ab0f00f408885c7039604a2ac2c489096155d633881d8aadf192432185feaa9724dc4e4806d2a95554e20282f4aa9b01042e38111093a05c449a887b938e22fa043d28310f61c5c04386d32ade210c94486dd0dc24a1493684ff2ad644e407d954d249d21ee0d1887a937319242ff487ba4ee0184ac1956e8abb096c91f43a1891201442ae42ef9292554c40f408985921de2043d57501160224ab788432512021cac1927710824a2c38b82ef249e21ec91f870f251a3d441d086a101da1a548c589b90476561c2f288170af215ec43c958507da3082ac2c7170916133c39b958505d20cd2ac3c6950fde558c4b3896b139225ec49b89c12a4a2064936886909fe4a1c1758d6aab0b1c5c245928d1ea2133c2bc873710fa51aa4dcd28d17e636dc1f68737074f36bc4478dca874321049458843251221ec91f870f0e2e122c7a88f4f06fe0f8c4dc85e50bde133c9048737074e0e84152833690f71c5c10d945d2a6e0924904928706fe17bc38389b885df4a2c946808b1ea20c7c12b80ef247e462c10d824704920bbc17883e507c621ec94388691801560e4209581a51655fe94695390bd625044e389652ac555be930825b04da48fcab7924ea92714842c149b98fde207c4dd89b91392271c49b8965292555363ed8738a927524ca92954caafb462c0729138aa870e141c19543251555ee49b85c71392259c31353b18e7a1d521d4c73d27610e8e1d183a9054955e68e79577822205c2abac0f9227155ce1729454aae31b0c362802eaadf5154ab6c2e52a5955ae24586e700a213fc2aec55d095d55a63848778aacf1c2425d55658346558e34a8624aac305f40dc555f904a1b42aaec37f0491556e0309538876f0ecc1db841eaab313fc39c55579252270aaaac9c913021aca411c70d090654542f889491046554e4bd89c0aaa3086c1245441a88224f2aa7c9c713715536375926caa97250ca5254938e2e552c27f926d090200dca49554b8916133ca1c948f8b82523aaa4c2cf059a4a1c2bd918aaa8f0eb41245545890200dc24e55438bfa4822a47c5c50b9249b4a4791ceaa830a1c20f482183a6055a40ec8210d5a2072a9fc0372a4954f60f0918aaa771c64a2e553989061c342f584bcaa6f0b9ca2a5535a49e0b9c1235129a25254d4855807509c249daa9ac0ed09ca462c03d9276a2534a1402c9535215601d4038807324ee482489484830bda12f44a4897b131e54cc395553581da462c03c825f247d54ce3d8928c854b0acc152841eaa6350544a1552b929254ac3954895912a24d224dc2b701a214ac2ae926d006e126aa97c013003a1b5494286d9056e49b42ae80d0aa5b03b48c5552b92f6263aa94d489130d549e1d7928aaa4b120437094938b8a1272303c48b0a02524a302c6050c82181aa91c0812a431404a8e551f8b6a180aa8ec04b012d546e2e3849caa335454a8c8170a7a312249e8416d890612f40b69519aa1a251aa8bc1950bda301aa8ac70d0be212f21e1c72100ea133a1e0c3c108160f0aa89c04529a5544603181e102d922be4de88aeaa1f005c009817eaa1b2694460437d905a20bc0c1437986fa100c1bc550b8d0e13042ff55098cd2541e340869aa8270204a095505827e19c42ee55038b4e035aa80c6b3103226044e489baa9ff1a2c3c58878a83b1184a0e4187808a025400e80d08307061c00f8182a8b720bca2d481b8e021b5c3f7872b130e271c4dc881aa9fb)) (q (ReplayFast.packedGroup 6 0x48240ca85ef117a493c10d8725048e0b94acc918a92db42ac007827324c2097c91f849b04360f94a09449b801e49dc3818483215613944b685e5097a250c4e489370936003c855825f247e086c1399261117a493c3bd8605075644a224dc00f2156097c91f801300f2126cabe496d92da22f4927800f2156097c91f807d043609cc93083ab2ada090a4b6c00f2156097c91f896d2a5d550e10d83ad0e460912a97d209001e42ac93b84e504be48fc10d827324c222f492787270ef64a2c2f885192a2e0f9412182e52b1d548e290857caa37086c1248247073e0b8a3bdc21b0ef525864e78960a9d7120436c951aa9bb569491f548fa51620fc94449bb890626eaa2bc2b729b94a0e08d86528bab1754a75449d89021272894d45d04861c7c1728580849701f410d83b90495126e45e924f2156003c00e952f093644a260ac7030975227e10d889e9387037c01749bb8bda12f245ec1052155017e02f88bd043648fa4d1c21b075a504a4c0c21b0772504a45ec05f00ba48fc904889f8756504a3bdc7232a8d1dde3a0865281371cfc3b140878f32519a007d283010e134444f877710864a34007920900fe026c8558585035a473c04c804b24da177c35086951829026e44f808709a24a0c38b877710864a2404d928d09de49b4375873904ae493c3ed9456801f1ddc94188432512210494587ef01361c3c44f808709a201a42f78391103e270c49488c3103a473c00790ab00ea1612007c77b249e1ddc94188412516026c1c8870f00d2210c94487ef0bde207c4e189291186227c38b808709a213bc0ca926d02e21bac00787390faa1f6c94392850dba003240ec111032205c23bdc09b00d21ddc941884125161c3c109839110864a243f785ef103e26fc4d288e9047a552444f4585835e56522bcc5790ca512c6245807f0bfa133a04dc7772506227c38b808709a248fc10d8081049212c485583e5013512c63bb9283113e1c5c040821b04920eb404384d10916133c343945d0c0613bc31c86490b6a16ec93686eb09625194368873900a216123bbd283113e1c5c245808709a249843bd923f042622f403a84cf0bca550c3bb86d30dd61ba4373926d25124a1424085c5103a4a2c3f789a30e1e207c4dd89c9130224dc359874b093d268e0188096903b1dec91f926125061ddc37492890dd649b42e2889f010e134438b848b117a01d42679543106a56446c24777a4c21dec91f889f25061c5c04384d1091622f403a84cf2a861794a47928b0e1e095439c924f0f3a1f6c3ea9285250e4a3439e8869103a268c3bb548f913e021c26888bd00ea564444f848b010e1344941883d2512523c38b88bd00ea133c41a85f324c21dec91f95431b0a012c30384af294719bc2ee4d85a51249848e783790bbe0d646c248bd8ef648fc930825b21551dee9309283113e1c5c245808709a2086c04084cf0bca528c123824906fe20d4945877b25121fbcabc91cf06f206841ac9523239e4a2493685c50bbe56845f189b702fa24a490488bd2a4d55e604095908ef70b24941889f0e2e021c26886e9251a1ce43ce878f250e1c1c434881d0ef6268e4df89a51345528e44f9283010242acad8889f24c242acacf95b52b4a4a2c943870725121fbc941808709de49b4375889f0102069c38b84d10916133c2f2881f138624a446194a30b6a17d4258920900aa0174abc54a3913e4a0c38b808709a2122c04084cf09de49b4375868729464a0c44f80812ae609b492755b5a506021c44f808109a21c5c24584cf2b6720d4ad7559fa506227c040959f2b6354dc2bd924f01de462aacfd283107a4a2c946808709de49b4375889f250e567cad2c37f2b5d567e43487072506227c0408717010e134424584cf0bca20744df89a51346515439c82c90f3a1deaa51c5830c76148425794a328c90036383873d103e26ec4e189c91252260446186b3001a05c244fd28324ee120cad280592b6242ac0388073241248fc388889f24c22104421928b251217b41c8959eab4f1f5439c489fa4ee5694ad890ab00e648fc388821300de462c038920900b2120c94183832b4e1c4c38a928725160b542f8889eab4f5694ad890ab00e648fc0389209070649dc388821300de462c02c8483010e134494184d50bda569c936924f0dd61ce43ea928705aa227aacfc7ef103e567c4df55b1a4ee138c04355a7ab4a01cc12a923e932727244c955a5ab4a49da44fc89f0479569604384d524da1344271951d2155568e29086528b0b1d5c2b245818b02190c2c255a18dc2172c400559f934a251c25f5593938e22b24d0c9bd1341560e14a86df0a7e4ec2a96c6850d3d2476005816a8abb276c48e83fe810f021c2ae8075215601eca96545790ae4a122aec08700b24a0c93b855d28ae01c40399209247e1c44420884325164a242f695390fde0e44177556588b611eaa93c111032254662e380410259515e94180870aba49dc8558841251a4a2caad85eb1282271c4b295648abb49dc241805924c21574038807300de482491f918b07061c440cb85ed097a251c4d288c103c205ca2aed26121561574855896d80f254b2352c6a5097512e624184b88bc717c41c39518810f4a0c04390ab0bc6141c4b68843013a025c944818b035a06bc02580452412473c93691392b4e5026a0b958692db141c4b6809a9b3b) (q (ReplayFast.packedGroup 6 0x3c39395570a2105aea1580af813e49dc124806d247e086c033918b00be00240388f4f001e06a40d691cf24c209bc2f1924f25160e3c17285eb0e3e090c0be80af29ae18dc341913903b2072c61a81f91925027e04f818b2b16174c02f409f80be002400783b90e4a227c93085cf0012027c02f807109160ee439284cf0bf6227c930821b1e9e003c7a8826f02d6504c9278583076205f41da863b0a42073404c88bd24da011c89c81d909da473c0e58ba4839b027c00487250962017c038848b099e17ec44f800f0e4e3d3c7a881cd10950ee61dc923e913301c40d680988773027c02f8009001e44a4125c1ad1131027e02f800900e2027c0d484c129bd05ae10d805f001201c4007826f2a69027e02f809f247e1c940b5800f0a0249b426891cf0b8e510c49b89c912ce188c2f288ad24da473c2e3800900be003c38086ff25164a1c2a7824b07721e646c287f1107522b60079443127a25ec4c7872504361b6402f800900e21cac123889f24c209bc92782e7123a4a1a2e9c0470ba5027e260805f013e00242f3c071012a005c0c045d380be523c004416ba9ba13041bf805f001201c4aa4809f801e002402f81ad22510026007800924c2017c904816b00d649dc04f806323161c942e7c38f04de493a1c7c07304360b9412342c78a52194a160c2c1080a0b1a0e7c63b0b050736025848b0dea181c25785d30b9e568a0b5c05f001222b400784ed24da012c04f84d112d904a609081b4801348240c9800f241204a4031918b013e017c10d807300d649dc392824705ca493c17892870f56153c94585ef0e02002404e84d10a0249b436c872b131a26944b495628013027c02f821b241204a4035927728260dfc03980090a9e4a2c2f781af239e502404b800f0e02017c268850112d649b2094d2090326482402f809f0a9e4a2c2f7821b0492504c1bf80730252230426885012b3a49b2094c09f00be086c124941306fe01cc2a7928b241217bc00781af239e4a34a90926c813f48240c9805f241248fc04f954681475494a028626813f028c8e78047013e01a412480750129028e034824900be027c03a805f2812025204fc00f00d2092402f955d0a0249b424084d104263d340d78093239e04442e39443008224f449a893b12f6271c4d2898f112622fc45d80112b0e04a404f91390392073c0e680cd0146462c0b59285056e0964927416b80d209240078705001e017c280926d0db213442bd9287014b1e7c39540a380d20784a8880a5014605ac2f485e707120e3c944c63507fe4a244bb555d80be50ac0d791cf281201a4124953d80ea025aa04c05f00960114a9e926d281244e2a9ec05f001e00c4025926d29d713b4a75542b813a017a460c2491182017c03a800f0b0a02648e7804b24da4a3624086d909da5532460c48b1182017a456c00f24c222b4a1548c18bca17bc1e1928a915b017c12480750916086c39288c12826091c17382e5115a133c34385830c9220d430148ad9182092402f92610a0249b400786d904360924392805f00ea091c17392870dfe0b948c582c928260dfc9048197123a1cac4c389c703c222b248ec00f0f4e4a32456c8ad117e247406e48c191824982a21c04129d5270601280cc84930924ac594432412017c0238071138154ce31b952f8c7615faa21c19304910e8637883a0a7c711749f1528992fa24924e0c2491283062c04a46a98f561caa2a7c0730ef509262a7800f00be1aa40d792612856017c2a786a9035e498412488c19382493a124c05f00e6086c00792770e06120c270854f0d5206a490485ed097a251c4d288c112821c8c124824706fe0b94a9e81729283017c007927709c2153c35481a9241217b43818483097a25044e389650c4a251c4d288c1035e4984945838703f205ca4e0c26f001d1aa6354800f24ee138402f854f008e1c0c24187271e9e2704a9792090bda12f44a4894112f6271c4c789650c461704aae924f013a02542888023003e05540a8836f07d24a2436b872b0f3a54cc19b9285056e510c9eb555d84b2003aa97c05f0a9e011ca47c0710129301631c85fe938354bc354d23f00be01ccacd854f8d5248fc2a791cf24ee017c6029209035a2702602c00f09c21c0c24185ed097a25044a389c7134a25944608623103a17241c8948e9383003c93b84e10a9e473c02f872700e22704945883f25121724602955780960252602c5110bbe30124e0c00f09c255fa461c5210ac920661c888c28d53153c8e7800f24ee1c0c02f80730ef64a2c27085eb2a7225244a3897b134a263c4e088c10d520dfc1d5881d24111aa602f80730ef64a2c10d800f04921c7c943928d0f4e21a439586a9103155260c280170129519e34494668a9f153caa3d23f2a5f003c894c25d24c1153e93b800f24c213848e787030906017c10d80732a5e482408885ed0a9e12f494589470e4644a2a97c05f00e649dc00784e10bc65602a15c25d247d44a64d288c12aba2072855c073012925b60398096918705c440f9557118522f615281868bc7086c1dc942a8a9f120c2f1449b8a9e250a02fc00f215609cc930849b00c2017c93b449b801e42ac12f923f043609cc93088bd249e126c44f80810e4a482412382e5231613e40ca896d225207842608bbca25325b4855800f04e6498412f923f093602043bd928b113e) (ReplayFast.packedGroup 6 0x24ea4c0c06f012e00c40248047008a4a6490091730dca26041259349232709a4127939b04864b82125c24b246a171c4d794170939260627384d513024e528c8d403039604ba8c7c04b0a1a025a8c3c04b012e142c0809394a2f701042e38499093a14ac3729513055e4a628bbc6fd0e0a0e3c970512f8a0a025a758c0a7008a01bc758809525320abca7e80d1019a3d3e09e843d0ce64eaa758c06f04a64b8417294d6930315cc9c246a7820245ca2b4d1bf01ea4e522b1c1af01290ede2b1863b0ad10bc63af87e485c30bc47a7409f80124a14268809f00e6504c7578eb12b16462428385010e4a46348c386d9130245ec89795af28c20b2490489c90d263d44170919129ba1bfc3d481b50e561a9c2cd898d0a5614dca19918f2a2e0adc2f780d3076e464a897c073295d260628091870a0e463426889810d2656024c0c507231a227c8c28501230e1b6403984d1012a26040188045008e464c892912f22ee1c0429c94150b8e06844c495310b321caaac5c09f001212d42c088bf139126ee03589baab0f1fbca92881f12e224eaac1c3e108e956060c581a9297645daabfc8f9123d55f63df87a924a955ee19e8372aaf31c8ca305575850e1b42ab9c6410c92160aab6c11f005d559e4c4872aaac7202c40484b2aabb191c328857ea25301cc894555b8bae12ca4adc6bf0ec51a9e37f86a68e871d0c0548288876f074c1db46a792b625744ce898b0ef21a9c395554d926655269ff872aaa8f202c2ec553b8c82176aa9ac5d902a9537e3399286a7d314dca3f409fa50a4fa428394132302462404f871129bd54be2e381910c45537e94285072312134400494df22f617b4a8b95210979537e00492850d2614348c3850723121344038952f12f6449401e85392a6a0674a6f553580e254c42e394dfa9be45daa98c627280a1262a97c18b035245dc352c0410b8e189c4b38965282a5224352849caa2f1a4c0c98624a9e70b24198542b856e1f4419853e9a9e64a142889413230246348c493e9013e4a1426880090d26545c8bd81930bda50aaa90d433128d545e0258071012a06b412e9184a83754e42f5941aaa2b1bc43b155118dae1caaa7fc6d50f661caaa79c00929e603d48c054f3a50a140403a84d10012504c8c6918704ba4614a5794dd835e53748bb512f926644baa76c36f0bb15376349819d297755ec49954af92f64822897d26d225d529633485daa93b19a4329548faa6249b601e926ca8f31b8424e5465a8ca33e40ae8db4a8cb05840af8cd8a8c717bc92c545d8096510e37584aaa7d31c143889278a51701d404c528788724eaa942d28b28264624943917b0bda4a149f4543f80825492a15c4bd2837251ca198624a5174a2c03a93a9808a025a942c00928264ea403a89c72509504e07a8008a813210c2ee5139a272498c91c825924914fd633981d8a7e7176c3248560a7df171c6f848958e06225245fc2e7117d4fa60048693138a37fa9ebc9870e554f4e37888c2a75b175c9e853a989b64622948c075138d3d2e7a48f4b0ca50046a868010a51b11749f9528ba4120022943c009239e0114904528589e6463293bc7bf0f5e4a42936c53928fd1fc642787f11099498637884aaa49f1904324857ea47f19b40ec520981ea040489251cf80e2025a8c5c6410bb944e689c925104aa490289cc25d04de48da894c5811ea30b9c7a7c71f28c13d36a0180109b0b07ac63e49db89e6136c93c49cf8e4a133a4e4c0f50216460a4e3c717099d271606b86832a5d26fe0c8954c82db01ac0b649bd83864f5a4d7c19d2b0d208e0358822934b138ca8b4985886253ca4c1c855275125f621893e880bf122402f497b808a02524bcc7132b4d25de3d2958292eb120ca8a4973841652ea4abc67327dd089e108822683a306fc0e844978902125a24cc4810931127e240849e91e30f2447841e78382079a11ec213047912f624184bc897f120c25f493389da510a48cc9331231233649988cc924b25f4492492992fa255a450c929114125264bd894892ab26bc4aa494d938a2532485c9c5121523be4e288ee9247273c491489b939e226a4a9c9cf12a5253e4ed894e9223276c4884971934a26fa4aec9bd12b9147e4e3851e9127271c44946b3930a1aca4b7c9830d6518d64bc863492d725cc31a496992ea18d24a7c96f0c6924964bb8634924725c431a451f929e147a1ffc92507fd248649083fe923f248c1ff489b923e0ffa008c89b0021224e449801091432284008493d838655d249bc0672acd0f0e24583c2923b138caad48c1843253b245fc21b293922f642994ae91772144a7f48ad80da529244bc489112d21fe22c93f48ab712242ad487d8912519243cc07d28b91fee38c94628e8b070c9d6411f838a047a2fdc8530ff50a2610e82888bc7214443c45d390a221f22e7c85110fd091610d824483af070c0eb41d9838607620efc1c303bd08de10c8236846b086411a4231843208c2119c219046512b624484ac8967122425945bf90aa1d12267c48b099d0d1e10f83468963123c2df422f843208ba257c43327a512ae24484ae8773122425543b180fa178a043c68b010d092639084b0848f01f4a9d424380f255ca0e6c45f28f105ae040941a815f1224a1f409f80ce01b48c0405f8aaa12ba007c02f0d86091a004c16b015e027c02f800900e2)))) (q (q (ReplayFast.packedGroup 6 0xb8c9cd83a522e6013c94c825104c6099c970931f26921c64121951b237e11cc15995110fbe0cda1d2c00b01f24462171c013002a002c88c825f04e209ac970931f2532013c8b9800b223203948df82e501c50ae615c82e322e50e7e27f84aa85c7002c88c9047208a03f49ca80e5237e0b8c9cd825f04e609c413592e126924c7c94c807905ca512ca30839f074a1ad411a823306d20a8c20f42e380164464823904505c64c7c12192e104a2096c94c93490dda08d411982ad05460d9420f82e908e250ea171c00b2232411c822825704c64b8494c807904950ae6005911905724a6412892e104c64c7c135939b04860b8c8df551181e24e52171c00b01da446215cc00b223254449a482b925c2097c12b82e2aa23002c88c826d04e60b8e98f939b055e48d215cc00b2232411c82282b9263e09c49cd824b00f203bc8df42b985720abc11994fd0d6a1adc1b2951b05c600741228289074a107a15cc369057153ae21e81d6a74b1bdc11a53a18c6e180a9c2c177023d4dae0248073049548d63768232a40316d4a6a494b8cde230a176c6410d35002e00582ec8d4f171c24e456980e2463a1dac80b0bbd002e038800b263e411c8228569253201248c3934904de09541da456984ca0934130939b25c2091c9a442b9857208ba176c2ed0ad246fa176c6a722e6011491a800b263e01bc04b809509a20bb4970806927424e142f68711097a250c4a49415131e09549a481af240209344a59299273611fc28693a5287e4daa9d0c00b263e141c12c939a85db01bc3539173008a025c005931f05da4e14282810b27290bb603782e127421a9c8b98045012e134405392350016411c822806b0bda1c2425e8943129250544c7894b27361434125871926d64a64a3086e50086522c176852b01a252cc21f82be9e9b17b426d84bc929701bc005931f04de0964132934925c24a64170847f27424e943d595108d4f002c07f931e8ad3002c079931e876b4e6c970824b8e321bb401cd55128c208d49f1823280231be411a400b876a46fc005920104964b84039801109a200e48978097013a4dac0248045253245cc10880a109aa4e14ad789cf02fa0f9491a934900c60d547a640398d4e4e52008c3b5237e252c8b9856904964b84039912f26d6002c900894b22e600e41da91bf117e4e840089385126e250ca0a85c729d612749cd86d30e32537628794af8fbe1ce2897c04b0a16025a4a5c3b5237e092c97088bf274200449c2893712865054039800b2402011404b894b0a1e142c9cd893326d544a637c8232929700441da824b22524b82008c24b25c222fc9d08073001648040089173008a025c28085070a0a4dac9cd93950dfe1ea436c954c8023092c97095af06fe01cc0059201076a46fc0508039129614144e78097013a17940258049031605f49b59299246a12041088063022200440b8494b876a46fc2b4c0eb2729092e4a5800b240215a49cd824b00e2463c9b580410b8e44bc2878507272a4e144568943282a127424c86d30dca14e494c91730092523e1578232a25f092c03883b5225e46fa125c5692736252c0059201246a523c9c280750a0e463c04b936b00620124022929922e61b94125824f2691523e0059201032204444a583b5237e1c44a09c5ed03c205b22b4c94b001648041da870504ba094c9a4929908fe01249d285c90ad24e148c3923503224a164dd85ed232722744a3449b8222028401c849aa30f01c40d680948ad301d404b85050ad1126e241849b137545ee024822e929713444a5939b09c213b49c2936b00ea54724a5c4d1076a46fc4a5936b09aa4e1403a912f812e011407391729e9b010424081111e9a549a4a5d12f272a1f7c26883b5237e0194109800b2402012c375918f00be1ce403a807122e61bf49c29235014200e424181110bda22844a584bea25f13441da858909e6136c273939b270a4dac03a89c70dd651744bc8eb18d0e524a005c047001648d44dfc07103520252457c6870bfd002e0ad8047076a46fc0f086a7272a26fc9c286050bda002c9cd850f12da027497081af26920f041c18cde801726fc9c285ed02b618143539395076a46fc0f0819300c6011c2708703137605b44a289471292043c00588af2866263c67c850b26d61b64758912f01ba2a445e18a951a260b240488331005e039c8b98205018230d2897c68d0c493ac63ce872a937f1a9c9ca804700ea44ba4d7c0751303141c04b46a7876a03d48df43b580de0ed49b5918f27363ac48c39172876b01bc4c084d1076a4d244df92e1232602540d781ad240248d48bd89430d4e24eca0189af22e63ac49cd8507270a1c444dd46a7876a4d240379193012a06bc90085c7008226042688933093a4e6c37286a7253145ee1da934900de464c04a81ad246a06bc900898109a2505445c917b135e45ca8c9c9bf25c2260426880310092011c94c92010dca094c9cd8507270a171caa5849c937f0ed49a4898109a201bc121838f05ca4e6c392944b0db24e141bf83ab246a26fc04a9177802a038a4dfc06b090206bc90085ed137d0ed64c084d100de411c822919325320124353939b1d6245dc12e917325c20e3c17286b50e4a512c1198235270a0cf415682a3083e0ed422b9235066a01ac2d284bb291e4e52353c0491302143c376939504660abc3535191a322) (q (ReplayFast.packedGroup 6 0x11e467d8439086a1a146178cc90ba6573c111882f19ee33643ff81270676583443256559116339cb2b8cff08b60c0415296551949594e22d86672ca51f1613d89cb13a623fc47c88a705b20a6c12987c4acaf222c673879d054a0cc422c8ca50602220cb2ad655199210d423c5655844657dcb29cc2f2ca310e423c55f78e9e10c49f380b92bed593e22c832b08f557d613d8309053d222e15295f50406062c1078c2f19f619b49ee83d3111559363a9866310c9222e3368ca5063657fc67e964b19fe222c06b564b8d0a1a72445c4250892222c237892d2776167c67a862b8cc618aab23c5210abd590e48588f6abef53c41504a7d8f1a516a152d5f72bea57dc152818b14fa080c1078c2f19f610fc9d794250cda33d467b93ab27ba19740909643110e1a743428cfeac871ffc21183c72c8a579c4eb83f712620c7c23754e1847e53823acc75d0eb21b42af9c44910e529f6afb82a514fa57cab17c3d3291929f61528a7d19fe57dc342869d0cda080c6174a7dabee221cafb8a7d04060a94b178cfb031657dc61793af284a19b467b93dd084633d432e8301089259144eb893107a611bab17c20f2bed29f6afb82a514fa57ce1078cfa94fb0a9453e8cfd1503169c3504a7d831657dc1528a8114fa1e74b218c2f087e4ebca128cf519ee1974192820f0b2233ec336962f27ba108caf993c10ede1dd465c827f01c20be40398c06ac87080cafbc2a52bee30bcb21820519f5560e22b9582ac870a94afb8c2f19ce07f45de9397054a57dc61784332c8633fc6738301065a0c9c67e8cb911061dd4350858928ea167c67a5643854a57dc6178ce7086e116c23c81fd07da2ef2afbc2a519ce590c5de95f70cda082c67d5645885a1ffc43055f7854a590c5de820b074633ea317c9ad0f8e18bcafb89aaac870fb49d78cf5284a33dc32e964719921ffc216964313a2242c21b9645024256ec66c833b07960d82b24c77528e9591621b9644ac8f10dc1f3813d2c8b06ec0eb81b5008a473aab2c32d2ac9590e1f688652be60cb423e432187a60c8423756418eea21d2b1fc33d06ed58f64e588cf03cd58ee3789584ac7324944ea5633916a2182152c1f705494f7e23793df10c50a961529632ac6f572c2a05635872e53044395633ac5a2f5c0f58c6aac6305142ee562f8cda1d149d5804d018204c4017562d83f23742af3c42d2bce2182b15c91511a558a637a84aaac4f1c7c122562580f20beab11c5a70d3558863c782f6ac3f16e408f561984a24aa29fbc39303c20b5a630c2c32c320af2152c2a5086e318463ec45b2c1131861528c6118fa32069fb8bd7190131f663e961d88b6584ab0dd3bd10b9584e21b960987da11e263ec1f91c09318663096092c2621fc63e4d8583f2361263ec88318f958663798234ac2f04f41bb4c7d8cfe11540f581f918fa35ac9d78775062637ccb0ac5912bf1584e1f682a4abbf10dc19395deac2316d4300560998c25824152560f89961b42b06c9d112160d8ab05c23b072958260fc93a31c0531861528bd718c207ac63f93a3865a4e5e1f6847c98c30a945eb84372b7619fc22a81eb18c20fb423e887f0602313c3ba823b01b60b7c48189e1110621d28e0c14506ed303603c802e98131dd44d64c0780fa06e25ebc66d07471a0c34e43678b2251d2152c43703e258046058c07064e2f5c0f581f901b62e9460481c3275e503433693ab056e0a9460687751816300c2c8874d11064e5c9d1857523810a9621b885108b61a1415285d308f21fdc08c836707460d1a603c1f1180e581e0fc8c08980f07c4b008c072c0b07ac5d24c07886e302c3369565181a11ec23e845908ae2f5c5f6877501b60c4c1e3845507d2575c5f08c07067608ec0b4881707320b7cb01c903122d58060f881eb03f22e9460495ff8cda540aafec3e908f957ee03f9426abf31d344d6c9ad10e957de4a98546abeb07dc1048bbcabe733f43a68cf4abe353c414d55ef867608ec48f95ed92060b62af5c45707c611e2af4c45308aa32e2af3d3fb06c157962da85d8abc7103415f55e182964eaaaefc45908f557763369286abb7205c43955d986761572aebc6810d3957562bc8540aba710a432e80bf2ba3049c0e855cf8cd21a72ae6c7190489572e49489d4ab93274c4aa8546ab8f014c11755c588aa079c439815b101e0efaae1c75322e957063768230a81b19b4a0655bf846208bc35a801328c156f633681dcab77115c1f08478ab73171c3139433008224ec35355b78342171c0209407093956d637695b1809208ca948c5072521569e02681570386075432953c580ee4f12ad2c11b005d567e2d99288ab3b04641a3559985ba240c48f55958d0a174aa3cc5cb28f10b8603c82e0ab1f1574479829eab171f4c39c4033806613bc3535581809e08caaacc55d1396217aaa6c6f7046154c63898738aa371bacaac531f8df24c7a88cc05322311fce3f983469043013441055178df2015c01c5511a8c24f8caa8437180a61bdc1b88234a877014425653ad8df2015c259539b85ca0cc29cac11706d605529a4c36d04694c7e02b9584a5c34ffca45529989fa017a8dfc6eb0a12017a8b9c0552759017e028805e8af325544b445778aee15e288cc6ed208f0dac11a45238fbe0e96284873885c7148c2df42b98e2e1ce2005c00b2232411c82282b90026) (ReplayFast.packedGroup 6 0x2aec0175693ad2614ec29b8e86ad273a3c29f8fe4ad1f5a3c12682631c815a3e79d82571c755a36b46826504b23ceab46cf53049a3dfab43c40708320b0cb4481c5038e3e0cb43802f04325a32b43c40708320b0cb448f832d0e5a361268f56ad1319440e2863f038e086c01784890d76159cb448e972d1a08cc7ab568d89123fb435d871f05222aec29c901904ca40a43e982630e72143c72e56898c7e194424485672d120a4c55d968f2d1a5a461328e92ad1b18fc32884890ace0a4c55d968f1d0e14dcb468e8ead1f0a4c244853f0a763f941328fe92d1b1f4c3a68acaad131aec244968d052a2aec29f82331e8d2ade203841905863a5c3938e7f0fca2adcb44568d846639e2b44ce7f04b239ea555c1c5038e2aac554802e956f07140e3821b005e12247439689156e5a2e1498e78ad13086c0e281c704e238ac024802f2d0f1aec1194ab789163a2c26b85a5156d464e2f591932a715a1639280812a2d58b6107962cad070db411856818eae1d6c368567f891e122c30043b58de21bbc2ec414d829a0ed2263c72f098e1442150c6490c86180a14ec2a107e60a72a49c5a1292558b610281f9185957262908566a7734d7488384d926ed247e33195c92c99222e22a93b8854b0a94445891f03ee58b2b3ec82f08be1a2c2e9567b827a0de2b3cd0af251e097c92156778dde1d94b3ac6c7101959ce37b8236ace30ff41b1566f8d0e13342c342fd905a1a242e942f985fa103417c566d8d0e05dc301566b827e24f2b21c43d2c8559a641688baaccf20b4043491f854a222c5eb891e98d71e346354d95827e176a6b5c17b037134f63428c6b88c2173a627c66d27b5247e0f581f718d50a96152888b123e313c69e8d6b150210e46ca4df388b6597a6c2c911120d35ae6b5888b189e36146cac1eb18fd3616152888b123e313c5408d3c9ad70a94445891f189e34f433693ab026204eca0683ed272e5824aeb86a12b76116419885ad01a2007404b8189037134f66c2843907da11f46b581f91a7935ae6b580b31b2a075a6b5c3011b2a4eac33981f91c0637cc19584310ea635acadd845104f6036c6db829f047623cc47f82d69b2b04f40fc83011c06365419584291ad656ec13d8db72cc70cec11d83cb12193486391824499eb09ec1838984990304c463cc5bd023d313e48f888b054a313c1f68d85087207e469e8c79190235ac22c847899030c74218874f08a209ec06d95f511e623fc16e876f0eea33d263cc0b3017a503c6f94c4f8f3a247c44582a51a4232042a596610e9e592c350866b01a61da4a0e857503d631e462780bd01b644aa640d6631901599647f88f2acc70a94445879d123e34843a78883074619b433580d30ed207ac63c80bd22e9350622c8d2e9a770c049cb4d2f88725822690c1eb188210e433696611a8256ecb048d2f08b2348406d877527ee575c69d53f78cfe115440b93f6acc319b4b25565f886a0f9c23c565d80f2512ab2dc4550cfe21d2b2bc90b06bd595629480b0ac8704f40eb55d38de608ca466c42f2ba61ffc46689d72c99046608c8154ac1b198c4315607883e0ce4b02c27b2b1d58063fa84b0ab3b0eac03e9426a9831fdcace54b9a98221da9fbc16910ee4ee69dc81e6a7bb1574479829a923f222c0f8891e99ff0fa423c4cf59c0a30be345947297c301f4a25491f985e247c44582a517c2581a5f6c42919e92f8621c866d281a4eac0598121179a302c3a795eb17da0c642188cf517c20fa467ec47d08f211641984cf586760f2c111835d2c860a82673d25b264233663798230985f30bc4454cc9905e174a617c1f12c09243622681c11219247eb00888a921b248448f891512064fda445c88b19ce58344868bbd03fa0f446178cd9197310e4af5490dac1a0f1c4868cfd1116339c9ee8cb908f2116c67f8885150233ea65cc88b19ce58344868cfd078e11f41528ca5065632e413d8301086210e421a8c2f1992081405c822319f60a6447c86a113a616b4a5c8cf4a7bb58341e3890d19fa0a94652888b19ce4f7467d847d06020cac65c827b130a33d4b29c5ad0d414f760c5960d121a33f41528ca51116339cb298301065632e4102827b185e261421c8cf50ce64f741e595eb19b1594e1e3847cac1b222c673960d177a243467e8a8119f60fb423e832b19720814617843908f256ec22d8cd919fe08ec44292bd289601cc03c90e701da46b29fdd3fb06bd58364868cfd041633ec0fe95ff185d52e6218964d0ffe33dca32c6692a053c3e33495d6921b0a94652888b19ce5834787845928ca59541e3874f08620f8c1f68cd9177a0cec18c822329720d74486890b11f22744b2982a0a97304840918125185e33dc21c94b8abd30ff41af54659106223467f8cfb07da1a145de85d32b9e20b467b860f19f13c3e6528431197209ec18495e919fe116cb2b888d19f60f8c1f483ed0d0a152c66c8cc9177a174c3b7844b0476550c416837d2bde51947875657994a57a467f874f0862595c43186550cb6592c67d565799721d3c2189656acb304840eb565784f60c244e988f90536088cb2ac3e9199157a665c83090e9e10c444195e90eea59544ee88750c521f1443156558e9e10c447a93bb2bea594e43193e70166196c617940d19f558364458ce708fa0a94652874f0862222c673965719fe116cb299655111a))) (q (ReplayFast.packedGroup 6 0x2db2753c9831dd20a4437384070386191c207863f1de239147538f9f0a0e1ce43ec8fbd0d323e8c3488a5308f62a5c0f68b329d4f260c77482910dce515426884db1d4d51567788e451cfe086479f803b04363dac4c182910dce515449a824f1f2e55a47cd952510863ecaab4c63f0c9a143442195850b0a1772a2ac21b1ed601b438882191e7e0714a4489bb2a7212f478a8fb70bca06241d7824f1f2d3bc610c8f3f043609447b54ee9838a071cab849839cfe260c4c84d238b3a1ce2517c8691bed260e51782911f3601240238ee5080e106415e8e7f038618fc32685c70bb63ba47d194850a72348c4c14ee98dce191c32687d90a1e1ce438b87151f3e3edc2ff84d50bd637e2753cfa30fb21ce2517c2911cfe10642038057057a28ba745c1c701ca5a1a517ca2f0096391428480fd1f4528be0258e45145e1f642a98768945f3e8c1d2c4f505490a461d282911cfe28bc7cd804b132128be1488e7f1f560e9432881c30c7e1934248853f0ace28bc14b8f3f00a63b942ed85c71a4702e46414acb8dee5a0a517c63f0ca212442b382911cfe3eac29f83a5080e10641618983132303e472249838386310c02381cb1dc90a461d2840708320b0c328863f13063a5c4c885671fda28bc72e804905223d5c5658d230206406428782652051348e80381c309aa310405d8d369597260c1d28a2f1cba01247ab86470c9a093413082651f063f44814889f0a9e180c9484a2f930603ec74b49919d2e012c07c8e5c93070e9420384190586194431f8983132228bc745804b0ace2b2c6918ab728aa143c1328fe89a470a5429f830d0646348c3c78d48959718fc02580470ca2159c51782951dd214fc69b8acb1d4e139c77885711de93ba60258ee928ab040c7f24ee98aea03a475f4ea78ca218fc24884d50ace34da745c3a5130626442038419058628bc56885751a5303a47174ad182063952565c1c3159528be328863f1c56012c02480470ace0a4473c82651d2628bcb498e751d0e18fc32685db0b8e350a517ce751d0e18fc326850f0fa615c47458ea70bb61ee426a85c71bf5266e0848e8e932303ec4c1899101de39c24c8c1090aea3a3a4c1c3a50032006c203841905861944323840f0c7e19344c18a2f05ee2644131827104da2b4420a864d1cf23a4c74186ed0e321dec4cd4ad181f6264255cc999287a522a4cdc6d12d0617ea4c8c419081e28bc17b863f0c8e19443268983074a006400d8415133626442488ab704ca098472c8e490e321bac3bd86d1108617ea4c8c99b1c56101c20c82c3074a28bc56887a50e7a0b24726897713222674ab48ab893370e9402482910c7e19440258567080e1064161840f145e0bdc56881c30c8e19344cd8ab71d0e09941308fe91f82153c1238ff71e36180c2f78c47017635124cdc419081e28bc1d28049052218fc328804b0ace011c3d2873d05ee0b2401884070586191c326899b1cf225dc4c8899d02061de40048709285e3d2a4cdc7a5080e18fc20a864d04ca09844cd853f1d2639d474188431d3e17741bd85cb06b634a24cdc6df0e7a070c6218755132226644cd899d287a228c3bc849f044e1bf438381272aa23ba41d68f0895a319440e1863f1d36398414a804b008e159c7f88f010a7e2b2a55cc419081e38ac7288103285e395255bcab700ae012c71d4ab79c9a01247a349a79292269a555c3ab2a1d28be5178aab038e03a455b80e31c5d2ade07d8a2f955628bc73c82631c55063602e818d2aed2aae2038419058628bc55c82911556070cb4c8e7105a230f40f58c9c955718fc32883a50096159c2038419058628bc148804b15562adc7a34aab809609941268aab0a7e3fa4a2a8f7295733d6c132824d15712b2e0e58c4295733e1ca2a902c945f18fc32881c7038a51242b383a50092101c20c82c3145e38ac12b8e7b28c21c641388e92945f0a545178ab78a7e2aae1868d22945f03ec72643a5880e10641618abb074a101c20c82c3038a191c20781c72d2a5a241488ab915560bdc10d802f2d1628bc74d87a515962adc7498ea70b9e2b4443488571d4620f474f4a2f838602ec517568b8522070c51780bb1d2d2aae1488aaa801f086c0074aab95565a6432881c50c8e071cb4d821b005e122c2c3429185225a2c74b5689ad2a0e942038419058619440e2840f0c7e071c2b38489005e086c17b96992d362aac14896891d2d0a4614882951ead5a6eb4d82d1059a3e1ab4dc6510c8e18fc3268eb3059e3b42b4cc1c701c55a561d2840708320b0c32881c5081e18fc0e38fab1cfe3ebc79f9699052e159c244802f04360bdc7b58aab05aa5a1e0718eb6874b101c20c82c30ca2071431f81c72d0e3eac73f96951e7e5a642b28567091200bc10d8f6b0d8a1af41298fa70fa60e92b4ccf3f052e07140e38ab90a7614fc7d18f9b091200bc10d86bd1ed612ac285969784a23912b4ac40708320b0c55d56899cf639c473c82cd05262aaab43c40708320b0cb439699081e5a2417a96890ca2071431f81c72d2e0a54555830f15765a34b4d802f15921f4c2b29694ad371944323848b15961f4c2bf4abb838a071c55d5699ad0e101c20c82c32d12194431f85750aca5a54b4bce7b049a096473c92351d255a560e281c7052a2ae4b49853b28923dec1268008957708cc10c86bb005d2ae60e281c71572) (q (ReplayFast.packedGroup 6 0x3ada738c10501fe03cc715806f1ce13a9e1528e8f9d4e13b47474ea79fc213847f44e8f89aa400a525c6bb0d7a00ba4c1c6f10096142c75344a5949612944c1821904365a324c1c9831fca012476284a504ca3a3c73c4fe59496260c25281c50386071c01786bb012a0c7c7f28a3f03d629eab48c5ed16d93f967748407081e4ed4ac182352aa25a32762ca4b1d263a3e07f84a49497292c4c182910ca21064323840f0dce1f6428787390e261c6438b82f72d32161a525ca4b1fca3a3cb4884a505c203a47624fe5894a040c7f254f785c2194432394f70afd3f962528a4b2d220b847f25691ad46260c525821b094a07140e39691202a2d34245802f0092099400456919306292c10d8651038a191c0e3969100925a92b48c4a52d465a42b52c02f091615f2b48c1032d2239e2b51c6511306292c32387192aa215f420784152522141c04e8ad187ca05f456856a1808e06d2b4fc1c5038e1224025802e9fcb03dc7384a4b9fca292c25281031cf6093473c501f8d961daa7f2ca4b1306129414881031cf601243798255012a08d41f58e829deb0864024802e94973dec7478983094a07140e1863f0c9a071c12c824d04aa40540048fc904325124024911908fe00bc7f28ef5203e17842e581cb14955a1e0248abaa8f33fc47808fd528f25a0c8254f019eb63f5488c8f00a9ef1b9c39f87cd0e4a194431f951b0ac21d8aa2ac21b1ae92b4641a83be933721043014983930612944cd8ad09aeb1b9c20a864d0e7e1b4442188410bf5266e4c1899b0949348e3e687629307260cb4394f7094a0a4420c84070dce1f6469182bd28aa38ac6ba969f1ca2398438481c7038a5124726803d0832101c20780e91c5e5a6417b955106fe5a8473483b1108220d471b8e6d08ee39242f687ad08d2379ab50c73909a217acac38e6510860dc47248d9d1c6535d673081c7038a512420c840f0e321c5c38a8ee91c820bdc02982cf1c6639a47288e4d0c8e18fc32685ff0bb6171c2f58d74ad3f140c39c569d8dce256c39c569b8ca2191c2c3568984c609b47a24d2385221b9c3ec87690eca1afc69154f785221cfc3e794f72d121b9c3b2569589c613bc7f0568993065a1e2528e9301f63962a98c01b0da153de14889830832101c15e95310f9e1bcca7b81c7038a51242b895778a2e0a92a98c71305221cfc3e7840708320af43798d230ec553de0e381c5289213442b894f72a623962a7bc4d129ee1364a989002a9ef1344a988fe89a5334a427884f71fc934a672a84e91c99260e6948983094a13e4568cad11c5534a625282711a523a2c2524d29930612940e281c7289253dc7158e4d09ae39442b98d28a9ef071c0e29449094a13c407d8e86a8ab04142524b4d8ca2191c2be4983894a07140e38983169a3934a248e8b84ca38ea5a6c2710949294602a94f6933703e44cd4983894a09c44c14991838a070c0298150930709bc36c8e2b1c9200f413282591c7639044c189332a4a38cc1b88e6493071dec7348701126a5054a4489890e561eac3df8e611caa1c7c43c8e37137615c4728489d8e7e23aa252ce7f1322260c7d384a51f2e227410c82691e7d22764c18fa7094a39fc5288f97080e103c23a889c94a3260c7d38291054a13b47459576913b070ca5a81c5038618fc32681c7012600bc24486bb1f3609a479f8235113a3b942ed81cb0b8e292a44ec48b1f3e12247cd864703520dc40a28f152cfe3ecc2f685c516d912964c18fa71cfe0a440e281c3038e129444e9577169a3edcb448f1528aa5a542a781af1ed63b940e59687005e122c52885ed1f3d5a1e10c9686ad2b264473f54559cfe260c7d384a505222274abb96890c8e193430084c105492d367d381c50c8e19340e3880f169a0f940c485ff09165a525a6c80f1f4e0714323864d038e3c5430185ef169a5154b4ac02f0432086cb49cf3f04a63daaa2ac18b0912122c7cd8f9f0a2e01ac8c981af0b8e3b925a6c1c5038e2d245a6802e913b12944c18fa70c8e193444e8f6b0ef63edcb498f150c06515426884e1139e3e7aa2ac5ef28aa391404982a4a8ab51540e281c704d63cfca2480531f363b9401994052a5d5a4e0e286470c9a5a2e1d58189113e17fab44c1ad132112964c18fa705220714252818102fe0eac1d78f6b113a1934abb950b054912960e281c71e2a1294b4584892d1200bc10d8f6aad17071431f864d038e3e6ca768ee50bb6171c0c88a0f141600baa76c1c5038618fc326815129da053ab44c9831f4e07140e394492d0f094c79f557789a213b42798f9b1f4655c63788ea6894b260c7d38e7f094a22747b54e8b80963e6a44ec25304be3cfc0248e44894b3c547d384a50096011c2a795711f363b947db893b09da171c0c885ef113912962528f9f1f4e1064323840f0c9a3914abb877b0c06273c28d942f1d1555de02b89a584d63cfa252cf151f4e070c323864d096a1c0c27085ed137618044a194152ae239140ca89a51756145c25280bb181d55c602580471f3624cc77254558db21b6c7cd80571e7d3a9e2a984aa930739fc32881c50c7e071c4c18ea7005e12247cd94551f46158429c8fa30c8e18fc7de86990d222d7aa2ace7f13063ba414886e70fb2515439c55698b8a464aa2ac50f13213bc62458f9f09123e6c323863f0c9a210c4208fb30bb23edc2ff85c50bd6) (ReplayFast.packedGroup 6 0x143c3ec93a90e72129438983ed05fe0cd20b6d0191fa206b40d7818b1d2e1344049955d130605b424d9029094905b632886470c7e19345558f0d1d5e3d4c7a58edd1e7604440f085ed0e0a05b2555c64d0c7e176c32386011d9a2aac7bf8f111eee3b7c381811128252aae555898104a6264479185c703c217b46854e979fa206b4323864d0c0240640e281c7208a0a9474789832892027c55584db1d2d40667e88091054a01bc03a90192d525572822cf7f1eee410627082a4a033191c3289018a0530aecb4350199fca161a803c8bf0ca2191ca2f89cf05ca14142c14fed8092126a7e8c6470c7e1a747c14fab8fb61b9c15c4f8383861a8a7abce970011292e0e281c714953c9e0e281c70d921b2c0174efd95563dda766cec904a63aca74bcf7b04a6405272ed68d2d263e9a55dc6bf0ec92aae80182531e9126467a382531fd1260677c82531db9126e15895d28523260480c829109a2126c7f689911eae010c3728abb1cba143c2829029200e1c0c12982691f063f445558f271376250ca0a86a71dfa011c0d794ec955706b4555918695772aec042849b13223d5c148851704a2098c7c18fab048603b47664abb93223d5c14889812032140c55d41e583c6079494449919322012472e804f01f23a5a4c8c99106e20a44268967f2052260480c8503200e143c72e806113223bf40cf849b1fda171c41e9193001526464c09019052259fc814850f1cba140c803849b1fda1bb42688407082a4104a9f8935291224748228991046a21041bb49918522260480c8503200e143c72e84d109363fb4820953f126a522448e9045127650cc2e2864d0c7e176488c89911fa2062c12d86231f0617b4b5d567f8432126c7f68291130240640e286470c7e19340e396b11cba141480396bf208217642e296c7132202440d4802f1e4e59fcb4856c79302406414896b11cba5afc24d8fed0a0a401c38186d9043213440e28407082a071c77e80410d4e24d4a4489bb1e4e01c401786bb046a0ddc0d696c387be05fab5fc29113024064b588e5d0a0a401c24d8fed0db2134423f8fd106e23bf4adb825d0bd617b47c190452d770ec479356b18e4e5aec803848b2d825ac2b5dc49b010a1c9c14884b50a2d5a6603c934985ca5a626c9c6f72691126e4c090192d7e260480c829109fa401c2858e5d00c21424814870309a20714323863f0c9a071c6c98f572892015c37c96bb1dfa5ac4139807900fa3f447668f270c024d242f6849b208217742e48b68ad77364c7ab86f900ae260480c82910a163974284902904e608d41b58fd09b27260480c82910a1639742848abb84d640a2148c291054a2aec766807b00de5aea55dcd931fda260480c8abb01ce3a5ab5fcabb1d2d5aeeb5f90069b270a946c984ef1cb9364e148807509aa401a4bcc9790b0d0a4614890291b263fb4b56c4ed0549364e1489029038e0714a248f570912364c017821b04a63e0a6c9c1c7038a51247ab82912052012c1358e5c957701442aa94b085230a4455d93a91cb92aee1488d931f06095c1288fab1eae013c1578aba9b27260480c8291237e3fb420c8407081e18fc20a864d0e325184b56848b285e5b043ef804f009a1ce47ab8efd0dd241041bd85e106b6172c0468d92ad5b260480c8291237e3fb4b569006aa37136425d4291ad76401c4c0901909165b0c72e871705221f7ca8d8fed2d8b13bc15256c385221f7c20c8407081e027477a82c52c120cdab5dc2a52d765afe2718e5cad77463c26a8fecad73194432382432a6e161ab56c4d90549260632886470b125ae42bf89811d2e5aec02884892d5a3d5cb608f832d7e09347d556bfad865aec4c08e9700a25afc28081c7038a122403a802f0d7a1624b5c86470ca2160c4bc84f320515b0eb5d96bf0a020a92b60c1c5038e086c040802ead77162431f86510abe5ae476689811d2e52c402280f11cb95ae6b568f5713023a5c2c486510c7e071cb5d8fab2d8201ecb5c80e30abe0b94a588f83008a094472e56c18b125aec7d596bd00de5afe0838e5cad7b194432381c701c60bac2be56b993023a5c02885892d763eacb5b96ad1eae071c03d80e31dd20b941948f832a365ae2b5dd6ad13023a5c2c48419080e0c0415f96b78ca2070c31f81c701a60334028855ead5b260474b85890ca2071431f81c7009e5ab4a2496b6ad5b5ab42c486510c8e15fc4c08e97009e070c0e396bb1f560abc06656bb80de042472e56b78abe52c2b57c0d90afd5ab603d8ecd00ea39744c08e970b125ab415780ef1f555ab60278651038618fc0e380d52252157a4c0c98101fa39729f7c2e500f23d44b56498181d63b342c486510c7e02cc2b2864700de5abc14882eb05ca3e0c2be848b2d6e3fb429c8ef51eae094c81484e713025adc7f6863f0c9a011c77e96bb0bb64fbab5dc5072d73094c8144ef5838a071c77a56b780ea012cb4f85010d7a12aab5ad349046a5ace1b585dcad633e0c12f9028ad5f071c03780e2ad5b194432396a70af94ffe39593ff24d95aae333843310c55aa64c180751d1d5a9e040945ead4b23e4497502d9eb609ac81656a3ad463dac1388f7ead47095c12f8fa69fcb008401187131ae93f8639f871f081e1054373945511d620a41df4ec58dce1ce273fc82d0bfd337e66f80db1ab939c62528e711cfe03e40738e4500de))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c39d8ea71c75058e0438407082a3b341bb82b12b81016e04384d109aa3eac72840338522021c0e287990db60884379849b0562014c0279683002600c402b82310692016c0198ab71cb238cc73286d909da1a9c2e3893b280650cc4d995272b4238dc3f78e69075e05fc0c4818b287100ce0b18ef91d2640c47f4819f0b8e1b848c8803282c7097c27c8e7b1dbe3e2c7b9953f033e3aea02dc2910db61bcc158823106921e64b41849b00ae014c2ef80310026013c1108301010e191c3268e5d2d321dec30188b7037a016c7648eab1daa3afc27c81632a7d06f67918f1b1db23cc46948f2c80b7016c2f790351fee3c2436c803302c7505ca93405b837a070c02d8215042e2afc5268a8f085e078c9ee405b80b60394751405b80b6177c7158ef91e0a3bb473a84f90e0254fc2e295870902028449f8d0b02c62282715c0e51d263a7c7438d2989f254fc525c7ef1dd122de323864d0c0600c455b8e331c5638dc7178e690902549c2e381110142018c2f788b716d2224a36dc799010e3a3c5258e591c761b6c0438d292d3238ba694c0871cba38dc0e18e79056e2604069804d00a215647198e4d1cda395469481910d2256e273cc0e71c55292e0438e8f149639e400980791dca03944c08e929cf3021c7478a4b03864d2477280e501e23a4c80a82b70ab2034a72ec1c50c8e193403e83b12d15292e13580871d1e1e645258e5d0026014473c80e526923aba72ec26b010e3a3c3cc8a4b0912086c0e281c7005e01e477280e5130239e2525c26b09f23a3c7a38a4b1dba55dc24596a72d820b940268ee501ca39e2525c4f904d61944323863f0c9a067c49985c7126a24eca44943314963d843bd9543010201e41738f4b1dca24dc8164a4b89f224747a48623113e17bc7864799810e397452587991d6d292e7248a4b1cb139760438e5d04421bcc24d82b100a6013c018823106923acc3ee939b1d062adc7248e331c5639640d089331d77171c8c84e839d763a0c0728e929d0709cc0728e829d6739740098f511d65397672e8e591c8209747244ebb9d9209cc75d4ecd9d9a38ec720824f1c9126060e181c713013bf67c382511eb53bd67b282511f253ace323865127de160a747ceb31d1e3962774d4412b413b96764826b1d5d3a9e15887649cbb39747534ecd9d9a099c12d8f3a9d9b3dbc1288f449d6f3f341358f448f3309cc3cc4eb39d663dfc1288f529d67097c1358f3a9d4f3f3412f8f6e9d1f39041298e3a9cbb09cc12d8f7e949709a41398e3a8f3339641338f52810f1e640438a4b1cba0a94555821b00e65a7c747848b2b5e401cb608047013a2d360be81b495571f6c38c8ec4949739741528a4b0f323fb40438aab169a3eac7538f7709b613547bd89831ee53a9e32387991fda292c0438aab169a39747d582a50ca218fc326824f1e96136c26a800913063d1a72eca4b0f323fb404386470c7e39745558b4d0a1e141c34d8ea7049e00247c180912d7a03d47574ea78c7e191c34d8f7b1f060244b5e80f51d653976323863f1cba122c28296c10d36024c7c14e5d8f3222fc03993492d35292e3cc80870ca2191c52588bf1d4e3b341528ee50afa3adc3ee8335066e0b9472e4ee589161414b608fc9008a04047414ecd9f9a01cc10d969f09da3f0275bc40f080e11e272ece5d1d753a9e45f86510c8e1b9c3ed871904861ce4287858294971e647f680870ca2191c0e38aab1f9a292c75d806f01c60bac8c78fc11d4e143c283857c9d4f3eac7e28e9789aa0a9272ec2b701ce3a0a525c0870f32070c0e380e71d0601144c0c2b701991e66043879900de26047cb80f31d7526063cc807300de004c5258e7101ea03cc4c08fa294973acc12a8eb693371bcc15d82328f3312940229029081e021c2038475038a071c4cd802f04361e6472e499b881e021c2038475133507ee52581ed03f6295a525ca3f03de2cda4cdc1c314951e663cc8096932329ec515820715351e660e281c30c8e18fc0e3850f0d3626443cc802f13362a6a586cee50b8e3e6a585c1c5038e2c2c586802e969b3d4c1278f7e95572aac134825d1e752aae7a282531edd1a962888096810f191c3268fd1035a4064043821b0ef65a7c30186a51556273c7534aab843607140e181c701263ba4017955107c2292e4cd8a7b040628aa4cdc1eb03ee28fa4c8c1c32c5926062ac94b08d4b1c640b6c3e52aa1021e7e881ad0c8e1934043816d13364a420b6d019010e122c77a8fd102da26043528505275215cc15284ed1d26039c76446a59dea0714323863f038e1a6c35282a5012600bc3cc86931ead1e660e1876794a607ac54b46a589ce13b480a416da0323f440d681af0c8e18fc32686f1009614043038ee90bba133c41f8602810f40640e281c702da021c352898328925af472e46a5a0323f440b680870f32024c5258f2709a2071c07181af031610640e1840f0a2215d42ce85a505ee1d9c7f683272c5a26043528efc930326447b946a58d4a3dfca5d8ede8d4b260403686a48f33025c152804b1d1d021e80c816d1fa21e6442081c30c8e18fc0e38097231e038c0228087094a1f6c1f6869d054a58b4a35901109aa3ff23ccc16d20323f44323863f038e143c34d96bd01c62d343c7879907da070cb168c9928d60c8c7de416da0323f44328864702da15fc3738419081e) (ReplayFast.packedGroup 6 0x19fc7114e15889e3852734c6830c6120ae345882a97c719ac5f149a580ea2692732c65f2c893986277953e9cbb06acace4e5588625932724c6712bc125d603589749c831e9438482d10e7a1de24abc1c312ad38ee21c81da93371bd44cd4e3789165b02719c057225138be286945c939f02044e748c180ae2302715d5e905310e8605783a10579388e22a88729c2b19ecaed4dc9905220ccb404dc78d0a117c2e945ad8cd616b434c4d9d901617726bad3d30ac1357619f8bee8c6319ac2cf869887174edc43a88710c620e2c2ae4d298b0618ec34c4c0d901658c25f7c2f705f6029c606482b8f2a20ac2f14be38a42167c2b24b0d905a2122585c82d0bc52ade55b8582957f1e443684abb8b42230a55bd4d700f615f2547c4610f1a50021cdc82b2abd0e661cd83f7073129361fa8968825b17241ad812c94971b64aa4953e934b14149d4499b80aa556a052c6d50149260694886870a0e1bac303945d0cde16d4ad1439f8dd613fc1cf80812b0a271c4a2c66f0a424802470c071022e06a40c248b780e61c8ca8b4823a0e2093483741bd838a071c0de47c18b3a53e239dc18903691c1e3af80ce8db71f643b146478046529a24dc5092ae110560cf88e084631f6476241bd8432013c017416389fa55c2043c4fd0067154c0574031852200c40198087037a016c25296a300f2058a0dec1bd134a3e9a0dec27104c63d4a0b1c163010f00cc0438e711c8a396402d8e8a82c700cc0b1827101de3b220b1c0331f4e09ac0b18f3e806700cc0b1ce7100b7013c4cd4033810e00cc38c805b1c8a38ec1308e49048e021c1308e491cda38dc323840f0c7e193442188410c06399473485d30bde058c3ec87cd1caa1a64730869110d2388a0b1c0870bde39b4323863f1d8a058c0de8e5482c7134428185091ca2393403589750086562202dc08700661c6432886470c7e193402d8f3f2d12091c786805d108621043018f5f1ec206542f781631d8a134411885030a123d2cab48f4684633d94323863f001206f634c87c10d2238820b1cf650c8e18fc3ec873700121a6427a86911bfd016e13382631f2e06f402d8419081e550cb12877a80b7103c32381bd0b9e3ef47d782471e2a084438c821b0dce10543268fb700b6210c38388691f3e18247d985fb090617c43f786e302c506f638c821b1de235d20b1d501170a1cec368405b9f7a103c32388431f6e091c78a8719083218fc32684b509160204b5396c128aa129417d8603285e01440269421161a17bc34886990bb23852019d68f1ed65a5c79f4031852200cc02d81bd0462021c766840f0c8e058c018876f11021f6c77a86950c7e3bd4323849b07da1a740d1946c893718fc77a86470d3a51aa118c6e705621f6c55d82b10936078c02787db1d8a1da42ce948482c706f404388411d9a20f424d805302c500c63ed86e70ca2191c207863f00621cfc3898ec50ba61e6c3b1876505d6167415b857f09fe51f2018c1bd00b61b9c7c38efd209e094412d849b0562078c7ea8f01006208c47f89683069213bc8258a4b28f106f632886472d322aac4a288230db625140438aab037a1944b4c863f0c8e193476888b700b5251638c8f5105ce008c03e8fe1048922de0728e9a8db7191c3b78aab2d32194436d88238a06160a36dd6990ca2191c3b78586837b070c15b898101a601442ac851280b71b9c04384150c9a016c10d969915561c6471784d1037a210412388431cd238dc2fd8e6d00c61b6c1bf95af2aa2091472880231fca0b2438689750da239844a2873b10d226843be46db810e06f44208e6900b6210c73287ef0c8e39b41238e370c9a180c55584d12d321b6c0408fe51ca239844348822837b016c55580872d3219340de8e3700fa0ec4a8586dbaa6e5ae43288647289e160a0dec05b0e325a643288647037a0dfc45b41bd80b61c6404396990ca2191c0de86db116f56bc12282e70b0d1b6e04387991c76056c72487db038a101c0e1840f082a0efc41e882f1cca0dd473683570db6055c02a8e4d0b8a36844418d9e8db7016c55587db0ca2191c31f864d0bb213fc284945729ee15f20dece49032e056c203840f0c7e10543268e33036e06f41df883d1cca17741bb85c906b22f8a0dec15b0c8e1934ad78e510c0217b45f8405b810e103c31f84150c9a39040de8e3700b638cc0c886db1c923b341dd81b7049e0e0c24d81e3156e176c2e38bee8db738dc71981911c82191c20784150c9a210430183c51cd20e442f781b317e1016e04381bd1c6e39043ed84190c8e103c20a864d0f323b344208603078a39a438783910bde371c02d8b0b1fca39844408dc90eea357407082fe80b7021c4208e6900620154726805b116d06f60438e41037a1b6c766879980a6126a36dc087038a210488c81ab1cd238ec38786db06fe1e6472694ed00b6010c00981810bca22de42195871cc91e660e281c300aa0f7c0a746db8c8e1934a13818300fe17fa0dec0870fb6101c323840f0c7e10543268e33037a078c7668e3b1082210c1bd8e650bba17241ad8d9f1cda174c4418da083c7015c24d41bd810e38cc726805b037a210c766849b002620f47248e41038a103c20a83bd1cd206241c2870f0bca36720dec05b010e38cc02084811c82084c3ed86e71cca1b84a928935127626cc0b188411cd21c3c3f795a112fe)) (q (ReplayFast.packedGroup 6 0x2ff276aced51c1d546ea8d82fea9271e3ca4956cd84ba431ab65ce6710ae397a42fc7531c1d0a3e147885ead9312442a4504b8d0e412a76ecedd1a660c746f556c782c2057468956c18b6a507e250941ead7f51ac97a56bd9666221c5c656bb850a5952b5cc21d04360bdab5bc52724015ac6218831d0e9e25f4b54d4f110bd5a8eb158392ad3f0dccb368232ad371bcc3b25699867a20244028eaaaa832154aa056978f261e5c36856938b6a19bc25085d8ad231c7caa854478cde511ab47c5291df15a364438d1aad1716f43295689817a1d4432e862ead0f0b5c0ad968384720eeab07c59d139d2d7e2c185810a4e583a5aecb5d16be00ba7b7c80b1edd5606b36958106e53f963fe8fe4acff03643b78fb69993117c664566d86e61bdc1bb565d88620a7cb0bd4f110c93c1678296171ac55936ace8e10ac8b1ff4432865f101635da1ffc8d707fd5906059940eac6302f43a9829cac4b39e4205965eac3309ecace561786220c1c69946658cca02ec31755a1ab42218a1c5c45311fe0e2a4a5c5a11295583613d8298abd31cdc42755e1a9ae004ca7455db8cde157aad0c62910e956762188e5529e23a9aac4c44b08a63732abbc45b1f3d55d613492a8aae311442298d1aa00f169480355698dde1ba43f0555fa16e429413490beaabb192c31e85daa5c314fc970462f8b220c4c22987750c5d556ea6b8013296554de18f83231bd5546ead78586aa2f529c928961921a1529ea53825f04d648daa80c995131553de1578372a9c305e4a7054ed863e0c346b154d98576077aa5dd5e308ed52c6045943886cb4364958825124b50aae21d83650555529e85382532169523e38f879aa90b0c341918d7ea8fb0304058547984aa42e2a36c80b2889519e396884ca8bf16843f345fb8b76209c40285fa9e4f1d6479386d0a8bb18f4751545781160f4486f545589ae43e2a24c33d0775469e86c806f234d51062c88546a8730c3411d90b4a86b064484742ab8556107aa16d0d721b2215c86947078e0e0af20a3c43b028e03140eb542793964edc70a5421a826392c1378e5aa82f18dc31d8586a827391c7cc82731f5150462908586a33f3e647b6825b1c8d45fe8cf917f0706465a9f7c4c120ef1a1c2be5035a06a431a839d06f20e609a483b53e59fbe40ec1348f66a02340448ac517780de45dc04b4abf8d1620ac55f85ce82b3056436853e190ae43929ebc6e52b714f4e21d81c3027a0dcc15782a328594ef62c68dd0a7374af48638267248d4d260388184873324541cc528988b611e2927d6271a4250028e7c2fb05ea1c7c8c8c0732aa144a62e2932ea08b19ec7454e9f8f163a7a768c6711da12056b1390449027204c40a897f27ad413e06586731185412e927860082d734840b5944b00fa1812822c16b2cba160281ad0b304a6445280cc33d1f824f8c4299018a063223c5c5502d87ae0f3c5f9483990722202814c0d904720be27dec8fb0b1a3ef280cc33d27c6117442a8eaaa02b202c0a28378a023039487350078e6e14627fbc2871e4d3fc68d6965d25793f9611083749fc335dc11d8dbe9fa310341624f9f8f163e7a7e6c80f109135764028e78899305ec2648604825f163424985448257102c2098d5c800704bc001812a951f0ca413f84610f1a2a3c77e872313b13f2620583729f8b0f04b53958c9f8310ec115880906e93ef624989290a893ede343949287170e2c16c4fb380de025a7d7c74f04f60a6a7b0cf611afd3c560658f14836302140d84fa7845620241bc4fa3865e1f9a7cfc68b0b9d3e6e0dd8f97a39e06d27c9c5b52a09270e07089c29f17071419f93e09d9b0b5c1fe839c87370e6c4048ecc845308a40a08378923324644eb4f83845252ca7bfd4d70026534a7bdc7ef1dd13ddea088754826f04dc0a3802e9ee719bc76f4f6f887a53627b5c445088e33027b0c0db1a313c4618883251afd3b5675d8d471daa3c427afcc1902d22f127abc413080a0dd27a9c6bd0d76104c202828506ee0dd40298f4d826600ba7a5cbf31b8a057c67045fb868217ea774cee9287d3d261ba837700a608ca7a3cac3158e1b425c5cb8717161b427a2c74f1a8d3cee1a0880528693cc63fe880b10c212bc32f8c8c9e5b20b4a334f278a4e16fa791cd191d76341278dc809108d3c5633981de9e2338243158d4c9dfb0bdc77e82fa8ca318fc32896b70ac93be69d58ef903b93c369f69575083d3c26223844319c13c16188831b1a493c0602792349dfb01e4aa84ef9809a034277ac1dd27560134a694ef18912122c2884eed85061b423fac7f50da13b96039944a9dbf12842af4edd864a0c6c6aa4ed986ca107a76ac65f27c93b460a581de9d4f1d4c7534ecd909e212439a839a9d9310fc06582c29d8b013ca474e49887a392275fc74d0b224ef475dc74d2c193ade0a285de9d6738cc11980490a353abe25085de9d571b444148241077920ce16082c504fe0cd2414c82910661b42753c0bd053d1e063c087870da13a8e21e93aa9d3f16943f447898d0e160a3c1c7830f121b42096c03f0259292e27c8a4a9d37143c4b6441589de1052749c4ed29753a2e22996409aeb14846ba40a58dfe02921cfce37073d3a1e030951a9d0716f4b364e7b8b6a365273cc43d2c2d148e37585229ceb01ac7a646a780821a9a13ec21504f9147e242851e9c47) (q (ReplayFast.packedGroup 6 0x1da419b93209f933b74699874f18e63d3c6c78f61866e3cc61118ce698e731cc10181f7186d31ce63981eb19dd32669e78e1487b70464a5b435f823209e66f581f71a31046613c81192bbe0d7c1ed958910e24ebc1f6888311560b7c3ba83130b22198c3a6862f06ce1f1c07383f3278d21c61f686a287b7220c1f083db11561a8ca42877508a64ebc16f85910e9a0d9c4d6842d0cfe334216fcd0503e2304213cc11906be10dc23c84570882102c23e83012bbe0b7c13c8871275e3cc464c8d5b1dab04f4a7b96429933220c3ba823b1932334476a8d049e63220c6c38d5f1b763b56b2186630e9a02cc3174871910605cca67877504763f244388c9981b6596c463d3c905b521c63ba8883186e10cc3338c991e620ddc09088c71f9a21c2463c9dd13c2231c48181d101ce0b6a64cc7751396274c9db88ff114e21c416d880f01ea1f24393884c8717202c8e04279abbe11f4180843708f2110422b82df110610b41c593af1c76326419d83cb04f235dc6b8865f0ffe1d34af3934b02420adc0eb4c999106357cb738dba871705cca6783cb04f308ec13c42df910622ac35186350eea08ec9d7827907a22f1460882dd8cfe585213cc88305be589c95e411982320fb423e830102320d7c4418279195a07ac22a867f189210e471d84791a9a1164692877501b63a2c4ee89e12776240c73282dd1a560fcc7a783671da909e608c835f1932530c13c84592cbe11e466884391ec109e63a78431110611f41809559087238ec23c840b2b8a0e2c6ad813d2c8658941b980b32c8a088413c55c59b0e357c6df8f4f2d1236eaaacc431110605cc1c594cf98ce07ac67054c399320d7c3a7888308fa0c041a4833108b211e421c82232ab257dc1e58c669933046422b95bb2cbe10e464c8fc999a23d860f58c5a99330464add84390806115c1af888308fa0c0411195f7186e19fc441874f2df60a7408080e71932388cb7a95c4993327744f093bb114e52043e587fd0e4e213a13cd4f1053905ce66081eb18a504661af86a30872533c218888319320c741e383e30c6a0e2c4558459023205cc1f48be682e707c41f48cd08233533c3a78883063a113c21886a303860d2419d82232dfa05cc5e281c127ba09e420f8e2118323d843398957128a04649d54f618ed2304494d80bd29fa45d2710c169298505ce19d81c303e2595c0b98d131a1a19c490089452d1d326644184310d4610e423c847d08ae11641808635071622ae66081f117b518d667081f117e50e2e3ba874f04f60e2c47989a92bea04043e3435f86be10dcaef94cb2b7632647b093af0c6a369c1f3813d2c86597c23e82af1f9118d670786631c76386c68c867f038235fc6e5823b085a0f2c19d87ff07da3554710816b25764664b1580e329ae00540eb913f297e048495983610a66170c4558634ac5705ec03781b89aab0cec1e5867f08a6205c0b4960b2c56079a1afcd552996326421c95bb1b9634641af8da711930f9c09e96432cbe102cac0435f8382113c71d8e1b0862088c3ff83cb06760d7c483855d04f635046bf434d837e23241a681d09e2b10fc78a574184a6441ab69d54d19b253f446095c72da555669a58cd924d10a36214828d06ae0d2caac571188ae5c420ecc0c703b1020e2668082ae7f109c431573d80a2534ab9dc5bb0ca55ce641385bb0bfd5cde86884e121995cd641388310eb15cce3389200a9231c84a4857318b42157ab97c44d08aa3732b96c27b0852226a764c75f1d915cae3ff8d0cae5310b443256d98d0e5b643c44faf887e10b475d8e651bae377c09f8f1486a323d444d835105353d163a7843127763d1431688629e8b09ec21888f511360d2c7d7485f90be1d347a2485f90be3552b93c6f30ec55c96013802101c55a0e1fe83392d060b5aaecc44b2bb15c26b84835c8ff31fe42de8346ae4733bc1928d18ae430cec1af571f8f1e1f8a0e7c637039d52e622794b907395c76b8e8103021241b2b8ed16d01f64432b8dc025002e033ab8cc025019d05ce3ff865f024a579a0b7c173000e05bab8bc7eb0aea1f8ab7cd6f9095d5c562168ebaae2720d44264f119e220c4c6f5571187c611dab87c045019d5c363a6862eacaf0584a61560f86860efa490d657124155fe2db883aa823148417394112c1e160a41cc45f1071270638b86d0869b0d541a6957f0531208602689c11041232621488c8ae1711142298decae13242c4905589ab12357c2278d80ae0f358c4478d7e91932314464855d11f20ff41a58298a987113c40b94c31c295c1611f82f4ae0709fc9ea9701857e013cb7fc6ed046922f61a2880311795bd6468880f27765bd4a4056fda09233647b356fb91e623e49db89d31c465204b7cc80f2de90b7e4418775269d0b6e16f83f905b53f1641a817d1f894636133918cadef507c324947aadeb1ff442456f39a42589c44056f184d64d12008c05700215bbe19594a8addb5bb46c383d31b5d5bb61e583cf1b1d5bae00b801f01295ba640386d0adcf1644b2456e585860afcb71c04f27495b862828600adbf009c00c80ceadbb123c24485d8adb7013c0268372adb3161c26085b0853f109414f47418e82161ab6bc01d00260342b6ac04512d95b4e33785670c921782b68c43d2d9d5a7eb4f804906e55b3e09e95812c85572e2a295cb0c5540b68168daf07a2) (ReplayFast.packedGroup 6 0x3b4621e8ed0a843508413682711f9d5346b6f82bc826f04dc9d554cf843a0afa927c31f249d530e379876aa9831d1c018433f8b7a0cfaa15c20b040a50ac5d254858dd21bb41ba54838dd65612832d0652192040c86f487190e2520c080810b20c55206339855ea70b12ac00c86d0a03f1af480f433f867e4e12a39c0150026038aa15c617175126e64dc857ca7d71bc41dc4f4d808e3d3404c53d980ea49060248096a1c302f405c8c309db301247d9436986d23b62856d0ad24824384129826b2abd4906856827304ba557a870d0a904be48e2856d0ad21c2093c133955ea1c34adc12890e0a15b498c920825b21594f4e03b807928914f3e2da92010ad6180268fc31f1a3d4f261868ad69a3f0c3418b8d1ea09f1d7c2d0904ea6430c7c1868cb6a49f0c5c651521399ea33a28e0ca870c5629a2808ccf519453f86225960a9ed31a34a5b431586160c5464e4f3b8c92161a6abc08d2871247e3a98431123d007e00f801302ad339e33e816903cd2afe40196e8921b11242238d1a90bf10042e943db86060f6a3d3c8831d150f6e13d82d8874f0f2c19d890c873738cc66c94fd076d0a26a1181ba84f30f8c23e4159a7f2218a08cc289054e52dc1f5828907b60a9ca5b813d2c8641cc21e8119105609e420596cf1cf259b41b9880504320aec0ac4279854e0464a0e833505120f6c21e94b727b218dc09e8f4f20e609e4a9b81c310a24fb42e785d31e761e4455f839b1f4e0a942d8876910be165c987428982320a2422f8461105609141ed828908020a9ca5b81db1ebe0464230833508be1034a9b83a7275e355cb7286358dde59d43b143a7854e3d7ca5b81190512118419a845f080254dc1ed91c106fa088c6739011246d0a261d382a70f4e5bb41ed8289087e52dc0ed8f5f023254dca0e868b249e174c31a883f1aaf355c95893230ffe3f826abc2792a6e223c8088ddf0ffe4ab21d3c2a71aae0462144c2a702320cdc1448421296e3d7c8e0822319ce59f415383a72a6e0464a0e868b249e4044b8385cf1ed209ec225876f2bdd339e15383372a6e0f6c92d8ce7045e076442f51c19a6607dc6564f5f9b1e22ae0fb8cd08e8705e411f83c085130a9c1ed94b706fa046442881c3066e54dca0e868b0b9e174c3c8882f249e0a24b7686351082545c0d793ab03ae19cc3a180d1083e00943144289802a005c14494d08c6b0a9ca9b92a120224bd2153c3db023210e422d8cff054d0df6a7e95c703ad0b7e37386ef108d0a9e08c845b07b610e423d811908b650743d3885107b610e434585d328e60cc48e093af054e0fb408c924f05fa0df47a586351156532c16f823b0e9a484a153c1c328560a9c0eb94c1083d3d2e7af8f4aa51310b41b34e7b8ce239ea901c67103b9470608c83db231b10e49444e27ae4a389c36848c1918208dc379855ea0e72a6c0fb8b369ebf5b1c7af5011874e08ecb834ff18ce2176a7e6c27b2b313ebe062813b03ad3d8680891ac87b70f6c6394871a90641a407f90ce87b70f6c08c845b086e21c423c4f318ffe049c8464f23811a5cda788d6eb26913b7602480949dab009400f80e28feb4fac3fa86529c4f191c01480e29c4341cc139918c9c3b46148d5826b20e538468cc918504a646aa6abd41d066926b66c986f72a611fde10f802b004206041e243db87b631ca3d3d67d023118a63fb834687b70464438847d05b7507419841b1812a545a08cc119036237b413bc1f71a3506c608c8e2707b6355caef8d81062618a468d80db2bbe360421c95bb1b9a08ecac489ad275e38443a6866307da34bc9cb840b1daa36a41e58ff1047610b419d97290796272c4e888ff122223bc48582db07260d843d3815b024206c413b4d5787b604647138d57063a1d3c3148e3b1c3a197c4d68e2104f635046c049ad87da26b2710d64d2c8259724d6ce3b1c3a1ff43ff96251b5118a608c8c2103e2346a1edc119193607ac68d42dd88561984ae842b7837e070461b4119856e0f1c08c946b296e31cc16e81f70892109c68c972308de24ac49693b727763c8c9d78f4f0ce632b4668874f1cca218ca408d0d0c521ff41f2813f2be64f0c67088171a250b7608c82b728d654dc63994b705ba37ac1f594b718e64ebc6eb83e51b5e33bc33194251bbe10fc1e38d8f085a3ebc19d87ff1d7e272c71095e70e524edc6f28121054a388c9d5880f06bf18e4a8542dd9bd63b74699874f066e4c843b48f4f1e62363a15bc35f023251ac7b08c7303864ebc16e82b703ee11242138325152e2a6c79189d7126211bc1e983cf19a2406467042b786be04647b08c73275e375c3a6859119de19fc22a8b33166e51ac16e843f07b654dc4d6876f1e220adcb5f93212dda04f4b21814702560aec1b942b7a84a377c5998b37275e3f34b76813d2c86051c7d382b70966480c2e3936c9f9b10fc9a582b703ae456409d813101ce270c8d64f1198e64ebc6eb874d284a377c13f843f038611747888fbf26424f8c20f8d8f068a1ffc9918fc98dde2032788c45d18e64ebc6eb8cef1e22363c2168faf1d7e272c39393b71c46203c4264f11867a4f4a16ec2dd03ee109c1928d052dce330216ecd6319de375c788970b0eea0b727b0c3db06be0464a358c731dba3f240fb8cad0e9e3f34656874f1e9e3d8466841d98ce604ec0ec4fc99dba34cc3a78fc91f9b)))) (q (q (ReplayFast.packedGroup 6 0x1a46375883d2d1e1bac41e85df0e660cc422c86e70dda1cd435e86bb10822f3415386910cde57242ec804d0c8216e42da89c32822164a348c5b11b42088c348929a9b43352469f858f011a44225e6c6eb107a177c37387330dda1cd4420809d0352011c6978bcd12da11e4ad385b12dea100c88e83bb0796368496a8dca85b71ccc41e88410e6a1bb437386eb006a11f419884591b2e0234b7d85df2d1e369c16d809d008e34bc5e6896d25aa569c2d896f51b42447216dcda72236221416d8daaadf7210439a8733006a365c23e83311b3e5bec30d8be8adf711646978c5d03d6334ab73c7350e6600d46cb86171b4d569eb0593a88d231a4400452d58d2a4a6a88ed32b26964cf48aa86910a72383a6d0d707049e0d5c96a86911b4d2f3e0dc83b10b27164c85790e3049e43022c9c59304ce096c9214593a4ca094495c40358dd61b9c3768735108220f42c98035213e0274420847d107a210437687350dce1bac2c98035213e1c543998bcf0d725b9cb7a888d1b420c9cb6e81189b4339a4b7e48df8086093cb7d92e711be17145d2d43d093d164e38a88410d721adc3998bcf107a1b4c39a86ed0dce1bac5d2874f223a52ec7348327086e14ac153940b111a164c6d093992b4e11e2b7dc227049e0d5c97356c7ab4a4b441279338ab4f148421b840d08b6115c162879b107603244d2868728573ecc2c3540b8e6a0a929dfc6eb0dda210493a932f049e099c96396e721ed4476b6e82a50e9e0a9c2958617223a2f348fbc1f919512f3633785df1c76050cae4960b012d2e96295809d174a2f3488ec74f06460234a1683311b6643dc85990e72242442e02185c506ae569a6d9c8570f4243946d990b0979b02743a78bcd064647dc045942d10ae1e8487290b1066236ce88e824f05ce43125d2c09d0e9e14aca5d8db3221639a415391f70a422e942b386730cde50aa5d2c0cb040a2e928fbc08b2815442e4468df79cd20a9a6d9c327013a39a4b638da1a77e13bc601d27504ce4cba5e7c6eb0dce1ccc37687350d6e1b4c420883d0e2a36843a6874f23ee02745e78c0329760c9c8854c038e9e1d34601808b2816220c42b8df721ca20bc1e88db2a81743dc85990e72242010c2e2849707aa502a885c09d0b2e023488593bfa1ee42cc87384d5049e4414b5390c6a217215c3d0911d21e6442c26a857122012f3e69b8bcf0c2a5b7c6a28883105a352a8fbc74f0e9a47dc2d882a7111a16649ccc00926c24e649df80430b8a569ea05849ea77f00249cc8357268147deb4796b9272e0e8c31c86370c7618f433691f724431a849cb83311b8610dc0dd81b92c12045c20695a7058947de1938c4303d6329a6d0c6eb0dce1ccc37687350d6e210441e87150e4e00d484f92212df616242d88683272e0c0434e863b0caa19b46e184592c1210846d08883277e1f2a6d0c6830d3a19b4ae7883d10821bb439a86e70dd600d484f96b90e66368464891ff26d24b0c2e4896d008e47da8ffc5c50b8e5c1c8ff970b808e25b2b83d347049e4b7a961d32b049e4b0a6e1d3970d060cc421b9609081a116c162879b2ab626942c34da18d06573c9cb927124ca4a5c2e28c91066210dcb0495eb08b6370c1e58da09923507464881eb1a215bee41e88410dda1cd437386eb0e66488435096fb10821bb4373883d0e6a1bac01a96e5213d5bf6b7d807328c15beeb5f96f5a6964a6c12792e2a44300d404e909e806b00d494d927124ca4a5c44684ef006e069c051403584ce094401a932b268e4d2c95c84ef111a0ec405181952441427e88d911721de42bc871888d0086093c86083b1213e065c05184d521fa5ba6ad989ce8147171405156e78e2a01ccaa8883525221bac3738735048622fcb6a94172b915b961d896a1ad4225b2b6ec66b272e0cc4b4796b92bae1a7422c96dd0c8634bc2b3960b10424ea40dd54bb886e52eab4bc4572d2d5b7eb6f81a709de4cbab6fd0f721ce13540cb91050492428ab6ed64b2bd620eab63c88d054d5afe4468118ad7710d4aaf8478ad73557cb2f568f8cd25a3ab4bd5d710755a3e2ec96898c821a72ad2d28109aa49d2a6cc66927851dde1f695e8802b0054009809305110ed61da876310aa1ddaa2ec5a301ad04ae1a09697025550061e4846e9fef1184a00492784f6249c7454e2188aa079a3c4c7890b0138767108e1c89b3136427884e525ed0aae0e182ab0c7a53626cac6711b29339e2268ce68f27037cb5d44198f263fda203c41900621d1c20382c283cb07040f247c5861e1f125f7d6b917dd38ae2148e2a86d3070c1b5945d06d1551e40596dd029a551cad285de93731a1c4dc565788622182ac6c17d2b1940561f59014867f184430b8b6c826704cc19f564da19e09449535479a8f24acc12b90daa8f309b4a3c5645a1964a8c12d92e8ac831bd425956278c8a193c2c156258d0e180279dc6411e75585603f84ceac17007400980ccabef1c9436855f380a212aa3c4c789099d57be1d885feaa5309ac12892d289b34bec26c93049e4f0294a948e8685071b441418f26a9b310ec1b594d8aba3434486584d72199571635a84ceab13192431d85dcaabf102c2008374aab3009400b80d0aa6f093413190bca99f0864a674f8388760afc7c182c2aa6358b47a78f68a843097c7b65413a842504aa7bc6450c9e15f2a54c4352951) (q (ReplayFast.packedGroup 6 0x4d2c9a0933921b6439c4d28d9b0cde159a1cac733044a007c6c888410e6a1b9c3758d9f11e20e542e293be872b367c1ca8d9691e31ccc39a82251b2e007c6c88361072b0f3c6c488350c1a36921b0c7330e6a08946cb801f1b221bac3738841107a42ec9968df71b35089641e88410e6a1bb439986e70dd6007c369880f085a2f346e983d3044a37ec3ff932d24ce4d442e388871c0e3804417882d1b72110c19d8361120e244447883950bda094499b92911a5908961e9842d101e17042ef812127c24cb49339351044a2244443849d1c0e380449d882f286636e4313833b02c20d846c288f0a7c317041e996b92976215c93482252a4a24eca1993e10c3e083431153e18bbe4f843098c0b027e081c63f54bb87a64d2c44893e1ad1e380a5e6c83d10821cd437687330dce1bac00f8bcd0bbe52ecb5096b927c25a5cae453e190821bb437386eb0e6a5ae442b93e1107a1ccc00f83cb06ae36c441a9410ad734efc1ab927510ae49c2b50d5db2d2f0f2c6d888351bce1844b478deaabb747fc85d932d1bb21354277866f2bb64cdc87289a50acd52ee41e88410e661b9c37583d3297642ec99693511bee13542778887266e4394709882d252152ee41e88410e6a1bac1e985df26564cbc26a84ef267252ec873532b90821b9c39a86eb10ae4cacae4c4d509de4cd487194bb80ea56429f0c4d509de4f82a08c6eb0dce1bb493a95a5253613bc94892d49bef13542779410979b37dc399801f179a42e46f054578c1a379a85cc6171cd237aa5e6c83d10821ccc37386eb003e1cd437690b91bee0f4c26a84ef28224f849a5933521c6221c948882d1799504641e88410e66007c9a8933721ca2244948882d1cd251aa9f0c85721ce49a499c835b00ea56448f850b9a17237841e990dda77e4cb26fbc83d10821bb439986e70dd6007c6fb8de11c160f4c85d90dd277f4cbc42b932aa1bb20f442086e70dd642ec39984e709aa13bc86d934b266a438c4439291105a428286dc8570a7e439c9a09339134a456285dd347265a139c26a84ef0a7e4cfc99b90e5134a455a6fbc7ff1bee42e42498dd9110e42843068c02a1731ffc996860d07a60f2c6f388351b61428670984931c3d370e20084030492273c1dd4dbda7c213bcad7925d04a24aca696d0db0b8a4392693c6690bb1304e1d896a103711ade96884d5258d1a4686584d521990b6e86d84d521b90a9e85d84d5217100d629f82971a4d007ea058715107a210435c86b70e6a1bb439986e70dd600d400f82db0d220274696861718260a9a696c2db281620f442087350dda1ccc3758035003e1a446968dc3092602746de93969b870274939932d049e5b949624dbd9a5a20f442086ed0e2a1ae435b87350e661b9c3758035003e0b6c348940b013a5ae46cd86170c1a0a9c7068dc3106a35246de82230796499a6fbd29f26a24dcc306824f0926135470692e72b664e32696c83d10821bb438a86b90d6e1cd439986e70dd600d400f82db0d220274b5c940b10ae1ffc6fb8d9b0ea6124c2c68d2d26c252ec6e185b09bef007c42b884105b617149df847c98275b746e193968d2317dc2e2869118264284a088da11bed504694f826726a1428696a90e5049e43141d890a1032e06e46054da18c1622147004c138c2e37da348c5f70b8a0a9430d849309aa13bc6099101049206e22fbc5f710ae43cc939826726590b6e00f80350dd61b9c39986ed0e6a1adc35c8841107a1c5434882da980720b470645f7980643da16dc5f71b4238ecb4782a705b6081463f4e019c0e20b470042db9b425a3c15381b904920ec49f08dab25aa16d42ec866f0b620b6c85e824f21bd4f8627784e3264e099c9354dab9b564b541279369a7c2439a96ad0b310ae42c26d5cdab10ae4e6c87b89cf09aa44126d5d0f3218a13544e791009b4336846d593692822306c30892d4a8235b7c42b90b121ca093c0cb90c5076242829b4cc0b1c02184c96ad68f054d48864178db89b57022c0468c0a9b4320d441685b50bb219a433782a70b620b6c6d08c0b28ae36e26d0c61d18460234442910c8bef37ec04685f7182e1854b6f8e1710ae20d487283d11b8117de2fb8dab054d17de9cb96bb03724b5421b83271cd211e46d083a308221a042fb863b0cda4882348c01f006a1bac37387330dda1cd435b86b9108220f438a8691013a0a9c9cb8dc32d1e4b56b6e911ca40710e490151ff8c9218ec2ec511d9a9e1d4c7054691806a1a4439a809d08b234bc01a87331b9707e4647c20518711a4639988411b56372c23e84370661007e01a86e70e661bb439a86b70d72210438a847d003e10dc3488dcb1b860a9c6478daa9b87027419384371cd25824350845b2d2e18ec3368dc29b971cd404e86eb0d72210441e87150bbe050c0d489af1b4258442da86370bb136ae0fc8d0e991f1a4441e88410e6a1bb437386eb191e4a5c8ff93689b4311e4af5845b1075323e41e88410dda1a4439a809d2d721ffcb734bcd9b561ffc70f469190821bb4373847d003e0c9c21b85932bd6348200fc01f107a210437696ba85b716542c78df4803f20f442087350dda1ccc37386eb006a11f416d869108fa0cc422c9651179a0274647801f2b21323e0da83b1179e1ffc6474bcfae0e4a5a5e6cbcf02a62f341ea8c0b175e305c0468f30979b4cac8f7841521c5) (ReplayFast.packedGroup 6 0x4af40a68943282a125ca9286a70a6e010c8f8934b0f3249a20a6d291115a4ce20a5c14b0d26187a0a5c6e112ce505424b95250a6e14e4021934b22b2016c93441158e225282051c841022a4d04051810322b1028e42081152682044c41e932f008a052c9a5935100b649a4021824d257a0ec491186930326028a0a5c841022a4d04089883d26a24cbc37083610f7614dc24b8939127626544d9814d0eaa1abc400834902965bfc934414b907a21041b09351265e1b840898115268214dc24b8939132a1eec0a687550d5624d4a448715049a4af41d89191244620d473a814a829b0a2c14995b524d104560898841107a4d4499786e1003e1c5428787390fb21f4c9a5934f028204548ac41418a7e00f455c8976822b01144d28fb3267246b449b89a71c81044e420932f003e1c5426884ef09ce13548739341267215cc8d694af25ea2694074915881bb4d8426a93788077062c04e401fa816050437586e70dda1cd4420883d0e2a037400f839509de135484f8dab25aa20d4130824f285a00ec9cd91050102554201dc8571b6605ac862401f81ba050437586e70dda1cd43698841107a1c5400f81130e9e04549b992752d7209841279301258e090cb6a88bf076246448db916126e248ac41a806300764a44113935b11b217b43849489097d04560a081130e9e1d3400f80dd28161bac37687350da6210441e871509ce13549cc8115106a4644b6388df248e09244d285730ae2053489d9195241a01a494e803d07060b54385849f11c608f208ac4d50da64a44a08910b2719044e00f940b0dd61b9c37688410e2a4db4b7a84d500e655449c388352521007e06e8141003e1bac37386ed108220f438a8883111e044c08a927125860ec40399551245220d44178de9252217b49ab411590ae1e843dc927325fe4dbc12788bf2589044e0a0888f1106223406e940b0dda20f426a81130e9a215c3d087b9022a49f49849389049e22fc9674115803e1ccc948882d28d639a46ed4113a816135437386ed108220f4089938303da2f3a089d40b09aa05044478883111a037400f86eb0dce1ccc3768735108220f42e2811324f609841278357260e4b344b6809d066e011c11485df1b15044e00f86eb0e6620f4948882d0be651ac6938de281bb502c0a086eb0dce1bb439a8841107a4374277820701ba223c11240dda81620f442086e70dd6437426a84e70902050437687350da60d849a0933924d24d2c9a8857304924a444d2821100861d343a4874f10b621648d692230ae220d48ac849f00c602849a795af126a224c95e95930a3e045408982d501ba09f40f24225907a210439a86ed0dce1bac0a0940b21ba13bc10384d509ce007c4468883044a00c49a393351fa64cf42e29291105a17cc2fc856b1bc652746f6422590ae1e8499f934d0ae24cda103d369213d07fe021822683db56cc948414da4ea171494f414ba5224ce20a0c735054a0504103883d10821bb439986eb003e05340a583d703da17a430881ff182e5a3c60f41ff907a1b9c37588410dda1ccc00f81ff040e05340a0839502960f5c1e781ed0bd218441bc90150352370470d8225105e0cf470f8fc1110e44749b645e99c2e405460d41ed8c1a306cb3d8c9503da34520a5d4570295053641e88410dda1ccc375801f0e6a1b9c103814103fe0e547ab83790d7a1aec41a814d0296185c30d8deb17fe1a040d4869d0d4218e431d860100ea15cc4d280b11e9905361e7814d2cf631a40f68ce2872b17dc938826721dd07fe0a088410dda20f410383790e6a1b9c37581ff09aa13bc2e283952202445c8588dab049e20d4ad790c4872b56440398075259e093c93e4225908220f4376955f0e6a1ae438a866b2c96575c6099449107507fe26a84ef0dda1ccc00f82070282052c1e781ff1b8240540a641ff907a210439a86ed0e66007c103814102960f5c1bc8835105e0cf41ba8dc303fe221c70f9015184507fe37586ed2d8e5c2c882414d87ae2fd20a5cde1202a2ffc1e88db1106a18546f34141840e20f442087350dda1ccc37386eb003e43740a5814109aa13bc0ff8de1202a0534aed822510ae438c945933483ff437424990b91bb1052e41e88410dce1bac39a86ed0e66007c86e8207101e374c0a58dfb06c236844438e031c02381c910860f181659ec63f844306c2221c70386850b66197c2138379024217149a381ff0c6237d20ffc1bf0ea614c429f8d3f03a23f0446283391222253c2f48396828320f442086eb028207fc1b0d12926a107fe41e88410dce1bb439986eb028218340a5820706f2221c995932d217637dc60190a08283081c41e88410dda0de439a87330dd61b9c0a581ff02820d84995932d217637dc7054361a65e13542779339135e439a0ffc1ff182e185470b882d1c3e221c99796df008e08920ffc60d0c36306c41a882d1b7a308c6968887008e0894997414b8dd6081c0a6883d10821bb41bc814b202a1cd43998361265a07fc26a84ef266e4a2c87243618dd6081c0a6883d10821bb41bc814b202a1b9c39a8733277e0d8499581fe86c308940ffcc0b03fe31fa112c4d509de4ce494590e6840f20f439986eb003e08946c88395040e23c41b042078bbe0f5c5f4813f18ba081cb478da691e320f4375839523fe177c3998735044a365c42086e7277e4cac27384d509de))) (q (ReplayFast.packedGroup 6 0xdac456c25b1f9d1cd639e879f0ea91ac635b8f9c810f238c46f84d11cb6393c008931f010e1b5c4058e66810f237c72d88ad010e1ac44718e4f04321be44628e4309a24c7c2e080110692237c72d8735132e26cc12e88011c960db473340878432238c72786f9118a390c10985cf0e3a398c322848b0c7a2154327841d292239ac37e84d100ae237c72d84f31cae021c39a8e5f132a1cf44b787ef1cce364c4bbc25d1c951cd62e7871d1cc602bc2958e3305161be446f8e5b08361024043805f0586397c39a93b0920f390c12c8e4691c713b447148f1ad9639ba471c8df09a213bc9ec8e5a91bf086437687ec86af40cc7f590371df61fbc1ab48d9806e4fa2462c85510a6122cafb44b78bd612da3a5c74b000a5552461c053272922de26b943e915b13cc72b48938db213c4aa2488b8df23ea44458e952532042480b488b81f63ea242cc85720751fd633f888a8fdb2154429848b13811ee602782af29a51ade3ee86b68f3309747c247498a7e522a35bc8550d6d17de38e85cf0bed1cd642a879d0f3e397c35bc2b12d351abe2b88e628c6318c472784e31fc518c626a84ef1ca5188e2708fc68bf358b463945f78ae23f9a2f9c8310bfd17a627084ed1fc5174e7be806d2001173e42a88530432122437c86d08b7f1b742e28537092d15a638187051ef1148e36c86d71fe9147e0399240897f1bd4a6c449b87d25bba1cfc43903ad0e562e286e110010d862f5870d103d0d5e1ac8ee8850f0daca7e427d939e15ac9004229886e0cb423d422788b6174a0b7c5ed02dd089601f86e3044d08461b696e283db4a142f686ad0c4620044d88966829b01c402395aa81bb05341ab91048087134400f883d0e2a1ce4021801b0026006406e805500960844b7494612aa207b441487d90fa60a1c17185bf2b1221f2108c03b00860374025884100ae07920f6c1ed09c613d49bc41eda21a136c88241e5a736096c11240dd8086006400d801f0e2a134439c803b03ca08a402480dd25225ba441385f90f022d7c36881ed0fb61064a3941ed83da139c1b041eda626098400440dd81ba4de4273935a83cb010c00f871509a21ce401d87df03da01240f296e92b4a098413e41e5808607b4022801f0e2a134439c87df0fb201241608019003600ec10881e52b4909f698584d52601084600f87150e721f4c3ef87d9007621049488573104e0be42b586d10b7e103420284771a3e4ac4127925a83db007c38a84d10e721f7c01d814d04f9010e00f871509a21ce4021821104521f7c41e803b03da09f613e83572dd213bc1b0d2c704aa4c021abc4ef26b509f600f87150e721f7c01d910521b20954b7490c6845308a487b84e7221908a627a84ef26c10846268801f0e2a20f401d804303da084427a8229003e12ac38a873900761684136931284531c5401d852326f2409c1cf825b25ad084600f9585095619bc38a803b1cde44141cf90c70422148c7d588c30146089612790b28423007c25590d90422154cab5971c8423436400f87150e7208442bd87d320f603dc8864211a1b21f9c94c857320da03a483d41ed89a21ce43ce814d0912561425585c10a56136c2719121221a46fc24d85230fa641b488d90d9223e0a5436e873d0eaa265c4d9826121660864b7f8233069210ec40082c30fda3bb20a6c4d509c643da021c01f0e2a00ec021814d01ba537426a8fff1ffa4c04130825524ea4dac96340dd896a136c06e41e5849e1ada0a6c043003e1c540a689af09a24d6c27380dd29ba4ea4985806f01e646ea0a6c043003e1c542688739107a26bc9ad938d22ca1b8427385c5007a0374a6e87d90fa64c2c9c3938b12ee14fc5d28998808713440a681e5003e12acac287150e7200ec4d7896d013a4b4402195b5049e07b2021c03b0cde1c543af824f04aa07b498596ff0a46010a0f2c4d1029a079401d4207849e4ac20f6cf671eca260494041e5935e25b4968824f04aa4a04051930a829b134401d81e5237e136c8139025029a002445b80a325ae0954989414da37e05320f2c4d1003e12acac280850e2a1ce4420883d09b615a44b6918f013a3ecc01081e529ba260c3e9854d1ce20be40f68145046a11f41608d1f234e039c8a641ed8cde528c9e186410c9616dc3fa82e3082610341dd85cf107507968b680e723790536127896d25ad010e2b28649181900ee00f88410e2a3f7c7ee8043007613440a681e521ce260499c84db268253748df92f522b23ecc07491ac83cb13d4271934126724a640f6414d80a2012c87384e303da4ce201dc8411fbe010c7ee814d21ce260499c801f107a4d4428681e5009625b495e8711040e488c01d9284840f010c420814d0ad2439a0a6c04310821c540a6915901fa03ec9a0852325e905364208043237e05320f6c08522b23d8407e8573268107962e085c92b0a01548f8414d820e4d02051c2af1c65010e420804321ce028c08292f4829706542f686228147210402190e701464d0407880fd235a456412192bd04a249a4089c2af1e01028e00f87150fbe1ce4420932f107a4d4402190e71cc224eca1989352912044c1b085032672028c08a8623257a06541d892228147439c7308935291217b491183b1115a4af2021c113107a21041b0932f26a2007c38a80a325ea010ca6e934080871b840a585e525224ce42f692230762) (q (ReplayFast.packedGroup 6 0x1247ec825d04de3e347da83b10d6e22fc82190ab071e41321ddc08712862524a0a898f0d4e3c1c4cc8fd904ba09bc7c68fb50d6e22fc82180a520990d8629187030c9618f42ec84b5010e19141b08971112a056c2f689bb0c02251c4a49433131e1cac1dd8623115a09643de8f94915b21447ce8fbf0b8a56a470c4623810e148c38189bb1292263c39589472866250ca0a85ed0c9618f42ec86b71332188c3d88fef2a5e3bfa1ddc0870e0626ec4a4898f0c9612d4322815b0c02214c2088851082e0eec41d871b115a097412c8fd71f3202944a0c6b71fa522b67b88f750b8a2ae244ac3610c9618f42ec80490812105c4568895128201c45ad8f7104de3db404a81a906ee4eac770822f06b20abc62b81cb1cf92d6e03880490c9e102431e841704ba09647e18f990d6e3f4c04a81a906ee3bac9d5822f055e159c742853f0396320a4a0cf1304ba3c6244ac049010e25044618f1300da266476d88951265230e0249186915b17142e48f1d1dde22b40d688c292e305bc4224941a30e3c7249bc5eb1f1d0d862918703010e01cc5ad89371376251c4b889410b8a17247fc8eef0fde0d841bf838723223f0c35a85e8928301240438941250924de2918b5b00e601240438937230e3ccc78e85c5128217ac0009192926f148c5ad816f10950e3e2918049010e102420b80a50f3e24dc39e898913262d740d48377046a08bc35a828b055e0e3c3aa8e730a7e3b025aec411082e0efc75682e51dc92d6e38180870a9e1c8c1d88b5b13763c641378f17117e0e3c79589371d592d6e2a78703010e25244c7872b16ae2d7435885c516b51ac67e18fef04de1ac25aec7030f3e1ed45ad85c51fe622fc7ce4b578762153c78c826f16ae3c5c3cf88bf1e552d6e0c9928496af3c5c35b8f289573065c9424a5d90ae40aa50fc7d70e61270639189a784b63e024d2c5230e0654aa4ccc04906d606bc4cbd6eb02a9224e043872a8e971b643f7872b13125054449849d092e1d2c72f4979aa5625d2474c989014922b67ba87fb84ba3f0a3e4c8ad1f011e8615785668e63215442882e7291d1b6e72f86b71c8d188e82b8fff116e3c2a2f4c053208d0f167e982731cbd069612f8f8c82df06941e2816f0c8a12d4325880f0bfe1bb442a88530c7a086439b87310da2191c014801b2dfe551c2f48f9d0bd62db42e385c51dce0dc47da45e98c8a12d4325880f0bfe17ac1918b8082df0f140d2816f0dda021c42a885304321cc4368864700365bfc2f48f9d1ff221041368fc28bd30d2404285e9107a210431183b1233e09b412b8f708c47188c1368fb51e2e069c37085c503d9188e7ec8f190dc217140ca81ec8bd33ee42f4955107be09b47ed45e99f72095c7c744bb9cc224d4a448e86878b188c3ef86b7060206940b786ed0e4e1624043885510a618f410c87310da2191c014801b04665bfc1579547097617a41e286db0e9a220c3e489a9276e596c54346dba07e3a642ba80e51d9d17a64288b6716f21d347f785c70b8a3bfc1b89042897712d4322864b16c6022c50f84bb0bfe2e042f58ff9001614fc75244bb87d6105c41e8e7914ba02ec74c8ea910ae3a821e2c70900c212ec4a19415078a20f42f487a11fde54fc82145e99ffe54fc82b43c5896a191432585ff0b4600b400d8029110641243a68b5b16ba182c5ab422b91063efa0d2c087054905be11586ed034a05bc3ec86b70b3a391c37680870836104442888e30ff6398c72182f7059e35bc6b688831cdd069611581a51cbd08ae37684b50c9e191428788e31db2161a0d2ce4f0dbe23c4727808706e238d4421883d1c9639ac2f595b682df215436d4087878a08ac2e787150e320044268931f02de021c3228411082e192c2f49119028a0ef42ff88e9034a138c73541a589c6392c72185eb034a0e145f848e99ca63de412d8fc691c71c4cac546238abe193c31e86b70226159a2afc64f0c7a158402d855e8bd318f43258d9c878b0f140b780871cb6138c80243c5810e05bc27c84e11ca508ae0b780870c6105be043804902de5bfc008822b0bd24012115c16f00220124b7f88e300e60f1426a822b1fd50f16043816f00220124b7f822f11c601bc15783c509ae3b2c0738e94878b17a47f5416f91c601bc32280870c9e05bc2bf42f592de02ba0b7c4d102de0272115cf7504b23e720b7c8e300de1914011808710aa193c429821902de08ac80286ed132e1b42115c8e3010e01cc7bc825d045505be270816e8457021c268863d0c9617a4311931f08fe5aca0b7c8e300de01c40398059010e08ac17a8ecb1f023c941e282c902de0fac7e7416f8e22062c1c1823d11d254340f0816e878b3c947c08ecb0822191442a8851082e192c4bc87d70f360cd438d83e7078a40dc3048fcf0be20e1466f49798c8a193c2c342f591c601bc04384d10c9e191437689788457238c037864500e201cc043864f04560bd44cbc7130b0d0bd6208841b05ea3b2c7d48f25132e0f9c0f09320932f3e0412a8fce8457104420d88e300de01cc17a802310aa214c10c86d10dda08ac7d493b51a3d238e02484d1012d021e26888e327b2021a4c1c41b081208bc11a86f30585222e46f888a92df193c31e81e301461592471c4f911be238c7f582190df223147c084d1263e02bc008898312de40ca4c1c36d115925be32587fd2946) (ReplayFast.packedGroup 6 0x84442b90208977215442987130c8e193c32288510f3615fc17082eb1efa3e9412b82551cae1aa47e54067832e001c2af84b5010e215432788530c8a214410c86e100ce1bb438986470da2006c91a823506d212ec3cd857f05c20bac3528fad1f0a095c12a8e5f1fa61aa61f580948d4b14dc5b187b70f763efa25dc41b08121f5416184bb0a6e1e8225dc7d5003618f47d686a905c23e1412b8e5f12f64f6ca59436990aa348a033c19706d214dc29c80672056016c74a406789761b840cb83690a6e14e4352879d000e157c04382b120563a6476287b90dee3b3c4d280668d4b001c2af84b50c9e1914358902b1d32230c49d43698dc2065c003855f096a021c1b486b10d4a40ac3988fa90f762272398c6b120561b7c04387311f021aa43dc88eb1d291a961b480070abe12d404386a5113b14446fa46a58dc20da425d8731000e157c35884b50c9e19143d98f8504be397c311857e8977001c37084b50d4a040425d43698dc2001c2af889d06d2016c1588e95123612ec739493b800e12d432786450afe12ee00384b505c2243c027893b1eda09c425d8e429277013c00384b504be096425d8e46921f3a0412c8e7c86d3227437080070abe12d432786450fd61054487891b06d21ee473e825f0c4638b21b4c41b08223ad4739825d055e3af4a7e836901a5246e25a864f0c8a5aba487c4b50c9e191474a88c3809e0abca69857e913b1e743708197000e12d4043864f0c8a230c20a889d20563e0436f88ebaa9600f244ec197010e2272461c1970f3a001c2af808705622274456c1031f51227638186d927fd22567658eb904b23ad23dec64f0c8a10523d0c73716811d261578187045e4f6c06946b190aa5c9a291c3491ef5065e003855f096a21542918feb0dda1ac40cb8fee8d63148c7f580071fce12d442a864f0c8a2144358879d0f461eec7f98f9d0e131c4c3cd82eb0afd1ac635886e1896a001ca7b46b18d621d1c2918feb0dda001c7f3855f10aa106c429840904321c4c368801b04661b8474482c30a761f545b146e18a463fac376821910a6215438986d1003608d411982e11eea191c003855f083618f47628f9d04ae393c76e93db1f051ac600386a9896a1a9632791a08a47001c7f3855f010e1c0c3528ec100ce25244c785231f3a0ac4a7f8fee8563215437982b10ed5148e043826f04e21efc7e18e4f08fe148c39546a58e4e001c25a86231c9e097c7ba82e129ed188e02484bb80de1a92033c067182912de0818f9c882b0b842bf43d98e2653da1ddd55d10a6203441e88430692408c7e585c706ad0e3e47594f683db215442982190dda1b4438a872f0ec6002a0c3c2af030d069609e80d2807b00f43a441978ec61f34a7b416f8a6e14e477f805b1ced052e39b8ef0800f05bc25a808710a6001c28b81971fd6396c030814b0dee0dc4aae8efb101a10540cf85c706da06dc8c98fcf206e096c1d88f80829705bc0cb8feb000e396c04390330b8a398449a893b291250cc48e814b206e3c941d88f8104ae3ea435b8a5d2075065e3818007010e065c727825f04e23dd47ce8a1f0d6e3fcc7f780a5130e522448e89bb1ff20ec478e4197832e1c0c0b784b5000e145c42981ed034a0d8637b837104570db4aae880c834b05bc00384b50a2e1c0c0cb81ed0db2021c429863d0c9617640d287470de61adc2f4822b1cce1b6c71a85c504b250fc5a38e43282a22744c486a91cc508ae42882711f6a1714525822b1bf9069600381a506c2399c1388fb486c30d8442b8e6f10ae09c47df43619cbe09c47d641a58e06001c0d290430976397a0d2c64b0c7a17640b78007096a145c3818361071e0694733438f810e193c31e85c510ae0e3c3a7874d1a721e846f8438f949639ba1b0ca1f11e21c0c04383611e4e41321b0c70314961e743d8879f0e62414a0f6d4131c961adc12f83c51ee207b47ec8a4b0f3a1e7c3988fd683db021c327863d0dee0dc4762955d1dd6159c0f68e84832f1c0c0b784b5000e145c043864f0c7a0f1c139825d04de504c7278e430db61adc0cb86f706e23b14aae8e350ace38b40f6c5c70a7e37c20cbce4f078e399c2e28ab91c720ec4425400782de021c02481970dee0dc423f823303da0d8436c80071dd609741378ee11dce1adc45f82af1dfe3c0c73b80a5007a4b821b0c08702de065c1b8847f03da1c0c7e186b104ba09bc7ba8f9d117e3fcc0528987291226ec78e83b1096e3fe2003c08702de065c1b8847f03da1c0c36c8933126a5054a44898913761cac003836116ae3dc47ef82590f6225047cc4361896e3f6a003c08702de01240cb837108fe4e941a481ed126624d4a44893b28060684a8c8007182907b6aae8feb1df6171c0f64357834217ac487919283db3f3c2048645082218f481d84790d3a1a542358dde832f01240b7808710a6102431e8851082e192c2ec83611fd640cc370838f1f9e065c79281ed06ee3bec1ab82350d4e0684adb83590d6a24ecadc85e51076246c1bf820f07b107b603881a91db9065e7e785c50dc212d420486450822192c0ad85ed1572065c30087110e1207b47c0902f07a622fc23a8ddc871f1b8404389991df61a9c49d943311863c942f6952e86c3192c31e85d90092021c381852306c23fd41dd89bb1e5e461c1b080870e06192c31e85d90a463fd41dd89bb1e5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c044828707770d841dd43c59f42287c7bc4287800e1072044c001000a01e404483610ae2413414387b120a50a1e1438f890e0a292a143d5af075a41443808a4a81130004002857104e63f5a000c0050e4e00041e2828728260014000828708d20f1437f80790f3e11dc04494150a4609cc29ecfc31fb224cc1b88eea8a47001403c800108d20a1c3cf86ff078a11dc044941504e639847e140898dfe1e7c39e899f04be09cc0448f7088ef01e436a80872ace393c03c86d50e8e021ca0a803d1c5a3b1437b88f0850f11a41e286ff00f21e7c39e86d5010e11dc4c48987282a26742918361011214f47278e67007a50fc71682871c69022604496a68a7b0d84a0a80790daa021c12f8f751f1a00f4a1f8e7d1dc20a1e157828686c3214c1b045239c8e0694a10447780f21b544494469878a1bfc03c879f0daa001c0438fe31f42394c20e9549010e00f474682af042253f4806836b287e3bca20ec2731f8d0f1603c8007010e08547f180a5131250544998ef306e20eee8068857202508b6a0a88e8845701243b7864f0c8a50aa000c0050002085411582711c9d08ae002800100f21e7c36a8747010e050411581051c5a084473384810dfe021c2e2874b1cd609644d18e4284570c04393941281d30b2416796a71c8500360038fe3010e18f4325847f201a50fc77985d9133100060038079010e1b547f181411d1a013c240879f0e7a191431e88510c9609bc12c82711f8e3de4729854f08fe461c039900f201a3c7c30485d912f61fbc2f785c5031638640008b691026003203cc007010e01e47f190090de61adc7d0822b200a08b47298049046a0d24074900b0f5609bc7e3847f06d640340338ef281d3016c746822b200a1adc7d080e91d860b841d4c2591ef108b602d8e8d0d6e03ec7d0422b8d6e3e8402d8e8d0de61f6411580fb1ca508ae7d0808708361044024850f1d36238c7bc900b05ee0b3c6b687ad202501e646f80792056016c35b8e951f5203ec10bc2151cb501e62b880790d6e3fbc81f86ff0d6e085472f8037010e21544298219078a097c7c287252b5e21e44d6837f075a3ca4821800b0bde561a03cc41b082201e410b8f6d04be085436d421784b209c472182158a0a4f620d2c41b082201e6a1796a6800b001c10c855f2002237c80b800520361bcc15888c51f4a09647be400580f23f9c003900111be405c36c8087000a3f2c0d2901d014a2624a0a803d1d220abc0f6c26f1f4906960028fcb000e400446f81a5202d0016003900111be405c0f6902100f20a2c7f386d91c52021c1158f7d2b5e020444f837f075a3c8481187ef0e02001480e8f511f4a1ed439589872a9e17bc40f40058e021fbc36c84810e7a1e7c052881b1312261c436886b13265054aaa954f0e6a08540028217103e14c429e885b2b3e1272115c007200207b481080791fce08ac11683a911be405c12f8e5700ea158a1d4c22b045a237c80b87050db2122c043841b0c9e105c32582191dee50fca0a89890e5602943da901d04be3e9472b857b055e01d405891872ad908ae46f90170e0a084c36c84810916021c42a864f10a61074322863d043252442f486d120463bdc38e87ef287e0ea480e41ed800e400446f901710a6086437b8371118a08ac7be825d1f9501e6003900111be405c2af8197203601e42349020834b09bc139825d1f4a395c45f8f7c832f2154a61407990ae409a033c6d9287e3ba4a0a86ad2acd001e04384b5000e157c0cb806700f2405c38186d903da408423b901b0776148c74894fd034a0dac77b88b7282a26243118fa50f6a1caa311c4b50c9e191446141a5809e08cca7e8409082e3f2cb36827304de395c7d281a5030d148e003855f032e019c03c9017096a07b481084770776406c36c8703010e193c322803d282a262429195c706d63f2c12e8f7d014a105480e45238db200f4a0a89890a7e408431e864b1dee17842e58d430e9e1caa23bc08700b61bcc1588fa504e209bc12c8e571f963df4024854f0bd2260c81185231ded0eee1458197000e019c03c90170db2021c80d83bb203a1cf43cf84771d2214fc25dcf77007911de0338007203601e480b83bb203a1e7c39e84b50abe065c0f690210db21c0c2418087055e3e943f2827104de096472b8fcb1efa153c81187ef014a2624aaa8511169d0eee03380072036065c03c90170db21c0c04383bb1d220abc7d2827104de09643da8e571f963df42a7871f204621e44bc8f208777019c0038079202e12d43278645082a3df412f8e570c46039c76341ed8db2021c32786450dee0eec7d282b11d8a406c748853f007a24e44ca846905161cd480e84151efa097c12e81ec88d31bdc1198acb00923f2c1398e56877709c413781ed9cae11fc7e5407980ce065c00380870dda01e41b883bb1ded01e60038067010e157c376847705623e9402d8e9101d23b1c42a876310a608640f6871900f25544368801b046a0f7c8138fa50812104423441ed80ce001c810855f0dda11dc1b4901d204e0ac47d28747032e021c20d84110c7a21443258f7d05ee0b3c12a8fcb22323bdc2f085cb1af635a456f886903d911de00384b529ee019c003901b0dda12d404388550836214c204841104321c4c368801b246a08d425d87d51f4a0b0c813864708d33f2c23b84690e6e2c72323c067000e) (ReplayFast.packedGroup 6 0x215442987130da21e845b14067800e237c7f186ed000216242af808710aa214c428821900b61ac41b48e8d201614e480987a10da21c543978a2f201d0036003800511be00347d080010b12157c3ce87bb0d624022006c005000e237c72995b505163f8c37680010b12157c04388550c9e1914428821905623b148048e8d0dbe14dc01e8939132a00343ce87a30e12402a006c85510a64ec480587130faa2d8c36840058002001c0028e53001a0404746400d801a012400085890abe18f43a4400d800e40147d083a900021624a7b80010b121ef2002c0010b12157c10c8005001a019c72f86f305622314483407984b2390a033c48b000216242af84090c7a0864024807500f206940758e9904863b3c03380f71f59019e03c8141034a03ac74c82170432214c42a848b207e1c7436886f720861b6403a8049000216242af80871ea2061c1578f85045e034c0748349027a019c0b74217809200042c4855f0c7a1efc3a48fac81d701e40d2903f000215ec0758ece834b122c00085890abe215442982190de60ac446286d10e3a085a0a0c48b10aa214c10c8fef1fe61bcc38e86d080f300042c4855f00f23fbc02d82b1096e3a2203cc0870dfe00043d486d90e562624a0a926d00ea012424585890abe086403c805b0de60ac4462890e80f3102431e8e99048603d4767400d800a00042c4855f2056016c15888ad1d29001624580010b12157c42a88530c7a192c10c800500f200347f5902f0a6e1c7436886f7206617642e285890c8a18f434d81a4801b00347f9821910a62154245871d0da21bdc7fa80010f661b54043863d0c9617640a08f750e0a1cac4c694330ff6000404389991dde1a4c2e4819d0c4d050600088bf05c23e7407b8ec0801b000403a858902825a9c006822b9ea20b94b13400d8432050446286f7000214dc0068fb5209a0b8410c88c50dee3b5c00085890abe191431e869b0d26341413781e11fb2227c797400d8432050446286f70c9618f42ec80010a6e1ecc3a385890abe08ac3f2800c84571714b53878f1c15050600085370f661d1c24585890abe021c42a88530c7a192c10c8141042e1c7436886f704563e342ec85c50fd6382a115c70504b23ed414385be842f3e2412c8fb08283050400085890abe03d40808ed30f723a720a0c0010a6e1ecc36a848b10aa214c10c871d0da21bdc074811f9f1a215c7ca40e98e0a097410c885310aa122c38e86d10dee000404380e92a9251fa074c0870082552404384970b82171478389990a7901e6002848b0002021c42a88530432396c7318e4f0e3a1b4437b8e6700f238b407494ff13125054a1f8e35023e390c12c8e47055e53f41b58976823f02047a882e11c8e03dc71840e99cb61c143808e431cd602047a8877b282501e629b87b30daa49b449c9415132a262439586ab0e0a1d54721829501023d4472340058002021c0028e5b1c9e1bfc03c8e4701d238b4143926c81d300043b785890abe1ee4b1340798002001472785370902396c37f86d50f461dbc3a3848b0b12157c043841b0822105c325830101d205043f28d731c5a0eec17b804f282601ec44f877b17de0d8408f8e6b1cce0dac3a587ff1b35001600087a30ede1d1c24585890abe021c204863d0432012403a80050daa01e418087e5042e14dc0a083bb048608ac37b822d1d410eee180876f0836104417d96a71ae60b4444a4217860201d43d1876f0916106c20484110c7a085c12182fb2d4e09647ba4243814e52cc04a802f02624eaa10bc3010e8e106c20482c31d1214ec14a8d4880f3001437f80010f461cf42c4855f010e090c37b8079042e02944c3899d07763b043dc81011d110eee3bc82c905aa5a9c7ba4217810e00042c4855f04861bdc03c80050dfe085c0438001045a192c31e85d90a6e1b5402487a30b12157c20b8993282a4ec4936893305163a84783822f030e266473c80d2845b08b42df4287a82a085a03cc7a30ede1d1c2c4863d0c963e743f28fb50a6e01e2121c005009200043d1876f0e8e122c2c4855f010e215442982190da208cc11582af1f3a1f9429b84c31be908ae024823305161b54000808704563a2429d80a52a021cd2115c04904660a2c37f86d50002021c29b87351326085e4c494fe800b012400087a30e7a1d1c0438feb0dbe14dc0028fa9042e08cc762828b09763a5210bc6f7206600047f585370f461dbc3a385890abe18f432585d90b8a1f8470541a58d263822002cfeb0ede00042c4855f0c7a192c18087e5000a1bdc81980798bb200362e28e0a800b021c00085890abe37d4180876f082208644628eb31f0227641678d728003001c0028001001a01e410b900480f31bb446f8e530a1e238c115900a801b00040028079000e003480283bb0349085637e87130e2a1c64805900f1ef21cf43f7821312fd06960038fc70dda001c136825b1f423de41218ec51d86039474640899f8e1c6412d8f78801b000446f800d01123f3c12d8f8111be5a9c17280ed1d950226002807911be00041b0885920650036000800511be3ea412b81a51f0100060038001001a3f8c2fb8ff2801b00040028089042a01e400687b1000e404a006c007001a08548058fc704de09741e2400d801a085610a86ae801b01e436a8007010e394c006941513121cac38085690a9e403a044c00500f2)) (q (ReplayFast.packedGroup 6 0x2ae48c983571e42069c77b88e11cad001e005800500f23f2c00085cf010e001c1b88ef70342019c80e871d0e3e1c6c80085d32326408a033c005001601e47e581ed000a002c03c8fcb000e0dc477b81a1000200441a480870146078c748901b014a262445c81cb0005001e005800500f23f2c00085cf00220d2404390210dae019c80e8089014a09bc003901a8113001400580010b9e00441a490210dae01e47e58989136220043f790230e4609747be4079800a002c00080110692173c37c8e33010e18f4325836d0bd240842ee8ef7275a17244b78fa50066405c36b8067203a1eac17883eb033a305a033c71d0e3e1c6c80085d301d2408a019c00b023e0002005c0010022002c37c805728d9002e000800b0df217a431e864b0bba015ca22400b8002002c006c0570df25112005c0010b9e00441a480870b820034285850909fa002c7258fcf1fb23f1c36b806101d2019c7ed400b80020034284850b0b9e002c391803304e60222019c0010b9e1c8c4d38e5a8017000400685090015003600080110812105c1bb81450b9e0274019800d00f2514404e82730002173c391808984ba390a03cc409082e0ddc0a2809d001a392ca2880678e46097c7b8403380020044204841706ee0514019809d0b82173c37e808711be1c4c38a871900ce392c7e38fd31fae3f6c7b884830e7a247410989431fb21b743f7955480cf105c20887150e320ef403386450c9617fc7218e6b1ca60e142f58db480cf1c6438a808904b601847c781a7232500367e78e5b13825142003c1e31f49001600085cf000a1c842c480ea800b001c00280670e4e0004005d4510021001e002800d00021be431e864b08fe001a002c00d0b12000437c848910aa214c303838f0b12000437c800d0c0e53dc00086f90b9e1c6c2c493ad12de019c3938005020605041b885e91095001632280010df20034303864b0b9e1c6c2ff8589275a25bc03380050dfa00441a48e330912021c4298219001611fc0c3878100f1040e000800d0b124eb44b780670b92040c23f816f030f3e6412e8f6c82df09641378f7082833b9c12c8ee082073ed412c8f8c8017002c8218fb50ebe01e2005c6d702061efc03c872b0ebe261c8048f8500165224036953882073e847b68fb901ef01b4074c7ef2a7252b440040798f7e385c12c89371ef1019e00680050002173c00886f91c66122432284110c7a192c0b780670a1a40ac802805b03c63a5403c847f0bd20aac81985dd1df64eb42e4875f01d203dc38d90370bfe17ac0e58c8a81ef3e047d4841b08220bdc81787af059e35e2074c58910aa214c1c74079801a0004033850d000a40ac0f18fa902de162437c848910aa214c7e78255071e3e02033c00d02de00040088057263e01e42c4864f0c8a03a40a2806681d3102420b880b06ed01e6000931f015e003437c864b08fe03a2033d4970131003603c8589000200340338001000a397c02d81e31c5a040c723407980f2000437c821901ee050472988df030d050603380f780f2001400086f90432078c8048fd311be23143cc902a80f3001400080790146078c72f80fd1d3100364b7800d275901e625a858910aa000424488530df20e3c00085cf00f2019c25a858907b2396a03cc90700cf001408480fd1f5a016c74040058b1200042e786f90c9e191410c806701ee05040028e5b1c8e061c2be871f00f1061e7238e5b118a01e2002c0011c661d1c20d840901ee0b0c2c4800502de00042e7864f0c8a15fc3cb806f29ad0016002816f800214049ec41418002162408fc5cf11be0f6207bc5890c8a18f434d80010022028c2c4896f275a3b442048417001a0e2c35140eb8e3653da033c0850e8e162400085cf00ce03dc445811f0a3203aa07bc0010b1225bc9d6800d05ea019c2e786f9043203dc46f811f8e26001207bc0850a3223143e44067810a1d1c2c4872700ce03ae00086f90c9e18f432580af263e0bd42b29413042203a62f494a280cf1c9c04285890002173c2618518801b000437c80570c7a192cb5a40078bd21772002c58929ed00060008589000e019cb5380810456001c46f8005000203a410c800700ce231436995af001a237c00280850002021c3d980eb11b250544c4827128260eb47dc87010e5503ae000800502123e72033c001000a001c46f806701d2097c1388f6c81d304247d4406780ce001c46f8005000216242af80f101fa3b2c3dc8e9480cf0034002825f04e63dc41b0811e801b0014042800711be00042c4851b000e237c00280010b12157c327800d056240ac12f8f852d4e1c940408f5105ca1e22006c00d000e237c00282191f523eb412f86f3118a3db2006c00711be122c00280010b12157c429821904e2095c8158f810d62065c3928758800f001400085890abe001c006900500ce402415882711f41019e0038fe3001a40140008589000a021c327864511b2505412f89891ef21054052900a801b00140038fe3006e021400085890abe021c42a885304321bb403390090dbe14dca458939132a003414580e920161c4c3688513168103a63d193b0801b001c7f1800100ce402429b8005006e021c36f948b126a1bb4240885510a60864ae0923500361b4438c82151ef2403412d836d1f8d001600085890abe001c0438219000a1bb446f8fe3001a019c804853729ee) (q (ReplayFast.packedGroup 6 0x10e4ac1435789ba13dc874422d801254dcb26421784c6093413290be83db48e4924825721510376950825325dd019e0338243046d019e1078067042e03740f6421783da1e3c23f81ed083a38ec03386bb0916008c366802901c654cc9ed822d101a1dda0a5c3e110fd019e175806703da1f5c20e83e708f903ae92d929504b2491a033c06703da1f5c3e7814b01d6083c9cb83a9167e19dc5798b230d761b34244865b042e0d5c4068b291cca1ffc4ea93a726e6415429885c3124903ae03381ed02960ea43b783bb041a282451286590cee112407588748777019c0f687d707521dbc32d820b1402289433b80eb10ea113c13c89fa81d727d4216848913ba4eec7328861141e1ff407585de80cf07b42d281ed07520eec3eb87d30916008c00d8489012e1e3c0338885061a2baa0a5c1ed0b4207b41d4848f0296221425d43bb910a2d4a0a5c1ed0752123c20a814b091a12241dd94810fa210e4b888079272e008c36194290916006c2448095078a14545028b0929622b62247c14b03da1234244847f077619cc24794810ac21f44989939304ca016c004448f8b4207b20a5c48d091216242479481029512ee1028a62829716240f68595040a052c521448f8d2e07b43af874707520bcc24789dd2776196c4318431096f07e4534448f8cee07b43b7965b10ea114c3c78a6c82b30564b2d4415910a224459f42118cee19e455341ed848611a41088469048608dc0f682f383f22a9a0f6c243046e126c20e848f091236540f681f9152a182c54642eb841e10520f6c243046e19dc3b784690d921b0c3cd849b045a122c2468489091e1a1c0f68601101e056c43789e311ae12dc25d85130afe036417982eb1c42083c20e8a7b035a11da25dc59d03f22a1a25bc243046e19dc3b786c90d8611a40f6880f10de278c46b89e1114e27749dd8687091e122c300815b0f3608b429584b70aea083c1d881f9238229ec10ac327042912de12182370cee122c24684890a2215fc39380d91c4212dc3a68aa0896f1f0c550449b848611fc11b44978b32163c5b1447f840a07e45154477887211d2234c243046e001e003841d83f2082c4f64007841e001c155841583f229ea155c45b1a5d001e433868d000e0fb40fc820505550f162458489078a4ee426b83d989ca43aa1e2c48b09124d4c0cb93768777123424487d30f9a52021d4c68b18d6122c011848d00521e2c071858687171f7c85642f1a53e4c8c12692e6846f0e2c59b83a9272e04641d4838b166e0bc452b801b00520cb411b83ad9e9e0344b21423782320e2c59b82f114ae10e41d495bb1c762dcc35d86cd15fe20343ff823687530ea450c4039800200e21d4c1f115350e3e4058eb686af04fc1ab438b88ca41ca1b6ca7d151d0dae3a3856686d323e41b0c22305310d5e244848f1fe10cfe75d874d13a625542a2423795fe2c4c36186bb0046006c195832d15ca50a45638237044608ec92242f5a4ae491412b90b085e307ac54d42db884e58ca158c42d116a3992155ca2b231a2a9a06ec0dd02962c72153c5a30d410a1e14380f9020a452a143d0d301fe41aa138c0e701da41aa137d07901f244aa125c80d109d090e35085a3045b0374152422b8d02180210bc205147d085622c949883f719b434e40dd81ba1344011801b012d069621b956481d700b400d8489091e08540aa40dd8912122c06e819b09a21b0c35d873901ba13bc27184890916066cb4a80eb0c62008c00d87df25ee095c13192bf049649aa0cdc4e309f213bc9aa411f89aa138487640dd834a066c0fd80dd1722047c3c58b7d091600b4011848928b62a6c589818902d2426426a909681bb122c24480dd034a03ac10b84d509c243b43ec87d321de43c442b886921e620f487a42178916122487484ed21f61f643e990fd21fe215c4349101107a440a0fdc48b0912037444281fb042e18445c2421783f6085c245848901ba22140d286c30916008c244861d144a0fb4ac682db2aa22c5c15383cb04762c140b78aea83f7085c0d280eb03361b0c35d80230036047c308861d03f6284c1f6822b109e2134405882f046a5544856422b87da1f7c23e42178916122406e888511222cfc08f8611165d08562ec8671029d084636486c30d761b341088b8b11062e42108c88d110a2e5a0d2c6bb0d861344245821109aa0692108c4890916134436186bb21d2138439c90ec83f70cfc5be860d16e507b6245848f115d047e344811e8337066c26a84e30912138487684d10d761b0c39c85a701d5078e27690fa833703ac2d384890916134436186bb033643a40d2c4ed0e7243ea0cdc4890916134436186bb09f213bc39c9354830f1a0c32940eb81d6122c2448186832f13c4a2a4187830e43a426d90ea830f139c26a90f881d713bc075416f886a126a0a0c6672c6e5aaa08fc48b091e39fa081d4792c8903ae245848909ea138c9a940e98e6e025a001c1cb0336000a052c1f503de2eba051d26d09d25522044c0730b09021e0d6934880f310e4b27406789b2574201ec4310e9e196c43140338dbe00f2005c5db2c521772003c1fb1321001602b80011c6e5a12000c001000a002c03c8fcb000e17049d6896f1f4a00cc1379016800f002c00280791f9600042e786fd00220d2404386450822105c3258007202e237c38a87192002408c2ff83bd0ba6) (ReplayFast.packedGroup 6 0x282c3ff821b04321c64335928713ce3cc4093871ba3a609448ec471994361b2c35e821b04321d8c503874d25be4a5c12891168e1b006401080948e13055c38380190056055415386c50d7a006401087390132086c10c819d034641fc844825321011c1e34195ce8dbb07c454e46c3833a068c0c9907c8d3f10dc00c821d0432009c1968707299d12c6010802b03010a7e4e989d711f224c414f83f908dd02ae36186830cda575c0e18157003200ac36795cf0d3e05544de84b12756102421f80ab0ca51b0e0ab86dd0d8627f236ec20903fa28ea361c20313cd055e0ab83ed17ae0eb636186dd14ed055e1d186a10d7a006401086cf0cd2055c40681bb075a213a380cb3911062cea376c7291d7d1b8636586bd275e10fc3b194ce8dbb080c51346d58daa07ac36dc74f14c91b563a78a2c84e32a740f58a5884df09c41374157803200ac334866d02ad1b4e564862b16c10eee2d783ba8da3221c4478b928d9b07f451946c987960f4c58346c383ee07ac51d46bb963e124c58c46b782fa56b2358c5ff0c02203c0ad96348d5f0064015821f04320dd41b9880b02a11ab610d821f106a0ef2355caad13de048c51646a78f1a2202352c11f21d1033e00e8013019d1a6e34384c10f811a5e1c780af2029191e0a294d88c630cf41ee83768c47573c40645e18cbe248a2eec685105a1774b2586a10c721782182c3052919182634186050c0615c431c869886a30d44b944607898258922fbc27f0182037cb2a45f187d606d22f0c5710bfd177634485e28bb319b4aeb45d38f2a1e4420d4383870e0e0c95745cfa4360e1490745cb8126024401745c38e061b6426b872a8b7f029c02680068aff20bc6e34569a316573a177c9750be20bba003c007278904ae003812a802b001c00a4565800e4e1209bc007026d0a0e00382828513001c1444561800e2afa2afc0072e6914f600396988a47001c3c044f7800e270a278c0071e191396003901889bb001c6e444d9800e1d6226ac0071d5512ee0038782894b001c414449b800e508a24bc0072d0105260038148883b001ca55441b800e1b42017c007005d101e3448b0a878b012c2564395aaf20efca2543219f2e0272179c10100110bae7d9809e853b00047e98f59049e3e12121c7192321045603084e328350226000825f04d63cf201ac0011eaa09447c0402980023d9c01a829d2026090c81d80891e160bac7ff86e509aa1a9c49a948900523e541908114805300d414e9013048640ec0448f0b00023d9c1758fff0dca1354353893529120e5473785c70c9618f42ed824705e6153c79b80291bf10e561e3891d00764162175c007053a404c121903b006a1bac42090590e1a022478580011ece215442986450c9617fc2f5839505d62d244a386d12a1a1c647ca825100da39bc02588991e6e0e4440e4395848640ec3758089053a404c01a863d0c96138c737804b28125612190c8410bd64162179c6450c96091c30042eb822a12f47ca806b048e3cda121c243053a404c82c85eb09c2192c32285ff00023d9c204863d0112094c1358f0b1f2a39bcb6a8ea903be072c63d429d806a00047b386450c960a74175903b04a63e544e7889f0c050bae0448f0b053a416401a80011ece102431e84170c961c5c421905706f60d6c1758fff0bc2172c57b87ed0dce41243f786e3072a26dc39988a31b3e1d3c0ff42eb800e3c2c0008f6720ae0d6c20b840906f62154429863d0c961bac36885dd0b922bda14ec035078e090c01d903a848700d40008f67048639bc2a782531f29090e000826b1ecd00d60008f671fbe00d41338e6e806b3f7c0008f67006a09847df403584863f7c0008f670836193c204863d082e02249f2824f1e160dcc7ca83552daa01cc5558ea9225e41241628567006a3ffa121c00127ca0a747ef80011ece090c1278f9484875b545558242853b409c14e84e71ffd0a76813829d0096136c4d79012853b13cc81d408980023d9c0448fdf04ce093c737970b1f29022600380011ece215442986450c7a192c0448fbf053a39bc135825120763e5410d82470e323cdc36888430dd6415c7ff82eb0fbe176411985c509de416430185ef1bf10bae7ff902709d60a9214ec1af013902260008f6704c6093473780891f29090e824902700023d9c20d864f081218f42b28ea9058a14ec14b8d36846f001c22e827f067a4f8c7c581c7080e5b6c01793d32e0908ce38a8211803e1ce20dec2230539052e00381bd0949028e0518c2504022eca051c1ef03ea2e6a033c4230641001e003824305d608da016c3250f9500a62f8905880471b640514007848608dc003841c801f0c4c2298c08800f126c1218237000e08cc9d78067001e12dc121823704220f1424b81f905e62a1c5368aa111120c4c22987752bf1006e33b8e8a801f08cc03386c3001e1164193827f02963bf2007c02d0046006c014800e896f116419389d8878b0f149d18232891f16949f7448d910a18aa119c2330789122e81a825104d64b72244c27304d242ca23fd13901bb03741308265049a4ada06ec0dd049e55d2234c73710990eb62878096846711a4121823708fe0eb4119888505e508ce121823708fe38ec35d86cd101a12dc00d823303f229cc54682230ffe4a7a1d6c01b00520eb220ac453124d0f16121841d046d0eee39b87e88753)))) (q (q (ReplayFast.packedGroup 6 0x2a8c3808e2701b602ac1b9823b23320f44304813d14411e0e1f480aa82af086c00c80211f2a1e0c12881571cdd13a636586c504360864433879b0eea13a49f68fd51f0e093c7ad44e98f2a3f5c1278f88850f22444428b3a83db086c10c81ed09d20a1a3dec5610f79014e71980530bbd17ce2da8687099617ca3dec67102924f0a3ddd5af2bdd1ee603980490dee00e23dbc04b00ea140404b47b18ea6572a021c8490086213a3d7c32927a9061600b80130309063e0888387031e05c23d6ce6518651eae1608011076d1c76a2d83e5105e1dfc3c285611091074e0e988208a7b0f7c29e44e986021c7212cc66f04b1047e271811e832f13a40cb401b9112006a3d1c66928b91ade1f286b68f43011c4df46a788c21a9a3cfc6692bc907fe37281fe844b0d6c11247998cfe38823cac0011eb91e460008e3c8f1300047a0478380023d9a01ec88d00790a3614b828c869b10bc1a643f787ee5a0a3c0c3091e891dee2258ecc89ab117426a453d88ba14f209bc43d026d0a0e29182828ecf10c475344e587be13923aac3e52e251d2e34394928e6b116c17e473184fe3b221c7d0151c660e3a258c21f043612c2370c30d0e62086c10e83010dc21cd42008437087e58843a5473586021d543b387352bbe1de64f881f114d51cd639a8e3b2bfa2b7435e86cf15a620343ff81988ecf53942f183010eaa1d6662780aa8eab533c3af821d04325342370c30d0e620c0437083ad2bbe0c8c573474b87262b5a3a4c21d043e214422d841e8e6b01e434f426d84da00640108301012a1c72136c21b0032008410c825504c209b404a90a48e630c0409286d28e032b9c4418ae88da31b2c362845b28d11b36368870084cb1b344f840eb843603ac13292b104a64c6a132c24d04ca4b7238ec21b043207b41268263216d1c6e3ba823b25c90bd610d821d05e91c663b3870d840a07e451347098cee003a364c6c915de0f3c57646dd84360864899913d049e4512369c31f062e2aca366ca6b02ba2b52355c6dd1435182655181eb14bd178e2f18a77041e2a5a2f1c1f903ee2cca2e7c3e51f890bd623082f48acb087c10c843b06e512c63fb83e50779123634080210056178c0bf8608882b1b2c36286bd0d9e19a4af295070b5e1592208cadb01b62a0a207c21b07be12c41e043cd84a6390a1c9c46507590e461f58848870749a412692bc85eb1e3417b42f184360874b1042cf95ae086c010802714ee038c06d917e85970b2c16785cf24290b3e1c8838325410b2e979838324350496afe8124840f086c10c925b040e4bd2092c2cf024a116422d844101560e4c1788acd155a29945548ac3085a0cec0e0867f0cb6221411d8861079a272c9db855d059621d2178c393024a116422d82f516020bc457442f588620e4c05582cf024a11642078ad315c20cec11183cb27f60bd2207c393015608ec1788afb110a0c0c1e6c21b25610e4e055812508b2115c22d821915622c545768ad5161e0c0c111888524b50bd632d88852cad0bc610d8219060608ec1119236859f0e4c178865b024a116422b845b0882086c10c8a6514de2a8c53a8a6b08621ffc33b8885067609ec54482f5059e272c246886315061d1c1e6887513ba5cb47b182931f750f363b7945e859f4edc2ae88751f760b3c7c842f594d62a8c53286cb0d8a1af43b2879b153a0bd43ba874f20790e4e0fc82f085eb0cec21884410822103c13d972d082a15744ee89cb1c2a1b4c4a28b7e85e302ac092845908ae11045618a97161e2b8457d87ff16de0cec0e0972d12260bc45298e3b142a05741e6823b07250bc60f49397142909662d58ede824b0494204847a824b04949cb870c8333086c10c82f0824b049423d847d087210d400c802b03324e5c0a780ab0436086409188432a2e085c12c819d142a1a54075419985ea4e5c3558857043608640cc89f306ca0d6c38442f5803200ac9cb80ab029e0bd43664709a166095c92342f58432215c8ea829323cd066617a8293033242ca17ac19921b1048e17a8123255a094486b46cd945a2b0c10089ee84b3086c10c91cb239209648e840eb843608640754287a1920944950415787da0252092c03127da10e400c8027019a086c10c812502ae0a1c8a5925325560404073930f234a1b3412993148d9b00642878fb282af4fb421c8019004e033436586bd0eca407c0ab81010b42006401380cd224e1b2c35e87650d961b1435e86cf1c4e086c95382190012087417b87cd04a64c320abc5a10d961b1435e821b043a1b3c893815705ee389a0abc21b227a086489987cd04a64522092c03127da10d421c80ab0032009c06686cb0d7a03fc08581570eca407c2d081250f9a459c10d825922810496085821b01fe450410e82f7024a45aa0abc0f3021603fc8b4912b0aea086c07f9143043a0bdc8b88125859e2b841028a308247098c12690c481571af400c802b0d9e055c0558707101a0554386870929ea1c64aee8123024a1b32091c0ab003200ac0ab870702aa577435e86cf101a1c3438494f50e322bdc5a18a47011e048c10d8219211a423c83f908110ae093484590830fba1a82092c125043608643ff871b21191c6635e80192b0a1b3c406821b043227cc5058a030ffe39a4503849321e64b1412892728e13055c05586bd0d9e1c1c406870d003200ac0aa870913e6) (q (ReplayFast.packedGroup 6 0x2ac14340d5813201a40ab821b0042086406a951701d61614a7a828681ab0264013806902ae086c00c80210056086442187370b0a0d9414386810b5a10540a8866d2c450266013806902ae1af410d80190432081c23f8099050e1b3434085ad0e6e12ac357810303da03a406a86ad0802176413840e9815612c40a286bb164902660ab821b043211fc10380270d8a1af4b3484e9054e1ce2013c0f700d2026401380bf07d602ac09140278132062c015802101ee062403481570436087c10c820708fe0b2c07481ed0d9204f41ba955f0876009c1438f9f09d1009e2588e69004d03a604c818b0056008407b818902ae086c10c847f040e0b2c36286cf252203a4424883b283a04b423582cf160d04b60ab92150bda2a440fb8b2a813303dc0348157043600640108219025a081c23f80d503da026439b818109d103561c580d5160d04b607b806902ae1b1435e821b003200840158219017e048c0c085852a2e1ce4a32812d2a05060600c802b28ba1e8c096c66d02a1048e03481570436008410c828709d222ec42095171d3e161207bc06902ae086c010802b04320dfc0e680f70302048c0558287256203ac1038365243a210c42085850a0e066499284d126161c3c3f782ee8247055c10d821907be103c23f9449107a557a07bc1cd02ae1b1410d802104320f94103847f050e1b3439b84b10b4e133c3578b19045a136c074c1570436086492692a5049e4baa06ac3d113f902fe0ab821b04320d9401d81af07dd00ee1b78349078e055c10d80210432496c95880eb06ca00ec0cc86e30b0a1434283932509a24c0498585c501ed01a601f8069017e13a414381cd004200acb348188817f01a4010802b015602fc1f596c2817f02ac034803f02ae086c010802b043e086423f837306f21594200843d107a0ef41c995950d9a009c2d686810311009e0ab8019004e035405f86dc80d301a410c821b02ae545c23f80190042178c35480aa80d300fc0ab821b0032008410c80692396475c128824f2106476c421884101d20dea034c03f02ae08640919205025a01a41d6c84324ad01a60c88111108208640ab821b246e01a4a3192590e1e1fbc40c412d8432055c902819124920b2c1bc925706b204b2091c03f02ae048c1d682cb0322068490a43ad84320de41d6835b025b02ac09642cb82ae086c41e83c1059627dc58384b111222c3a1d6c15704364ab412792f0824700fc0ab821b04320eb436a86d11086048a368c7fd06b6087c10c86db0e021b444f9470187d612c409646db93fa0fac57746d58322067c84a437b843e086427486cd01561a1442f837a875b00fc10f82190d5e14341d687fd06b617242ef8af7164a1b461bd843d07250eb6357850d09a2055c421873724324bfc1d6819127ad1abe00c8021012d04b6577889115f500fe0ab821b0032008410c91e724b603ac1038365007e210c4208199264a0d6c2e486e30fde20044db89b5286e50f435780991132062c90e811102591abe268850d2a4a4c0222fc453228d0bd617a84e8839b117c0e646ab82ae087410c959702491826b3c860925b20944887460984d6094c86044b18156313c1c941cd839a20bc258429d853a1b2c36286bd0d9e2e344418b8a89d31b2c36286bd0d9e0eb48188b3283cb079495e926904a2439a245c24f25b911c69a292bd04a649a205fcab3147602fc58f4411a0da0a5c88d43d7891640d4923825f25290eb6448888d16710e2e1e783d713ed0a1e14396bc853b22344428b9284e31abc055415784e2055c14e815708222a8c0fc81f1171a1d6451041578e320eb451381fd13d202ac0ab827104360064010821907ce53d4350809707150eb60ab8271065611c438687190d9e1af436586c51c4e0cb410d821903e207ac06d89e7145a02ac21a95bb075a28dc11d918088e328c40f58a6a8823055c138832b082229ac0fc95ff15c110460ab82710d9e1af436586c5065a104453281f903e23d1c3ac89ee88231824138843902ae0cac10d8019004257ac53a823b08e203b407a95ff152e22148638cf525ae025c2ce841088e309c421c81c302ae1b3c35e86cb06561b14713821b0432460475a84e927da11c48cc460984e210e40ab86cf0d7a1b2c19586c51c4e086c10c81f903e2036caf583ad230208ec587875913ed0eb60ab82710d9e1af4365832b0d8a389c11184e9075a1e0c1f48afa89d3086c00c802104d2099c127919b01d241c21d6c21b04324664708823b0fbe1a8458742718bc62a040abc15704e2055c1d68b870eb21aaa1d6c1f915390a760e184390e91055e0ab83ad02ae178c0558c4f29c9055e35e86cb02ae10dc3b28439086a11cc10d8219053a1b54b7a429d911a02ac08c4157853a1b4436d93ed0c121c043a48a6b1546055c27446db8062070c380874d150639a438c429d8e021b2c35e83270eca0a7436d8290853b1af436583270eca1c04368860904364fb40ab86db05391c06368847903f21e0c08c46d18c121b4422b845b08b21c0408c81f90e362a8a380c6090d9e1af436586c508b2389c22d84570da211c438087950e37086c53a871b14d51e563ca80db0eea470a3cac21f043202ac1b981eb03e228c409e89f08e03086c58a8aa315d2036c11d919c8c131b2c36286bd04361b3c10f82191106223408c878308f2115c22d8459162a) (ReplayFast.packedGroup 6 0x12045428a670b1e1ec21afc13303f229fcb2180b31e9e04f432d828907d603040c081ba859f221433b865b090e12141fd835f081e39944e5894f03820b3a1fdc487090a2bd453f8e65038258e21afc8850cee196c2408487090a103c73287ff139627449db894f12c60fec2e688730242203c1af9286881f07e453843df83f22a2a1c9c20b07250a0e4398875101e1dbc14143c1ae7214442518102877b09ec22f41418ea605021c9c1f913d509664a285210b42214c0148259007e1284263438b81b21a6a1c1c785080d0e060fc8a2886cb083c59342898902121453c8a67150a224414442cf841e29e2166ce3b04db07dc59a41e9808607c454c41bf84f60952021c1e904da06fc15380430c1a2d44b308a40808707a413680431706598452741e984da07a40df85c100860a9c1668b4b17061a1422d83650d3a37ccb04866b15f210dc5ac88cd15810b360df82a7050f1834152426d854e0a94136860d037d09b60df804304da293c1c082cd0cba0a1a166c04303d22a4c0e0940d01660b342408487090a25a44aa8543050f39a45ac426d84da06fc33082cd008639a41438b5884db010c13642cd8b121a820f4c1bf00860b3c59682a70c1a2c6a0dfc1bf059e0e0a0dfc70703d22ddc5eb8a490a961a140df804316d60e4c35093970b121a743eb866b16ea2d541c582cc8727010c153836516890e2e33e8a8a87071c1c59341e997ae07a43838a488703010c33d826d8cfe2a4a0f4c04303d219d433d95cf16d507a61c081e90d420fb43838a8b08aa0e0c441826c870706fc24384850cce248c49289dd13aa5be443941e98e0e28340f48a8a87030b3c1c542cd8902121c242866307050a1e2408487090a06fc05d828684db169c5ba40438d0207ec02141418902121433196370c55010e1678393077a39a4153804303d62a041c088830281010e1de8e6904da0a9c2408485148229142c68a8114b61d342a0895513a6220c166885d085a1ff451a83e900850ef616783930e6a29840f58aa4872728f41c5c1eb14f10e0e3a695d4870307ac54f42f58a4248042da81c7038a01a40bd84cd2c2101a6034802b0952176a167c2cf1cd207dc54242cf85ea59841678a8107010dee255879e86cb0d9430d861516d50d96506860d14210bd61bd82cf05ea519454f81f314390bd61bd8669059e0bd433483652cd650940598481110e0e2c53383830f610e2e3318481090e12140e0867f12d225542a183838b12035a1c0c20314b50dee1bd82cf15022dd21bdc36503ee19b41538a7f0c1a575c549436583ee080c51442f5aa062e52178c67f129d0bbe25683b9002657120a0c481090a29fc5428a290b160502168c66d087e1d140cc93aa859f109c331888f059b120424285910e9a58dc75d42cb8622523214ec6392c490a26315875313a625542a442878af2150a141c4c12ade4fba138c381113509b63338663148905063a6814084cb4d1488a825b25b9013e13f840306860afc3d7804f0055098e3d68c2884af1534941944c84ab112c11d830d05ad00662f986710386130400c424d8be61a1c33881c30b6a17fca858019899a00a490085270a520062010c4a10cde04fc6ca802127e616e42db803f01860604397851a846f1cdc2d5851a845b335c0fc8dae843f01ec4e3421d98ea220c63b421b8aa64faa0c2c1851131086621f81dc842f09fc17f421588164fc2103c9a913564edc9dd95a083db1a0c2cf9522839f1cfc3a041cd8e2a007ca6e401980321ef20d8c0190e39066600c85be830300642e5415d8032174a0abc019046d001e00c8006825700640954015803200520a8c0190fd904de00c8136829f0064141414980320a22096c0190ac1049600c855e8247006429e41038032148a07bc01909ed03ae00c84e481d3006426e40d58032136205fc01909a902ae00c84ba8133006425240698032126a01fc019092d00ee00c8148805f006420d402b803200ba013c7372b09008612c8649283d00660ab8027272e0064010809502ae009c0928437299e1d1c0188749007601a414e86cb0d8a1af4367802b1c4e1164178402b807e009c0ab8125086e533c3a380310e9200ec034829d2e22055c09282190436026410a8437299e00ac166877880570084015817f043602ac10b82630f9a424c86182d104c902ae10d8219020a4292034c0270f0601a204cc82304ae098c8c0406982ae11f4013403f82ae009c23e802707da055c10d8019004208640d8803b02ae009c0928437299e1d1c0188749007e1e0c14e403f82ae009c0928437299e1aac36586c50d7a086c00c802b0d9e1f343ec84b70d3e389cab98581039e55ac94388432bfa54d201dc1570436006401082190dc2081c1b28563007d009e10d8219004e00ec034809904aa09849234099843608641c14069804e00ec2f1846d02ae087410c86d306462ce413680ab189e4ecc21d875f29a100ee013803b013201a43704099815602641ef8b0706921b6c1f58027004200ac53b817f02ba086c00c8021043202540459093049a424204cc02708da1b82034c15705ea0a1a01dc027063e4f24013c099004e01a401d81cd017e048c41681cd01560fac246403b8132009c03481570d8a1af410d80190056086407480d50d9a03ac1b2803b10861ce4286814f02aa19c4af240e9813201a41f283eb017e))) (q (ReplayFast.packedGroup 6 0x3d3c05981bd199d174e68a8cab0e9e340c3b480bd0f6258c40de85c704d2333c09e91ee884301e421045cb8b7e08140fc83f1055630d22dfc55f0b7e07dc68945bf841e157a2d6c43f1f5d0e9e1f6887e86d3157c1b483a70b17324c0f58d128b0b53c44be43a79afa0fc468985851aa210c46a8827b08720fb469795eb08163714b67823b074e368a2c2c3f10b034e8c08c436986d2159610281f918690da60fc856506d115e6144940e86d30fc471d82ab197e32ac6858d17086209ec44284e5281e3d3c0598ccf1cca0da44e9456587e232fc9d78d030556345c2b193a31a29158e442858f0e9a1c222b0c01b27f239922afcde503f233b22a9c32b272d150e21c854187da5bba29ece0d0ea6354a291c90104a913de63283cb18b10ab613996cc85470a8c156841e89d313a405e80bb188d13a66a280b91909139665f8d0319ea32aa24dc74d0e9e35121f8c49b07e207dc5e14415900226cc20a44b790a6514a235c887111e3892021c0431141117e0219554882b010c35943f1882a126c5fd83f108be594c60d8bc308d612dc9d7874f17a1117e1f8849b17f6139403c845e89cb126c60783f117f6105460d874d08be12de22c8439281a5774b2895df2bd611ec059812107d22f445f8830117da2f92235c1eb17550fc624d841517b20fc422fcbab03d62f0a1f8cbc32cc2036c60e867f07e257fc60d43f191060c4c3ba83f108be303c13d846a8937126c25b44dd9a2a220c68b44d997c658eca1844d58656116413f835f0b4e1e3c3f4872d1df90d7e21b835e898f1d34a2044b783fa12da25dc65f0ffe5ca225bc1f1186912ce3ba83f18e9a164418994750f8e0fcc1f893c689630c1c13d8766894b2014404810289372f5c20a44979a2e34546818cbf1106198cb86448daae616e407b4487a876225c91f4237894208da242c3290e61120e294947c890322446f3446d86763f82235d3af17a11086442888d1c49106e1868d60882b105460c81f11a2510560fc820b1785103e22d8cfe87f7048475743f584460f2c934404f81aa013a1c9c737138d0e4645d878b104a20ac06a814f0e661f821c0c4592831014e117954d00a504e609c941e86cb0c9c1f494a886bf0cb4b8842f58d3600a20a0c6f50771010e0a0820500850b361cb825d073909b609688470e6622f40174043808605040f58a9883e719bc17a41e9898214842ce90768283010c0a081f316e207a45bd860f142e09b41668b8e84db010c0a08a9903e62dc40f48b7b0c1e285c52a82ab04d907a6021814103d2285c1668b8f05e359a408c42cd808605040f98b710cbe2a640e08487090a19fc16685e1139627741788b35084e221c73288611c462bf43fe880f07210bc624284870086050454c81c103e62dc433f85e11202277452a84391a5e4e5cadd845916222b8c3d38b89065a2b1406d81be83d305040f442cd8382121c24282f083e7010c0a08a9906be05040218a550ce20d940f98043028229541668a1686f305e41444365a50e2cd21afc04302822a64021814114aa04fc0f88a1685fb1e3c08c42cf8b3a3dca0a0c14107010a2606180c7005503be87591b101de4be2106c4cd2c49050614481410d2a083421c848109061a4c1678a230e6a2844af58611054a27ac4fc818302d248ac91784fd24610b3e30981f515261cd4552420d859e08340fa8a78859f083c4ff4141841e196c24284870d1e0a2417e89cb129e07040a082cf1c7629e217ec1410d2a196c17e8e3b03b604fc21088610ffa3e4c1078b21165a3abc3088b1a85fb050410782ce82831a4c34a868f0cb6120424384850a5605041c987470e9a106c207835f129e25442a180b32cd6590c9d683fb06ca182c7328af9155e0bf421f8fd086bf103c34786950d26106c0a0852b03822a940e0846b275a1a5420a805109661bac545865b0d2a0fd443087fd0c1639941af813d06f111aea128e3b041e2ad2207c68f0d2a1a4c32d8481090e121420780b30a8625444a784811ff5103e34786950d26106c32d83930e9a0504b35964307f60d94732840e86cb59ac55e8b75034a0d9220dc65b0282120424384851396274c4a789550a8602cc20a43fb96ee2c0c1fd8ace882b590c0e0865b082a299c53883fb887e59641fd4415acd62a2a1bcc3eb06f10fee24084870ffe39941efd4950b990d7e57c882d10890b3e167835f07be19e439a8a7887bf1a2432d8481090e121439a8b27164229e43398f4f03822bc44a7882d0ffe257c2e6812110be4eaa1afc2cf16ca2cf45bb867303b2503c30b928701862d44098818107da35ac01542cf859e0aac5c1860b16ed0a26144835e804316ac010435f87be184c10781f914f20d7c71d89ea87bf221433b83fb16b20f7c105820f14222cb471d8f4f16d6399457c43df8cb6121c24283de87f719dc32d8487090a0fec1efc3df13950fee442869302822b0421f865b090212141fd8543016608640eb867116d618647328a11027a2be21fdc65b0cee121c242895107bf253c0e08a928727120424384850a8225544e98a4d10c50d7e549860b15150b3e596860b164d0a261c988850cee196c0e18487090a0b3c71d81db284a59ac7c98421081202cc3fe88611396253c0e0894505110b3e1c983df0c2e2214167813d02663d3cb2180b306be0f9c0da81bb02f6011401580c103f2) (q (ReplayFast.packedGroup 6 0x58a47c9438b8b6a58921b1c52500750ab61568264861f4ee40cb83d926a50b1600082c483e7130480341d39e7658920bbc17b02ed072606081c8803705ec30080750365006634680190d4617e410281f900364e8c61c88890e6a30ea00dc68d003217e4351820503f24e8c61c873518760fb443f8c27003627749dd865b0ac630c40f982631866185c0e982a484c716d43378c0c83a71cd461d93a318720fb443f8c270b9e30ac11d838b03a507ce1318c29085a21843fe969300521a1c0f94019861e0064aef8f68861f0c3c00c95df041e07e41dd8363077f2214679430f80320e9c1874339899a1812187c20f03f20064187966719e50c3e21f81db041e07e46758369198e1ffc9d78ce9067233c43a686570b321a3433b830f0c2e0c04152961b0e4e1d5434384c1045a113c19d83cb2bce1ac4090863927550ce621f80190a820ce21b1c32904fe1a24230878d0d4e20e441b8efc867307e4107843f03b633ac00c832906d2331c1878cf30f1a3cb2187c6770b5a006413f868d0ffe399421686171396274415293b712160d8c116883502fa11741f28b4d077e132419c830e86c716b421f844f067621cc40784c9061e4eac0eb86390c6e0304301817782ee00aa187c43f024204c41b1802b0442030415e4019861e00641f8846b0d1a2234a65446b834a082c0fc8421910a2f221f8c30f00324e8c0fc8735073322144468d1c843f05dc09881b480330c3c10581f900320da45da93af03f2082c5df868d0e6a2f242b194cb065a57f2071c41d083d00660fc820b061e038c5da8bb7041607e49d78bbf0e6a2f2434384530cee1a342b194cb065a0d7c10f8bb908fa2f0419d83c70b6a006435840e3861e4e8c71d873503f24ebc0718cbb1a0e342466585611a01038e18793a31c761cd40fc80e31a22343c2b18cbc81c70c3c39a81f901c632cc6628e650cee272c9db8617054a1304ac68cb5089e21cc43a880f0ede1324a85863907323cea071c65b01c50b3601581811ad5038e2c7830f27460fb439a81f9275e1a341f88cd51a3a10b473283130e9a272c4e98ebf06ce24444aa876f059a02cc06085470a3a5b64b1580e2859b0c3c9d18735275e1a3410c86390c765b6421085b10ae6542cac69625101e33940ad844b06760b32210d3ef0837185c15243f18d0e07e49d7868d0cee158c2298cd31cca272c30b93b7054a21cc43a84c1101e1dbcab785ff09925b6431c8399a9ae0862187c30f03f2083c1cc83bb911a33c21ccc8852cd233ca187cf690b5a0c3c0fc820f198e3da41cc8cf30d124ebc67486590b1e10fc0ed8ceb196e1a342168e650ffe27444e9890b12aa59a4678874d062651d4b0d876f0e4e20e4116833b0d124ebc21f882d110210341dd93ab03ae18e431d85ff156e15ccb6c43bb9d0610b42d681212bce0d8c1e3822110960eec05980c10a8e00ac28e962b2cdd0eee21f81db275e18d4162439983f24ebc1078ce9087e076c6758cb706d2331c0fc820f08a6158c10f8cf086d316b4187d3db0266590c31c80c1005605ec106421f8cee39944e58617276e0a942d2828283a70c3c3ba88c70035074602389968393031401541398b7204e205fc0bf06020fc49cb80bf0602074c0e481d10d06169c3c79503077634a43f4821f298d074e1f880bf1a7616fa0e8c0bf063e02fc1918de6839302fc18f841b017d045e1cc89de817f0fc421084970aa6108424b846b06d2126c26e866b08b207241f886a107da4e5cb04869d0b52597c20184050c82190c274954d03a2582c2ac95a7037206ec08b81d30312201c40180bf0d7e0b8c39c82e7215907463fe84330cce0fc427b853d0bb6159c090874710ca275446581d103d6139229ec4a90bae3e6a27bd6770ace4f448b9804b037513a64248233109d1376210849708b2584c1f8449b8842125c23581c907e20fb443f80d309d21da4a0e84dd093614f226ed17503d6137224bc4971cd20da2272c0b91955125e1b48a8108420da4350858908d6125c2c584e5110613da2c5c1eb1a2913de21984e503d632fcb248d0289cb07ac68b449787e2116c3428df32c12573c21b81eb1a06342c66788cd195511ae1b48e6906d21084235845907e20fb49cb887f065634bcb2f8c4701a613a43b48c95190a1d4c8ba9155110613dc2bf8c9688d70da4734836907e210842358bd718a2325c6428c3501b61394441849689cb12cc24bca81192911aeb308df318a231642168c350382114406d96611be631642a5876f08b615fcb048c65086e0cec7e68c4688430fc41b48421283a125c73484e508d6221caff8203192d1396101858b0b96540c33684e48b9707dc68a458b89ca07dc336945d084e340c3768cf8892f37a47348ced092e220c6f395ff0b15125e67684970b1707ac63844978cda540c6278d8d085a19b46ea8de71d7e51743948dce8843108454083688843108424b820309cb07dc61a4497884231c40f58cec8843108424b846b1bce220c6f4449788420da41f88c4f092e162c0fb8e6909c9162e734858a892f313c33693af043202cc2c581f7092d162e6b08de71b1a37a46ea877525111086b3083698842162c2df846506d20fc421c8541023210860fc8205186a172c2df846503f20da41f884390842150471d8d0b1a2a0e9c2cc8cab007a1d3c1f689d311f2229c3e585d3281e) (ReplayFast.packedGroup 6 0x1b5636a86db04d2093c96c46dba51e097492146d5a686499412992b88cc3198436a825d04e6430236ad2d904b6443a332c6650daa099c134910e8dab438c13593428ccb49949478273215d156633285590db9199627384f309ea43b2330d34321c6097c95c462fa20e138487c45e980aa12aa2e9c223195915f6656822319a1149e4ed800886871bbcb3a876a826b0d0c09a961e89ab4ac46909324898f07848c2442587ca55821c9c3092c090e266c0823b1b990c16af689e0834b10940d242dd92525b22126c3dd01dd060e3068dd082d756bc79d86870f76074a0acc449193104be1e78ce081df0cf4b68400f82d604bc54080ef05ba03bca38800f11061d34259824d2bbe0c14332400f81de003c39a815881df19b4aeb800f801e5194077838905b903be00785a72a0603bc19584d50a4e1e3c07094c707261fa2077c00f2a06169caff8183098e10dc1968229081a53d4afe82a50dc6174c04e858d092603ba263c5a70306034c36d94f5054a1634249915d095a0ee400994730d6a133ca994389abfe003e0078bd705bb2e9c0f58bbe801f1c1c0078bd728e1003e05f82dd0cf62f5c3a68883049a577c2c88665001e0c160f58b9c85bb02fc5eb81590d0a3324207874d03061974a0e82dd17322e745cf83050cfa114406d87ff2c7a5ca216ec65d03d62edc05d87ff2e52273416e4305973205a45d0424d8ed2034c36d917483072f040f58ba882b32ec40f58bc8825f04bc540816a826f509c315412f82d6060c1828bf707122eec60094e3296a19b421f8745018a02cc341945d054a1b54331874d09662f540978bf91c9253342f48bdf01ee10b4b8a81591396274c3b793b712aa388c263880f0a3a09342c380bf139e01fc70a928d17d504be3a280b30cda16443a680c10386124c097833f12a210b49db8bdf1c46596c0758137101e1dbc5f580e1102e02fcb3784cd2add0e26b3094b4860b0c14a7181f70b2252d4336945d054a1a0c3a280b32b9e109c447833f09262f020d2c1a52be9060e0b594e303062fdc182c1f7177d060ea5a866d0ed21d341828bcb17760c741c486d52bae15fc05f8beb030605a4a0e8333242d0e2618e80bd0b2210c4a5a866d1d7e1ec4a2e96ac860b1d343318427111e0c9433089d311f207dc5d99631017a3afc134829e834b5a94182416ba96e04646088bc50d4610e41c48bd3065a0694610835f2bfa577c5f98be717b6036c6aa8c1902d615f4152809d1aad0e260e08753017a10c4af5964f17e62f6c226827b01b60c1c258958f11e6233c47f957705ae30841c487988b070f4c15844b38cc61d3425980e70c5d149e34185a70f1e149c2c146f5879e0f4c5ee46ed8e661d743f546e3a7d621f43f546e18cfa02fa332cb990cca2ed236ed35d09de441a352c19b0d491b6e05e80bb17351b5636a8c01111e308a36ac883110e2ffa369c6630cc11b46399802e8d9f580c1ed46cd81661b2e3a7803d29e217ca364c4a50fc11aae21a95ea82bf05840af8cd688270c0cb064377882610141bb45f3863206f2210c3810d650fe62fe884487033da40fc820b07021cd421043818e6a1aac0fc820b179208145cc843907022f1c0fc820b00322ecc3a8831d0b1e19dc1028b99017a196401e84310f62261475f89cb27820fe427693b70ede21cc5de880f0982542c79d86391de90e06195820507022e62096c5f302591b1618b81bc8d7b1d4c65746bb88ba527a293c7e90fce149c399876a809f000402743bf91220efa355cf690e6a1aaa1edc44b07b51aae35586b383f2082c5df43db84760f6a358c51d0d1d1abe34694ca8d571aac356c20b259107be5cf81ef176d1aae00c820b0d4e221467a86a983f22eca353c1f917911a7e021893e883b14f408142bd887e0af2058c41d016112ce44184b2898f198c2634185835a0612330c88f0cc117a621f85e88d1f070cb9944e59112139227bc44709ed1a263ce96be881f10d4207467980de25ea33ac687279d0a7e212829e8ad319a42b441578876055a222c4450892111c66246618e9a5cfa20ac7ef08290c1621283048c9b1d346ac464b8bf62024017404f84fe013a324c5cf02d5038e31480e28c332154b5b43a1815e0e8415f42bd9e2a032c15e461382ee181a1a2c489222908fe8c191a304a6465a0a5d1a321a203948a4404f847e013c0a5841e809f0d14120804e8c07097495345e9a99a07222f1c04b008e176a2ebc07100ea58420bfd50f019e05fa161d701058505feb8c817e8ba7556ca398c60891706ec4cd851688e314442388518842320c4108447180965902156c47109160974134924684cb099415690e704be4af2245c48b2529172e35a895a8acf19342b345bf8d821ce22bec6870e6e169426087e90fd65ce43c380d484971fc41254077a9ae01dc19c42bd857a15f42f4458b9daa51cc0aa457d85861bcc15e45678c961fe420f44838c9e4fbc01440b18056072405842818502120a2b0d3fb2e51156627c84ed21d5154e4488885111a37ba2a3c49b01ed150608184cb09b914f64048733109d1496396814e89ef11242218ce489cb166438444dd8a4216842be43c18b421a1c2608737078207a2064c0c90f55132667b86191779126e0e2968a892f0cd4438447d912e50ec0eb446b864a0c4466143f1898256321ddc3bb1cf50f6631c93a08777))))) (q (q (q (ReplayFast.packedGroup 6 0x110e0fc84428947372c1028c270e1a30ea221c0d105fe110c87083808887106c32b8dcb0b320c740b7870102450e063658dca868f0d1c278434583f20bfe1028c28837b571c8bd81ba81330fb40dc4021841e02641c08659041e58b4315875313a625540de8021091e04fc73d81db127a124420480b30d621522010d62d0042083c1c081bd05fe034422181f9198e187465b87ff017a163c48f851d0689110e107838101a207e405e844285ff0a9417f8617091d06f61c0820f0c56274c47c87532c5a0344091848f027e24f405981f9037a331a247c1f919d5123613d848e8887331c3658cf0871f10a4111838e883356bca8b42ff827e16d417f893c87030084387436b888650020ded24f03790bee2db84a70156168424640218042083c04cc1f9194500860fc962d05f6083c04c8ceb00420a942ca83808133083c068962d05f6331c33985a103b2148446087ff1cca27444e9890b11f210a42d081d90ce61a349278223001204042ca8413037a38ac1528cb70e8e0f2c55d9647083208b406184a301320daa1c7c3cb2e410e0610780d1198e0becb1681d9045e088c00485ab054a185c675966b0aaa39ec3088cec85f707e4107962d0ce6070c678831d0b32196c0b7876f05f632dc3868309071e02cc34583812cd64fd40ee811b08022204416960085f7083c678803d13a623e42cc831d0cb605bc3b7874f01a2331cb16856503b219cc9fa81dd0262100420280f7066e0bea2b2c0b30be512a622a84511acd123e181966289171ca4171413582ea04d2244c3e502f206da167c2a50e8e0b3a1bbc08503710dae1f2874308ba0dac01542ff827e19c4a8285db100e57ca142c33108f5050e0a184a90bbd098e21183c902b1048e30580be81df082c0fc8bc081a3196c0918f6909123d3c1a480d104c6590cb6b9559027a0fac07785e50e7503462448f4f2c864f6c31b8639027a10f41f5854703760114a8980d1050a06d41ba85fb05fe12242a383eb027a06d41ba96431e9e55640dd951327b618ec091868d0ed20facb6c84190f2e192c1bb42ffad9e1eec20582fe8913048cb16438f841e33ca08bc1171c29048e1a481230992116421a8cfe8337082c5dc41238e36048a0b7c43129cd048e1f3843503f20d24207812302de0e3c131965f2bd6179420585850ffa12244e593b70915048e0fc840f0c9a1aec647803d13964edc09186ad0f4e1cba091c1f90d76323c01e89cb276e1d3c207843107ce10d422c94a9071e0c0401881230d260b8c9e087270e521dbc152819b0aca122e3058d111c2a33720cdc64d0266081461d8c2b089e21cc0f484c1091e203c2454123867a5384aa081231e923d4c0cd46bb840a3092352c2051865193633b872e85ff0bfc29e80aa8a8f04f421e81c3067a117439f8630895f19346a5448f812606043c980f70d36034a1bbc48f027a10f4b4f967b06ee102c02495b101ee1ad48e79191066e1e3c17f448f827a10f419e83dd2d3d1226257965718490d163c7848e84cf099c1a290e684cf099cb78926884cf099c244929486eb590c7a795592dae0622167c521059d078e34385210a8d066e19e86bb00020dd208fc6a50336047c0f145859e9216141c18f1a8e7f55040914585a90a3d22264c26303f2082ca378e490c162f021c1c6b90d6a20ea1c0c8510d16568a131c0bf0706098c0fc852b070237cc38e80190b0a1cbc442820509911cbe1028c3a8b0b0064295871b0701132667a8c2484c707e413144818bf6132408187330eb61faa20ec10309910efe29085a10d0e137455b84cb073300fc55d426387061c7413183be85c7229401e42638032098c102871b1861098e39a801907ce3d3c131841d073100be39687d50fb60b8c01743998732161415282050901161600c869b03d203643b782051876309433b83070779120630b8c32883b14f413185fb0d0e16841e0841d020651ccaf084dd2b0a132c01f83b6877f0e0c21a871d0d1a10841f483bf08f2102c3518f6f090113263f387e90e5a00fa240c3c109910efe210868d00321a8ca6583bf281e02cc1844201978e080461c43bf84162eca184c27b0612161401e4383817e54c4240871d041e0e0c39781f9077d1cbe38781f90c391c3e10781f919d1187600c90108aa7029c01544c98992185c30e8bc0880f32a430b8ca4870717ec4168383080e1dfc325802f0e662112240c72f111a12042fd953108420fac2a984070e1e2c32397c72f017d1cc667a8cae8e5f083c38e81f90032328c7b4962d1e9e484a38ec6ad03f232ca356c6ad03f21c741328e3b197a1c6c00c860b197d1c760fc820f196d10762d083eb0bf61074758471b886a232238cc3eb0e2b0e0c58684070efe192a1d4d3db0c7a04f40e183e7086a115c19e83a9054655ea132c1f9040a309a0fac1f50402309a0f2c1e52b820992387c80902b9135611d84d48e1b1d3c2724709808a53a2383c30b079e0562380c76f03d1122e245884a8dc747941aa835924a659cc98e42df85be4ff2147c33b085224b414789092e4119be19d844b2e1101a63378068851f24ac496855d27760a3a36ed617053510ae215827b27ce088c3a795f0872705a4b518ce686d705d4b074351885a4eec1a8428d84f61d3c146434b8a3a12441b5428d8dba0d2c14683928dbb4f741a796a905351b6e00b80130311) (ReplayFast.packedGroup 6 0x272c30685cd006612ea0f7c65f0ffe14cc29a81ee83f30f941bb810c83eb197c3ff81f512d6253c4b189cb0b9a14dc25d41f58cbe1ffc297852d03df0f7c25d419b8cbe1ffc4b093bb0bc2173429884ba825311440e0842d02d20cec40b8ce727ee234446a88d31136240c48a82d30ef5048e091817502f20722091c01507ca030405993af1bae10fc0ed8ddf0b5a048c45981b5026206e418e8085277a0432091c65f0ffe25849dd85e1097614c409485cc81df00546b180db059a59f46d740d1a84a377a052cbd70079028e1118d30807b005408c4019802a346c6c083891b9a036c12b4015841e081400a946f002a00f400c807904161abc05280a3275e503c36681ee814b03441b281f481471abc11380bf0c1603bc90180b30d96577c0f7403d8032005410580a30ce64a1c21c8957014a00f40e186950a42066c09180be833700f40518673275e10e44ab81f90a4202942d088c10c1603bc0cd859502720a920cdc2ff0011048e343825902aa162c17a849a8147029405192c9044e02fc34a81f9050a0cb41af84070335029610586af259202949d786b3048a028e05186a680333da400ac2bf06121a5400a83a70d2a00549d181f9024630cc34a8265073230c40518c3b002a006405f8dcb09ca184416743998d2a005405181f91876158c9d18dca86130afc20d82bf03f21a5400a93af284a006405f83090c163402184c1f90d2a0054a1280a30246344465e85632746343a091c695002a006409142bfac5a1a5400a8019061202fa120c52129a903560e1878f0731013e21f81c30bee1e3c194827f08ba12dc1ee8241009e035415f441b8d2a0e9c00a43998d0e3edc07084dd0b4219cc29084830936132c32982890b760e62203c30d102e1352142c69504162efc67a828487eb148434384832e760efa1bac68f017d0c4e7cf840b11760fac41588251f82053a051c313014658b218cc31b064a32ba189c20f01461a541898019002a3da2189c0bf01461a547b4801506135094305848e850b1a5400a8bb2844f1a5421080190029028ea0e80a281a31a5400a80d103eb07e45db41ef8d2a005435440a3841607d496480a3044e07d401e95770d2a4ebc35986af03f20c4c5db842d03de0d9a113d46f03eb587405141ef8ede30ba052c695002a07e45d98bc7061233d4059940f0d65028eabb845b0d1630bcb3e82270ede203c05184390509028e34a801501a207bc05180a507ea0c6421581f486c70dd40da4237a7461c6a09cc7370b5608dc25081390a2201d4144947b06c65bda1fdd5e92ad2092a0efd4fd2b8e077a136ce3f22f63ce206cc0d902063eda074c75701d2519c13643f597362e845ce86cf07650f7619489d886d71684004432fa83a22ec41585a1104a0e44197836a87670f2c236439582ee3204015435d88520d721c9c33b04f6088c1e58920870710a424641f583ea521a1c0c303044609ec225833b07964f7442b892086d700fc1b542ff85fe088c5d9436b8fce1fac3bf86d086bb1ffc3a98560868b124c152430b8e661faa17fc03d176d0b8e12585bf10190b7e66186d319750b3611d825682af0f740ab42a388460c2cb17425786760f2c12b428382ee0262133c5bd0c2508063a683c927bd045e40b8116814b0294100402f8e6600ba12bc44d0725091644184b283d3108c1b5400180020a8a0b5c4470951014e38e8d5a807b0d2426440218aa2095a00ac01502d6008471d81f90d7500560fc802102d638ec00a803d03d20344029820507da1cdc18b822308d20fd4156826724b630ac1d880910656115c1d98394807b00849cb80d1004205ac71d82ff0042005419580d102d6014c1f682a50446184434980bf001219243ef82ac802b00840b58e3b1b961d3c1f681e901a206f4111801507ea4a6c141882f05be516a00ac02102d638ec6e5803d13a623e40f484290e9e088c18c829b07fa03441f681bd13a2242c1228015059a0a0c09a831d05c6128a18ec181279600aa171c02102d638ec0f4838101661e4a166c3cb2e4249941ae87fd07f61da2141c205185509166e58319054a1a4c24541e981a200840b58e3b068905ae0b591f703f205ac0f480d1193e00841f686bb087201e4af58c9d19420df411d83cb257a3b94122872d04cd07a60b58caf0b320084141843901a2327c34683ed055632c433b8e651396274c203860b276e229c65587a7043e32740b78459194e1da423a837d0e9a0c043e587c70e4e1dbc33286d503020b940f442838d7605ae0fc8021050610e41f6816b01a23334af5837d07ea3372141c16b03f21a920b5c16b0836008406883ed08d21ddc39b824b0dee0a0c21c82ab00f256ec1c1864905590a0e20d816b00421ddc06883ed0e6e092c377860b017e0f04069820503f24384ae18c3082d707e40b541e98a525b620b5c0210886106c0b581e91cca274c47c89d11216272c9db87ff0556347433b82cd198633d42298d070b3a0a0c09142cd88520fb421c845908ee0c0411196311a0e19cca0793ab01660484b38829883d3106c221816b1cca274c47c89d112161ffc01083ed063a048c10f816f09825634111838f2c62336a0b7c1d9281e030c166416b80420aac1f684390cae03446698cd50e1a166418e874f0e3a05bc17184590ede1c9c305847706fa333c0f484c10ed2563436a82e502d5)) (q (ReplayFast.packedGroup 6 0xd046ae40a3802a00b462780192c86051c08c878f06520fac09e8fa7087a04ac1b98e790576201429287e2809f221c16d402d97ae005400c802d007a150c6c780ef005b00646a08015003202d4016888703ee507468d402d802a013c05a842d003200b405184851e1203a46708cad07920c6c15880d102b234343fe8d1b027e528c3208c6a81d307dc05a40a3814607dca0e801519c232b468281371a35028e00a842d06da07dc68d8ce11a0a198c0b394252e5500b600a80a31e1203a40fb8d190632338465683c903d21d3c15880d1125e34343fe88a7027e3abc67d85970e5200b2074d3af014700542168f0903ee34646708d05064a028a027c015016a00640278887023229f413b404f802a0f9400c80b5007a29f4486804f090a07dc92785d307a60ac468696d324d1013e00a8019016a00f402781f7018f32b468283d3018d0346216846f05b618b414740c786361d4c05e829f0c5502d600a801901a234cc01e80c7026a375c0748015018e00640688cef002a36bc2268169067634cca0e8ded102e5bb405a4135802a36bc19d8753017a04d43fe87ff1bbe54143208c6b1bda205c22796ed0d8a23e448b839702d233ba09ac0151b5e3954094c9d112160e3a074c7fd0ffe377c09f81432a0a0bec2ef40c7802a03446998019007a04a46eb822307ca17943c785a10736031c00a8ddf03061cdc1fd40c781d204d2013c0150b4219cc6ef84bb0e8e2aecb2387e1018e1ccc0134135826a04e409f85a11296031c14482eb091104a600a83e50ea602f409489d31caa12ec3fe8ddf2bd204fc6e885df0b1a12442a2895911fa1b12094c0bd0ea6048e47c86c481a3005400c843f19de00f41b684851bda375c33181231b5e1e3c09487ff01a104a600a8169102e0cec22a832902525c0cb768747072e2464b94412982d20cec3f187472e52272c467891119ce40a41ce41238032013c01e401997ae005400c812300a6330400a8e491aee4f6c32a8f4f1ae2590c05981f71ac60aac11b8d811afe1a243a6859102ca357c70a89dd12a64eec2a285c510b9048e00c812902460aac0bc8237007905e600a8d8719a236a406d8ce727ee23543ba89031b4e4e8c0df8d2a82cf509c4304123802a04a400c8123087a04f40b381192756076cb2186370c7605e421381f71a363384443870682f300541168cef1bda377c06d93f70ede2adc2d2828682cf0064094812307d604f42f283630032048c189803c825332e4094416587520932094c01507ca0064091843d027a0cf431881192c864f6cb6d86370c76129455b81b5037616940bc8096824700547af40ef802a22aa052d11d0e9e1d346a140a38cc6080200cc0a52bfe005405280a3003211942168f6b19820c44091813f01de221c68d81b119c20ceca128cad02ca09ec3318753017a5674258958f0ffa23ec31982dd0bbd03be00a8123027e028c660801906220294a128cad19ea34140948d1b04c633841f2813501de59aa094c465065d048e00a80a31982006418880a508ca34343ff8123110e346c0948cad04f656740b2c32f1a0904a600a80a30032029409188871a36343400a83910b4a183467d4123802a343466083111ed6160a052c0a3003211941a48123027e04a4b30923f284a11140cd80b3062a0ccc0b28cc519863274131874f196a0f9405281bb05be1da402286e3053d0596b30819b284a059468e8caf04c633d467180a51a0d0596b30819b284a10b40b28263208a27744f2893105961e040b380a51941059673481648253005409f8465085a3dac6608d190622223ca12966b195a0ccc059827b0e9e5ac40d283591dc60a32091c0a30032048cb308445033604a465e846b0b05066e44788871a3904a600c80a30246598409482a282cf05940b387311a0d059e822824513ba1e046534165996233d46844129925624b49db93bb1cca34448228d0e824700547b58d0d198234643ff865f0622223c1e982da814b04fc052923e81df06ec0da8071051102961f28122814707dc00c4033838210b419d83ff19cd00665eb8015014a10b41a48033087238ec9d193971a5e0aac1f695eb060211041be8019014633046868cad19c2174c3ff83cb1e860e4a051c01501461ffc6bb8dbf016f036c09440a3802a02dc06d80a3025236fa05bc0151abe34940b4833b102e0f2c05ac38f1b0a0e5a051c0150cbe16cc0e0867b085a036c0948d31008609ec36e959d0e8e36ec339940f250e02cc090841311e623dc4a789630a3a17342489730808700540514033802a33bc6b181c10cfa036c22880ef1bda00cc699830704f604a46d783e5008659ac6ef85b30ffe56746eb867327ea07740908403080202d432f87ff12c20d442f0834b0b99010e00a80a519de358c06d80ef1bda00cc6998307025236bc1f28043016e377c09f8123826a0de40da40b7802a02cc6b180db006634cc183827b08a210b43ff865f2cba1d1c05b890129de1dbc2d08fa2816f23d41b040b591a22404b4381e6808700540598d631a6609ec1838cef08a2036c0e0842d1bae3dfc3a9959d2b1e1ffc1a783531bbe04fc8bc4033802a03bc6f68d6329da005421f81db1bbe197c3ff85b3275e375c22880db0cfa070459881291b5e048c0eb8121033622cc46881e702b605940b381f503f202dc05a8043127e07bc4b5894f12c6) (q (ReplayFast.packedGroup 6 0x5e60bc81fd03c50ca67248ba2826b171c09a431d910e04ea18cc0bd0ea63ef42584315801254a4ba090bc86270c4c27a84f309b643ea189c62f09f2138c9bb42ed8c720bb2187c6f529f62f7a17fc4011fa1065e17f830f032e0d5a17fc30f05fe13ac26990fa85ff43b426f935485cf0f6406b41439a0e050c172c1f1001d050e0a182e71a0e1a040fd82e485cf3834683802d05cb07ac64441558b6a16f40aa42ad901653620f2c69109de138c97b41bd83fa060e612818303ee30fa0c1c183037a0b943348c450d421cd4623860d0b4631020dec2ad1886079462581f11736060c62684550cfe0b9c3a6939707da1a841808589181230f422c965f03790b9e0f2888318950b96b258182855b39a40c141e59502060a0dec4592c121a842018405037a0b9417385a3074618dc31d94172a362b444e741bd864e06f422c86a11a5e50742cf832b064e1da415681e510920bfc18a859285ff1ba428786832b9e0b8a0f2c2ad0ed207342c982ff03c90ab63b482ad0daa0bfe189888305fd0c5618982fb03d61d346214313989607ac657405382ca014a188c6b7084a0fc4175896c8613089c0f58276854705a40f58258850305ac0f5821884af06c40f58182843f01ec0f58183044605aa0b2c32b0079053e11681eb02e502c6adf8cd92b8245ec3304053807a0cb4063843929b62324063843929b656ec140802d029e38ec12b82a1007a0cb4151830900a60df411183cb06760c4489a821f0cbe0d740b28957018615e40bb962b01610c461f694da818303040bb85f0861302cc05e940f02c90bfe257874f0ea6384a17ec74f18850bee3a6874f194d0bd635e8d0685e3312c3a98c8885d7011c022839e85bf41ac080910885bb4ebc5d142dba75e1a8a169c42727bd0b3e286804b2b0906860d082b0844b172411288db053d04d62769407126504b666981350259005600a85d2825f0054097400f802a003a08ac01502290b3600a8f4a856f005415b42cb802a5cba162c01520590afe00a95708577005478442b1802a3a4a155c01517890aa600a8bd28547005469242a1802a330214fc0150c410a3e00a8624851b005430f4285802a189a140c0151abd09de00a8c6684cf00546dd4265802a36da131c0151c11096600a8d0c84af00546bb424d802a37fa122c0151a2508de00a8c36845b00546824227802a338210cc01519a1083e00a8cee841b00545fe420b802a375a102c0151ba1080600a8d2a83f300546cc41f5802a2f9a0f7c015183107a600a8bf283c7005461041db802a2eb20e9c0151a6106c600a8cac835700546a341a5802a34ca0cdc0151a99060e00a8c4882f3005464d4173802a321a0b5c01518b505a600a8c8c82cf00542cd4165802a35c20acc01518a5053e00a8d7c828f00546b14143802a383a09fc0151a3504ee00a8e04826f03a49e14135802a369c33681352bae369209ac1f1005a2fa2096c1eb18b904ae4438de0825330ec1018cf2824b029cb874123819e4ea208cc66d27b6009a07bc89700aa1362071c4ad2876012c83440d180ea133a063c01502e501a64209258804f00b405f80ef00d239a40134069827e3e4c2da81db2cd65b040718403018603440d68c7900d220fc03a8604804f005400080c701de34cc2188d8f03b200b405f8cef038200f4b3480f70106358c0b580db04f6173c6d7833b023256643b78026823300546c78ddf0ffe04a469940ef805a02fc2ec8015018e000401680bf038634cc6c78dd7023203bc6ef41198ea602f425d812313a503be33880e91f25031e01680bf0bb2005401680bf05e203bc0634103802a5a3207bc6730e96038406f81e3082e0e52063c0150002031c0ec86730a4204642d088c1005a02fc1e08687038603541fa8029026a090424d85bb02061ccc6ba8289099a149c0fb807a818f031c077c01503ee5a32063c015000207dc06380ee81d3186409640e383b206cc9fa80c302ed0346338813f0b6a59ac2f183bb043e06d40bd82888163131c90340ad8aaa50ea051d0c925da03f48a24083802a3c1203dc0150af901de00a83171a65000601680bf0bb200542c08000804b00941334001805a02fc2ec8015000200b405f807702320ca409285ad0bee01ec420971e80f7005401680bf02ee087c0dc80f7005601d417e81d280ef00b405f80010b5a17dc7418177067200aa000c02d017e01dc41a882d08c601ec0928827106216b49d7843f03b6070c0a780831daa18a4051817b2c5604ac256800081473b5405680e2810700b405f8077106a16b421f828102ee028caa18083275606cc31c820d0c26025a041c0b1035e020a051c5ad005a02fc140817700ee01ec4138831029e007c41a843f036a06e405880751dca083406886390ace0774154847e80f700b405f85d9007901de01680bf087e070c0518ed500ee01ec10c81d7015a18f41ec817d035604dcb34846301d104de01680bf01461a1c03b82190c7217fc1ec8573087e075c0d48496814700b405f85ad087e0a040bb860505420f649d584cd0145038ea6b82c501c504d600a8dd103ee33ea000c01f107e5c5c00086fa8257181c26090072936159a074c41f0fe6212203dc17b00f61812068c1d30fae412a058c43f038604ec09880a30c9e038a051c13b026202c2016c0a3005a0fac00c8547027a17941b140b587d6) (ReplayFast.packedGroup 6 0xfac09380bb2261049e0938203198d087619e8075012e08741a8404f867a01d404b8351009e087633496890bc5013e1a88363035a0e0419e8391050e02fc13283eb07ca12d41e38085009e07dc1178c5f18aa31dc182844d0cfe0a94540821c854b1ffc1a2842d0cc621844e589d1276e253443982a5101e0c2c17385a718e9013e1c88c2d186204a41c7831f09ee1974027433d86c60d440d6835707320cf41c8439986f20cf6143833d017d0de60f58378872f080c1174395845e07dc618439198de07dc619435786a206bc334835706a219a41c081af00965a24005438f840630a43ff8c32801719a40054389a4f23a5c93741178c76045a1c0ce6906a10df60fb837b864609121bcc20319d50dde97d8e9726090db682092f686c704641a8c36307da0d440608f4f0bf10d461f6835086c70a2c1f683eb004e08521a9c4d10e550a3e268828e8697134424e431d89a2126218dc4d129150a36268828c850b1344142431989a212f2189c4d10971059e2688166854b13ec152430b8e520a92046c08d05490c162c682a48607165c15242fb892a0a9217ac61505490b5e27182a4859f136c15242cb89ae0a9215dc4f905490a8e27982a4854349dc1a94033889a00ca01fc687007d085610a85f88393062c0e440198592006213bc6eb059d09d637585e883cb0a940f2887d1e4509c627382a484cb177439a85f904ca1cd4136c027296d05a632f866702d1099613283eb0bba1cd4a5b42658bba1c5401e424d8c360a92122cc7503d633c2117cce903d631b2107c7f52cb5061e0e28186827b1a0418e40c785f60bd2060c0c70e36031c09e8ea3003607dc0d8831b0181031e2fc820f07ce095c0a780c7060e09ecace87fd2bd200f2107c69707d6095c15285f9029e031c18c82a283c352f4a8340fba19e43443d490d48147028c07d906483670c7c0d941c9838652d20d9c323061a359208ec11b023a05960d98164832307240c8819f213507268e28195210d065e2ac851b054904be29b8142821301d42b58339099d03ee08480fb22a1023e04782a4823f146418982a4820714540cb82a481b3047c15240c58ede0efa060c0c11e9e00b41228363086208b43a993db0caa083c06c82bb025e4f7a060c1b10392040c09e802d048a0d2c06280c0820706c40e4820f08ca17e206cc1030e3200f2059c03d1972089c72482590cbe06c421882a104f610e41f4871b2bfa11e41558301081a0f4404580b30476183c12285fb03ba0884b5d87fd10125974ace8747045a00bc0f089051152036408685890d91078613d83db2cfe09520eec275082623d447641bf836210c413d83491972089c03d8303079608ec059841311e623dc47f88ef04aa03b413a40b38166503c05440c780a652a4063416ba30a1c2489a41338392060c0b582230852014c13d917b0602033422b83e1056e08dc22881330012040420988f3119e23fc2ae83f702b605f437081e68267014c11b81c905920cc42d2801c819b05ac111842922f60b240428ee5026609dc1368381248d007602982c9013a072419881bf22f645dc00e95a7043e44942d080aa803b014c1649177013a072419887d708720bac04b8075003a505c0ee401d813a014c16481c9066200b405f82eb012e01d403884392b7606fc22887df0b120c0404280b32dae155c08693ab116222cc0d788ff12221814407822f03c2033400e422f83a60ecc10041e191ea09ec21882d7049e0a620dfc053013a10d41f382c922ee11440e081c903d61aac23c8ee508165b44b4f82150612053413d81bf086204cc480919904e245f2066c2a500a601d403780db09c246a200ec07100de46ac00e921f03c2064c155401d80ea08bc048806f2356004c00e80f325de03d4073933b22a609342fc81c9019909367a793db0b621f5ca0b422f80e2487c03791ab0026078411781c9000217e2117c22f00f6498a11cc5b507690816734800e830b0ccc64180b91a850596361800e82770f446c141178c861a72043c4ab097e12b203ec3ab00fa554404387250e461c7c4dc4087913e021c1d5807d2d220ec47fb8be0810f091c0438519030a0eac03e823902b60f1c350824d04ca04ec08b82052d222f840b287e90079021e1d581ad2dd6021a0c2c247075613440c28312853755dc01e421584ae0724351420b82e60ff4a5c41c9a74600f20d2d4f300a505ce229830510ed056618585a1083902c68ac91352a9a02c442b9156828f494c42b9256826709dc11d8158816b095c15b821f016a08dc13b838302d502d613d81eb085e089c10c82992bb223ca03bc31f00ed02ae1998173035502a605e822c81074eec47a843110ca3f9414d401b807a17e4a5b8673041618dc31c8027069600b409e843d016a0fac059855f0e320d8c09985f10a7a006c0dd81c9008a0694a89802b0ea610c40548083015656043dd82148107069410782cb038218fc31e814708c6020cb034363827a05f42f84361a3c61ecc8f2435d8cd20d5ea9d95ce86a755f492841878cd614840c34351804e17e21a5d643004d05ce05e80b902e50d061a0819f0322417a1a0d12d032a417219dc33b06f50cf6b12863907450cee3cf805529b10ce6334920085a319b41688ef8863b301434e4205863a081201fc75b0a8200fa0dec1bd05510cce05d80bd03050cbe13b81fd03d1)))) (q (q (ReplayFast.packedGroup 6 0x1e242cf810324965ab492892910672169c37386e924a6495c2e2953d008a0b0405241038096040a055c0cd001215c403a810d099e15cc0558fb7007902ae3c48f3f021249444c0924b019a0024086856b00ea133c2d8953d0fb201140239253058244cc8e5853f0156171c3478262821301d4084410d80ea1c5c9288109ad5a5474925410389560f1435a8108819b1e2479f82710546492c4c09250818b0a8401140b19346545a021c2d7010a010c05885ed240a0ec491b951704b6210492440bd9082494205cc107001102c6030818b016102d6a90831881630a3c4b294890625010e0c580428153171473094050509020e1d7920480a71cdc01e4043822a4962019c57b24a900be0a3925a803b0aecb62925104ea492a00cc0152ca601ea00ac053003a09ec1968257065a0cac03d802f002a0064019401d802a00cc017807b065a0cac00c957706560cb403d802f069200cc00e804307c200540298301010608dc06d81330b420024080810720de57848304083857e095c33380b9069a44d4af0918501ea0daa00ec015006600bc1a4807b065a0cac00c801d008716841cd401d865a014c0178033002a010c1a4832b06020fb40418257003a1ff43bb808d0152033405c80b48153429411d830881073b94603944a803b10b4184844b072500660298019017e0d243399287026215e40bd843903be0fb40df809902de036c8bb801d00ea00241679188808707040df82b6802b00bc111803300a601ec196832b002a036c12b8019017e34bca078673250e04c4144817b00a6115c02183cb047602a40fc403380f6020c3399287065a020c21c802f069201ec33981df00a60cac09080b105520aac06d8033017a1cdc09c81d10b16387205ec2ab0382088c029827b085a0f1c33783e303d100ce029808301620aac06d802f065a0aa4111827b08720d2403d867303be0cac04e808d0f2241bc2c5852106ea00cc65c81e881630cb4041802f00a607c40df4083805e10b41a4805300f60cb4180957702f2114c05881bd0446168402981bd06020e6c004810101ea020c19780bd07c605aa05ec0bd08e657aa05ec009020e42a2058c3d50552076c13d80b90cce0d32017c02f016202f420781e303e204fa05ec0b10d56014c22980b1005e01ec196832b06021a8c33980bd03d20aac154823b0382036c33f827b0862095448089051136235c0f382cd071a05cc2fd80c4817b1a8c0f880b2816300bc0fa81f1043100be0178053003202fc03d81d9281e030c0bb94df026200ac2d08687099a53e4054c06f013100be140807b0b42014cb2f8457061208ec196825707ce0a9403d832b060200bc04180091c66044c08192d3256a09cc85e853d2b61020e13d810101ea0a64b328254805f014c196965f04ae09ec22b8309081a102c1f3843500f60c0411096bb06e61ff40a28169005e1b243a3965d0106039c291402f900a00ba03dc0b1065a053c03d833301a60cac05e80a91c66043483385a720d203d429b905b05be51ccae9410d865a02a405895b52b62066c37b810d043a213a086c09d1dba16bc03a89c4815302c405e80a9065a053c03d833301a64184086819b865653d48bb410d81520cb403d80d3016248242d380088163014cabb82bf06020cb40a7807b01520adc19980d306561a8c12b80c104f60a04214841311e657642ae830907c258641a780b081532a0405440bda9ea0232054c32d00f625cc00780c1043d01ee03d95ff00a501ee0a795ff00f6003c71d832d018202a406d8019017e10e4195830107da173c32480bd03a6066c100823b07961ffc8cc92bb1efe51cca5f8343227e4acc29f92b8817b02f4b0c84b10ffa23ec3bb88a9060a023408640a9865a06fc10c407babfe0cb4195830103e206c465c80a9044e022c218823b07a20774059807a83f319241a89198835707f40f88c30829f2a040a7800f03e208b20a7c20b065a2a04060814f03f20cb40d58019045a02fc188838304cd082e5408052840f168c260851082bb057412c8207178204641bc8c32840f05741048cea82c310d41f38cfc82bb057419e8d0f040e10dc0b08bc118fa220c6884161840e0cf4687832304b207f461996610bb232e468895df1a16337465e81610cf6205c11d87750415081e19e8d0f02ba096416c8bc111063444b30820685b30cf4687815d272e0fb41988cfd0872220c648415d82ba0b64680874d06ad0b667348258840f07f4619415d84b2057466e857f07c632e46888c3308660b64654843710fe0d7cb888cbd1a1e0c042298775040d0b66b5589d311f202e436286ab1999057612c82d91a221a14a3b82592cc230ccb5584330a961dbc22d868506fe3e7ca0e815d1a1e32f4b79832306ce08ec22587c525c634043b08ca885b30b9c21a83e9067a343c16c8cbd06ca33f216cc323089e09643ba823b040e0fcc21982d91866240c2ec89e1208a342a173cccd05ce0d5e687833d95020962173c42d04b20c8c173830b1d7e39a468042e7854e0962103c25906ce081c68087c70cd6517418141138fb6044c1db4103ad4e57347728102854b10cc2188182845f52f4a96421d87da013a0e2c3d92bad06be0e381c50301021e0258086809f013c1538350824f1a04897850105da1802027c38106c606bc19e8075012e012c022804f072e08741bc81eb068a) (q (ReplayFast.packedGroup 6 0x1b6433806c80ef15342ea406d840a017602e829b296d017610281e2805f0ddcb56836c80571004aa94025818203ba00ec079296d006e00d801d29ea00aa00ec081003a017403e802507de01dc051808100ba01b4017800f011e0c0407f810b041221c40fe80e321d6029c052866d087a541c16880bf02be426a052cc6f068a31b2051c0250146029419483ee814b017400e808100f9028e334805d0146541c05f40a3804a00bc041c2f5001d0176012802f001e01742d38077804a52da017c025005e0b7403b407d820a042c86f402f8b3e594c01781b304fe0074040830100fa0094a5a407d857a032c051401d804a119c00e807d06460c3418b8bff17aa2f2c24294b480bb07c402e407d803a119c03e866b06460f44a818db0803b0094007846706460f446d88025001e01f404183c7014a09341e8801c814b14f4405833b013f0bd405f4083863e0c3ca7d813a8103009404e405d863e017203ec01b058901b608280f3021641d2012c01b1a760464540802480d74454b5690f680b315cc02c406980d246bcb5691b880d33a5c82091b280c34454820910480bb0c8c6784059ab5e15c417c405380a6458c74b915e80a74104b56915a803734ec00d4051805a02fa026c229086e10341614023848a07dc011402780a21554a59401b8bf20c7c00d802680870de41c84037a0823a5c9b2402f863e0c8c18b8d3480570c7c01280270232006e00d93da804b0df41bd83250047080c61c401d863e36b2004c023214e0074924800904e64942004c01d2492008c853802b240a01740ca802f24b2518c08a8387249a0094147850312ca002443d825b031e05c491b91cb021e03f407880812266460c0268552805f00749248023214e096c91b802f05ae5ba4926402f8046429c0159205032a1cdc41e9257015200f492584ff249a010c10240258046429c1d282d72d8a0024926924b237e01f200ec023214e007415d925100a6493438b83a5001208c4421802e803b00ac9028023214e014c926819500b2008c029924d0056481400e80b128c5007601190a7003a472c029924d005648140ca828f12ca21ec030818c803b014c9268023214e00ac9028195003a494415d802509fa492c01b86d904be48dc040872500d2518c1478967282a0c6c295816d001d01a600e92510046429c0159205032a014c92682bb004a13f492580a9107e495a030c37f08310076029924d0046429c3c48f3f00c20e94b62801d0012492c37580550a9a56142b785d480c3014c9268023214e00ac902819500b313fc92580a90759014e01190a70056481402e819505ae17b408a828f24b22594a4483190e0602f2015c023214e014c0d3802b2491014e01190a701064934021806d24965b14289805924a2003c2d480528057008c8538083249a0184036924b2d8a01649288247246e1c440348319128e00ac03540698106493402c92510bd601a2041c023214e01b492596c500b2494428180b880db01649288023214e1bac03683a505ae0024926805f00fb15cc89980e5230501b601190a700b2494428480b880b3008c85387272a2e09cc1d8802b2492496444f8115249900ae01181a3214d00960048023020e429a011c06d226601140118059001202944e4806f0cf202fc0538025005501b602c82f280d750cc1474033850a501418e402380b2179404f806f00d6492410e955700b201ac9248023240a01f491b85e5013e020c036924d0e1600ca036c0590bca027c00480a5249601b48998083249a141c2bd80c524a1020e03580cd249101b60359249043a01642f28679013d008e05285ed249a141c9288501249601ac92494630a9e48dc38280590bca002404f857b05420874037802312f644ca035c0590bca027c0378009014a1e2479f806b249a141c280857b24a2492c92a82a10db2068437f802306a6472c899898b008e029c4ae802b023615dc0b381d50a565c3a035c5ed240a0f1c02c85e5013e0024052878900da3c44016808305da01ac09280a7030e0602041c5ed240a02942f592590762014c23f406d8bda48142f285e700b2179404f8009014a05d40c080a700d704048994059814a143c282850b24a249349258059249206848e5806b0bda1e84902406b814a143c92880592492142c9258505249a1c0c12e92370342472c02390ab0f42062c902828f00d602d202cc05923960294282924d010602ac0528505249a087402c806d239502ae2f285ed02110166052821d00b216a40ce800e8107029410e80590b52003c041819d2395020e0528505249a020c10e806d8a1e4944381850b2496011c855923700da0c644a39433051a17042e280aa821323849024059814a0874285924b0a0a49342879251019a016401e879d0b850166052850f24a2141492687030a16492c4c48987282a5224499831923960164acd40cd843a17942f680cd010717ac2f6808324b1033678892048157495c1b781d0814b0294926904124a23a5c9258e2f059e00242d0803d014a493482092511d2e492c7178277059e00242a687891e7e033405580be819b1a04a2340ab81560294926904124a23a5c92582770bd6496441e856881570294926904124a23a5c92582770ba2053411592050bda02fa052c7891e7e033400480ab0b3e169c081924b2d5a494438b8739019a00242b58f3f0156) (ReplayFast.packedGroup 6 0x434208bc0190139044e06c80d681e3043407883370d6a1c4c0af80db018603641dc80f10b96043408b8587009a044c055812780461d340874113843a048c76c84e9106610ec171410d81e21c4c35a86c107da045c02684e9021a036c0af858702aa5a740918112821b03c41f684e90e261ad436083ed03760dc40dc811701b6057c2c381552d3a0664086409f812a0ee200ec09f0039044e76c810d82c20bfcb2f410781b604e2078c7df019101e603c8e972651032e06585c901e101e625a82cb038901d609481f703d631da012c025266501ce0e382c6808f20f409e40458226010a00cc04500320322022c0e500e201d4b12863901850096b569326803301cc00c821d0bca062c03c80930092011c08681b5008a049c0128107026a4972093d1eb23d2049cb5691ec820f17940128727020e56bc09a8253256500960b985fd264e4ccc2e38211004a05720b9c84d024e04f2022c21d00f2011c0da8093008a17f442681278e2e020400f8738808b011c02281310126043402480730032049c121817302fa473489b923d0b8e072c0ae8c63004a0e14108927e82fb024c08681270486093c13092a5039a04f20b9d26b049e4afa093c047008a024c02480730bca062c09396ad04d249aa093d355071247ec8b183550b8e000c45c8967053d041e9939333026a47aa03cc073012e143c03c401981ca036408d85b50bae178c0c38019012d01ce07280730236175c8974073809601cc37c800d02e501ce13b87b700960874083927924be05f404b807304ba48f2083c127020e05f628580c8820f12443db821d020e012c7d982a323524cc405680e7229d049e13b87b7009609a4093809700e606fa093c26904ee03943db80910a16049c0b8817d0f7606fe12792ca837b06fc15181bc837f06fc167827126a906fe0df935c83a3074474b96ad23f507468fa904123e507168209326838341049b341bf9d2e4dda0ded0412d5a4d4a0d8c5c70085068e07281a2834b16d40c341a381b208e20cdc6032619047636d8189095a0474005410581661ed43d2937d05ae444200fc6e9003e2122003c105000d00060008006816b02d40034087810e001a093c127000d063e0e28006831b08bc00341038206001a005c00b000d061ea528006830717640034117822e001a09ec13d000d0606a64800682f3531400341778672001a0bac35d000d05ce0f0800682e30bb4003416f854e001a07bc0f7000d05ae69e800682d3121c003416783f6001a0afc1ed000d0566323800682ab188c003414f989e001a0a3d5bd000d04feaeb800682773c3c0034139ab9e001a099c3a3000d04c691f800682432714003411baa12001a08cd4bd000d035e06b800681eb1db400340e58d02001a06dc683000d0366334800681ab168c00340cd8b3e001a064c6a1000d030e34e8006814b1a6400340a38cda001a04ac66b000d023615d96ad2195022e7348006810b001c31e86450d3902062d3800680fb17f402e4079840e001a037c06f286a428a037c19f032a471a02ec51701b101365eb8006807f5174003403d8f220f3472d4015938e004ca214007814a00f402e8015272e020402e8007087200f400a803f04f211ec03c840d29b607c403e830d044e4ebc11d806f0b4a01341d0809d01ca5a9c85a406f84760c3403c8007102a1bb4a1c92a705d6027404a806f01ea08d439b823e810300f402e80152bf901b615d9304807f0aac036800f007a078c0428887041a005400e8025090200fc35c88530b76022c04082410ce61a8a045c03d002a1d7c11480c9046a0332042c1e3007a52dc00e80250d46003c33981c30cfe00f406a904f279a0fd4154830701b61dbc1de401983525b82003c00700a2022c00e4007810a001c34d808c800f021400c8085281e030ca6f843912ae001c303808c8033046421c895729be2f5c00c8154810b2f5c01e80850146003c0f9808e8233503c061843912ae0214141409b8de2026a08ac2bb0546433a089c345021f0e5c1ca410d884a0874ac684cd2b222d32085d38d1d2e4dca084c2bb2d8a4d9a083d33304ee4c9a082c669055a55fc6ce410184961b5433286b5232101ee91785ef271d01363ec804c804b040403d8025272d01ee2d3805c804b169c2d0807b004a0a2c10a801904d900962d085a700f60094080c5a105c9009601285f881fb0a5483040f1a3be3a5c8ee40c1818209c4b56930c81834be415192fa8003313c000405d80ba09b42fc405d8bf2006600c805d00a20da4060405da96e57f402e94b680333d3c9d794b701e200640d240f19e9e57f4a5b40e5a196433416590d081c7153402a85d52905031e1818305028502a605481eb018d00ae202840105ee15d401540cd8802578a065d3091d2e4bfa062c29720c502f6b6290788173004c26740b7a41642741289210816702cc82082bb21f902d634095af0f7608aa059d10f05ae4dea058c0b121de5ab488740b1ad8a0aec9b140ab815643f474b90ee81575b1416b935681530bc40c1875105f9029e0539361074a43da053c2712d8a4432052c5f900ba4e5c351403f807e0562051c019272d01f616481bf0166086202ec0190079007600e820505b6003a00ec205055207bc0518439055601f400a971103d257f402e81f5003a4f3418380b6814708143514081a982194203ec2050079))) (q (ReplayFast.packedGroup 6 0x11840554035807a022401a404b81c602dc2f796ad057643d2019c0d9026d00b6026810f00e6003c02681aa800b1c9c01680330116012c0cb80052a2e001e00880571c661be49d683eb2ac610ec08c814502b230342dc963f00fe06da002c02d0e4e012c0cb8007006600141358008800f00fc0168727033e00cc0458007009e03540cb404f8e4e13f486780fb0f66026c8694007805a00fc045803303161c9c02581970986013c02d94a70022015c71986f9275a0facab1843b031a5144b1f800680b742d438287271336435c36b8353131a50cc14285c1275a545a027c04b005a00fc01984c3098a1c9c0cb800502da002413490c88097035401fc08b006600b43938115057600b4722808d1c8e0554057802d108a5ba4a8b4033805a1c9c054806c805b00b40498032805b012c2c4802d02be162406040338096162410e802d01de3e6c019803f0022002410e80ef1f3614040258589005a060409082e101b900fe10e80ef1f36012c2c4802d0066140401f807d043a013c1d8847f01164eb2027c04b0b120874016884b011611c2025c0ef009e00b4025821d01aa03c2027c04b0a161404981821d25da00b403e805b009e02fa02dc171043a4bb401680ef169a02d40cd404f8bd64c441d8819a8097012c066821d005a03bc0af80f08097087401680ef009e016c98680f12082012c25593030d6a034202dc05b01de05fa02dc02d005e15c42b9804f005a00bc06886fd139e0f0c05f80ef031601f40d6809100ca039cb56805a80cb4bec98b91a326324aa49779315070a084c03282d5047a239447389a1010d02460cf85ca810f1b7c39e845f10221df202dd2fb04ba4a8a027c02d01de006404384b5005d00b60778073005a02fc04580191c5e12d40d28039009e143c0268043008e032a027c07302f24be40d891e080731624064402d826a00e4143802d01de01cc0ba80428073143c064403380e6067c0cb8511009e06bc048809301de03c401991db23ba478c12e82690012475c39280390de604f48f28361025d00ce0398197009e03bc0c580e700e6065c027809101de03c42888093035e062c08092fb0082171c01982850a6e14e44b393152292505402d834b0dca0022080c0ef033e068412e82691f3a4a8c92595af2d4e1c9401c87b90de6177c97f813d25fa17241ac87b3025a055c88e40f1a5f24c3497681a123c103be0d4807c81cf4ba497782b123b501fe03f8188816f02dc2f7911325b6094494940a981aa047a04cc5d5112d0216039819f024e053c077407d8192035406d807300fa02fc0268139050e010a03ec019027e12d414e407381920354039808b010901ce9cb807d043a01cc948801f021a5372042c0db00e602fc0288085013202a409c8287030902a69cb807d064e45da04cc07d010a15cc03980510246036c04c8052810b01f4039805102460874054808507862132054c0db00fa026609c83c4810b01a4073805280fb05bc045807d07da213442781bb0372266c124805c80fb01f40cf83ed272e007c0b780f10e7101f603e8503019101f638b80732c2a0262039c19f00e605bc1f6801f057201cc09f8639033e05bc10888ae80e705bc0398019096a04fc31c9625035205ec09d821d109e1fc404b93a9009201f421b960908160bfc1b98fc880fb067c039808b0276087400c84b5027e18e4b12817b012e0124ac681830ed20584054810080e70fb40dc81bb011601cc0b7884d112e01f2039c1b902f6021407280d90b6a01cc0a4403f81b200fc0458696837f396cb568e4e836b025406141a79c3e223c6f1419f8102032201bc03726b25ab49bf40e381c60aec05b41999d2e07020c7d22d2d5a4892089c11305dd05fe0dd804b1f3505ce0cb81bd096a00620afc08b02260f120a8c1f103fa51c43a68c3082234224820908481c7425cb56909c816302c415d96c51fd102c672c96ad1c9902ae19b82170669018e03181110d3e127a04fc0b1016602c404f80aa81af0334007409f8dd6036c09c809f018502f607182748163035c05e8491016102f609981510ae6035c05e80ed02a215cc06b80bd01461c5c0408491027a03cc13790d3019e034c4e382b302be57ac39c8211003e0f641f6817e82bf0364051804482a3035c0a8827122110546b6280d6827b0254066964681af022c09e80d720563fbc375815081af0a440af856b01ae05540b9817710fa061e0a1884482e702bc4e780150c11035e0af857302e6035a0bec1b91082063a0b9c0ed2369057e0af80d7074a4d7a0afc0d7027a0a440af817d02ee21f40b9415f81ae04f40af817d802a05ca0afc63b01ae04f4148815f02e70e949c8415f90fa09d409b40d7827a0a44877910f1cbe1bac04583b90956036400989c7240215ac06b413d85220aec8778e5f0546442409e9117019a05560a080db0ad651620a1c0cd0ad609240bb889702c904f61519109019a0a8c8848e5f0e4e0a44057813d01b209f4304413d815e42bc15191091cbe1c9c14880ad095a225c1dc906b0026422c35a835b01020c2c3048143025a5444a758332826b022c717412982524414167910c82530e9416b93788213036404a943a820b21f41e2810503c901e60d382d7033e065415d933323f63974916406d80f20b5c0364079a19a4104868406b821201aa012c0790049023604692fb2d8a) (q (ReplayFast.packedGroup 6 0x5bc124800100160024a5a40118092002ca5a40058016067c00281330146008a002c0050266036405180750192099402180d5050e02fa002c133014602540088203000a043a008c13301b2028c04a94b5021e010c2c8874d002605bc02280010012056c0038287017e005487b80f901da004200ac0010012053400c91f9096a06642e480470215004e0878591017610cc19f816f008900463318a39185a115433f81e7041e234446b87730ee2254c9dd89e30a8a5c5442e8e2305f60d1420a400f909a003600f819f0e7100162c8874d0cc614ac19284270da651d475f89d70ede24c419281f70f3a00c4104800f000a0cd419b816b187611241698067079e30a40758c2a8017036c09c816f001609340f8815c8017036c0398014801301f40dc4007800221f40a0884e800300e40038001023e057c0de4001805e033400480010072001c040800b001e0bd405f802500ba003401980550025003602e81692969002604080010016003c17a80db0072001c012805d07d2059c05f808f0012225c0ce8110801300cc528838a800300e4003802500ba020400080730012003c17a800d0436068c05f400d8002020400480db02ce01cc007800700720032004c00100e6025409f801c8003033401c800701b65074000800f049a04e402e8081009e00a401094b48003001c01c805d0002004404280b2800300e400380cd004e0004036800907ca006a004c05d296a003c004827f087e0e82004c24d0102037c07085750ada017405780252e7a005c204802b02ee1da403c8105016600246a7401783ae00ec23e400180820204066800700720cdc174805d004a0f941f58001002e049c059402781020334070856d01b6001c01c805d015e009405f82f5001e0f941f58051004e00b41748337002e20cc2048099023a059200bc0810de249843b182b5002e1b1c42a86bf068d00b600d806c8023020406d81cf2a29002e003803900e6002a006c1510165002e19a81b300d9001e003800b001a02fc0668082801b001c05f821d07ca014400589cf0072033400680d32e36033c26786b50e42017c00882af0312012a006c00b0ae2001c05f821d07d60f9403985730102273c01c800d002200f4083806b050e013a008c07300360232006c0cd002215c403985730102273c0068059066e02ac17f81630b9602e2006c073066a006c01f814a8017022c01c8007005e044c0cb40078192001c039808b001e02040c183e307d212d408b8039001a0fe42fa950f2bf6002c31a8151013d0036045800703060fa403984b5022e04cc06c815302c9001e00384b5022e039401c808b001e00340cb80a501ea00b42ad81090282225c04f83f9032214ec1a0400d800e00e42b580810116003c25a811704ca014c01a8029001a0fe401b8154806b099425a81170116003c2b581c900ae03640bb80e9006a5ba44224057810209340274053816201ac04781bf049a05dc027c1a7110604aa003c0390116013c0cf80c70eaa56bc25a811702e6001c18a404f811600e4072804f015e014c09c814080a71d54ad784b5022e211474780350285013e02684b5022e0994035804980e6067c011888300e900e601c821d033e022cb4e8085013d010606d80c3014652d201cc19f01165a7404e809f01b6059c0a8800e802b06d4007400d801a01f404e4013820e12b2006c00d0252029c009801527260e9488a401585760a8c88640138026039408d80a5012a21f2009c08b00290036009800d0072018415d82d7270100e601b806b005203340a180af139e0f5a01bce6d057640e2006c039002601ac01b80490bde02fc072951f001a086c056809f008203340a04041809217bc03580f70081012689182bb273d010602082bb224242cc8478411044901069ce929522de47f414b82248073004c0358029006e01bc8b982f5032a02fc0308e6d030d004e00984b5010200dc2f68039017d004e0408013007202fc119807a807308443024013806e064c0208013019a00e4a274041806e013c0c980492d8a01040408037017e17bc1199122809f0334a214049810200dc02480bf0bde08cc9ba4049806e43dc0ca8041819a00e60be800e806f00e491880cd007248c406a8037246600e49188f351e6e5ab482082bb245648bc08190a2806f00e491880410a1e38bc91580db1d2e48bc01b80192521010601c923101aa428c79a8f372d8a0b5c915922f10fa005406c8674806f027479a8f3721465b1415d922b246602f403780d6804305a40e18555028e04c421e8077004100060398001066d009601b9041004900de72c82d72005009615d8e508007017404e8003037a014402e80f301fe01a402980cd0249000e02e802f004a000c077809c805f087404e400380b607440de8057017e0174017828700063a5c2f6922700e200dc9208388806f06f4017805700b6074405f828700063a5c2f692270bd600dc1e382210762013a001c05d01024d54020838906aa012446e94032a4e063c03880032752014a024c35503fe0a2c19b4041a6aa010402e851f1fda0124965937b066e3b6404b82130dbe0abc034807100a602840c7853f00c5016e1e3805d2d5a4104134926b00920c8202bc05d00e60272004c00905260312004c0fd0011013e012804f04d2097491e82cb2475013e1c4824f25963a5c960403d866a) (ReplayFast.packedGroup 1 0xa0134008882b000605bc000800e800705bc0088107001220ac132808b0002001c00680028013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39976 : (runProg 6 (evenMask 217) (s39976,get4 s39976 0) p39976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h79 h80 h84 h103 h108 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39976 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2970 u60 60),Z6572,(R u1 Z3 1)⟩,⟨(R u16 Z790 16),Z4080,Z7285,(R u16 Z790 16)⟩,⟨(R u93 Z1484 93),Z5011,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2237 u108 108),Z5775,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u65 Z130 65),Z3263,Z6751,(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R Z4216 u79 79),(R Z7538 u128 128),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5156,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),Z6056,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3538,Z6853,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1201,Z4466,(R Z7651 u128 128),Z1201⟩,⟨Z1848,(R Z5278 u79 79),Z1848,Z1848⟩,⟨(R u49 Z2577 49),Z6218,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z560 u79 79),Z3767,Z7082,(R Z560 u79 79)⟩,⟨Z1363,Z4680,(R Z7786 u128 128),Z1363⟩,⟨(R u103 Z2026 103),Z5580,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2816 103),Z6428,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3024 u60 60),Z6620,(R u65 Z26 65)⟩,⟨Z883,Z4118,Z7348,Z883⟩,⟨Z1500,Z5050,Z1500,Z1500⟩,⟨(R (R u44 Z2265 44) u60 60),Z5853,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3327,Z6776,(R u1 Z195 1)⟩,⟨Z1121,(R Z4240 u79 79),Z7567,Z1121⟩,⟨Z1749,(R Z5210 u79 79),Z1749,Z1749⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6092,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z459,Z3593,(R Z6882 u128 128),Z459⟩,⟨(R u20 Z1219 20),Z4519,(R Z7681 u128 128),(R u20 Z1219 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5421,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2615 113),Z6264,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u44 Z581 44),Z3821,Z7110,(R u44 Z581 44)⟩,⟨Z1389,Z4909,Z7844,Z1389⟩,⟨(R u103 Z2059 103),Z5637,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2842,Z6460,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3087 124),Z6678,(R u1 Z44 1)⟩,⟨Z980,Z4151,Z7495,Z980⟩,⟨Z1553,Z5092,Z1553,Z1553⟩,⟨(R u109 Z2318 109),Z5978,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z281,Z3427,Z6813,Z281⟩,⟨Z1144,Z4347,Z7591,Z1144⟩,⟨(R u103 Z1796 103),(R Z5230 u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2512 113),Z6132,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z499,Z3642,Z6963,Z499⟩,⟨(R u93 Z1287 93),Z4556,(R Z7711 u128 128),(R u93 Z1287 93)⟩,⟨Z1945,Z5472,Z1945,Z1945⟩,⟨(R u113 Z2713 113),Z6356,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3856,(R Z7166 u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1410,(R Z4930 u79 79),Z1410,Z1410⟩,⟨Z2136,Z5689,Z2136,Z2136⟩,⟨Z2860,Z6494,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u62 (R Z3181 u61 61) 62),Z6717,(R u1 Z92 1)⟩,⟨(R u20 Z1000 20),Z4187,Z7514,(R u20 Z1000 20)⟩,⟨(R u93 Z1594 93),Z5128,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2336 45),Z6014,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3496,Z6833,(R u103 Z345 103)⟩,⟨Z1175,Z4402,Z7625,Z1175⟩,⟨(R u44 Z1826 44),(R Z5253 u79 79),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2530 49),Z6184,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z522,Z3708,(R Z7000 u128 128),Z522⟩,⟨Z1330,Z4606,(R Z7747 u128 128),Z1330⟩,⟨Z1972,Z5536,Z1972,Z1972⟩,⟨Z2779,Z6394,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z729 16),Z3884,Z7230,(R u16 Z729 16)⟩,⟨Z1445,Z4981,Z1445,Z1445⟩,⟨Z2187,Z5734,Z2187,Z2187⟩,⟨(R Z2887 u128 128),Z6534,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z2987 124),Z6584,(R u1 Z11 1)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4088,Z7312,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1488 93),Z5016,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2241,Z5797,Z2241,Z2241⟩⟩,⟨⟨(R u20 (R u8 Z153 8) 20),Z3272,Z6758,(R u20 (R u8 Z153 8) 20)⟩,⟨Z1091,(R Z4226 u79 79),Z7543,Z1091⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5161,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2420 109),Z6064,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u8 Z372 8),Z3564,Z6858,(R u8 Z372 8)⟩,⟨Z1205,Z4476,Z7657,Z1205⟩,⟨Z1856,(R Z5284 u79 79),Z1856,Z1856⟩,⟨(R u49 Z2587 49),Z6226,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z564 u79 79),Z3794,Z7086,(R Z564 u79 79)⟩,⟨Z1374,Z4695,Z7791,Z1374⟩,⟨Z2030,Z5594,Z2030,Z2030⟩,⟨Z2820,Z6436,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3029 124),Z6654,(R u65 Z30 65)⟩,⟨Z926,(R Z4123 u79 79),Z7357,Z926⟩,⟨(R u29 Z1505 29),(R Z5060 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2297 45),Z5922,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3337,Z6795,(R u65 Z226 65)⟩,⟨Z1127,Z4314,Z7572,Z1127⟩,⟨Z1756,(R Z5215 u79 79),Z1756,Z1756⟩,⟨(R u49 Z2492 49),(R Z6100 u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z481,Z3613,Z6893,Z481⟩,⟨Z1231,Z4528,Z7691,Z1231⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5436,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u20 Z2647 20),Z6276,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z593,Z3826,Z7119,Z593⟩,⟨Z1393,Z4914,Z1393,Z1393⟩,⟨Z2067,Z5646,Z2067,Z2067⟩,⟨Z2846,Z6472,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z6688 u128 128),(R u65 Z64 65)⟩,⟨(R Z986 u84 84),Z4163,Z7501,(R Z986 u84 84)⟩,⟨(R u29 Z1557 29),Z5097,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2322 109),Z5986,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z292,Z3455,Z6818,Z292⟩,⟨Z1148,Z4354,Z7597,Z1148⟩,⟨Z1800,(R Z5237 u79 79),Z1800,Z1800⟩,⟨(R u113 Z2516 113),Z6146,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z503,Z3649,Z6976,Z503⟩,⟨Z1307,Z4566,Z7725,Z1307⟩,⟨Z1949,Z5477,Z1949,Z1949⟩,⟨(R u62 Z2736 62),Z6366,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z671,Z3868,Z7202,Z671⟩,⟨Z1414,(R Z4936 u79 79),Z1414,Z1414⟩,⟨(R u44 Z2152 44),Z5697,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2865,Z6502,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3216,Z6723,(R u1 Z102 1)⟩,⟨(R u20 Z1004 20),(R Z4196 u79 79),(R Z7521 u128 128),(R u20 Z1004 20)⟩,⟨Z1624,Z5134,Z1624,Z1624⟩,⟨(R u109 Z2356 109),Z6022,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z356 8),Z3503,Z6839,(R u8 Z356 8)⟩,⟨Z1182,Z4418,Z7633,Z1182⟩,⟨Z1830,(R Z5259 u79 79),Z1830,Z1830⟩,⟨(R u113 Z2550 113),Z6190,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z531,Z3729,Z7011,Z531⟩,⟨Z1344,Z4649,Z7760,Z1344⟩,⟨Z1976,Z5544,Z1976,Z1976⟩,⟨(R Z2784 u126 126),Z6401,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4054 u79 79),Z7238,(R u16 Z778 16)⟩,⟨(R u124 Z1452 124),Z4987,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2196 44),Z5742,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z2891 u128 128),Z6546,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3011,(R Z6598 u128 128),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4099,Z7326,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),Z5024,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 Z2247 44),Z5810,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨Z176,(R u62 Z3280 62),Z6765,Z176⟩,⟨Z1107,(R Z4230 u79 79),Z7553,Z1107⟩,⟨Z1712,Z5177,Z1712,Z1712⟩,⟨(R u44 Z2452 44),Z6072,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R u1 Z408 1),Z3572,Z6870,(R u1 Z408 1)⟩,⟨(R u8 Z1209 8),Z4495,Z7665,(R u8 Z1209 8)⟩,⟨(R Z1865 u108 108),(R Z5297 u79 79),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2591 49),Z6242,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u44 Z569 44),Z3810,Z7091,(R u44 Z569 44)⟩,⟨Z1380,Z4708,Z7803,Z1380⟩,⟨(R u8 Z2046 8),Z5604,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u103 Z2827 103),(R Z6445 u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3033 124),Z6662,Z35⟩,⟨(R Z931 u84 84),Z4134,(R Z7376 u128 128),(R Z931 u84 84)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5064 u79 79),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2305 45),Z5960,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z244,Z3392,Z6803,Z244⟩,⟨Z1134,Z4322,(R Z7577 u128 128),Z1134⟩,⟨Z1762,(R Z5221 u79 79),Z1762,Z1762⟩,⟨(R u49 Z2502 49),Z6116,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z486,Z3619,Z6907,Z486⟩,⟨(R (R Z1250 u72 72) u84 84),Z4533,Z7697,(R (R Z1250 u72 72) u84 84)⟩,⟨Z1930,Z5449,Z1930,Z1930⟩,⟨(R u124 Z2662 124),Z6286,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z612 u80 80),Z3843,Z7129,(R Z612 u80 80)⟩,⟨Z1400,Z4920,Z1400,Z1400⟩,⟨(R Z2082 u72 72),Z5659,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2851,Z6480,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 (R u93 Z3147 93) 109),Z6696,(R u65 Z68 65)⟩,⟨(R u20 Z992 20),Z4168,Z7506,(R u20 Z992 20)⟩,⟨(R u29 Z1567 29),Z5109,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2326 109),Z5994,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3462,Z6823,(R Z296 u72 72)⟩,⟨Z1158,Z4368,(R Z7604 u128 128),Z1158⟩,⟨Z1818,(R Z5242 u79 79),Z1818,Z1818⟩,⟨(R u113 Z2521 113),Z6154,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z507,Z3671,Z6984,Z507⟩,⟨Z1316,Z4587,(R Z7731 u128 128),Z1316⟩,⟨Z1961,Z5494,Z1961,Z1961⟩,⟨Z2750,Z6372,Z2750,Z2750⟩⟩,⟨⟨Z696,Z3876,Z7209,Z696⟩,⟨(R u20 Z1421 20),Z4960,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2171,Z5712,Z2171,Z2171⟩,⟨Z2870,Z6514,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3233 u61 61),Z6735,(R u65 Z116 65)⟩,⟨(R u20 Z1008 20),(R Z4203 u79 79),Z7526,(R u20 Z1008 20)⟩,⟨Z1637,Z5142,Z1637,Z1637⟩,⟨(R u109 Z2362 109),Z6030,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z360 8),Z3517,Z6844,(R u8 Z360 8)⟩,⟨Z1193,Z4427,Z7640,Z1193⟩,⟨Z1834,(R Z5264 u79 79),Z1834,Z1834⟩,⟨(R u113 Z2554 113),Z6198,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z536,Z3735,Z7027,Z536⟩,⟨Z1353,Z4655,(R Z7765 u128 128),Z1353⟩,⟨(R u103 Z2009 103),Z5554,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2789,Z6408,Z2789,Z2789⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4066,(R Z7247 u128 128),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1468 29),Z4996,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2209,Z5754,Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z6554,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3020 u60 60),Z6610,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4104,Z7340,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),Z5042,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2255 44),Z5842,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨(R Z191 u84 84),Z3320,Z6770,(R Z191 u84 84)⟩,⟨Z1116,(R Z4235 u79 79),Z7559,Z1116⟩,⟨Z1734,Z5183,Z1734,Z1734⟩,⟨(R (R Z2482 u108 108) u128 128),Z6084,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z3579,Z6876,(R u65 Z440 65)⟩,⟨(R u20 Z1214 20),Z4514,Z7676,(R u20 Z1214 20)⟩,⟨(R Z1869 u108 108),(R Z5303 u79 79),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2605 113),Z6252,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3816,Z7096,(R u16 Z576 16)⟩,⟨Z1384,(R Z4904 u79 79),(R Z7816 u128 128),Z1384⟩,⟨(R u8 Z2050 8),Z5620,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u103 Z2833 103),Z6452,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3044,(R Z6670 u128 128),(R u1 Z40 1)⟩,⟨Z936,Z4145,Z7490,Z936⟩,⟨(R u93 Z1529 93),(R Z5069 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2314 109),Z5968,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3413,Z6808,(R u8 Z261 8)⟩,⟨Z1138,Z4334,Z7583,Z1138⟩,⟨(R Z1787 u39 39),(R Z5225 u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2508 113),Z6124,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z492,Z3635,Z6951,Z492⟩,⟨Z1254,Z4538,(R Z7704 u128 128),Z1254⟩,⟨Z1937,Z5466,Z1937,Z1937⟩,⟨(R Z2677 u84 84),Z6349,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3850,Z7139,(R (R Z616 u80 80) u108 108)⟩,⟨Z1406,(R Z4925 u79 79),Z1406,Z1406⟩,⟨(R u109 Z2116 109),Z5668,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2855,Z6488,Z2855,Z2855⟩⟩⟩,⟨⟨⟨Z88,(R u62 Z3175 62),(R Z6712 u128 128),Z88⟩,⟨(R u20 Z996 20),Z4174,Z7510,(R u20 Z996 20)⟩,⟨(R u93 Z1581 93),Z5121,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2331 45),Z6006,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z300,Z3488,(R Z6828 u128 128),Z300⟩,⟨Z1170,Z4384,Z7618,Z1170⟩,⟨Z1822,(R Z5248 u79 79),Z1822,Z1822⟩,⟨(R u49 Z2525 49),Z6170,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z511,Z3679,(R Z6991 u128 128),Z511⟩,⟨Z1323,Z4599,Z7739,Z1323⟩,⟨Z1966,Z5505,Z1966,Z1966⟩,⟨Z2764,Z6384,Z2764,Z2764⟩⟩,⟨⟨(R Z719 u80 80),Z3880,Z7224,(R Z719 u80 80)⟩,⟨(R Z1436 u60 60),Z4973,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R Z2183 u108 108),Z5721,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2878,Z6524,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3258 u128 128),Z6743,(R u65 Z126 65)⟩,⟨Z1042,(R Z4211 u79 79),Z7533,Z1042⟩,⟨(R (R Z1655 u80 80) u128 128),Z5148,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2386 45),Z6046,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3531,Z6848,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1197,Z4447,Z7644,Z1197⟩,⟨(R u44 Z1838 44),(R Z5271 u79 79),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2558 113),Z6210,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z546,Z3741,Z7042,Z546⟩,⟨Z1357,Z4672,(R Z7775 u128 128),Z1357⟩,⟨(R u103 Z2021 103),Z5568,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2810 u39 39),Z6416,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4075,(R Z7256 u128 128),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1474 29),Z5005,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2232,Z5768,Z2232,Z2232⟩,⟨(R u113 Z2939 113),Z6564,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z2975 124),Z6578,(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4082,(R Z7286 u128 128),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1485 93),Z5012,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2238 u108 108),Z5779,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z139,(R u62 Z3266 62),Z6752,Z139⟩,⟨(R u93 Z1077 93),(R Z4218 u79 79),Z7540,(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5158,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6058,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u8 Z369 8),Z3540,Z6854,(R u8 Z369 8)⟩,⟨(R u20 Z1202 20),Z4467,Z7652,(R u20 Z1202 20)⟩,⟨Z1850,(R Z5279 u79 79),Z1850,Z1850⟩,⟨(R u49 Z2578 49),Z6220,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z561 u79 79),Z3769,Z7083,(R Z561 u79 79)⟩,⟨Z1368,Z4691,Z7788,Z1368⟩,⟨(R u103 Z2027 103),Z5587,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2817,Z6430,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3025,Z6624,(R u65 Z27 65)⟩,⟨(R u20 Z894 20),Z4119,(R Z7352 u128 128),(R u20 Z894 20)⟩,⟨(R u29 Z1501 29),Z5053,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u44 Z2266 44) u60 60),Z5856,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3328,(R Z6778 u128 128),(R u1 Z206 1)⟩,⟨Z1122,(R Z4250 u79 79),Z7568,Z1122⟩,⟨Z1750,(R Z5211 u79 79),Z1750,Z1750⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6094,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z471,Z3594,(R Z6883 u128 128),Z471⟩,⟨(R u20 (R u8 Z1220 8) 20),Z4520,(R Z7686 u128 128),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R u109 Z1905 109),Z5422,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),Z6270,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z3822,Z7112,(R u44 (R u16 Z583 16) 44)⟩,⟨Z1390,Z4910,(R Z7845 u128 128),Z1390⟩,⟨(R u103 Z2061 103),Z5638,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2843,Z6462,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3093 124),Z6680,(R u1 Z45 1)⟩,⟨(R Z983 u84 84),Z4152,Z7496,(R Z983 u84 84)⟩,⟨(R u29 Z1554 29),Z5093,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2319 109),Z5980,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z282,Z3430,Z6814,Z282⟩,⟨Z1145,Z4350,Z7592,Z1145⟩,⟨(R u103 Z1797 103),(R Z5231 u79 79),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2513 113),Z6136,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z500,Z3644,Z6966,Z500⟩,⟨(R u93 Z1292 93),Z4562,Z7718,(R u93 Z1292 93)⟩,⟨Z1946,Z5474,Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z6357,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3857,(R Z7169 u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1411,(R Z4931 u79 79),Z1411,Z1411⟩,⟨(R u44 Z2138 44),Z5692,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2861,Z6496,Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u62 (R Z3182 u61 61) 62),Z6719,(R u1 Z99 1)⟩,⟨(R u20 Z1001 20),Z4188,Z7516,(R u20 Z1001 20)⟩,⟨(R Z1604 u79 79),Z5131,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6016,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3498,Z6834,(R (R Z347 u72 72) u79 79)⟩,⟨Z1179,Z4403,(R Z7626 u128 128),Z1179⟩,⟨(R u44 Z1827 44),(R Z5254 u79 79),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2531 49),Z6185,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z524,Z3710,Z7003,Z524⟩,⟨Z1332,Z4608,Z7754,Z1332⟩,⟨Z1973,Z5537,Z1973,Z1973⟩,⟨(R Z2781 u126 126),(R Z6397 u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z741,Z3885,Z7232,Z741⟩,⟨(R u124 Z1446 124),Z4984,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2188 u108 108),Z5737,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2888 u128 128),Z6536,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z2988 124),Z6588,(R u1 Z12 1)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4094,Z7314,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1489 93),Z5017,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2243 44),Z5798,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨(R u20 (R u8 Z158 8) 20),Z3273,Z6759,(R u20 (R u8 Z158 8) 20)⟩,⟨Z1095,(R Z4227 u79 79),Z7544,Z1095⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5172,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6066,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3566,Z6860,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u20 Z1206 20),Z4490,(R Z7659 u128 128),(R u20 Z1206 20)⟩,⟨Z1857,(R Z5292 u79 79),Z1857,Z1857⟩,⟨(R u49 Z2588 49),(R Z6232 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z565,Z3795,Z7087,Z565⟩,⟨Z1375,Z4696,(R Z7793 u128 128),Z1375⟩,⟨Z2042,Z5601,Z2042,Z2042⟩,⟨(R u103 Z2821 103),Z6438,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3030 124),Z6656,(R u65 Z31 65)⟩,⟨Z927,(R Z4124 u79 79),(R Z7361 u128 128),Z927⟩,⟨(R u29 Z1506 29),(R Z5061 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2299 45),Z5954,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3339,Z6798,(R u65 Z227 65)⟩,⟨Z1128,Z4316,Z7573,Z1128⟩,⟨Z1759,(R Z5216 u79 79),Z1759,Z1759⟩,⟨(R u49 Z2495 49),Z6102,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z482,Z3614,Z6896,Z482⟩,⟨Z1236,Z4530,Z7692,Z1236⟩,⟨Z1924,Z5438,Z1924,Z1924⟩,⟨(R Z2649 u60 60),Z6280,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z594,Z3827,Z7122,Z594⟩,⟨Z1394,Z4915,Z1394,Z1394⟩,⟨Z2068,Z5649,Z2068,Z2068⟩,⟨Z2847,Z6474,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 (R Z3102 u108 108) 124),Z6690,(R u65 Z65 65)⟩,⟨Z988,Z4164,Z7502,Z988⟩,⟨(R u29 Z1564 29),Z5098,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2323 109),Z5988,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z293,Z3456,Z6819,Z293⟩,⟨Z1152,Z4356,Z7599,Z1152⟩,⟨(R u103 Z1808 103),(R Z5238 u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2517 113),Z6148,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z504,Z3651,Z6977,Z504⟩,⟨Z1309,Z4567,(R Z7726 u128 128),Z1309⟩,⟨Z1950,Z5480,Z1950,Z1950⟩,⟨(R u62 Z2742 62),Z6368,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u16 Z682 16),Z3873,Z7203,(R u16 Z682 16)⟩,⟨(R u20 Z1415 20),Z4955,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2156,Z5698,Z2156,Z2156⟩,⟨Z2866,Z6504,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3228,Z6726,(R u1 Z103 1)⟩,⟨(R u20 Z1005 20),(R Z4198 u79 79),Z7522,(R u20 Z1005 20)⟩,⟨(R u16 Z1625 16),Z5138,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2357 109),Z6024,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z357 8),Z3505,Z6840,(R u8 Z357 8)⟩,⟨Z1184,Z4420,Z7634,Z1184⟩,⟨Z1831,(R Z5261 u79 79),Z1831,Z1831⟩,⟨(R u113 Z2551 113),Z6192,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z533,Z3730,Z7012,Z533⟩,⟨Z1347,Z4651,Z7761,Z1347⟩,⟨(R u103 Z2004 103),Z5546,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2785 u126 126),Z6402,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4055 u79 79),Z7239,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u124 Z1455 124),Z4991,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2197 44),Z5743,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2892 u128 128),Z6548,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3012,(R Z6600 u128 128),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4100,Z7327,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),Z5025,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2249 44),Z5813,(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨Z182,Z3317,Z6766,Z182⟩,⟨Z1108,(R Z4231 u79 79),Z7555,Z1108⟩,⟨Z1723,Z5178,Z1723,Z1723⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6078,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R u1 Z420 1),Z3574,Z6872,(R u1 Z420 1)⟩,⟨(R u8 Z1211 8),Z4496,(R Z7666 u128 128),(R u8 Z1211 8)⟩,⟨(R Z1866 u108 108),(R Z5298 u79 79),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2602 113),Z6244,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z3811,Z7093,(R u44 (R u16 Z572 16) 44)⟩,⟨Z1381,Z4718,(R Z7807 u128 128),Z1381⟩,⟨Z2047,Z5610,Z2047,Z2047⟩,⟨(R u103 Z2829 103),(R Z6446 u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3034 124),Z6664,(R u1 Z37 1)⟩,⟨(R Z932 u84 84),Z4138,(R Z7387 u128 128),(R Z932 u84 84)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5066 u79 79),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2310 45),Z5962,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z247,Z3393,(R Z6805 u128 128),Z247⟩,⟨Z1135,Z4326,Z7578,Z1135⟩,⟨Z1763,(R Z5222 u79 79),Z1763,Z1763⟩,⟨(R u49 Z2505 49),Z6118,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z488,Z3620,Z6947,Z488⟩,⟨(R Z1251 u72 72),Z4534,Z7699,(R Z1251 u72 72)⟩,⟨Z1931,Z5459,Z1931,Z1931⟩,⟨(R u124 Z2665 124),Z6288,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3847,Z7131,(R (R Z613 u80 80) u108 108)⟩,⟨Z1401,(R Z4922 u79 79),Z1401,Z1401⟩,⟨(R u45 Z2084 45),Z5663,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2852,Z6482,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 (R u93 Z3150 93) 109),(R Z6700 u128 128),(R u65 Z69 65)⟩,⟨(R u20 Z993 20),Z4170,Z7507,(R u20 Z993 20)⟩,⟨(R u29 Z1568 29),Z5110,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2328 109),Z5996,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3463,Z6824,(R Z297 u72 72)⟩,⟨Z1161,Z4370,Z7606,Z1161⟩,⟨Z1819,(R Z5243 u79 79),Z1819,Z1819⟩,⟨Z2522,Z6156,Z2522,Z2522⟩⟩,⟨⟨Z508,Z3672,Z6986,Z508⟩,⟨Z1317,Z4588,Z7733,Z1317⟩,⟨Z1962,Z5495,Z1962,Z1962⟩,⟨(R u62 Z2754 62),Z6378,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z714,Z3877,Z7212,Z714⟩,⟨(R u20 Z1424 20),Z4961,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2179,Z5713,Z2179,Z2179⟩,⟨Z2872,Z6516,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3234 u61 61),Z6737,(R u65 Z117 65)⟩,⟨(R u20 Z1009 20),(R Z4204 u79 79),Z7528,(R u20 Z1009 20)⟩,⟨Z1643,Z5143,Z1643,Z1643⟩,⟨(R u109 Z2364 109),Z6032,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3527,Z6845,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1194,Z4428,Z7641,Z1194⟩,⟨(R u44 Z1835 44),(R Z5267 u79 79),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2555 113),Z6200,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z537,Z3737,Z7029,Z537⟩,⟨Z1354,Z4656,(R Z7767 u128 128),Z1354⟩,⟨(R u103 Z2010 103),Z5555,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2792,Z6410,Z2792,Z2792⟩⟩,⟨⟨(R u16 Z783 16),Z4070,Z7248,(R u16 Z783 16)⟩,⟨(R u29 Z1470 29),Z4997,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,Z5756,Z2229,Z2229⟩,⟨(R u113 Z2928 113),Z6556,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3021 u60 60),Z6612,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4106,Z7341,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),Z5043,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2257 44),Z5843,(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3323,Z6771,(R (R Z192 u72 72) u84 84)⟩,⟨Z1117,(R Z4236 u79 79),(R Z7560 u128 128),Z1117⟩,⟨Z1735,Z5186,Z1735,Z1735⟩,⟨(R (R Z2483 u80 80) u108 108),Z6086,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z3585,(R Z6877 u128 128),(R u65 Z441 65)⟩,⟨(R u8 Z1215 8),Z4515,(R Z7677 u128 128),(R u8 Z1215 8)⟩,⟨(R Z1870 u108 108),(R Z5306 u79 79),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2612 113),Z6254,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3817,Z7101,(R u16 Z577 16)⟩,⟨Z1385,Z4906,Z7835,Z1385⟩,⟨(R Z2051 u39 39),Z5621,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2835,Z6454,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3051,(R Z6672 u128 128),(R u1 Z41 1)⟩,⟨(R u20 Z941 20),Z4146,Z7491,(R u20 Z941 20)⟩,⟨(R u93 Z1531 93),(R Z5072 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),Z5974,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3417,Z6809,(R u8 Z262 8)⟩,⟨Z1140,Z4336,Z7585,Z1140⟩,⟨(R Z1788 u39 39),(R Z5226 u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2509 113),Z6126,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z496,Z3637,(R Z6958 u128 128),Z496⟩,⟨(R u29 Z1255 29),Z4550,Z7706,(R u29 Z1255 29)⟩,⟨Z1940,Z5467,Z1940,Z1940⟩,⟨Z2681,Z6350,Z2681,Z2681⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3852,(R Z7144 u128 128),(R (R Z617 u80 80) u108 108)⟩,⟨Z1407,(R Z4926 u79 79),Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z5675,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2856,(R Z6489 u128 128),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u62 Z3176 62),Z6713,(R u1 Z89 1)⟩,⟨(R u20 Z997 20),Z4175,(R Z7511 u128 128),(R u20 Z997 20)⟩,⟨(R u93 Z1583 93),Z5122,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6008,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u8 Z308 8),Z3489,Z6829,(R u8 Z308 8)⟩,⟨Z1171,Z4386,Z7621,Z1171⟩,⟨(R u44 Z1823 44),(R Z5249 u79 79),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2526 49),Z6172,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z512,Z3689,Z6992,Z512⟩,⟨Z1327,Z4600,(R Z7740 u128 128),Z1327⟩,⟨Z1967,Z5516,Z1967,Z1967⟩,⟨Z2772,Z6386,Z2772,Z2772⟩⟩,⟨⟨(R Z720 u80 80),Z3881,Z7227,(R Z720 u80 80)⟩,⟨Z1440,Z4974,Z1440,Z1440⟩,⟨(R Z2184 u108 108),Z5724,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2879,Z6528,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3259 u128 128),(R Z6747 u128 128),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),(R Z4212 u79 79),Z7534,(R u29 Z1044 29)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5151,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2394 45),Z6050,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z365 8),Z3533,Z6850,(R u8 Z365 8)⟩,⟨Z1198,Z4450,Z7646,Z1198⟩,⟨Z1841,(R Z5272 u79 79),Z1841,Z1841⟩,⟨Z2574,Z6212,Z2574,Z2574⟩⟩,⟨⟨Z547,Z3756,Z7054,Z547⟩,⟨Z1358,Z4675,Z7782,Z1358⟩,⟨(R u103 Z2022 103),Z5571,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2812 u39 39),Z6418,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u16 Z787 16),Z4076,Z7259,(R u16 Z787 16)⟩,⟨(R u29 Z1475 29),Z5006,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2233,Z5770,Z2233,Z2233⟩,⟨Z2942,(R Z6565 u128 128),Z2942,Z2942⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z2976 124),Z6580,(R u1 Z6 1)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4084,Z7308,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1486 93),Z5014,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2239 u108 108),Z5782,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z141,(R u62 Z3267 62),Z6755,Z141⟩,⟨(R u93 Z1082 93),(R Z4219 u79 79),Z7541,(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5159,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2411 109),Z6060,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3542,(R Z6855 u128 128),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1203,Z4468,Z7654,Z1203⟩,⟨Z1851,(R Z5280 u79 79),Z1851,Z1851⟩,⟨(R u49 Z2579 49),Z6222,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z562,Z3771,Z7084,Z562⟩,⟨Z1369,Z4692,Z7789,Z1369⟩,⟨(R u103 Z2028 103),Z5591,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2818,Z6432,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3026 124),(R Z6626 u128 128),(R u65 Z28 65)⟩,⟨(R u20 Z897 20),Z4120,Z7353,(R u20 Z897 20)⟩,⟨(R u29 Z1502 29),(R Z5058 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u44 Z2267 44) u60 60),Z5859,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3331,Z6793,(R u1 Z207 1)⟩,⟨Z1124,(R Z4251 u79 79),Z7569,Z1124⟩,⟨Z1751,(R Z5212 u79 79),Z1751,Z1751⟩,⟨(R u49 Z2490 49),Z6096,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z475,Z3595,Z6887,Z475⟩,⟨(R u8 Z1221 8),Z4526,(R Z7687 u128 128),(R u8 Z1221 8)⟩,⟨(R u109 Z1906 109),Z5426,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),Z6272,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z3823,Z7113,(R u44 (R u16 Z584 16) 44)⟩,⟨Z1391,Z4911,Z7846,Z1391⟩,⟨(R u103 Z2062 103),Z5639,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2844,Z6464,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6682,(R u65 Z62 65)⟩,⟨(R Z984 u84 84),Z4155,Z7498,(R Z984 u84 84)⟩,⟨(R u29 Z1555 29),Z5095,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2320 109),Z5982,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z290,Z3451,Z6815,Z290⟩,⟨Z1146,Z4351,Z7594,Z1146⟩,⟨(R u103 Z1798 103),(R Z5234 u79 79),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2514 113),Z6138,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z501,Z3645,Z6971,Z501⟩,⟨(R u93 Z1293 93),Z4563,(R Z7722 u128 128),(R u93 Z1293 93)⟩,⟨Z1947,Z5475,Z1947,Z1947⟩,⟨Z2731,Z6358,Z2731,Z2731⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3861,Z7180,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1412,(R Z4932 u79 79),Z1412,Z1412⟩,⟨(R u44 Z2150 44),Z5693,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2862,Z6498,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u62 (R Z3183 u61 61) 62),Z6720,(R u1 Z100 1)⟩,⟨(R u20 Z1002 20),(R Z4194 u79 79),Z7517,(R u20 Z1002 20)⟩,⟨Z1606,Z5132,Z1606,Z1606⟩,⟨(R u45 Z2338 45),Z6018,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z354 8),Z3500,Z6836,(R u8 Z354 8)⟩,⟨Z1180,Z4404,(R Z7629 u128 128),Z1180⟩,⟨Z1828,(R Z5257 u79 79),Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z6186,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z525,Z3725,(R Z7008 u128 128),Z525⟩,⟨Z1335,Z4619,Z7757,Z1335⟩,⟨Z1974,Z5538,Z1974,Z1974⟩,⟨(R Z2782 u126 126),(R Z6398 u128 128),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z742,Z3886,Z7233,Z742⟩,⟨(R u124 Z1449 124),Z4985,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2189,Z5738,Z2189,Z2189⟩,⟨Z2889,Z6538,Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2997 u126 126),Z6592,(R u1 Z15 1)⟩,⟨(R u16 Z796 16),Z4095,(R Z7319 u128 128),(R u16 Z796 16)⟩,⟨(R u93 Z1490 93),Z5020,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2244 44),Z5803,(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨(R u20 (R u8 Z160 8) 20),(R u62 Z3278 62),Z6761,(R u20 (R u8 Z160 8) 20)⟩,⟨Z1101,(R Z4228 u79 79),(R Z7545 u128 128),Z1101⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5173,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,Z6068,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z376 8),Z3568,(R Z6862 u128 128),(R u8 Z376 8)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z4492,Z7661,(R u20 (R u8 Z1207 8) 20)⟩,⟨Z1860,(R Z5293 u79 79),Z1860,Z1860⟩,⟨(R u49 Z2589 49),Z6238,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z567,Z3797,Z7089,Z567⟩,⟨Z1376,Z4706,(R Z7795 u128 128),Z1376⟩,⟨(R u8 Z2043 8),Z5602,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2822,Z6440,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3031 124),Z6658,(R u65 Z32 65)⟩,⟨Z928,Z4130,Z7364,Z928⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5062 u79 79),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2301 45),Z5956,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3382,Z6800,(R u65 Z232 65)⟩,⟨Z1132,Z4318,Z7575,Z1132⟩,⟨Z1760,(R Z5217 u79 79),Z1760,Z1760⟩,⟨(R u49 Z2496 49),Z6108,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z483,Z3615,Z6901,Z483⟩,⟨Z1242,Z4531,Z7694,Z1242⟩,⟨Z1925,Z5439,Z1925,Z1925⟩,⟨(R u124 Z2659 124),Z6282,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z599,Z3829,(R Z7127 u128 128),Z599⟩,⟨Z1395,Z4916,Z1395,Z1395⟩,⟨Z2070,Z5656,Z2070,Z2070⟩,⟨Z2849,Z6476,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6692,(R u65 Z66 65)⟩,⟨(R u20 Z990 20),Z4165,Z7503,(R u20 Z990 20)⟩,⟨(R u29 Z1565 29),Z5101,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2324 109),Z5990,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3458,Z6820,(R Z294 u72 72)⟩,⟨Z1154,Z4366,Z7600,Z1154⟩,⟨(R u103 Z1809 103),(R Z5240 u79 79),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2518 113),Z6150,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z505,Z3654,(R Z6981 u128 128),Z505⟩,⟨Z1310,Z4568,Z7727,Z1310⟩,⟨Z1951,Z5489,Z1951,Z1951⟩,⟨(R u62 Z2748 62),Z6369,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u16 Z683 16),Z3874,Z7206,(R u16 Z683 16)⟩,⟨Z1416,Z4956,Z1416,Z1416⟩,⟨Z2161,Z5701,Z2161,Z2161⟩,⟨Z2867,Z6510,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3229,(R Z6730 u128 128),(R u1 Z104 1)⟩,⟨(R u20 Z1006 20),(R Z4200 u79 79),Z7523,(R u20 Z1006 20)⟩,⟨(R u16 Z1626 16),Z5139,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2359 109),(R Z6026 u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3509,Z6842,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1186,Z4422,Z7635,Z1186⟩,⟨(R u44 Z1832 44),(R Z5262 u79 79),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2552 113),Z6194,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z534,Z3732,(R Z7015 u128 128),Z534⟩,⟨Z1348,Z4652,(R Z7762 u128 128),Z1348⟩,⟨(R u103 Z2007 103),Z5547,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2786 u126 126),Z6404,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4056 u79 79),Z7242,(R u16 Z780 16)⟩,⟨(R u124 Z1458 124),Z4992,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u44 Z2198 44),Z5746,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2893,Z6550,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3017,Z6606,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4102,Z7332,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),Z5037,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2251 44),Z5838,(R u44 Z2251 44),(R u44 Z2251 44)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3318,Z6767,(R (R Z188 u72 72) u84 84)⟩,⟨Z1111,(R Z4232 u79 79),(R Z7556 u128 128),Z1111⟩,⟨Z1724,Z5179,Z1724,Z1724⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6080,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨(R u1 Z421 1),Z3575,(R Z6873 u128 128),(R u1 Z421 1)⟩,⟨(R u20 Z1212 20),Z4510,Z7673,(R u20 Z1212 20)⟩,⟨Z1867,(R Z5299 u79 79),Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z6246,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u44 Z574 44),Z3813,(R Z7094 u128 128),(R u44 Z574 44)⟩,⟨Z1382,Z4719,Z7810,Z1382⟩,⟨(R u8 Z2048 8),Z5612,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u103 Z2830 103),(R Z6448 u128 128),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3035 124),Z6666,(R u1 Z38 1)⟩,⟨(R Z933 u84 84),Z4139,Z7390,(R Z933 u84 84)⟩,⟨(R u93 Z1527 93),(R Z5067 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5964,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u8 Z251 8),Z3397,Z6806,(R u8 Z251 8)⟩,⟨Z1136,Z4327,Z7580,Z1136⟩,⟨Z1765,(R Z5223 u79 79),Z1765,Z1765⟩,⟨(R u113 Z2506 113),Z6120,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z489,Z3632,Z6948,Z489⟩,⟨(R (R Z1252 u72 72) u84 84),Z4535,Z7700,(R (R Z1252 u72 72) u84 84)⟩,⟨Z1934,Z5460,Z1934,Z1934⟩,⟨(R u124 Z2668 124),(R Z6290 u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3848,Z7132,(R (R Z614 u80 80) u108 108)⟩,⟨Z1403,(R Z4923 u79 79),Z1403,Z1403⟩,⟨(R u109 Z2110 109),Z5666,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2853,Z6484,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 (R u93 Z3151 93) 109),(R Z6705 u128 128),(R u65 Z70 65)⟩,⟨(R u20 Z994 20),Z4171,Z7508,(R u20 Z994 20)⟩,⟨(R u29 Z1569 29),Z5116,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2329,Z5998,Z2329,Z2329⟩⟩,⟨⟨Z298,Z3464,Z6825,Z298⟩,⟨Z1167,Z4374,Z7607,Z1167⟩,⟨(R u44 Z1820 44),(R Z5246 u79 79),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2523 49),Z6158,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z509,Z3675,Z6987,Z509⟩,⟨Z1321,Z4595,Z7735,Z1321⟩,⟨Z1963,Z5499,Z1963,Z1963⟩,⟨Z2757,Z6380,Z2757,Z2757⟩⟩,⟨⟨Z715,Z3878,(R Z7214 u128 128),Z715⟩,⟨(R u20 Z1427 20),Z4968,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2180,Z5719,Z2180,Z2180⟩,⟨Z2873,Z6518,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3235 u61 61),Z6740,(R u65 Z118 65)⟩,⟨(R u20 Z1010 20),(R Z4206 u79 79),(R Z7530 u128 128),(R u20 Z1010 20)⟩,⟨(R Z1653 u80 80),Z5144,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2382,Z6034,Z2382,Z2382⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3528,Z6846,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1195,Z4431,(R Z7642 u128 128),Z1195⟩,⟨(R u44 Z1836 44),(R Z5268 u79 79),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2556 113),Z6202,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z541,Z3738,(R Z7030 u128 128),Z541⟩,⟨Z1355,Z4659,(R Z7768 u128 128),Z1355⟩,⟨(R u103 Z2013 103),Z5566,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2796,Z6412,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z784 16),Z4072,Z7251,(R u16 Z784 16)⟩,⟨(R u29 Z1471 29),Z4998,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2230,Z5757,Z2230,Z2230⟩,⟨(R u113 Z2933 113),Z6560,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3022 u60 60),Z6616,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4107,(R Z7342 u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),Z5046,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u44 Z2260 44),Z5846,(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3324,Z6773,(R (R Z193 u72 72) u84 84)⟩,⟨Z1118,(R Z4238 u79 79),(R Z7563 u128 128),Z1118⟩,⟨Z1736,(R Z5208 u79 79),Z1736,Z1736⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6088,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z3589,Z6878,(R u65 Z447 65)⟩,⟨(R u8 Z1217 8),Z4516,Z7679,(R u8 Z1217 8)⟩,⟨Z1871,(R Z5309 u79 79),Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z6256,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z3818,(R Z7106 u128 128),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1386,Z4907,(R Z7841 u128 128),Z1386⟩,⟨(R u103 Z2057 103),Z5633,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2840,Z6456,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3080 124),Z6673,(R u1 Z42 1)⟩,⟨Z962,Z4147,Z7492,Z962⟩,⟨(R u93 Z1532 93),Z5088,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2316 109),Z5976,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3420,Z6810,(R u8 Z263 8)⟩,⟨Z1142,Z4343,(R Z7587 u128 128),Z1142⟩,⟨Z1789,(R Z5228 u79 79),Z1789,Z1789⟩,⟨(R u113 Z2510 113),Z6128,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z497,Z3639,Z6959,Z497⟩,⟨(R u93 Z1281 93),Z4551,Z7707,(R u93 Z1281 93)⟩,⟨Z1941,Z5468,Z1941,Z1941⟩,⟨(R u49 Z2682 49),Z6352,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z618,Z3854,(R Z7151 u128 128),Z618⟩,⟨Z1408,(R Z4927 u79 79),Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z5676,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2858,(R Z6490 u128 128),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u62 (R Z3179 u61 61) 62),Z6714,(R u1 Z90 1)⟩,⟨(R u20 Z998 20),Z4176,Z7512,(R u20 Z998 20)⟩,⟨(R u93 Z1590 93),Z5123,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),Z6010,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z326 u39 39),Z3493,Z6830,(R Z326 u39 39)⟩,⟨Z1172,Z4394,(R Z7622 u128 128),Z1172⟩,⟨Z1824,(R Z5251 u79 79),Z1824,Z1824⟩,⟨(R u49 Z2527 49),Z6178,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z518,Z3691,Z6993,Z518⟩,⟨Z1328,Z4602,Z7742,Z1328⟩,⟨Z1969,Z5526,Z1969,Z1969⟩,⟨Z2773,Z6388,Z2773,Z2773⟩⟩,⟨⟨(R Z721 u80 80),Z3882,Z7228,(R Z721 u80 80)⟩,⟨Z1442,Z4979,Z1442,Z1442⟩,⟨(R Z2185 u108 108),Z5732,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2882,(R Z6530 u128 128),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3260 u128 128),Z6748,(R u65 Z128 65)⟩,⟨Z1065,(R Z4214 u79 79),Z7536,Z1065⟩,⟨(R (R Z1657 u80 80) u128 128),Z5152,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2395 45),Z6052,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z366 8),Z3534,Z6851,(R u8 Z366 8)⟩,⟨Z1199,Z4451,Z7647,Z1199⟩,⟨Z1845,(R Z5273 u79 79),Z1845,Z1845⟩,⟨Z2575,Z6214,Z2575,Z2575⟩⟩,⟨⟨Z548,Z3763,Z7055,Z548⟩,⟨Z1359,Z4676,Z7783,Z1359⟩,⟨(R u103 Z2024 103),Z5572,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2813 u39 39),Z6420,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4078,(R Z7282 u128 128),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1477 29),Z5007,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2235,Z5773,Z2235,Z2235⟩,⟨Z2946,(R Z6566 u128 128),Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z2986 124),Z6582,(R u1 Z9 1)⟩,⟨(R u16 Z793 16),Z4086,Z7309,(R u16 Z793 16)⟩,⟨(R u93 Z1487 93),Z5015,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2240 u108 108),Z5785,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u20 (R u8 Z147 8) 20),(R u62 Z3268 62),Z6756,(R u20 (R u8 Z147 8) 20)⟩,⟨(R u93 Z1083 93),(R Z4220 u79 79),Z7542,(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5160,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6062,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3563,Z6857,(R u16 (R u8 Z371 8) 16)⟩,⟨(R u8 Z1204 8),Z4470,Z7655,(R u8 Z1204 8)⟩,⟨Z1854,(R Z5281 u79 79),Z1854,Z1854⟩,⟨(R u49 Z2586 49),Z6224,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z563 u79 79),Z3793,Z7085,(R Z563 u79 79)⟩,⟨Z1370,Z4694,(R Z7790 u128 128),Z1370⟩,⟨(R u103 Z2029 103),Z5593,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2819 103),Z6434,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3028 124),(R Z6628 u128 128),(R u65 Z29 65)⟩,⟨Z908,(R Z4122 u79 79),Z7356,Z908⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5059 u79 79),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R u44 Z2268 44) u60 60),Z5865,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3335,Z6794,(R u65 Z221 65)⟩,⟨Z1125,(R Z4252 u79 79),Z7570,Z1125⟩,⟨Z1755,(R Z5213 u79 79),Z1755,Z1755⟩,⟨(R u49 Z2491 49),(R Z6098 u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z478,Z3596,Z6889,Z478⟩,⟨Z1229,Z4527,Z7688,Z1229⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5434,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2628,Z6274,Z2628,Z2628⟩⟩,⟨⟨(R u44 Z585 44),Z3824,(R Z7117 u128 128),(R u44 Z585 44)⟩,⟨Z1392,Z4912,(R Z7847 u128 128),Z1392⟩,⟨(R u103 Z2064 103),Z5643,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2845,Z6470,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u124 Z3100 124) u128 128),Z6684,(R u65 Z63 65)⟩,⟨(R Z985 u84 84),Z4162,(R Z7500 u128 128),(R Z985 u84 84)⟩,⟨(R u29 Z1556 29),Z5096,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2321 109),Z5984,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z291,Z3452,(R Z6817 u128 128),Z291⟩,⟨Z1147,Z4352,(R Z7596 u128 128),Z1147⟩,⟨Z1799,(R Z5236 u79 79),Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z6140,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z502,Z3647,Z6974,Z502⟩,⟨Z1304,Z4564,Z7724,Z1304⟩,⟨Z1948,Z5476,Z1948,Z1948⟩,⟨Z2734,Z6362,Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3866,(R Z7187 u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1413,(R Z4933 u79 79),Z1413,Z1413⟩,⟨(R u44 Z2151 44),Z5694,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2864,Z6500,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3211,Z6721,(R u1 Z101 1)⟩,⟨(R u20 Z1003 20),(R Z4195 u79 79),Z7519,(R u20 Z1003 20)⟩,⟨(R u16 Z1623 16),Z5133,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6020,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3501,(R Z6838 u128 128),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1181,Z4406,(R Z7631 u128 128),Z1181⟩,⟨(R u44 Z1829 44),(R Z5258 u79 79),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2549 113),Z6188,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z530,Z3726,Z7010,Z530⟩,⟨Z1336,Z4620,(R Z7758 u128 128),Z1336⟩,⟨Z1975,Z5541,Z1975,Z1975⟩,⟨Z2783,(R Z6400 u128 128),Z2783,Z2783⟩⟩,⟨⟨Z750,Z4050,(R Z7237 u128 128),Z750⟩,⟨Z1451,Z4986,Z1451,Z1451⟩,⟨(R u44 Z2193 44),Z5739,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z2890 u128 128),Z6540,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2999,Z6596,(R u1 Z16 1)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4096,Z7320,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1491 93),Z5023,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2246 44),Z5807,(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨(R u20 Z161 20),(R u62 Z3279 62),(R Z6763 u128 128),(R u20 Z161 20)⟩,⟨Z1102,(R Z4229 u79 79),Z7552,Z1102⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5174,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6070,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨Z406,Z3570,Z6869,Z406⟩,⟨(R u20 Z1208 20),Z4494,Z7662,(R u20 Z1208 20)⟩,⟨Z1863,(R Z5294 u79 79),Z1863,Z1863⟩,⟨(R u49 Z2590 49),Z6241,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z568,Z3799,Z7090,Z568⟩,⟨Z1377,Z4707,(R Z7796 u128 128),Z1377⟩,⟨(R u8 Z2045 8),Z5603,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2823 103),Z6444,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3032 124),Z6660,(R u65 Z34 65)⟩,⟨(R Z930 u84 84),Z4132,(R Z7369 u128 128),(R Z930 u84 84)⟩,⟨(R u29 Z1508 29),(R Z5063 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2303 45),Z5958,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3385,Z6801,(R u65 Z233 65)⟩,⟨Z1133,Z4319,Z7576,Z1133⟩,⟨Z1761,(R Z5218 u79 79),Z1761,Z1761⟩,⟨(R u49 Z2499 49),Z6114,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z485,Z3617,Z6903,Z485⟩,⟨(R (R Z1248 u72 72) u84 84),Z4532,(R Z7696 u128 128),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1927,Z5444,Z1927,Z1927⟩,⟨Z2660,Z6284,Z2660,Z2660⟩⟩,⟨⟨Z605,Z3830,Z7128,Z605⟩,⟨Z1396,Z4917,Z1396,Z1396⟩,⟨Z2073,Z5658,Z2073,Z2073⟩,⟨Z2850,Z6478,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6694,(R u65 Z67 65)⟩,⟨(R u20 Z991 20),Z4167,Z7504,(R u20 Z991 20)⟩,⟨(R u29 Z1566 29),Z5105,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2325 109),Z5992,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3460,Z6821,(R Z295 u72 72)⟩,⟨Z1155,Z4367,Z7602,Z1155⟩,⟨Z1815,(R Z5241 u79 79),Z1815,Z1815⟩,⟨(R u113 Z2519 113),Z6152,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z506,Z3661,Z6983,Z506⟩,⟨Z1311,Z4573,(R Z7729 u128 128),Z1311⟩,⟨Z1954,Z5490,Z1954,Z1954⟩,⟨(R u62 Z2749 62),Z6370,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u16 Z684 16),Z3875,Z7207,(R u16 Z684 16)⟩,⟨(R u20 Z1418 20),Z4957,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2170,Z5711,Z2170,Z2170⟩,⟨Z2869,Z6512,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3232 u61 61),Z6734,(R u65 Z115 65)⟩,⟨(R u20 Z1007 20),(R Z4202 u79 79),Z7525,(R u20 Z1007 20)⟩,⟨Z1628,Z5141,Z1628,Z1628⟩,⟨(R u109 Z2360 109),(R Z6028 u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z359 8),Z3510,Z6843,(R u8 Z359 8)⟩,⟨Z1191,Z4426,Z7637,Z1191⟩,⟨(R u44 Z1833 44),(R Z5263 u79 79),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2553 113),Z6196,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z535,Z3733,(R Z7026 u128 128),Z535⟩,⟨Z1349,Z4654,Z7763,Z1349⟩,⟨(R u103 Z2008 103),Z5550,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2787,Z6406,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z781 16),Z4062,Z7243,(R u16 Z781 16)⟩,⟨(R Z1460 u84 84),Z4995,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u44 Z2199 44),Z5749,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u49 Z2895 49),Z6552,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3018,Z6608,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4103,Z7338,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1495 93),Z5038,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 Z2253 44),Z5839,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3319,Z6769,(R (R Z190 u72 72) u84 84)⟩,⟨Z1114,(R Z4234 u79 79),Z7558,Z1114⟩,⟨Z1733,Z5182,Z1733,Z1733⟩,⟨(R u16 Z2455 16),Z6082,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z434 65),Z3577,Z6875,(R u65 Z434 65)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z4512,Z7674,(R u20 (R u8 Z1213 8) 20)⟩,⟨(R Z1868 u108 108),(R Z5302 u79 79),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2604 113),Z6248,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u44 Z575 44),Z3814,Z7095,(R u44 Z575 44)⟩,⟨Z1383,Z4720,(R Z7811 u128 128),Z1383⟩,⟨(R u8 Z2049 8),Z5613,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2832 103),Z6450,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3042,Z6668,(R u1 Z39 1)⟩,⟨Z934,Z4142,Z7489,Z934⟩,⟨(R u93 Z1528 93),(R Z5068 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2313 109),Z5966,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z260 8),Z3412,Z6807,(R u8 Z260 8)⟩,⟨Z1137,Z4332,Z7582,Z1137⟩,⟨(R Z1786 u39 39),(R Z5224 u79 79),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2507 113),Z6122,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z491,Z3633,Z6950,Z491⟩,⟨(R (R Z1253 u72 72) u84 84),Z4536,Z7702,(R (R Z1253 u72 72) u84 84)⟩,⟨Z1936,Z5464,Z1936,Z1936⟩,⟨(R u124 Z2671 124),(R Z6292 u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z615 u108 108),Z3849,(R Z7136 u128 128),(R Z615 u108 108)⟩,⟨Z1404,(R Z4924 u79 79),Z1404,Z1404⟩,⟨(R u109 Z2115 109),Z5667,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2854,Z6486,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u62 Z3169 62),(R Z6708 u128 128),(R u65 Z71 65)⟩,⟨(R u20 Z995 20),Z4172,Z7509,(R u20 Z995 20)⟩,⟨(R u93 Z1580 93),Z5120,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2330 45),Z6000,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3465,Z6826,(R Z299 u72 72)⟩,⟨Z1169,Z4378,(R Z7611 u128 128),Z1169⟩,⟨Z1821,(R Z5247 u79 79),Z1821,Z1821⟩,⟨(R u49 Z2524 49),Z6160,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z510,Z3677,Z6989,Z510⟩,⟨Z1322,Z4596,Z7736,Z1322⟩,⟨Z1965,Z5502,Z1965,Z1965⟩,⟨Z2763,Z6382,Z2763,Z2763⟩⟩,⟨⟨(R Z718 u80 80),Z3879,Z7215,(R Z718 u80 80)⟩,⟨(R u20 Z1430 20),Z4969,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2182,Z5720,Z2182,Z2182⟩,⟨Z2876,Z6520,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3237 u61 61),Z6742,(R u65 Z125 65)⟩,⟨(R u20 Z1014 20),(R Z4210 u79 79),Z7531,(R u20 Z1014 20)⟩,⟨(R Z1654 u128 128),Z5147,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2385 45),Z6036,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u8 Z363 8),Z3530,(R Z6847 u128 128),(R u8 Z363 8)⟩,⟨Z1196,Z4442,Z7643,Z1196⟩,⟨Z1837,(R Z5270 u79 79),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6204,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z542,Z3739,Z7039,Z542⟩,⟨Z1356,Z4671,Z7770,Z1356⟩,⟨(R u103 Z2016 103),Z5567,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2808 u39 39),Z6414,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4074,Z7252,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1473 29),Z5003,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2231,Z5760,Z2231,Z2231⟩,⟨(R u113 Z2934 113),Z6562,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3023 u60 60),Z6618,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4108,Z7347,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),Z5047,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R u44 Z2263 44) u60 60),Z5849,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩⟩,⟨⟨Z194,Z3326,Z6774,Z194⟩,⟨Z1119,(R Z4239 u79 79),(R Z7565 u128 128),Z1119⟩,⟨Z1737,(R Z5209 u79 79),Z1737,Z1737⟩,⟨(R (R Z2485 u80 80) u128 128),Z6090,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z455,Z3591,(R Z6880 u128 128),Z455⟩,⟨(R u20 (R u8 Z1218 8) 20),Z4518,Z7680,(R u20 (R u8 Z1218 8) 20)⟩,⟨(R Z1894 u39 39),Z5420,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2614 113),Z6260,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u44 Z580 44),Z3820,Z7107,(R u44 Z580 44)⟩,⟨Z1388,Z4908,(R Z7842 u128 128),Z1388⟩,⟨(R u103 Z2058 103),Z5634,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2841,Z6458,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3082 124),Z6676,(R u1 Z43 1)⟩,⟨Z979,Z4148,Z7493,Z979⟩,⟨(R u93 Z1534 93),Z5091,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2317 109),Z5977,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z267,Z3422,Z6812,Z267⟩,⟨Z1143,Z4345,Z7588,Z1143⟩,⟨(R Z1791 u39 39),(R Z5229 u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2511 113),Z6130,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z498,Z3641,Z6960,Z498⟩,⟨(R u93 Z1286 93),Z4552,Z7709,(R u93 Z1286 93)⟩,⟨Z1943,Z5469,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6354,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3855,Z7165,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1409,(R Z4928 u79 79),Z1409,Z1409⟩,⟨Z2133,Z5688,Z2133,Z2133⟩,⟨Z2859,(R Z6492 u128 128),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u62 (R Z3180 u61 61) 62),Z6715,(R u1 Z91 1)⟩,⟨(R u20 Z999 20),Z4186,Z7513,(R u20 Z999 20)⟩,⟨(R u93 Z1592 93),Z5127,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6012,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u103 Z342 103),Z3495,Z6831,(R u103 Z342 103)⟩,⟨Z1173,Z4396,Z7624,Z1173⟩,⟨Z1825,(R Z5252 u79 79),Z1825,Z1825⟩,⟨(R u49 Z2528 49),Z6182,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z519,Z3707,Z6995,Z519⟩,⟨Z1329,Z4604,Z7743,Z1329⟩,⟨Z1971,Z5527,Z1971,Z1971⟩,⟨Z2776,Z6390,Z2776,Z2776⟩⟩,⟨⟨Z722,Z3883,Z7229,Z722⟩,⟨(R u124 Z1443 124),Z4980,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2186 u108 108),Z5733,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2885,(R Z6532 u128 128),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3261 u128 128),Z6750,(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),(R Z4215 u79 79),Z7537,(R u93 Z1070 93)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5153,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2398 45),Z6054,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3536,Z6852,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1200,Z4452,Z7649,Z1200⟩,⟨Z1847,(R Z5276 u79 79),Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z6216,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z559 u79 79),Z3765,Z7056,(R Z559 u79 79)⟩,⟨Z1360,Z4678,Z7785,Z1360⟩,⟨(R u103 Z2025 103),Z5577,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2815,Z6426,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z789 16),Z4079,Z7284,(R u16 Z789 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5008,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2236 u108 108),Z5774,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u62 Z2965 62),(R Z6568 u128 128),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39976 ok39976)
