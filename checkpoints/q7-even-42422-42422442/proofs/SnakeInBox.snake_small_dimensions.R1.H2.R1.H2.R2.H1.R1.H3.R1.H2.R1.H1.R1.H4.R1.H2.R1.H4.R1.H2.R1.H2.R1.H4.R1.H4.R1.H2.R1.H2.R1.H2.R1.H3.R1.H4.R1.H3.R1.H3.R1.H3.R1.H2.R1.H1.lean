import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s41018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 8781587005880947834894) (lf 57349)) (node (lf 999886538786652302) (lf 1008906378532118582) (lf 9076843028238220197958) (lf 999886538786652302)) (node (lf 12953559197) (lf 8264961094718503436332) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 1130517866820010022) (lf 6510338079) (lf 6510338079))) (node (node (lf 4899151881) (lf 3408215) (lf 7674728322658879438870) (lf 4899151881)) (node (lf 11879620745) (lf 7084261376612771282968) (lf 11879620745) (lf 11879620745)) (node (lf 12027736542807803314182) (lf 8265042163909842763828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 1130531063107223622) (lf 15906676901) (lf 15906676901))) (node (node (lf 5436219401) (lf 878297595049787416) (lf 9002947946860493013028) (lf 5436219401)) (node (lf 97318524477583) (lf 7822131141761518780444) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730827) (lf 882790748243132424) (lf 16040730827) (lf 16040730827)) (node (lf 16040911023) (lf 7305658325498614562824) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879239) (lf 900827138461597726) (lf 1153035865627951152) (lf 118207768879239)) (node (lf 31339772698647) (lf 7895981169550786134046) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 140747891392526) (lf 118211661586583) (lf 118211661586583)) (node (lf 17181884648) (lf 936825693676175372) (lf 17181884648) (lf 17181884648)))) (node (node (node (lf 1335435) (lf 3375405) (lf 9002758786880050085908) (lf 1335435)) (node (lf 6510092317) (lf 1008911880586788928) (lf 9003083079038570184784) (lf 6510092317)) (node (lf 12953575607) (lf 9371900847131911159852) (lf 12953575607) (lf 12953575607)) (node (lf 794705) (lf 936845489918836784) (lf 794705) (lf 794705))) (node (node (lf 13624270987) (lf 3309923) (lf 1153051257046138902) (lf 13624270987)) (node (lf 15772000427) (lf 6641611576436974796824) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 8265042165009354391606) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 1062977065811017832) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801155093) (lf 1008889885857701912) (lf 8781442903887011250214) (lf 46732801155093)) (node (lf 3288719405) (lf 7084333436405832597532) (lf 3288719405) (lf 3288719405)) (node (lf 1071978771065127054) (lf 140747891343368) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1657385142991847472) (lf 7674728314962298044424) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 31337759301653) (lf 864785697394393132) (lf 1107993268392067128) (lf 31337759301653)) (node (lf 1107989974220062870) (lf 7822230222052832739358) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5839069209) (lf 1071941933398343700) (lf 5839069209) (lf 5839069209)) (node (lf 141304358953199) (lf 1153030365653811212) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 8707745989688981749780) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 123156241842252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115624304816) (lf 9371765740242601426990) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892581) (lf 107762541953080) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3277173) (lf 7305703376888051138596) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 7084369463003828371480) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147973) (lf 7896161332227578953792) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908937) (lf 140754334629998) (lf 1908937) (lf 1908937))) (node (node (lf 117110136316053) (lf 864780749122306076) (lf 8707908129171172032550) (lf 117110136316053)) (node (lf 12282405043) (lf 7379517370382741323804) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 936833944040112140) (lf 16309199059) (lf 16309199059)) (node (lf 16443662517) (lf 9003074032256896827400) (lf 16443662517) (lf 16443662517))) (node (node (lf 3825410057) (lf 819750794189783086) (lf 140753326932024) (lf 3825410057)) (node (lf 516123) (lf 9371810767442782191646) (lf 516123) (lf 516123)) (node (lf 12765570287955020955674) (lf 1130534358420930582) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3219847) (lf 6125057700878335901710) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 1153011674626949142) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 5829873772398985314328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55530505183301) (lf 9371909855430677545006) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315726437) (lf 936856485035114564) (lf 7315726437) (lf 7315726437))) (node (node (lf 3288457229) (lf 3359103) (lf 140748494667812) (lf 3288457229)) (node (lf 8707709976289488486564) (lf 9371846792941266337816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1925323) (lf 9371954912317672259668) (lf 1925323) (lf 1925323)) (node (lf 15906717924) (lf 6493920521460625080328) (lf 15906717924) (lf 15906717924))) (node (node (lf 30238650327059) (lf 1008913529384468508) (lf 8707746005082144538672) (lf 30238650327059)) (node (lf 93091568025198314593337364) (lf 954848888547278876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 1130494775464869902) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783975) (lf 6493992581253686394892) (lf 17114783975) (lf 17114783975))) (node (node (lf 85837127663780156267462668) (lf 98961147322420) (lf 8707908145663846449220) (lf 85837127663780156267462668)) (node (lf 2056363) (lf 7084333445201925619756) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 1130531060825522212) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 8781442890692871716878) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548871) (lf 3522847) (lf 9076861011850404134926) (lf 548871)) (node (lf 253981) (lf 900825489529700416) (lf 9076870049835984470086) (lf 253981)) (node (lf 864795044384964764) (lf 7896071249239915102252) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321431) (lf 1071947981182058534) (lf 15101321431) (lf 15101321431))) (node (node (lf 13490004103) (lf 3211609) (lf 1153029266813255702) (lf 13490004103)) (node (lf 96768164659336) (lf 7895918115857467949080) (lf 96768164659336) (lf 96768164659336)) (node (lf 13490512007) (lf 8265096207105371308084) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 1130537660177088582) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1543675923) (lf 864774695835664408) (lf 8781695104366632828964) (lf 1543675923)) (node (lf 131403519221903) (lf 6420241642551826022428) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027382927) (lf 936833943771676680) (lf 14027382927) (lf 14027382927)) (node (lf 7449976913) (lf 7674638242969750470664) (lf 7449976913) (lf 7449976913))) (node (node (lf 100615985488007) (lf 954849988058832926) (lf 8781713125362212110384) (lf 100615985488007)) (node (lf 65424633258023) (lf 6715398556030482104350) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 1130494775867523092) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 1098955282677432332) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 7674638249566820237332) (lf 7158066364012550996100)) (node (lf 794689) (lf 1144019866924638272) (lf 9076861061328427384936) (lf 794689)) (node (lf 12819292335) (lf 6715425586424339398702) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 1062946276330831899) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 3020136461) (lf 3260777) (lf 747687701855387684) (lf 3020136461)) (node (lf 8633859947400709554314) (lf 783709903146827800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416069) (lf 8265096208204882935862) (lf 5436416069) (lf 5436416069)) (node (lf 16577847527) (lf 1130538761970434152) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840616371656237060) (lf 1144021517937393688) (lf 140748628885542) (lf 83418980840616371656237060)) (node (lf 401455) (lf 7895990175650529263644) (lf 401455) (lf 401455)) (node (lf 5436448841) (lf 1130484879725854732) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 9076680864566774104072) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 900827139401121836) (lf 1098987168514752568) (lf 31337759301641)) (node (lf 35737953558553) (lf 7084369466302363254814) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510157849) (lf 1130538756333289492) (lf 6510157849) (lf 6510157849)) (node (lf 9445881521099734106334) (lf 1153035863212032012) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 8560226080294565445652) (lf 10000375941)) (node (lf 15369347237) (lf 139651063988300) (lf 15369347237) (lf 15369347237)) (node (lf 140750441922736) (lf 7896071250339426730030) (lf 140750441922736) (lf 140750441922736)) (node (lf 1876131) (lf 114359611818040) (lf 1876131) (lf 1876131))) (node (node (lf 3154370575) (lf 3309943) (lf 8781442902787499622436) (lf 3154370575)) (node (lf 130304007577771) (lf 8264961083723387158552) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 9371909865326282195008) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 6493884492663606050824) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283269) (lf 900805692213452828) (lf 882802288551723056) (lf 117110136283269)) (node (lf 16308953267) (lf 9371765730346996776988) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 1130533258238197772) (lf 16309182611) (lf 16309182611)) (node (lf 1103514964915290292) (lf 6493893502061884063756) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84122707067016) (lf 95662612439086) (lf 8560181070686570725444) (lf 84122707067016)) (node (lf 1548467) (lf 8265042151815214858270) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 140754333909014) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 7305649321597894688782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 792716001547780118) (lf 4765048839)) (node (lf 12282290311) (lf 6715317487938654404632) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115941660810297348) (lf 7822239241346715402292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1062957274601717828) (lf 7852630117) (lf 7852630117))) (node (node (lf 5435940873) (lf 3473791) (lf 8781532974780047196196) (lf 5435940873)) (node (lf 8707709976289488437388) (lf 1143997876692156440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 1130481580922486792) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307833233580) (lf 8707529810309797806088) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 84022336846697872777953286) (lf 774706001822973982) (lf 1153029268558086192) (lf 84022336846697872777953286)) (node (lf 134702322573461) (lf 7896161312436369653788) (lf 134702322573461) (lf 134702322573461)) (node (lf 990909030104334484) (lf 882790748645785614) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 8707601870102859120652) (lf 16577781943) (lf 16577781943))) (node (node (lf 846763051944411276) (lf 1008905283517022260) (lf 9076861041537218084932) (lf 846763051944411276)) (node (lf 4362575925) (lf 7895990184446622285868) (lf 4362575925) (lf 4362575925)) (node (lf 761941) (lf 1130534359360454692) (lf 761941) (lf 761941)) (node (lf 3522833) (lf 140747018272782) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 6493929535256949604372) (lf 1204357)) (node (lf 4362330137) (lf 105564055633984) (lf 8707908152260916215888) (lf 4362330137)) (node (lf 4362592287) (lf 7896107278036934131756) (lf 4362592287) (lf 4362592287)) (node (lf 1827031) (lf 140754334040102) (lf 1827031) (lf 1827031))) (node (node (lf 13490135177) (lf 3359067) (lf 8560226081394077073430) (lf 13490135177)) (node (lf 127555161342088) (lf 6641602569237720039448) (lf 127555161342088) (lf 127555161342088)) (node (lf 14430036103) (lf 7379562420672666271798) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 1130531063778312272) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 89620398833688) (lf 9076861023945032040484) (lf 14161191059)) (node (lf 7010555477762724118670) (lf 7379472334386467536924) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040681615) (lf 1062934733338279944) (lf 16040681615) (lf 16040681615)) (node (lf 7449747505) (lf 9002803816279254106120) (lf 7449747505) (lf 7449747505))) (node (node (lf 7895918115861830975622) (lf 1008913529518686238) (lf 1153052358302613552) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 7822203200455068467230) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108003719927611542) (lf 137998641856532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 208914457788476) (lf 8560172032700990390284) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 891794094777892884) (lf 2483101701)) (node (lf 1368227) (lf 963880284506996808) (lf 9076897092324469669996) (lf 1368227)) (node (lf 17114325167) (lf 8264952088618760306734) (lf 17114325167) (lf 17114325167)) (node (lf 140752589652176) (lf 1130534360165761072) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 95118293049483) (lf 3244399) (lf 8560036937906308562980) (lf 95118293049483)) (node (lf 59926403964965) (lf 9371729699350954491928) (lf 59926403964965) (lf 59926403964965)) (node (lf 4899512329) (lf 7822320312737077985344) (lf 4899512329) (lf 4899512329)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626131) (lf 774708756574732316) (lf 1153029267886997542) (lf 99516339626131)) (node (lf 532529) (lf 7084360458003596869660) (lf 532529) (lf 532529)) (node (lf 6510223433) (lf 1130494775330652172) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 8707754990291166740488) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410069) (lf 963877534184423468) (lf 1062963868517138488) (lf 3825410069)) (node (lf 1405154423445291032) (lf 7896026205547059920926) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1549291054145536024) (lf 1130500273559961622) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 17249067233) (lf 9076861010750892507148) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 1153052356423565332) (lf 13221666949)) (node (lf 99517413499013) (lf 1008922877850550356) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 7896107279136445759534) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 138004547862584) (lf 1892515) (lf 1892515))) (node (node (lf 11745222795) (lf 3219847) (lf 882795691481956388) (lf 11745222795)) (node (lf 130304007577765) (lf 7822284261949826400280) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 8265105225299742343240) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 8707493781512778776584) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230218758660702340) (lf 107212853313564) (lf 1062946276330897456) (lf 7822230218758660702340)) (node (lf 31339638579221) (lf 7896071240443822080028) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704818709) (lf 1130537656284774412) (lf 5704818709) (lf 5704818709)) (node (lf 69826975031351) (lf 8707502790911056789516) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 253979) (lf 1008913530592428078) (lf 9076689904751377694788) (lf 253979)) (node (lf 1564851) (lf 1008893184392658974) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 90170355810340) (lf 2056415) (lf 2056415)) (node (lf 3514795) (lf 9002749776382260445198) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 8707655918795945803798) (lf 13355786375)) (node (lf 127005875364007) (lf 7822122132363240767512) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276696404162) (lf 7379562419573154644020) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564517) (lf 1098986071620747332) (lf 7852564517) (lf 7852564517))) (node (node (lf 106505) (lf 702645109250031640) (lf 7674737337554715590692) (lf 106505)) (node (lf 61026184060943) (lf 9371909843336049639448) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 738675560167014408) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735143) (lf 7305586267904576503816) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517546408279848181766) (lf 810737553727979550) (lf 8781541988576371720240) (lf 84023517546408279848181766)) (node (lf 846776247694688404) (lf 9371954881531346681884) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1098999269653250196) (lf 1130517865209397262) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001717) (lf 792710503989641228) (lf 17249001717) (lf 17249001717))) (node (node (lf 8117414155484147122316) (lf 864791194952532022) (lf 1153055658179723332) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 810742496027377708) (lf 4094074925) (lf 4094074925)) (node (lf 761885) (lf 140754334023716) (lf 761885) (lf 761885)) (node (lf 3162391) (lf 8707745986390446866446) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 738671706507608084) (lf 1204359)) (node (lf 6510092319) (lf 954868679756505152) (lf 8781713142954398154832) (lf 6510092319)) (node (lf 8523341879) (lf 963864884029259820) (lf 8523341879) (lf 8523341879)) (node (lf 1826975) (lf 882802294390292528) (lf 1826975) (lf 1826975))) (node (node (lf 9597722763) (lf 3318163) (lf 9076843001849941131286) (lf 9597722763)) (node (lf 3020251147) (lf 7822194189957278826520) (lf 3020251147) (lf 3020251147)) (node (lf 4899528773) (lf 8265006136212335362102) (lf 4899528773) (lf 4899528773)) (node (lf 7449927719) (lf 1130534362313244752) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 954846689523949592) (lf 7305703377987562766374) (lf 1220629)) (node (lf 8781505959783715618958) (lf 8264916049926136627228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159878) (lf 1098963530357309448) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7047094321) (lf 936823494652919816) (lf 7047094321) (lf 7047094321))) (node (node (lf 7896026205551422750854) (lf 783720904101576748) (lf 936856480001851448) (lf 7896026205551422750854)) (node (lf 855784546461073558) (lf 6715425577628246376478) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5839167561) (lf 1130517865612050452) (lf 5839167561) (lf 5839167561)) (node (lf 1720444884563640382) (lf 1153029266142167052) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 140747420925972) (lf 4630618117)) (node (lf 29140078338053) (lf 1144024269602144328) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362543153) (lf 819750794793762862) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 1107982275759226928) (lf 827427) (lf 827427))) (node (node (lf 94567463469188) (lf 3457393) (lf 9076545771971115532324) (lf 94567463469188)) (node (lf 59926403915789) (lf 810731500911099928) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 954868679756578880) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274569) (lf 140753326931995) (lf 7047274569) (lf 7047274569))) (node (node (lf 99516339658901) (lf 810737553593761820) (lf 8560226090190170095654) (lf 99516339658901)) (node (lf 12953460909) (lf 7896017197248293535772) (lf 12953460909) (lf 12953460909)) (node (lf 15034097864) (lf 882790748511567884) (lf 15034097864) (lf 15034097864)) (node (lf 7852679221) (lf 8707800026287440527368) (lf 7852679221) (lf 7852679221))) (node (node (lf 3825410069) (lf 1144008874291871788) (lf 1071984262045827128) (lf 3825410069)) (node (lf 499755) (lf 864777994974527518) (lf 499755) (lf 499755)) (node (lf 761883) (lf 1130517865746268182) (lf 761883) (lf 761883)) (node (lf 141304291655872) (lf 6051207674188580175886) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 738672806019235862) (lf 1543577607)) (node (lf 56628540203047) (lf 1144031961552699459) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 1008901980485681198) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 17181139000) (lf 1990851) (lf 1990851))) (node (node (lf 11745353871) (lf 3441021) (lf 1062939679261130788) (lf 11745353871)) (node (lf 103915460010125) (lf 900803493458673688) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249747592) (lf 1144030862041055308) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 893005) (lf 8707502788712033533960) (lf 893005) (lf 893005))) (node (node (lf 47830433718291) (lf 963856087936163868) (lf 140749299974192) (lf 47830433718291)) (node (lf 31339638464533) (lf 7822320292945868685340) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 1130484879860072462) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086115580952630) (lf 8707529812508821061644) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1269907) (lf 900818892459933748) (lf 8781587035567761784900) (lf 1269907)) (node (lf 1466539) (lf 9371900839435329765406) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 891802896575283236) (lf 1728667) (lf 1728667)) (node (lf 3260681) (lf 7231916388498450808846) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 891795194289520662) (lf 11208417415)) (node (lf 15637733541) (lf 6346391613663047041048) (lf 15637733541) (lf 15637733541)) (node (lf 1026937276495052932) (lf 8265006135112823734324) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 140754334285892) (lf 15638241477) (lf 15638241477))) (node (node (lf 663565) (lf 878288798956634136) (lf 1153030367264423972) (lf 663565)) (node (lf 91277957943850287122169894) (lf 6715326497336932417564) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947084) (lf 792718755695558664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 7231862342004387381256) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87421443301511) (lf 864777994370547742) (lf 8560226095687728234544) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 7084324430306089467934) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986667543) (lf 1071941932995690510) (lf 7986667543) (lf 7986667543)) (node (lf 140753999134952) (lf 8707655913298387664908) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 86441664369572064459407374) (lf 900827140072210486) (lf 9076734941847163109446) (lf 86441664369572064459407374)) (node (lf 499757) (lf 9371756731943835041836) (lf 499757) (lf 499757)) (node (lf 123160135106716) (lf 882796796832153638) (lf 123160135106716) (lf 123160135106716)) (node (lf 3391773) (lf 9076689875064563744782) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 1153035863346249742) (lf 90117)) (node (lf 999903581552459926) (lf 1008913531129298998) (lf 1153049061244076102) (lf 999903581552459926)) (node (lf 12685058221) (lf 7379562415175108132908) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 1130531060959739942) (lf 8523604055) (lf 8523604055))) (node (node (lf 9740205143286557491204) (lf 3424599) (lf 8560172038198548529174) (lf 9740205143286557491204)) (node (lf 15637815461) (lf 7379409281792660979736) (lf 15637815461) (lf 15637815461)) (node (lf 98531217821732469624815622) (lf 9371846808334429126708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 1062958374113345606) (lf 16443547845) (lf 16443547845))) (node (node (lf 663601) (lf 810737553325326360) (lf 9076734923155465437220) (lf 663601)) (node (lf 131403519221927) (lf 7895918118056491204636) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027415695) (lf 1130511267736879112) (lf 14027415695) (lf 14027415695)) (node (lf 17114718383) (lf 1153012773199069192) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782161559) (lf 89620801486878) (lf 8707908134668730171440) (lf 118209782161559)) (node (lf 65424767508519) (lf 8264916051025648255006) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 140754333843470) (lf 135804116164759) (lf 135804116164759)) (node (lf 17181868264) (lf 1044912086343680012) (lf 17181868264) (lf 17181868264)))) (node (node (node (lf 1597579) (lf 3391789) (lf 792714902036152340) (lf 1597579)) (node (lf 532505) (lf 1008911876090257472) (lf 1153055658985029712) (lf 532505)) (node (lf 12953575599) (lf 8265105209906579554348) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 1130517867491098672) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 9076897045045469675542) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 6715398552731947221016) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 9371846809433940754486) (lf 7047028807) (lf 7047028807)) (node (lf 16577798375) (lf 1130533264412213352) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801187861) (lf 1008913529116033048) (lf 9076590809066900946982) (lf 46732801187861)) (node (lf 3288719405) (lf 7379481341585722294300) (lf 3288719405) (lf 3288719405)) (node (lf 1071978770662473870) (lf 140754333794312) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657384043480219696) (lf 8560172030501967134728) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1677910037) (lf 864785690951942188) (lf 140750642249784) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 7896017198347805163550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256201) (lf 1130534358286712852) (lf 6510256201) (lf 6510256201)) (node (lf 141304358887647) (lf 8560226075896518934540) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10000343173) (lf 3309881) (lf 9076680871163843870740) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 123151745384515) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620231151792) (lf 7379562416274619760686) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925349) (lf 138001863180344) (lf 1925349) (lf 1925349))) (node (node (lf 2080497675) (lf 3162487) (lf 7674638258362913259556) (lf 2080497675)) (node (lf 90673421238059478307602444) (lf 7379517368183718068248) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514274869385) (lf 8265096213702441074752) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 1130538762775740532) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626117) (lf 864776894858919964) (lf 9076861025044543668262) (lf 99516339626117)) (node (lf 12148170899) (lf 819740899189112860) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1044920335097200652) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 9076861008551869251592) (lf 16443547861) (lf 16443547861))) (node (node (lf 84122774184073) (lf 864786796906020910) (lf 140753461166136) (lf 84122774184073)) (node (lf 417835) (lf 900806791993557022) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 1130537656955863062) (lf 1827037) (lf 1827037)) (node (lf 3260675) (lf 6493992582353198022670) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 6494001593950499291158) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 6346382606463792283672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336097181701) (lf 9371954891426951331886) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852597349) (lf 1130517868833275972) (lf 7852597349) (lf 7852597349))) (node (node (lf 5435940877) (lf 3383707) (lf 7305793448880598712356) (lf 5435940877)) (node (lf 8707655931444491223180) (lf 954846689524023320) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663115) (lf 9371954913417183887446) (lf 1663115) (lf 1663115)) (node (lf 130307833233580) (lf 666607515399782408) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 47830836371475) (lf 1144003926019784732) (lf 8781532981377116962864) (lf 47830836371475)) (node (lf 93091568025196665124454420) (lf 963856087936237596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007206549) (lf 792718756098211854) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114783959) (lf 738667308461096972) (lf 17114783959) (lf 17114783959))) (node (node (lf 103914386137229) (lf 954862087988478004) (lf 9076843027138708570180) (lf 103914386137229)) (node (lf 2056347) (lf 7379481350381815316524) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 1062939682415673380) (lf 6510321741) (lf 6510321741)) (node (lf 3375377) (lf 9002803819577788989454) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 1153051256509267982) (lf 77978150488493595035746308)) (node (lf 4362330141) (lf 900825483422752832) (lf 1153052359779008582) (lf 4362330141)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 1130534359494672422) (lf 1843423) (lf 1843423))) (node (node (lf 10268778629) (lf 3277145) (lf 8560181045397803286550) (lf 10268778629)) (node (lf 127555161342116) (lf 8264852997332330070040) (lf 127555161342116) (lf 127555161342116)) (node (lf 127008023060679) (lf 9371900851529957670964) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1130538759688732742) (lf 1892455) (lf 1892455))) (node (node (lf 82814444134824463330082835) (lf 878307490654584856) (lf 9003056033251550101540) (lf 82814444134824463330082835)) (node (lf 96218744414351) (lf 6641602571436743295004) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730767) (lf 1130517864806744072) (lf 16040730767) (lf 16040730767)) (node (lf 7449976881) (lf 8560081958509419560968) (lf 7449976881) (lf 7449976881))) (node (node (lf 118208171532423) (lf 963857187447791646) (lf 9003074054247129382960) (lf 118208171532423)) (node (lf 65424633159703) (lf 7084333437505344225310) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951430) (lf 792714901499109396) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 208914994790492) (lf 140746884055052) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1089541) (lf 3408175) (lf 8707655917696434176020) (lf 1089541)) (node (lf 303139) (lf 109956263641155) (lf 1153051262549065832) (lf 303139)) (node (lf 12819292319) (lf 7084360467899201519662) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668572) (lf 1062946279485440048) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 5167620109) (lf 3309929) (lf 7231871364596804927524) (lf 5167620109)) (node (lf 1417261) (lf 7822203197156533583896) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 9371909859828724056118) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 140754334580840) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657363) (lf 734173611149213724) (lf 7305793449980110340134) (lf 86321931657363)) (node (lf 4362477613) (lf 8264925057125391384604) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 738675560435449868) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 1153029265873731592) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910025) (lf 94568939356204) (lf 1107994367903711288) (lf 1677910025)) (node (lf 35737953542169) (lf 7379517371482252951582) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792315561036808216) (lf 140754333892628) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 9445881521099733975230) (lf 8707908114877520871436) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 8707908119275567382548) (lf 11074117765)) (node (lf 12148056197) (lf 963886874261880899) (lf 12148056197) (lf 12148056197)) (node (lf 140750441906352) (lf 8265006131814288850990) (lf 140750441906352) (lf 140750441906352)) (node (lf 1925351) (lf 138002668585016) (lf 1925351) (lf 1925351))) (node (node (lf 9961448981879698046982) (lf 3342711) (lf 9002803831672416895012) (lf 9961448981879698046982)) (node (lf 95119232770189) (lf 9371765728147973521432) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 9371954901322555981888) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 630578718380752904) (lf 15906726059) (lf 15906726059))) (node (node (lf 6641530511650192507012) (lf 900827138327379996) (lf 891809487940681776) (lf 6641530511650192507012)) (node (lf 8929043885775664726162) (lf 7379562406379015110684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 1071941932861472780) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 7231763265011608305676) (lf 2023543) (lf 2023543))) (node (node (lf 10268885128) (lf 107214061273134) (lf 8707755023276515573828) (lf 10268885128)) (node (lf 1548459) (lf 9371846796239801221150) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1130494776941264932) (lf 1810587) (lf 1810587)) (node (lf 3416479) (lf 7674584203072756809742) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 7231916392896497319958) (lf 9597689991)) (node (lf 15503646887) (lf 7084252369413516525592) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115943859833552900) (lf 7896026217641687826484) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 1130533261996294212) (lf 7315693637) (lf 7315693637))) (node (node (lf 401423) (lf 3506559) (lf 9002893903664964468772) (lf 401423)) (node (lf 1433647) (lf 8265096191712208519192) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 698139315229851656) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906668716) (lf 1153002877594271752) (lf 15906668716) (lf 15906668716))) (node (node (lf 84023517438318590189256710) (lf 878296495940796446) (lf 7674737344151785357360) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 9371900838335818137628) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364884) (lf 1130511268139532302) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577650871) (lf 1153011673955860492) (lf 16577650871) (lf 16577650871))) (node (node (lf 990878240020267148) (lf 1008905279020490804) (lf 1153051260133146692) (lf 990878240020267148)) (node (lf 4362575917) (lf 8264925065921484406828) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 1130537657895387172) (lf 6241820701) (lf 6241820701)) (node (lf 3358995) (lf 7305793436785970806798) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1153003977911222292) (lf 1335429)) (node (lf 6509813785) (lf 105558217089088) (lf 9003056057440805912656) (lf 6509813785)) (node (lf 8523358271) (lf 8265042159511796252716) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 96760781733915) (lf 17114587351) (lf 17114587351))) (node (node (lf 900803497552822404) (lf 3391835) (lf 8707800033984021921814) (lf 900803497552822404)) (node (lf 127555161325704) (lf 7084324427007554584600) (lf 127555161325704) (lf 127555161325704)) (node (lf 8486466154191170060422) (lf 864791189114060854) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1062963871671484496) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 83567984533528) (lf 1153051257985663012) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 774704902915325980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845511) (lf 1130533257969762312) (lf 16040845511) (lf 16040845511)) (node (lf 7315726417) (lf 1153018270757289992) (lf 7315726417) (lf 7315726417))) (node (node (lf 7896026205551489900690) (lf 1144003926154002462) (lf 1153055656837546032) (lf 7896026205551489900690)) (node (lf 135801968418967) (lf 7895990176750040891422) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553853078) (lf 1130511268542185492) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1711431637323710524) (lf 8707745985290935238668) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 936830091722686484) (lf 4630585349)) (node (lf 1400995) (lf 1008916274136809539) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 9371756733043346669614) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 1098975073886666779) (lf 843877) (lf 843877))) (node (node (lf 95118293049477) (lf 3285391) (lf 8707610890496253411364) (lf 95118293049477)) (node (lf 26941055082509) (lf 6715425574329711493144) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 7896107289032050409536) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1099008061853302892) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525670547) (lf 878296495806578716) (lf 7674737338654227218470) (lf 117108525670547)) (node (lf 11879702701) (lf 7379508363183486566428) (lf 11879702701) (lf 11879702701)) (node (lf 663625) (lf 792718755963994124) (lf 663625) (lf 663625)) (node (lf 16309182643) (lf 9002902895471056437256) (lf 16309182643) (lf 16309182643))) (node (node (lf 204821) (lf 1008900885470511148) (lf 1071971067906097208) (lf 204821)) (node (lf 1405158271937331224) (lf 8264961087021922041886) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1549291054011318296) (lf 137998776074262) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 17249067201) (lf 1153051256375050252) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 1153055654958497812) (lf 13221798021)) (node (lf 125906229502117) (lf 1144030862041055299) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 8265042160611307880494) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 138004682096696) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911367) (lf 3375485) (lf 891802890870915108) (lf 96217938911367)) (node (lf 103915728511117) (lf 7896071238244798824472) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747652) (lf 9371909869724328706120) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 9076428662987640897544) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957683957892) (lf 954852741669879836) (lf 1071953475719856176) (lf 7822230220957683957892)) (node (lf 64325255864371) (lf 8265006121918684200988) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433429) (lf 1130538755796418572) (lf 7852433429) (lf 7852433429)) (node (lf 13798732086116386390070) (lf 7231790286609372577804) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 221203) (lf 819754099167117364) (lf 1153030369411907652) (lf 221203)) (node (lf 1564843) (lf 1144001175227039774) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 137999715598372) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 9076536752677232869390) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 9076590800270807924758) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 7895909108658213191704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 954873085387358340) (lf 864790089602433076) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6778560549) (lf 1130537660042870852) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288440841) (lf 878287699444989976) (lf 8560181053094384680996) (lf 3288440841)) (node (lf 25841409253391) (lf 9371954879332323426328) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 1130493675550572552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 8707538817509052563464) (lf 8523735087) (lf 8523735087))) (node (node (lf 87421443301523) (lf 810734798842003486) (lf 9002902917461288992816) (lf 87421443301523)) (node (lf 1098981675319574692) (lf 6420241643651337650206) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761367) (lf 1130531059349127182) (lf 1761367) (lf 1761367)) (node (lf 16577896681) (lf 7305703363693911605260) (lf 16577896681) (lf 16577896681))) (node (node (lf 1302559) (lf 864791188510081078) (lf 8560226107782356140102) (lf 1302559)) (node (lf 4094074909) (lf 7822230229749414133804) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 792724804284579878) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 9002893891570336563214) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 7231862348601457147924) (lf 1335431)) (node (lf 237593) (lf 954870336271843392) (lf 9003074071839315427408) (lf 237593)) (node (lf 4228243487) (lf 1008900880974053420) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 1130511270421233712) (lf 17114587295) (lf 17114587295))) (node (node (lf 11476770955) (lf 3514795) (lf 1153049058022850582) (lf 11476770955)) (node (lf 3154468875) (lf 7895981166252251250712) (lf 3154468875) (lf 3154468875)) (node (lf 57729259987013) (lf 9371810780636921724982) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 1130537660848177232) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801122323) (lf 954870333587488792) (lf 7674638259462424887334) (lf 46732801122323)) (node (lf 8781505959233624260750) (lf 9371720694350722990108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999913480043151502) (lf 1130537656016338952) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1657385143260479568) (lf 1062924286098341896) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1253401) (lf 878297596391964716) (lf 1044942872669356088) (lf 1253401)) (node (lf 1107989974220161190) (lf 7084360459103108497438) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5839167513) (lf 1130531059751780372) (lf 5839167513) (lf 5839167513)) (node (lf 1720444884563509310) (lf 7674737324360576057356) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 7305793440084505690132) (lf 2483200005)) (node (lf 55528894341157) (lf 116559171977292) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568176) (lf 7822239238048180518958) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942183) (lf 1130538758212337712) (lf 942183) (lf 942183))) (node (node (lf 94568470126730) (lf 3482023) (lf 1153012775078117412) (lf 94568470126730)) (node (lf 90671650296583557193433100) (lf 7822230218754297856024) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028745) (lf 963875879145537600) (lf 7047028745) (lf 7047028745)) (node (lf 1621353597059760200) (lf 140754334613612) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108525703317) (lf 819744752848519196) (lf 8707800042780114944038) (lf 117108525703317)) (node (lf 105564995961004) (lf 8264952078723155656732) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728595) (lf 1130511268005314572) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 1153035862943596552) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410057) (lf 1144021519279570988) (lf 140753058463800) (lf 3825410057)) (node (lf 499739) (lf 7822284265248361283614) (lf 499739) (lf 499739)) (node (lf 778315) (lf 1130531059885998102) (lf 778315) (lf 778315)) (node (lf 3162371) (lf 7305586271203111387150) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 7305649325995941199894) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 1144037461594194016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728707) (lf 8265096203806836424750) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 17181925432) (lf 1990819) (lf 1990819))) (node (node (lf 783713206178758790) (lf 3473789) (lf 1071946878650089508) (lf 783713206178758790)) (node (lf 130304812884133) (lf 7822320290746845429784) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249731208) (lf 1008923970718318668) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 892973) (lf 9002650693891923230728) (lf 892973) (lf 892973))) (node (node (lf 30238650343447) (lf 963877533110681628) (lf 7305793455477668479024) (lf 30238650343447)) (node (lf 64325255864357) (lf 7896107269240841109532) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 1130485979371716622) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783987) (lf 1153002877862707212) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269899) (lf 900818886352986164) (lf 9002947964452679057476) (lf 1269899)) (node (lf 1466523) (lf 8265105202209998159902) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1130512369127571492) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 7674638246268285353998) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3539277) (lf 1107967979624529942) (lf 13355901063)) (node (lf 11879637129) (lf 6420178589958019465240) (lf 11879637129) (lf 11879637129)) (node (lf 1630279) (lf 9371810779537410097204) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 936857584546742342) (lf 15638241445) (lf 15638241445))) (node (node (lf 5436219405) (lf 774708756306296856) (lf 8560226089090658467876) (lf 5436219405)) (node (lf 91277957943850287122169870) (lf 7084261378811794538524) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 1130500272620437512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 7674584199774221926408) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985504407) (lf 878307491057238046) (lf 8707800048277673082928) (lf 100615985504407)) (node (lf 1098981675319459988) (lf 7379472335485979164702) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 65426780905495) (lf 1130534357884059662) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134952) (lf 8781442889593360089100) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 105014031999119) (lf 100066497495094) (lf 1153035867104346182) (lf 105014031999119)) (node (lf 499741) (lf 7084369473998944649260) (lf 499741) (lf 499741)) (node (lf 1826911) (lf 1130511269750145062) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 1153030365788028942) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 8707908115977032499214) (lf 155653)) (node (lf 999903581552459918) (lf 1144014371850010678) (lf 9076861042636729712710) (lf 999903581552459918)) (node (lf 12685058205) (lf 864785691555921964) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 1062940781927301158) (lf 6376054815) (lf 6376054815))) (node (node (lf 10268778631) (lf 3490135) (lf 8707745990788493377558) (lf 10268778631)) (node (lf 15637717129) (lf 711652309108768792) (lf 15637717129) (lf 15637717129)) (node (lf 12027736550504384708614) (lf 1008905279020564532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 1130533262130511942) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035389090457404407816) (lf 819738699561877528) (lf 1153035864822644772) (lf 10035389090457404407816)) (node (lf 105015240155279) (lf 8264852999531353325596) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966988999) (lf 891797947497889800) (lf 14966988999) (lf 14966988999)) (node (lf 1144045712696983726) (lf 7231916385199915925512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488019) (lf 86866519416862) (lf 8781695110963702595632) (lf 100615985488019)) (node (lf 65424767508503) (lf 9371720695450234617886) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 1130485979774369812) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089211) (lf 1062926485121597452) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335443) (lf 3457325) (lf 7231916391796985692180) (lf 1335443)) (node (lf 794649) (lf 1008913531800387648) (lf 8781713156148537688168) (lf 794649)) (node (lf 12953575583) (lf 9371909854331165917228) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474257) (lf 1044931880975925296) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1155085) (lf 3178857) (lf 1153055655092715542) (lf 1155085)) (node (lf 15772016811) (lf 7084333434206809341976) (lf 15772016811) (lf 15772016811)) (node (lf 4899528713) (lf 1008906378532192310) (lf 4899528713) (lf 4899528713)) (node (lf 15638257863) (lf 1130534363923857512) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840616371656237074) (lf 1144003925751349272) (lf 1153018272770555942) (lf 83418980840616371656237074)) (node (lf 4362477615) (lf 783712102170083356) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 698136016963354636) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 8707745983091911983112) (lf 1990771) (lf 1990771))) (node (node (lf 3825410071) (lf 878307491996762156) (lf 936857579513495608) (lf 3825410071)) (node (lf 35737953558581) (lf 8264952079822667284510) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256153) (lf 1098963531162615828) (lf 6510256153) (lf 6510256153)) (node (lf 141304358887615) (lf 8707800028486463782924) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 1153029266679037972) (lf 11074084997)) (node (lf 12148121765) (lf 123158389325900) (lf 12148121765) (lf 12148121765)) (node (lf 140750441922748) (lf 864786791067549742) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990885) (lf 108862053597240) (lf 1990885) (lf 1990885))) (node (node (lf 2080497671) (lf 3252619) (lf 8560081973902582349860) (lf 2080497671)) (node (lf 97318390292645) (lf 819738700165857304) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035271) (lf 9371900858127027437632) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 140754334679156) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670533) (lf 878307490923020316) (lf 1153051258119880742) (lf 117108525670533)) (node (lf 16308936883) (lf 7896026204447548293148) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 1130531059214909452) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 1153051256106614792) (lf 16443547829) (lf 16443547829))) (node (node (lf 84122707067016) (lf 864786790463569966) (lf 140753863868472) (lf 84122707067016)) (node (lf 11584834534455200006170) (lf 7822320294045380313118) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 1130538756467507222) (lf 1810643) (lf 1810643)) (node (lf 3285391) (lf 738668407972724750) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 7305658333195195957270) (lf 2617434119)) (node (lf 12282355879) (lf 6420169582758764707864) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115943860034904130) (lf 7084369478396991160372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 1044942876092203076) (lf 7047258181) (lf 7047258181))) (node (node (lf 122889) (lf 3408255) (lf 7674728330355460833316) (lf 122889)) (node (lf 8707709976289488486540) (lf 963853888912982040) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772246155) (lf 698134917183275016) (lf 15772246155) (lf 15772246155)) (node (lf 130307833233580) (lf 7305577260705321746440) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 47830836371463) (lf 1144000075715338268) (lf 9002893910262034235440) (lf 47830836371463)) (node (lf 99517816152213) (lf 1008892084881031196) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 1130500273023090702) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783927) (lf 7305649320498383061004) (lf 17114783927) (lf 17114783927))) (node (node (lf 121506572181645) (lf 954870335466537012) (lf 1153049061109858372) (lf 121506572181645)) (node (lf 9224227824150015983770) (lf 783720898263105580) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794717) (lf 1130533259848810532) (lf 794717) (lf 794717)) (node (lf 3408145) (lf 1153018271159943182) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1153052356020912142) (lf 1106053)) (node (lf 6509813789) (lf 900827140743299136) (lf 9076897071433748742214) (lf 6509813789)) (node (lf 4362592311) (lf 9371810775139363586092) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 1130537658029604902) (lf 17114603743) (lf 17114603743))) (node (node (lf 110511187370117) (lf 3293529) (lf 9002902903167637831702) (lf 110511187370117)) (node (lf 1044931881714614408) (lf 9371657641756916432920) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 118210990497927) (lf 8265105214304626065460) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 140754334302278) (lf 7449944167) (lf 7449944167))) (node (node (lf 10134659219) (lf 900803493190197272) (lf 9076843009546522525732) (lf 10134659219)) (node (lf 131403384971407) (lf 6715389547731715719196) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681671) (lf 1044920334828765192) (lf 16040681671) (lf 16040681671)) (node (lf 7449944145) (lf 8707655911099364409352) (lf 7449944145) (lf 7449944145))) (node (node (lf 118209782210711) (lf 1008895937332641822) (lf 9076861030542101807152) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 7379481342685233922078) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917328870719638) (lf 792718756500865044) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 208914994790460) (lf 7305793435686459179020) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 872488965) (lf 3440943) (lf 9002803822876323872788) (lf 872488965)) (node (lf 319523) (lf 109964249628744) (lf 9076870070726705397868) (lf 319523)) (node (lf 17114325175) (lf 810743595539005486) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 1130533260654116912) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5167751181) (lf 3342697) (lf 7305658340891777351716) (lf 5167751181)) (node (lf 26941055131661) (lf 7895990173451506008088) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 9371954895824997842998) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1071986461069115419) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190675) (lf 711654507528044572) (lf 7674728331454972461094) (lf 99516071190675)) (node (lf 4362477613) (lf 9371729701549977747484) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 1130493675819008012) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 7674737322161552801800) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825410071) (lf 107213927055404) (lf 140750776483896) (lf 3825410071)) (node (lf 11511056563710617616408) (lf 819741998700740638) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1549291054145634328) (lf 1130493676490096662) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445881521099197104318) (lf 8781713105571002810380) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 9076861015148939018260) (lf 13221601413)) (node (lf 15369412773) (lf 963886881576763476) (lf 15369412773) (lf 15369412773)) (node (lf 565315) (lf 9371810776238875213870) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 138004279394360) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911371) (lf 3449251) (lf 9076590807967389319204) (lf 96217938911371)) (node (lf 103915728511141) (lf 7379562404179991855128) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 1008916274136842312) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 7305541231908302716936) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822122132367603810436) (lf 89620667269148) (lf 936845484885475376) (lf 7822122132367603810436)) (node (lf 1482805) (lf 864776895462899740) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1130534357749841932) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 7674485122781442850828) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10268868744) (lf 1008901980485435427) (lf 8781541999571487998020) (lf 10268868744)) (node (lf 1548443) (lf 954849988058906654) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 792723704772952100) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 8560027918612425900046) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3408201) (lf 7305703369191469744150) (lf 10134560903)) (node (lf 15503515783) (lf 7379400274593406222360) (lf 15503515783) (lf 15503515783)) (node (lf 117111478853765) (lf 8264961099116549947444) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 1071964473856475204) (lf 7315693605) (lf 7315693605))) (node (node (lf 663567) (lf 3539327) (lf 9076680879959936892964) (lf 663567)) (node (lf 26941189316623) (lf 9371900836136794882072) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 698140414741495816) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279848181778) (lf 783715955963707422) (lf 8560181059691454447664) (lf 84023517546408279848181778)) (node (lf 134702859460757) (lf 8265105201110486532124) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098995421161226388) (lf 1130512367651176462) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310192311) (lf 7674593209172499939340) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 990895282651873428) (lf 1008913530995081268) (lf 9076870048736472842308) (lf 990895282651873428)) (node (lf 4362575901) (lf 7084360466799689891884) (lf 4362575901) (lf 4362575901)) (node (lf 761933) (lf 1130538757407031332) (lf 761933) (lf 761933)) (node (lf 3195157) (lf 7674728318260832927758) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 6125057704176870785044) (lf 1597573)) (node (lf 532511) (lf 107215269232704) (lf 9076843033735778336848) (lf 532511)) (node (lf 4228309039) (lf 9371846803936382615596) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 96767425577008) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 3473755) (lf 1153035863883120662) (lf 1138699)) (node (lf 1400875) (lf 7379472332187444281368) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 7822284278442500816950) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 1130533262801600592) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161207443) (lf 107212584878104) (lf 792724797640802342) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 7822194192156302082076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966907023) (lf 1071941932593037320) (lf 14966907023) (lf 14966907023)) (node (lf 7315726385) (lf 882780298319167496) (lf 7315726385) (lf 7315726385))) (node (node (lf 7896026202252887867526) (lf 1144001175226966046) (lf 1153056756349190192) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 8264925058224903012382) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 1130512368053829652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 8781532961585907662860) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3522869) (lf 1044916484390191124) (lf 1409392645)) (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 9371810785588483047582) (lf 7084369475098456277038) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942181) (lf 1098975076504469552) (lf 942181) (lf 942181))) (node (node (lf 774704907278172292) (lf 3375473) (lf 8781397866791225835556) (lf 774704907278172292)) (node (lf 59926672416805) (lf 7084360455804573614104) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047094345) (lf 8265042170506912530496) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266164902) (lf 1130537662727225452) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283283) (lf 783715955829489692) (lf 8560181054193896308774) (lf 117110136283283)) (node (lf 106114751783085) (lf 810733699934355484) (lf 106114751783085) (lf 106114751783085)) (node (lf 794705) (lf 1130500272888872972) (lf 794705) (lf 794705)) (node (lf 9224480056519836713138) (lf 1153030365385375752) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 1008900880973979692) (lf 140751447654456) (lf 31337759285257)) (node (lf 1405158271937314840) (lf 9371765731446508404766) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 778333) (lf 1130511268676403222) (lf 778333) (lf 778333)) (node (lf 141304358772929) (lf 6051198666989325418510) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1105927) (lf 3522881) (lf 6125057705276382412822) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1008923970718318659) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 9371846805035894243374) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 138005084799032) (lf 1925315) (lf 1925315))) (node (node (lf 10671480967) (lf 3391869) (lf 936838887815708708) (lf 10671480967)) (node (lf 130304812916909) (lf 8265006119719660945432) (lf 130304812916909) (lf 130304812916909)) (node (lf 936859236700815496) (lf 9371954905720602493000) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 893035) (lf 1152998479547695112) (lf 893035) (lf 893035))) (node (node (lf 7822230220957885309060) (lf 954848888547205148) (lf 1098975073886732336) (lf 7822230220957885309060)) (node (lf 64324987412517) (lf 9371810766343270563868) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 140747891376140) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386258998) (lf 7305577262904345001996) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1286299) (lf 864790095440904244) (lf 8560226106682844512324) (lf 1286299)) (node (lf 1564827) (lf 7896161313535881281566) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 882795697320525860) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 1153011674090078222) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3440973) (lf 1153018271696814102) (lf 11208351879)) (node (lf 11879637157) (lf 8264843990133075312664) (lf 11879637157) (lf 11879637157)) (node (lf 1026930679425286276) (lf 7822284277342989189172) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 1107993270875504708) (lf 15906709733) (lf 15906709733))) (node (node (lf 5435924489) (lf 734173610880778264) (lf 8707755005684329529380) (lf 5435924489)) (node (lf 61026049777679) (lf 6346391615862070296604) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 747682759421771784) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538450182190) (lf 1153003977105915912) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 100615582834835) (lf 819744752982736926) (lf 9076689893756261417008) (lf 100615582834835)) (node (lf 1098981675319574676) (lf 6641602572536254922782) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7986667591) (lf 1062934733740933134) (lf 7986667591) (lf 7986667591)) (node (lf 17249001705) (lf 7674638245168773726220) (lf 17249001705) (lf 17249001705))) (node (node (lf 2080563215) (lf 900819991971561526) (lf 8707800060372300988486) (lf 2080563215)) (node (lf 499765) (lf 7896017206044386557996) (lf 499765) (lf 499765)) (node (lf 15101304989) (lf 1130500274633703462) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 1153029266276384782) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 7674584206371291693076) (lf 1597575)) (node (lf 532509) (lf 963875879145463872) (lf 9076861048134287851600) (lf 532509)) (node (lf 8523341871) (lf 1144008871808434220) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 891809493645049904) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3195235) (lf 8781713111068560949270) (lf 13624254603)) (node (lf 11745468587) (lf 8264916047727113371672) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 900819986133090358) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 1130538760359821392) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004497941) (lf 963853888912908312) (lf 8560081975002093977638) (lf 29139004497941)) (node (lf 1450033) (lf 6641611578635998052380) (lf 1450033) (lf 1450033)) (node (lf 1071971074081079438) (lf 1107970729612066824) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1657385143260479536) (lf 140746615619592) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1677910037) (lf 810742501865848876) (lf 1062957271447273528) (lf 1677910037)) (node (lf 1107989974220161174) (lf 7379508364282998194206) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510272585) (lf 1062934734143586324) (lf 6510272585) (lf 6510272585)) (node (lf 1720444884026638398) (lf 8560181039900245147660) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 7674728321559367811092) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 116553870311491) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197744817) (lf 7896026214343152943150) (lf 141300197744817) (lf 141300197744817)) (node (lf 942187) (lf 140749299908635) (lf 942187) (lf 942187))) (node (node (lf 774704907278172292) (lf 3539313) (lf 792723698129174564) (lf 774704907278172292)) (node (lf 90673421238059478307651620) (lf 8264952076524132401176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 99135754491495030974873608) (lf 1008911876090331200) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1908967) (lf 1130537662861443182) (lf 1908967) (lf 1908967))) (node (node (lf 99516071190661) (lf 819740898585133084) (lf 8781587019075087368230) (lf 99516071190661)) (node (lf 1466419) (lf 9371756723147742019612) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 891797947766325260) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 8707908112678497615880) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 204809) (lf 810743601377476654) (lf 1071986461069115448) (lf 204809)) (node (lf 516147) (lf 7896071241543333707806) (lf 516147) (lf 516147)) (node (lf 778267) (lf 1062934734277804054) (lf 778267) (lf 778267)) (node (lf 3187075) (lf 9076473702282449567758) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 7674584207470803320854) (lf 4764803079)) (node (lf 10847144912193109418018) (lf 1144037459110920259) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1613893) (lf 9371900848231422787630) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 891820488761327684) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739465) (lf 3506557) (lf 1098968476816965668) (lf 1006739465)) (node (lf 130303739076749) (lf 7896107267041817853976) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1144031961552699468) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1152999579059339272) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836387863) (lf 1008895937198424092) (lf 7674728336952530599984) (lf 47830836387863)) (node (lf 64325255864341) (lf 8265042150715703230492) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319253) (lf 1130493675953225742) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 7674521151578461880332) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 900827139937992756) (lf 9076734940747651481668) (lf 1286173)) (node (lf 2056371) (lf 9371909846634584522782) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 936838892849070116) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 8560081961807954444302) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 140747555143702) (lf 13356032135)) (node (lf 15637815463) (lf 6641539518842936737816) (lf 15637815463) (lf 15637815463)) (node (lf 12027736550504451858498) (lf 7822320306140008218676) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443613413) (lf 1130517868967493702) (lf 16443613413) (lf 16443613413))) (node (node (lf 401417) (lf 878296495538143256) (lf 8707800041680603316260) (lf 401417)) (node (lf 97318524510375) (lf 7379409283991684235292) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 85221278416904) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 8707601867903835865096) (lf 17114718439) (lf 17114718439))) (node (node (lf 118208171548823) (lf 900809546275553310) (lf 8781587024572645507120) (lf 118208171548823)) (node (lf 1499191) (lf 774706002426953758) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 1130537656418992142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17181884660) (lf 9002803818478277361676) (lf 17181884660) (lf 17181884660))) (node (node (lf 122606218043535) (lf 100060658950198) (lf 8707908146763358076998) (lf 122606218043535)) (node (lf 12953559221) (lf 7379517379178834346028) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1130512369261789222) (lf 6510338135) (lf 6510338135)) (node (lf 3490077) (lf 8560226076996030562318) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 8781713106670514438158) (lf 155655)) (node (lf 8191210140077751713934) (lf 900825483422728227) (lf 1153051260267364422) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 7822284272944942678060) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 1130533259983028262) (lf 8523603999) (lf 8523603999))) (node (node (lf 110511187370119) (lf 3178841) (lf 9076680872263355498518) (lf 110511187370119)) (node (lf 15637815433) (lf 7822131139562495524888) (lf 15637815433) (lf 15637815433)) (node (lf 14430052551) (lf 1144013269854945332) (lf 14430052551) (lf 14430052551)) (node (lf 15369543845) (lf 1130534361642156102) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 864780748853870616) (lf 8707908128071660404772) (lf 1204243)) (node (lf 131404458762415) (lf 9371657643955939688476) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730823) (lf 1130512367248523272) (lf 16040730823) (lf 16040730823)) (node (lf 7449976937) (lf 7305703361494888349704) (lf 7449976937) (lf 7449976937))) (node (node (lf 118208171532435) (lf 107212987531294) (lf 9076843016143592292400) (lf 118208171532435)) (node (lf 30239992635415) (lf 6641611579735509680158) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 1130493676355878932) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056435) (lf 1071933684510556172) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597587) (lf 3506477) (lf 7305703368091958116372) (lf 1597587)) (node (lf 6510092313) (lf 1144019869408149568) (lf 9003074085033454960744) (lf 6510092313)) (node (lf 17114341567) (lf 9371954890327439704108) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 1130531061630828592) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3020005387) (lf 3211625) (lf 6494001601647080685604) (lf 3020005387)) (node (lf 15771984011) (lf 7379481339386699038744) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 1144014369366573110) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1130537662458789992) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840614172431630340) (lf 1143997876692082712) (lf 882796790993584166) (lf 83418980840614172431630340)) (node (lf 4362477615) (lf 7822203199355556839452) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 698139315498287116) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 9002893888271801679880) (lf 7986913395) (lf 7986913395))) (node (node (lf 204823) (lf 900814494413422636) (lf 1044943972181000248) (lf 204823)) (node (lf 31339772813337) (lf 9371756724247253647390) (lf 31339772813337) (lf 31339772813337)) (node (lf 5704851481) (lf 1130537656821645332) (lf 5704851481) (lf 5704851481)) (node (lf 140204310388927) (lf 9002947933666353479692) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 8560181044298291658772) (lf 13221568645)) (node (lf 11611185285) (lf 139646433067075) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231151792) (lf 7822284274044454305838) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876163) (lf 138001997414456) (lf 1876163) (lf 1876163))) (node (node (lf 3154239495) (lf 3277175) (lf 8707655926492527198244) (lf 3154239495)) (node (lf 97318390292621) (lf 7896026202248525037592) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 8265105220901695832128) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 140754334695542) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136348821) (lf 900809546141335580) (lf 1153055656166457382) (lf 117110136348821)) (node (lf 12282388627) (lf 8264961085922410414108) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1062934733606715404) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 1153055654153191432) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268885140) (lf 900827139535339566) (lf 7674737355146901635140) (lf 10268885140)) (node (lf 1564861) (lf 7896107270340352737310) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 140747891458070) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 7231862345302922264590) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3260743) (lf 1153012774138593302) (lf 4764917767)) (node (lf 11745419399) (lf 6641530511643681980440) (lf 11745419399) (lf 11745419399)) (node (lf 97926681079912863791333380) (lf 7379517383576880857140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 1130531062973005892) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288457225) (lf 3441023) (lf 8560172045895129923620) (lf 3288457225)) (node (lf 8707709974640019669132) (lf 1008889885857775640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 698136016694919176) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906717868) (lf 8559955857719852957704) (lf 15906717868) (lf 15906717868))) (node (node (lf 47832447049751) (lf 774708756708950046) (lf 9076680886557006659632) (lf 47832447049751)) (node (lf 134702322573477) (lf 1144000075715411996) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364932) (lf 137998239203342) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781975) (lf 7674584201973245181964) (lf 16577781975) (lf 16577781975))) (node (node (lf 121508719730837) (lf 963869282075697204) (lf 9003074065242245660740) (lf 121508719730837)) (node (lf 1548349) (lf 7822203208151649861676) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 1071946881670430756) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 1062927584633225230) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1153055654555844622) (lf 1138821)) (node (lf 253977) (lf 105558217064483) (lf 1153055658313941062) (lf 253977)) (node (lf 4362592303) (lf 900814488574951468) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 1130538757541249062) (lf 15101321375) (lf 15101321375))) (node (node (lf 13490004101) (lf 3342681) (lf 1153030366324899862) (lf 13490004101)) (node (lf 127554490237064) (lf 6420241640352802766872) (lf 127554490237064) (lf 127554490237064)) (node (lf 15503909063) (lf 9371954894725486215220) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 1044949473161969744) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013707411) (lf 900827138058944536) (lf 1153049058962374692) (lf 12013707411)) (node (lf 131403384938639) (lf 7084324429206577840156) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 1130531058946473992) (lf 13624729743) (lf 13624729743)) (node (lf 7449944113) (lf 8781442887394336833544) (lf 7449944113) (lf 7449944113))) (node (node (lf 6715326495144419672198) (lf 1008893184392585246) (lf 1153051258790969392) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 783713201681711134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 1130500273425743892) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 208914994659388) (lf 7674728317161321299980) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 882786895388934164) (lf 1409359877)) (node (lf 1351843) (lf 954873085252239432) (lf 1153052362329145452) (lf 1351843)) (node (lf 12819226783) (lf 7822230230848925761582) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668560) (lf 1071953478740197424) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 42334217805837) (lf 3162479) (lf 7674593222366639472676) (lf 42334217805837)) (node (lf 24741897609229) (lf 8264925054926368129048) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028805) (lf 900825483691229248) (lf 7047028805) (lf 7047028805)) (node (lf 16577781959) (lf 1071986464089030764) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108257235091) (lf 878288799225069596) (lf 8560172046994641551398) (lf 117108257235091)) (node (lf 401453) (lf 6715425576528734748700) (lf 401453) (lf 401453)) (node (lf 663629) (lf 747682759690207244) (lf 663629) (lf 663629)) (node (lf 16577880275) (lf 8560181037701221892104) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677893641) (lf 963864884029186092) (lf 1044949469739221048) (lf 1677893641)) (node (lf 1405158271937331252) (lf 7822239229252087496734) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1549285556453179416) (lf 1130494776001740822) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 9408965512754617893054) (lf 9003074034455920082956) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 1153051256911921172) (lf 11074183301)) (node (lf 15369281669) (lf 1008922871206674499) (lf 15369281669) (lf 15369281669)) (node (lf 581699) (lf 7822320302841473335342) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 129752774836280) (lf 1892547) (lf 1892547))) (node (node (lf 10671480971) (lf 3187075) (lf 1153018272636338212) (lf 10671480971)) (node (lf 97318390243469) (lf 864774696439644184) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 8265096218100487585864) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 7674476113383164837896) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957885309074) (lf 85767007789084) (lf 1044931877552980016) (lf 7822230220957885309074)) (node (lf 31339638579237) (lf 7822284264148849655836) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433477) (lf 1098963530625744908) (lf 7852433477) (lf 7852433477)) (node (lf 69826975162455) (lf 8559928838321111941132) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 237595) (lf 1008901984982138926) (lf 9002902928456405270596) (lf 237595)) (node (lf 2056381) (lf 963857187447865374) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1130500274499485732) (lf 1827019) (lf 1827019)) (node (lf 3482023) (lf 8781388847497343172622) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 7674638250666331865110) (lf 11208302727)) (node (lf 100617059360903) (lf 702645109854011416) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377182341) (lf 9371765743541136310324) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564549) (lf 1130534361507938372) (lf 7852564549) (lf 7852564549))) (node (node (lf 5436219407) (lf 734172511369134104) (lf 1153029267752779812) (lf 5436219407)) (node (lf 61026184060967) (lf 8265105198911463276568) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 1130485978969063432) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735147) (lf 675614714654539784) (lf 8523735147) (lf 8523735147))) (node (node (lf 84023517546404981246148614) (lf 878297595452440606) (lf 8707755012281399296048) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 9371909845535072895004) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 936833944174329870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372058511608756486326) (lf 8707610877302113878028) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 990895282651873420) (lf 1144013272338382900) (lf 1153052359644790852) (lf 990895282651873420)) (node (lf 532541) (lf 7379508371979579588652) (lf 532541) (lf 532541)) (node (lf 6241755165) (lf 140748495478820) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 8560172033800502018062) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 6493992585651732906004) (lf 1138823)) (node (lf 794655) (lf 954868685058244672) (lf 1153049061915164752) (lf 794655)) (node (lf 4228309023) (lf 954857684640301100) (lf 4228309023) (lf 4228309023)) (node (lf 2089183) (lf 138000520904752) (lf 2089183) (lf 2089183))) (node (node (lf 1006739467) (lf 3490139) (lf 8707908120375079010326) (lf 1006739467)) (node (lf 3154485291) (lf 774702703892070424) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 7896071254737473241142) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 1071971070926241872) (lf 7449927751) (lf 7449927751))) (node (node (lf 7748434236364146507923) (lf 954852741401444376) (lf 7231916401692590342182) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 7895981168451274506268) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040648847) (lf 1130534357481406472) (lf 16040648847) (lf 16040648847)) (node (lf 7315529777) (lf 891787497708126216) (lf 7315529777) (lf 7315529777))) (node (node (lf 7896026205551489900678) (lf 1144021518340046878) (lf 891820483057057848) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 9371729702649489375262) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272597) (lf 936833944576983060) (lf 6510272597) (lf 6510272597)) (node (lf 1720444884563640414) (lf 9002893890470824935436) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 1062930883168108564) (lf 2483134469)) (node (lf 1351717) (lf 1144024264971190339) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 7379517380278345973806) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 1130537658700693552) (lf 827459) (lf 827459))) (node (node (lf 85771370446980) (lf 3408241) (lf 9002758795676143108132) (lf 85771370446980)) (node (lf 59926672416781) (lf 7379508360984463310872) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416009) (lf 9371846814931498893376) (lf 5436416009) (lf 5436416009)) (node (lf 1908841) (lf 1108015261108060268) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657349) (lf 878297595318222876) (lf 1153030367398641702) (lf 86321931657349)) (node (lf 12953460911) (lf 7822230220953321111580) (lf 12953460911) (lf 12953460911)) (node (lf 15101206729) (lf 137998104985612) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 8560226073697495678984) (lf 2007157) (lf 2007157))) (node (node (lf 1677893641) (lf 1008913530458210348) (lf 1062977062656868408) (lf 1677893641)) (node (lf 516157) (lf 7379562407478526738462) (lf 516157) (lf 516157)) (node (lf 761931) (lf 1130512368188047382) (lf 761931) (lf 761931)) (node (lf 17248821441) (lf 8707529813608332689422) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 6493992586751244533782) (lf 1006706695)) (node (lf 1368103) (lf 1008923977362178134) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 963865983540887598) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 138005219033144) (lf 1925283) (lf 1925283))) (node (node (lf 11745222791) (lf 3416479) (lf 1044925280483213348) (lf 11745222791)) (node (lf 130304007577741) (lf 9371810764144247308312) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044945627757707400) (lf 1008922871206674508) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 893029) (lf 7674485120582419595272) (lf 893029) (lf 893029))) (node (node (lf 1237015) (lf 963859940924637212) (lf 1107982273275691056) (lf 1237015)) (node (lf 64324987412501) (lf 900805692481929244) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726246480931749908) (lf 140754333827084) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798700558169410289718) (lf 7674512144379207122956) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1302683) (lf 864790088998453300) (lf 8707800059272789360708) (lf 1302683)) (node (lf 2056383) (lf 8265096195010743402526) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 1130511269615927332) (lf 2056403) (lf 2056403)) (node (lf 3211529) (lf 792711603501269006) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 882787994900561942) (lf 13355835527)) (node (lf 11208532105) (lf 9371648634557661675544) (lf 11208532105) (lf 11208532105)) (node (lf 8412670170696942895236) (lf 7896071253637961613364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1130538759554515012) (lf 16443580645) (lf 16443580645))) (node (node (lf 401421) (lf 711652308504789016) (lf 9076689887159191650340) (lf 401421)) (node (lf 91276186993368266130636814) (lf 6420178592157042720796) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827885064449117683724) (lf 1130494775062216712) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718443) (lf 6493992579054663139336) (lf 17114718443) (lf 17114718443))) (node (node (lf 118207768879251) (lf 864780749256523806) (lf 1153030368069730352) (lf 118207768879251)) (node (lf 1098977826827436180) (lf 6715389548831227346974) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5839052823) (lf 1130533258372415502) (lf 5839052823) (lf 5839052823)) (node (lf 17248985321) (lf 8560081960708442816524) (lf 17248985321) (lf 17248985321))) (node (node (lf 6375596055) (lf 900819985864613942) (lf 9002947965552190685254) (lf 6375596055)) (node (lf 4094009373) (lf 8264952087519248678956) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 137999849816102) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 8560181040999756775438) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 7231871355800711905300) (lf 1204363)) (node (lf 794653) (lf 963877535526600768) (lf 1153051260938453072) (lf 794653)) (node (lf 8523341855) (lf 8265096202707324796972) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 1130512369932877872) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3260771) (lf 9076861016248450646038) (lf 11476787339)) (node (lf 11611234443) (lf 9371720692151699734552) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 7896107283534492270646) (lf 5436416071) (lf 5436416071)) (node (lf 6912794663) (lf 140754334384208) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190542357) (lf 1008895936929988632) (lf 8707655927592038826022) (lf 46731190542357)) (node (lf 35737416622125) (lf 6715398554930970476572) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978771065159822) (lf 1130538755527983112) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1657385143260282928) (lf 7305793433487435923464) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 13745439023113) (lf 819749701120606252) (lf 1098986069003108408) (lf 13745439023113)) (node (lf 1107986125593821334) (lf 810734799445983262) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510272537) (lf 1130533258775068692) (lf 6510272537) (lf 6510272537)) (node (lf 14093884494345342271550) (lf 8707754992490189996044) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 8560172037099036901396) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 117653516156995) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 141300197728433) (lf 8264961095818015064110) (lf 141300197728433) (lf 141300197728433)) (node (lf 106994141370981130044981282) (lf 140754334122032) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 94568470126724) (lf 3195253) (lf 7231916400593078714404) (lf 94568470126724)) (node (lf 90673421184014633310388236) (lf 9371756720948718764056) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614661) (lf 1144019866924712000) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908965) (lf 1130538762373087342) (lf 1908965) (lf 1908965))) (node (node (lf 117108257235077) (lf 864776894657355804) (lf 1153035864956862502) (lf 117108257235077)) (node (lf 3691421747) (lf 7084369465202851627036) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1130512367516958732) (lf 14430150867) (lf 14430150867)) (node (lf 16443662549) (lf 1153049057083326472) (lf 16443662549) (lf 16443662549))) (node (node (lf 466969) (lf 819750800632234030) (lf 1108015258624950328) (lf 466969)) (node (lf 516139) (lf 8265006123018195828766) (lf 516139) (lf 516139)) (node (lf 680011) (lf 1130533258909286422) (lf 680011) (lf 680011)) (node (lf 3195139) (lf 1153003977508569102) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3293509) (lf 9076536757075279380502) (lf 1543626759)) (node (lf 10847144907794593103878) (lf 1144037463741677664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734412161093) (lf 8265105211006091182126) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1130512371275055172) (lf 1876069) (lf 1876069))) (node (node (lf 122893) (lf 3539325) (lf 1107975676205924388) (lf 122893)) (node (lf 6936768500368374268044) (lf 8265042148516679974936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175328511995280900106) (lf 1144037459110920268) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7315497005) (lf 5534689829625983565832) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447000599) (lf 1008892084880957468) (lf 8560172052492199690288) (lf 47832447000599)) (node (lf 64324987297813) (lf 9371846795140289593372) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 747682759824424974) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 8707538819708075819020) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946329101) (lf 98966985867316) (lf 1153035866970128452) (lf 1946329101)) (node (lf 1400987) (lf 9371954882630858309662) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 1130517866685792292) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162383) (lf 8707655914397899292686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3539285) (lf 7305793441184017317910) (lf 1122313)) (node (lf 15637733513) (lf 6715326495137909162008) (lf 15637733513) (lf 15637733513)) (node (lf 12027664485213765386246) (lf 7896107282434980642868) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676933) (lf 1044943975603830854) (lf 15906676933) (lf 15906676933))) (node (node (lf 663561) (lf 783715955561054232) (lf 8781587017975575740452) (lf 663561)) (node (lf 97318524510351) (lf 711654508132024348) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027415751) (lf 137997836550152) (lf 14027415751) (lf 14027415751)) (node (lf 140203773452463) (lf 1153011673687425032) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615582834823) (lf 900806791725080606) (lf 9002947953457562779696) (lf 100615582834823)) (node (lf 31339772796967) (lf 7822194193255813709854) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 1130538755930636302) (lf 135804116164807) (lf 135804116164807)) (node (lf 16510779624) (lf 1153018271025725452) (lf 16510779624) (lf 16510779624))) (node (node (lf 855771350710796430) (lf 1008906383028650038) (lf 9003056051943247773766) (lf 855771350710796430)) (node (lf 12953559213) (lf 7822239236948668891180) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 936839992360697894) (lf 8523620447) (lf 8523620447)) (node (lf 3522845) (lf 8707800029585975410702) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p41018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c404c809d0896146c30593a9a74e29d41048a8aa74f083c10d8b04a74b0ffc05b93a38d0e115423c93a3271f17dc91b47a3a6fa133422a8089011e02449c7938503aa101c91b81ef01621e8c9d182e106664e949bb8029026611e432083070e0a1e141f253a58ca20c1c382878525194e8e22a868725d604cc23c47a3a70a101c0ea923708aa0f4c9ba829d0266043423c86410f4618a4101939e8f471e8c38253a18c324e7e9c8939f0452085c540539fa7222a2c10a8ad4a723083c1128223177d4e3e9be84cf08aa023c048938b08f21904341938f27224e049cd8154a73b0b84174829f016d4e6e3d88705273310bc95a5391811e1154048938b08f21a1c32486830c82172c2e284cf0112101c17082e907b24dd414e81e52722045a55dc55315754d8e9b188a4a72f4e4c9ca8229157a1cec5755395959e14b456a5393844a088c661873b18f14e461458273072e1dfa9c7c3330e0a1e843bf538d8b96170c17383d326ea4ca4101810d03d14e2e2fb85f302a94e260ea81eea70f108c3825385a7024e0c0aac15514d708a4112821f14d54e0e3078628a7034e041118215043a29829c0d38114d608245405381841e086c57d537f81d6037c7ba537d8cfe1b829bdc099016d4de60ed81d5016d22fe46888be9e9303b407c81031e914dde0589237021e00a29bac233053e00a29b9c38304c11ef63de937190c612029b7c01b0cb91e9634f8481889e1202183c3070f4a1c129b6c44f00d2120a9b5c80f118322cc460536986820f929b3c2310d5a19729b2d25f0fa94d8e3de886309014d86406935f91a21f5a9aed25f11494d6e07b8fa6a6b3218c46787d4a6af0a7418853559caa0d646d3535391b221f6466887ca6a3011c23b534f8cba1e1c39785dea69b014423b534b91c621129a4c40f0875119e2268466a68f00dc01f8f52a68b113c23e5343919e218a9a0c21f044a299299fc22b04814cf607b81031f454cee0368092a67303c407f80fd1ee91cae3c3872aa66f113433284ab08cd4cd630586288e571cac2ef533386b2199c01d8242a663199425786baa65f08b4032838104be4cb61d8932b902a233c41e5329853a027c06d5327821a0532992c61b08661eb205dc0bb001e02fa932c42b24c94c8e21387850eb61ecc3d5532187f21b7c3c8531f83ae080a98cc60d263116de14e8335062d13de27b85b709f94c762f6931b8db2492298cc7850f6a4c5e21387ac8897089410f821714c105560aa8a75043a2b520aac21b04462d4a0a7c14f00220552224c44b078e112298ac05108e54c4e2a387c18a1216323dfc00b0f821efa988c09d01714b4e19a92908013002400092d2a61f10c43d7530d8cf211c2985c66704814c261ce858f068214fc0a953078ab2157c2ef47c5907a21043de87c5118622a4982c7570c6a1aea96ac00900024b52981c34907c94c063a3877ea5ff115c26286a509254bf61a0839aa5f701440a852f9a5ba20fa97bc8cf11494bd63e2888b0b5d1fb600380010fda0ec2979c10d03291ebe3c287aea5e322a4977c8b310814bb622a8478a5d71154117805300514ba6327864108f11fb609387ed107d4b9e33f8478a5c74b8c35d47ed91a21fb2457c8cf115d160627f85050b02177a972cd7b1af2177a971d2dd114d4b86343805308e9217e44c885ea5bf222496ec8d110194b6e2b985aea5b30434027836f02a1204e45682410f931f2440952d783b6028a96ac6650d764a8c23452d38b5e4aa423452d19166222a967c3670d0a1cb43a452cd848e00a2965c5090a0e0c5a964c78504e61ab435887aea58f08c413952c5821a063a3fec5f50ff94b0e14e8333062d4b0620381eca57f051495ec13300514aee097813f005107b62fb81eca573044c1f252b787fe0ce422052b58c32075c06c8204a5671e1430b87030f594ac611886b304e54abe332866b0e4520d60ea92ae8fdf22cc3f747d38fa620d2442c8d110b5220e46b88228f9b1f34441483b910a226c41d52af880207ba956c85f11322042955c6c109b54aa642d88d111114a9e3608780a54b0024000866508ce1aec951c85b11a2229a92ac2970db64952950c6c70dc54a7e19b8440a53b22e438f529b9066233446c5299853a0c4a94bc7d111b91f2e46a86db0f9622dc39148e18e4222e647088e311691f3e3e788b8a4f70fdc93d5295a482234a949c20917954a461ff844087470e8c947c3d906354a36119823507c94a2e0898028a5130a74172528783060712934c40d24d11fe646b87f8a50b49cc21d5283848a100c16f5281822a080a93fc45908b6177a923d2470e4549f636d82c0a4f717c493cc6db0f2149de1a09275853a100c1f25273a48a2142938cafd15062e74937c405027248da936c223043a29b2935c1ef03d610140a85269867e0e3a933c5f10f1d49960eb817b0405498e3418476a4c3202c92fc8cf10294976476843b10ab1f4c42a525ba4ae1e7292cc08502fe072a92bc8e9105f22ec41752558e3e494e17d88b51053238c4145251821a00a2927c1d70409493629f856aa497092c14752498e3e1e44923c8b7248b235c46a480191c62002921c8eb100f226c403524191c6238291fc441247b0f241cd523b87fa110291cc40305c11ff620381ee8fa31f443fe41ed83aa04ec0f6523783aa07b291ac091039948ce36883df0bbd) (ReplayFast.packedGroup 6 0x4ebc9c253b78db6492247ad3b7120e085447a53b7841e088c4bb4a7f950229f41d28a7ea74b10a41cc5395821a06429c2c455270a4e042e185c90b9640b4324833b085e081410182ff2517033494583e4a6ff19043218704a6831edc31748138cfe1baa27ed1af23661c1c8d841ef8a92130c26784cd0112023c048807f10260a0413d81ef09fa07bc9d180b9013a186428d4fa78c32081227ec31d273e0cdc9da845d25e2029405c809d26fe3e9c27e8217019216dc57381050dba1fa427b885710f513f69bf8a85151629e42f186dd268213f29bfc20f044a2f442db852f0dba13dc9a0c87311ae22dc38f86ed0a394bc6978820f044a2e52978caaf24b7085c53d4fa781da14d42db8a8b155e146c30b851d052e106c2fd8af30dda3db692d82fa83df12547b6937d03aa07ba7b6c31d092a075c0f78155066e10942228f6d1f4e4a049789033837e06cc81952f181be05547c3821f2682298c3d98a770de6107492a52819ece3e8c7c08f570456199c7bb92e326653e9e0aa8425086e12549bf856525023d9c7d18fa71f02199c7bb835b037e1aec97883b4a6ff075c99393a8a5034a0410d8225163202b45b252819f0e087c53180ad14dd3e7e1b4814a9f0f29d40548a9c9edb14d42978f6d037e2b9a7c1cf6d0a6a03e40aa877f0f661d2c0df8a75153a2abc57983f7052e49f4379841d0f32208e94088229edb03e47c187130e1a3e147c38a998cfe4a820f7c45503d207bc2fb92e7274a11e432f8a9901f23db407c87131ede3e7c979c69300d244ce35d8f9b8f7a22927b6cf831f563d760df8621153a1b7c5734a999eba484c7d190fb235e484412092f915313d767bb86bb114a233c40a8863101a3d9c7cd8f811eda08ac227806904c2120c1be83810ae64bcc7ae480d915222cc420880d24362a648d84f778d221a4c899480d914e22a446888b3101a210412090d515324402120c22b006e0ae41204a99837e2a640568ae71eee2b8a54cca9d15323dde114873b0769204e26184cf099a1154044808f012212549ca8f7703ae4dfc9db81ef0bee4b9c23c865f0d0e204a9bfcf4926fe4ede9bb8154a6ff03e408181d708aa07a40f793a50b8617dc7be84790c921a1c9bf939702620dcc3bf8029068203349db537f83ae109491d8203267b04340a84f7788aa4df40ea81ef0bee4b9c23c865f0d0e204c07c81031ef21c4c7bb48139e9a3dd48bd917922d6430c34886bb04560ae401b88129e9b03dc99e87151f493d267a4937f1e9a03dc7ed53958a92130c26784cd0112023c048939507a24ee42108423084a4df405c845500424e943bf93b70d0e095423c814706e94ee69dc85c30b8e02e404c851aa7734e7c0aa83d707aa0f4491b80b9003e02749d293bb0ab64ee29ddc45508f205443438372a77318642ef53b7a7160a2a9dac09901b54ece30885dea72b15242678089011e0244220815527624e7c0eb93950b864e769d18204a72b11549ca939d2747026405c539d83ae07fc1028615251a115491b810d0052065404d93a507ca0e4c3bf539583aa17242e89237040608140869393813200a29c7d28d07ca1cc41a545b7953a083c5c145498a920ce41ff85b726ef1094220534b878a4d2c469528191ae23923d1c1d72502177a318c133271d16de9bb854907fe0ce4047809126fa16dc0ea845503d207bc2b092e708f21a1c17445b7811e15241ff809126ee4df49d28631099e02243d180b10b6e022496980da8b6f0ffc19c85b70efe11041458421271b08c49c5c6b104e54dde2a48339099a023c9bb52d388464b4a9bbc3ff26ee4cd22dbc4230b6d4dde22a85f50be640b4973868727394ae62e192b88a9313342a4863109864c6e30592b90c51152604780910112133426784c30a92170c31892b98b8e14622a4c155080e4e940ea93b1273e11540f79237016200a42a48133021a044423c86412742080c2c6842b08661dbc3dc87788c63133422a8089011e024431886570c864ae498d815503aa101c23c85f703de48dc05892bca63711548168629270a174c20387fd016248dc95e8478a05b115481652b98c621b1c3678643099a1154044808f01220ce41ff82e105ca110421287a326fa4cd4816c5f308f11e8e05893a28c63130c2668089011e02443d193b30c621e9e19c84488c6318bc376845502aa4e7c9d881d5080e4e943d383d907a60a7c9ba829d0c624e8c2e185e12716081410192e7271a04341638379257240b41118ae70a5e1b6490f502d95aa31e46258cc3272640b295cc229044a2b3c9ca8aa5156a0fd4194931a8f4f101c0ea86a908aa4ddc2e185c927164b9c23c868705ce0b84058833300521c143d392b904054dde20393a503aa1aa422a81ef246e4ddc058842b0f4e00a408681110a9218642c6876ea7671e8c95353b1a76208a41128906a7632884111891e8c630f4c1e583df26ea18c40aa939f246e04349d4c61904054dde0ea840703de02c491b802926ee04341f285d104054df622593a88c630f2c1e98339088d18be31885c30c5d1e8e3d1833907fe4df41e98440a75f17d499a53ad91da212e1e2885710954eae1c788e71073233441c502d86520484816454988aa19142a484790bee04cc2b553a588aa1a0c23c85f70aca48da9bec7a307fe0ce49be84c3099a0224047809105c20b942208425274a)) (q (ReplayFast.packedGroup 6 0x18dc82e80fd060a4dca31bc65f0c6e18cc2bb93510906440c4318773119e4404443866f0b5e43942a6942d88aa50ae0268478a85303cc9b9d3732185509e22a804d08e94d4631b86350c6615ec9b2838510d24d443ab5373a8464dcaa12d3e727be4b6aa11c05d27db4fb404142ff85fe4352a10c05b26e709f485752db845a4dca17fc2ff0d7e1b0435e827d215e08b402d942121e2115c0e0849327f6505404187d70fba1f6c468884d1132216c447881d04c21a74881877325b644029fdc38307024fec881542185fe09f4857805b27da1e944348899103a4fcc1c0905d0382507e1828082a83b216c2a888d1111216ca9d4d3a92769505622b802b0066439433c9414a82f115c33c9416a837193c3288028a833113c1c5936527e64f7e9ef8868a82f0134a0ac4c108e9504e2bf85dea8231a5c24042ff81fa430a164c2ff0592027c154540f8306072aa06c75b0cb9502e02e93e6a813185c3d75407909a232a44ec8d1113a18fa9a8c8991191230e46788c2a69b00140b752db8d4a4b6c26090e5089a00cc9a852db88ae124c9a692daa80b4404a01c77722094d362a6934ca80308b402d93738d3a4dca9ffc44d006611a29fec43907654fee2c4905ca69b153c2a990e5269a40729afc2a507c91d669af885a8eab1d6431d8754a7f300cc9e553f7845a1a741c58260a7eb07d47e553f3845a1a7c13053f185da097a9f7c86927be097a9f6c7dd27d7213443587a4a7d34f9488153e7889e1a6c2ba8482a7cb1dd48824f779eee4f9477d8071094643c29f2c0e5094e3f2c03b90f09eef01549f28efb00e201bc7bb53e580aa03947e5807500ee3dde7bb913321e14f8e219861b263d4f869969048858f0b4c16383e482d308b40d2838102d22a4413053df913220729eec6530e094f6e00680170cc243f416b80b8a7b3198435d53d780da3bec9eac07327a703947e553d18d764f3e9a188a4860b00bc80e810d0066439422a93970056377c6ee80fd01ca430c7e58099005208d411993cf07ca07ec18293b4a79f0b4c0f193bca79b0bbc12f53cb889a19bc9a8c54f08d1164e22b84c326a116462c885cd0b254f2613f877ea78f14fc2c753c581d63f2a9e1c7290d0619729dfc19b0d6e113433284af2662229c45588d11132216c3ed93bf0386407401e93c18aa211a29dfcefb052600cc041830100ae3f2a931c45524c54ec602c816f000a020a9cec38b20914e5e018802d1ecd4e16227848302d60dec43353658d3615ec2415333a7420174991c8ab2567020c940c8990fb50e86357807109250e7e1cf83d10741495602093a2a35f08ac9995049845a3d727d7c1950022024a7c4c011001a063a7c3c00d03213dae116825f26ca020a7aec69300ca09820d0c22d021206841c0826102de2a4640d837b91661fca1bbc37b07920dda48fc611090e162a412c5f3101b182431447a382fa18542c746eb827617dc2b546e78c1618b2366c4312565065e1f783f917d9064e0cb80190325157e086814a8a9317cc31441fd8dd6190c37341ef8bda02b499086df0582079e46d80bf91762092051c089011e024426684cf098615240f780bf050209ec051862f087e4e12051c31d079e0f341f383c708aa028c19b8401087e0ff49be81e703fa081440687ab264a1aa422a878326461d8c3b286830e9206542af80250f461b3432e480d818220349df80b5123e086c5b88b1916562574379841d0052495408680f903663d6a48fcf87157a247c7b58f8b06b200a40868f5a901b089410f93c283fb18649be41e7a7524df2051c3cd078e4e7c9d48155080a4ec49cf83cd07960f1c22a8495273a2034086802903ce028c2e7820483cf07f40f3480d82aa11540f585f725ce11e432f8683101a03e49cb8f891eba3eba406d281206620345488f770d752a4687d91af242241241ac82b915214e8634886baa73b4e7c1e683c727424e729ddc77122093d3614b82fa817f07bc2a484cf099a02240478091277602fc9cf86191e993e9e34382549efb0e5c1454f4d82aa10149d8939f079a0f1c98f820503ce4e8c0aa845503d617dc97384790d061a1c7a68fa701f24e5c7be4fa79eea40a48bf917b2186154c1af82b917e5079e22a810d03ce028401441e7880a0f3c1e681e702a2156e2ad85de817f1124200937d07fa0f341f383c70f6602fc3bf87370d063e9c9be80c1277e02d495a93c1043608945b88b191656107436d878d065e235614b86f305f6235446b882aa7834f0c10f8f87155e2bcc54e891f06521bcc36d82551ef63de414586ad1f071b1c38240bfa6fa1dc405f8f49018203649e093c3043e2abc5798a9d06521bcc2f886db1f0649229e1ca6514ea298c53b83290de614d42f293b6a783086c1128b7116322cac20e832f0de63e0c92a53bf819e4df29dec09901694eee266862f0f6e4eea9c2d385078e0f249c1860f0bea17cc816931f08121a0c343932706ed4eee26184cd011e02449dd9385a75e4e02101c3cd078e183c10241ef8a92133c2668089011e02440f7938504054eee31793830c1e171c81686410c864e6c28c528b819e00a27a6c1031e990c2e0568fa4840718bc3db8455266a170c2e485cb0bea40b49c080bf0c92190434186871e921dfc14593b904060e5c139830b25154ee6215842f04e54e1626681ef0a92022404780912682) (q (ReplayFast.packedGroup 6 0xb242b986b721e21364227869100ba120c1c8886910c6439444c88cf11561f5435d80830cbe509c9cb4395889e5152164c2ff0d6e0b24147439180664c8c99842c99eee158403d84571df60bfc35b82310d66124c26d946900ae3f2c164901d021a0144014809928dd0b262b08f770d6601ec118945721863beca3480571f960c041398391072a0df422b850f0a2a0bfca0f91030d1e1adc24984db21aa07043f682c9115222cc42083b106ba03c48808f670d0650aa164c2ff1bbe37749ec90fd05920f9416a81fc8fdb377c6ee854d0fda0d749839100a8d3158477d90d503820c1417f941f22061a3c35b8f770ac201ec22b86b30926136c77d945721861f7442688ad27b243f4409946e8ea708c418186c704e61c141be87950ea5518e39585df022a152a409c2d71025507e17f8f770ac201ec77d90d50382515c86193db28da0c0487f8fcb0d1a015ca34941e8ac33bec86a82ff0d6e41749d491030ac20a3a9d4c57928c515867bb807d0d663bec82e805921aa07042b0808310874e5c118945721863bec6ee80e51f960c04321d3b527724ea22b0c2ff0d6e3ddc03e84570d66124c26d82311df643540e094572186377c6ee87db1132210ca34868d21fe0c0c289850d27160df42b083b10e0a190c882877122020d7480e80510ab611e2a35c1110bbd51a63ee884d115a4f522b0c7a12209156e2b0855aa7ab0bfc35d866327774eec8804f779df643540e090f100ba3ddc82e9469060b020c9ea83049eef3bec878805d05fe1adc26c81c128ae430c31c8577215e3ddc628830128d5518e1c281a928ca2134a3154658d1e5192a38c22d05ea097aa14c67d0dc111a62268468a84308b41305385845a1a4ca1442c98d960b227bbc2eb05fe1a442278efb00ba120c43188cf0faa020c0029397270a3ddc0f980c9284151be0788f66a8db0c0c9ed53ef845a504417a93eea8d70c0c28e53db80f208c41cb938a9eef515c86182ff27b63ddaa34c7dd109a21ac17f86910901519e349822d04c2207c4269465915a232c98254638fba1fd49d8545d85fe4cc4a2e90e4a7fb1f149fe47d980b251843ec9402a8c300bca26545f81a200a2a2ec2ff0e1e1aec87f86630df64f0c880545b91525166459884127f9515e07e8efaa8ab15dc24153cd845a4f32a29c69327ad514604e85dea89f198c9d0544d835e020aa25d2a32741505e36386e0a8271c0c98754058eb2020aa01c109034605ba9fdc58528254f9640f863f109a228a87dc5150bbd148622b807b0b12124a17fd417215e4f94881869d21aa501487d86a505fe125422b940300e2124c9fd8573045a44143bb91010e4e1d5c46388b31036098412e80611f96145c87f82ef0a41068603281a0a8934cac1d94c69a202435480e83770ada0d746345447918e22cc40d92daa807505c85790d5280a115c17f849521f63bec02d9403001a01ec82e838127ca440c34e8579096250f40d090e52202407433c856508ed500e77d9417215e435487d94050d4a115c17f8495092607042b993fb28064404a1e91030b121dac25890e50cf2511480e837703920d74559544580a211d2a1ec05b2879505e87d827f21f6501477d827d05fe12c487294171df6430c0798f66a807500c87d5443836a0d74a1c5405a1e20bfc87d84a51df6435413f90af00d21a7c9f291030aea0e0c96d881f109a232ca0253e5a7ca43ea290c2872185147628e85cf0a4150e61c1932d25b522c646288b0a7a7038404980411ecd4e4e306862c908b238c42283c48fb31fcc45987d885ff0bfc9c980711df601dc9e953f18d7e19729c9d39305fd4f5e11693f0a72743c4227805521aa4e4c036806f00d641748578fcb07021a7c0d685770906219c45987f303ea05c29c9d0d521e201549c990af0c724f5c82e46398aee18e29c9cefb00ea4f4a23fc44f08fd18e6227869f27be15c61c093f285ff43ec17f8efb0ae21a9422b84c9092615cc86a86390b12440c9c9809304fe011c02190af21ca40749fd869d089a06e4a1c5393a1aa18e435284570992124c0c181770d4a115c264849304fe0a1c04590af21864fec07b80eb13ea4e4a31cd0d50d4a115c26484930ae641740d6827f288642bc049890d27f60194023804321ca407431c86330341510e86a905d035a1a9422b84c9092615cc13f8287011642bc86193fb20ba42bc032822d08ae03dc0758f671f96026428b90ff05de1a6412f881b11661fcc0b78171020e07cc01493b5046a4e944fa54418d82024a9c9cf6727263f2a9f5c06927d64fcaa1fc043012550f634e92db0e4e50ee3ab9407a80e207a9f4c76b073d15c617f8efb27d243ea2b6c56d0b8a15c2a1cc551007a16bc444888d11a2226442d88c908d218d43ab53e9a1e209fc85793e921a950960349424a7d74fac40f53e9a7d21a7c034857507064f9c4348899119250163ab8727280950de3b58590a86b115423b53dfa7be120aa19c5f703d550c62ea85cf0b1550869da8fcaa82b0f2c1884639807a1544084846902de216431bc8cf0fe10bfe87d82ff0382435217fd0d50c6e5054352845705fe18e431980fd2186508413e90af01061f6c44c881d25b6098488193fb0ee6124c88084c10cde4392a17c6390c6650a61c082608c6f06f431b53738baa162a31bd0f10c6e3d9c9cb94288c6f4354878805d05fe) (ReplayFast.packedGroup 6 0x14547e5806121aa11e43a94515840a05ac001806d08ae124c32083a122060bfc34985150a1e11e486a83830ea61aec45388d110b61fb404980430fe640723f6c00302d6070c3ef901d21ca1fb42c9447982d60bfc33186652202222c872420588ae05ac001806d1bba11e485782310d662224021810d038600a42439395277218640678204911305ac23c90af0d66223c17f84c321ca125480e855126e2216c46888890b5e15cc3ec90e5203a154400182ff0d1e1a3488190ff27b60e5c3818c690e521dba23cc49502d6130c87287df05fe1a4c447866508ae000c0368ddd1bbe121c23c8043021a4e540ca842b04c2018496a8fcb0a9a033c99381510052101494642618d2608b4321826088f312540b584c321ca0bfc3498478915b0da41f2488f911e42bc001816b06fa024403692b10d6608c4243819327724ad2447c16b0986439424a848705fe1a4c1be816b000601b43ef8195021a11e23efc2ff0d26000c0b581c308f31f6480e400382d61f7c82e82ff0006019c02f90f11f9609ec23c42e989c6177a171c2e307960ba2446c5c70a3d222e0238457103f1a0c23a400382d6000c17f84af21ca11dc3ef849504f6430c0b5804708ae0bfc38a90fd0cfe11d223cc47921851fd6032822d28062a447ae47f382d60bfc015804721ca09ce257827288f3145c23c47dfa0ba42bc032847705fe43540018381092a412440a881b119e22cc41e87f3035a0ecc3ef821502e11f7e22b87df02d5000e82e847708ae05ac17f90d5035a000c857822d0d260e047ae881f109a223c45693310d76439432f84c30b2615342d787df8ae615e41d09102800705ac13d80028f8b1dac2c7400388ee1acc82e90d5035a0bfc0b5807108ae430c00184930ae61f14881868f070a4ff23e2c6b302d601c422b849305fe1dac95887df08f1000e001809102d5000e17f90d520ba06b40b580030d1e15e41c287c528ca0ec4426834d0fea500c0b7901d020e010c0a8854d0b5e222c44688b3113222a446493048007430c23b86b302d601c422b91030006124c3b592b102d60bfc04993d3008e010c7e590e5203a0c3c3ec868d21fd000e88182ff08ee05ac26190e521aa430c03891050ee244049cb92b1011e000c34690ff0fbf0c3c9e2400385d6153c17f8477046241740d6816b00e2115c3ec9331203a229c45288a92716234446788b310b61f7c44593cb0b5e000c01c81671ece032c7e580d901a24dec95e8a86a72f0bfc23b86b30eca1c3c38a90ff21fa1b1c1328704a71741740d6945aa6e300f413953638d1e190c9ce535d8aca4bb29a8c5c325ef171c28d48638d22218c97b93a0a64719fca135277885249da23bc477037e4352421c34d02a11586426881e88ef11dc17f90f10d22113c0b584a31086070c86a905d0aee120c4348899103a15849c290ae8ac305ac23b884321e2070c82e857705fe128c348844f09064414434889911564354991856121854c8e13d816a8ac30bfc2518439289e1584880877122053dde2e2858a9087210c17f90f109461a4422790d51eee41742bb93df27093dde87882ff0946210c0b5847700861a44036810d10c6233c4529331289e4f64872910121fa11542b292e690c708b4227881510c609842418efb86fa232e2b98194908742bc878847721aa210c82e82ff0d22113c2518577090621a444c88ab27424d449ea9102908705ac878810d119621a444c88ab10860bfc251869126624e84a2793d90e1e439432f910121fa43fc22a85650d8e4bec3a09366919705ac03782ff09461a44227848327ce15cc88183970329210e13d90c28fe3184c98747db8d223e6a23bd0f105fe128c86a8477215e509488187db119e2294a2793ba8fb70bfc348937088ef0bfc251901d0d22113c0b5823100de11dc88186b10fb641742bb848310d2218c4338899119e22cc45588870fe616bca01855106fa43949c5845504f6517486147dba03a11dc88186b102d608c417f84a30d22113c9ed827b21861f64872845526c651723ecc03d26624a8c139447785fe128c0b5857527ce218c46788870b5e15342a98551220243943418455008e11dc051816a8ea74b6c321d35d0d7518d633286912265158634883850af61f141d944798e1e43fa1c8c23104d60994321430581ee3d9a164c6110b1d05ae77d82ff097605aa139c44d0cca4f020b5c2c928ae430c77d90d50ac205ac02a805b00b2015c857905d1f9608c4359830104e6063407893b51ecd05ae86a856108ae3bec0e082ff059205ac31a858922061a3c1c890e508f222ac44c87db060911e602882ff0d76197c33191010aca11e231ad0d50ac20bfc35b863500fa0a3a31ac2c905fe43542b08efb20ba4ea488186350d5e515c861875327aa1a3434990ff215e0c0c3b582728ea7158417f8efb20ba4ea488186af0382229445588cf113220543ed93850106210c857463585fe1adc2c3c231051d05ae86a85611df6070417f82c90ae6515c861901d28c21f743ed884d1132223c45688cb103a16c430e816b0b12161c03d91030d1e4b6ca3286bb27b242bc1be863521fa08c435982730ea60cdc98787b9220905ae16485731df643540e082ff203a51843ea88cf0fe21f6c44c881d0ac2515c861905d27524e143ec8109220642bc1be816b046201f49c5830127e9158677d81c105fe)))) (q (q (ReplayFast.packedGroup 6 0x1e0a169c1e5029a052c2b1837305a602ea9d4c01f0222177c0f280b6a74f186c92750f58cca1aea409c81300c20984a108661103a43d443487a4a033435c3499018a72f215c2a8885d25a214d42d953958ee243ba9c5c7a50cca4d0c45293a0a6e3199413053658cc61aea919c03924654d1e3378468a6671e847c15325808e4c5e33c8474a4cf09fc7e6827b0e323f0a80ec401246d3f3e21281fe81973f3c9858fc901963ee42bb92672039417e2ba905ea62b219c96885b09f9f000c0388fcb24d203b47e6870d1f9d406686890190fbe435a986c343022d499e001930b24ce127c7e4526780e23f2c933530b81da000a982c5cf0c5143de2bb857921ed40760018621203a334297bc48310ce4b4431085b0a5cf11d423986830ad54b863078200a5930e043318260a4c7159493152bd80e23f2a6eccdd91bb6177a1d1c42907454ad62b2877ea56318641005059a0b20e2c86f505583ea415293ec3810706417a065c06d0196004404582fea4d70184a2952698d56124a065c0cb000603b47e25267896a3f32824c719209148f691e8442a46713b499b47298f061ca43c0510580c642ba881d05d0f49440633f8474a1ff043417f50fd8f6e1122878c60f249d43a63d8862ea1cb17d40f550af8f4a1a7c176905d90d6158412f488da66a182c44650498e2244227d7c4a9093e438a065c06d0196024a7d3c6190866493a005c7ef00150bfe0c881950856081630c924e8197000c065905c82d71ddc22440cb85fe070c0cd806d050e09ec00180cb1f4e05ac85780ed1f823ed47e682051f8d032e22b84930ca21aac01484e30a3e186406581989f4f412400140cb86fa000c22b84930d16194432086ab0052025423a8faf01961f7c7d350d584122d7217fc2ff20ba000a861c6b30925417607681031f853f2e352849285ff05d40b981c300060a1c13d8fcb05fe3e9e0768fb485ff01b400182ff01da3f047e68fc70d3e1f7a17fc0030c420bfc82e90e709523e9a17fc0030c4212d417f8fa70926148434587df21da0e0c8554fcb84f60a1c0cd80031f9605ac857c49f0c423ebc348848110ce4d0c96888a50b664e842a6865f2869417685890f3070614848864fcb80063f2c824c0ed1f91407699a860b25ed3f2e03684930c8211d27d7c0ed1f993e9e6508bab266a08242fa8b409f3f49fca314f6b88aa51120b4c69302d13d9e0398fae9ebb016c7b54ddf894e4cca6eec1d524d51d4e34987528d2f1a5c9f748e380b650e231cc0690c7107be1fc81ee91af08c496448cf8f1248ca466c3f924f9231e251944e91770e0ca1e48b380b6510a451c065285d228622a93c2913f01a4a0c489b889e4d922b8c0690ae122660878f9e912f08ac9854895844a4e9a11fc22b047d08f6115823c848708ac12141e1839e0782232c44d08c911ae226846a90f30e9493441f983a207e2131c22d04c5096e116825a8907113c241425f845a097a12ec22d04b91216227848490af12bc9b8480990ae20223ffc8570ffd1fa642b87e8908f226c423484d913621e23eec84d0fb9137e44c84de8f8f22643e34869913221a243bc8bb10ed1f9e45d87e69067233441947eb91ae1faa3e1c8d70f8521ce46b88729093238c424410b91c6042a41bc8e3106d224e45988c68f77233c3dd463f914618fa448c8a10c7d21be44f863e8b8322542e0484991221702423c8970b811fae44985c089bf21bc26f43c590920f123e1c8470789042e3f5810a80171f0c00547bb8f76002a3e3c7c7001531a60ea94329523018ca0848d18bea4e0a464c06927e50e8622b83a0918b1294a05488f84624ee2445c22f1f4d090633682408f4b01a43d2488980764d1a42dc455262921063c29316903f1154973481588aa4c323fec1d50ff9045e0ec81168e6b1e1c39a42a984660aa23d4c7850f511eae3c287aa8f5b1e143d641e983aa07a20f5c1d503d507c60ea81f084ab08bc12a447388aa11ca368c7890da1124e22b8492869708d41a5454b88b6152a100c1d70401081e0eb820683ff075c0ff47f387f6499a23ac45508e911c622a84708fdb185ca0945218d5e14823f0c7852649145603e92b088fb115497042ffa15a438c102c6930fbd05ae03180691f81032e7e390ab21d2018417a822d04be205440c88cf118a20f43f083b3042a032a051c3d907a60e6a001c003040a05ac17f86b70146134a23bc691089e4f4423e43058a7e162a001c16b00060814878847700d242bc28a827b218601b4049804106091f660b980288a2b05ac048816b05fe0814878847700d242bc00190d50386407434884a30fb243940238455033609ec86184390a2a22cc42083b506ba207c8804515840a43c423b8069215e000c17f84a300c63f2c348844f10ce11f4387857521fe440c18793da88f30d342af4205a1aa06fc17f8205000611e4359852122061a3c0b5806d0a2a1fb487284af0fb250fc80e47ed840a000c359852102d60bfc35b888b0efd145617f80030d661484881868f02d601b422b849303064ac49df90e511164f2223cc20508f2000c17f90af0d2605ac03685150126011c02190e5203a1f7e25787d88a2b000c2c4816b05fe145444590e5095e1f7a28ac2ff0d6e1dfa23cc20502d6000c03684570926190417f90af08f212bc872804708e911e6102816b08ae0e8488182ff0d26) (q (ReplayFast.packedGroup 6 0x4d0c8d7904d0386043442191e921be0d341ad81510aca48c286fc2430002120286ec169231a00ac0238043008247a48268fb10aa20acc85c50b7872248140838285245242dc13b9142a16f0114251806d00d2437482681c3021a024c43190b70cca47a286ec0450d221f7c8f4868708ea42de0b4918d099a42da85cc4af21a10e461c8900902d24634284921d0a2e1c4491650ab86b246bc84fd2f90769041e0839009072305a4075918c82df4c5c8f44107a1723ec48df909f020e05a48c6816f107a497c86e8391245209fc8a1806504b6232417790ab24090e460358169231a3adc35b828b0722437a86ec06b02d246341be8381228609fc82a90dd245105be0b7837d21d60e04914827f228543ae0358169231a1adc14590dfa0aa4376387922c82df05a47e9918c820f02640358277050a46fc8a19229035a019434993850702206c92f837b114a4cc48f492eb020e05bc2bb9205098611f27e9c4391fa5435e02282e2a1a319cc99f92ad08d142e60b480f7231942de38c921ca16b0ffc22090b187a60b92856d3ad0f3105a60b490b4a0bf0e542bb8bc7a5ea219a0b4d1bf178e05a48268287050248a48888693235e3ed633392e2978f2f1c90e8fb5201201840b4904d050e48a42518693240a0a048df9111235e202c92f825f05ea141c9164bc7896a435a0b4c0431f6a40240b4909f00da070c0868bc7240a018c0498495050e09ec1409229228644443338862978f01b47da8093092a130c26484c704f648a482f914282d3435c0b492050aee055c2c88fb5201207d40d384a3178e4ac40488a88978f4ac45e34169a15a48747da900903ea017c02184c7050e09ec1409229228646fc8889385070205a43338817000a098496e84af048647a41ad9263246142b67da80ed201142a630c931e9f6b0a1c9148fb523d242a4255849b21b942a67da91e9050244441439229237e09ec8a190b92152010c90e904d235e202c44c90b69f6b0a1c91490d104f6450c8568495098648147da90b0a15b011c1409111050e48a48568fb1006e199c8df827b228601ac04990df209a498c0e19231213e0d6c032824324c24e1286fd1bf050e48a4140911121a246bc96e88a7216212d425190dda16e487286dc7ef101d42e685c90d7850e48a2868c693216942e68568fb104f6450c34990b9243a48cc44288a7216142e613d82812222450c8df806b2172131c9c59204a173199c34980932172413497191aea173070c84f806521670e049b850ada15a42cc90e50b78a12481285ac27b228542b613d91430d260a0488891bf216a125485684cd240a47a444c88a521e942d6020806b0126142490284a3113218e4405909f235e070c82650b38e324634386922d04f6450c28b920509421e9443488ab0d2642c614091110cce1aea856c4c7243a1c34855c517245942a60228043008244448268fb1246621843e491af237d417e047921d23d2402438c918d00c2199434991bf26e21f7c35d8381209a229c84f81c3110a4b7408682812222210e01f846904861534421505b8d3e01a41779102a0ab0c3c80cc6ad258d40562bb905e9fa706b41d947f58fea4d121cac06707290226985808924ce000a7e8c42108853f3605f83c49f931c6438690c89f8f0d041b84fc58cea505a7e0c64b0dc13ee687b905a9ecb109c2234dd1884a111a545c56702a10816212820490bb13ac99b4813885a0f923fad2d110cd1b9e9f38575262918ce9a886e68ac701949c24513a83a215a183c38b0af21fd2065c66526c5022606586c101110b4e2f9856881130a2c06584950006022416990b121ae18e487990b121ae0e047e6805f0122125426190e7035a0c1c319868b0d321a74884910d221e1e843b8910b0a9e144c40d885d04b6119417584eb0e0a1b1c8834513a5de4b441d985b30a1b10dc30e87b8860f435c0d690b107023f3402f9421102e206c44292d1221e14345638307221914360ab90d7035a0e7c183c771221619bc2a784650a5616ca169c089019612541698fc11f8a01943499385070220744348261092a19947e384c3072a3f22169c0890196000c16980030196125404890a90a1a158c34890ad035a204c34690b50d16144c34790b902ae023c38990bb21661e8436383070e0a0ccc545876f0c8a1b92545c20700060e641a3834102a2188482a85491515204e85593972029158e854850d2156199424a86bb11524b440ab8091035a204c563856321712b1e0d68385158d204e1cf8563a17618842d9854f0ee242da286c05f092a130c85685770d2206b497b42d38ac6204c86886651ba63744349805f0122023c24a86bb04c24d8c45388a506fa437c442925f268648cc12f87a51ec60bd486990db20321abc286851305a5204e349805f012212549c2838124be22940ab81ad2662204c1cf90ed158f15e456348138d76198c332939521d5158e24a84c30ac6434c44f87a521be4d0c45288c721ba1dc487045638d26017c9c28381103a21a43d2881301c63d92044c0cb26163ee47e08fcd1f8a02247e484950ac63ed64528899a6861e922b1d4251fa6231c7e887711fa9022634980890122023c24a84c31f8e1f7c9988fb511520434977819506fa4dc496a854d02a20d340df83b085a74ea42b185df03ca0b4c39888990ede1e843c145638e5e1dbc2a587a10aba) (ReplayFast.packedGroup 6 0x529c57e83fb28a62f2c5db831d066a2e3437987b70c5e149498e8bc2a8a732c45db83ff084e52b4a298bc8a95b32c4a53821f15f9529e6588bb7294e2a0ca5685f5044a2f22a57c3f50e761e3aa56ccb1294e2a0c112945b1791513694e871f0b76513445b54a7a5a62e345e1897d1302529c5ce83ff06720fd42208427179614bc19494a98de64c72a53c3ff027207340f481c7008202c40368029252709141a183709963083c9498215159a5254a5392c11962101c5068a090bea524491b813918e252a465994ab8302522aa54c73b07ea32bc2f3860528ae1ec43c78cb711a6107c920879d0f361bb437987511886324414e80d7085209bc18d54a784122d2aa52c24506e1528e379879ca9430d041ba549f91a620040fc549d908e237243fd2850f1d1f4e3e9887ea93709a41cc5499887649cc3c8483b90760e3aa4bc84d09e5525610b8cb4a92317d4a4854938db213caa48c7fd246e0124058812b00514a6e1fa929b0f1d51f63418474a8e7150c08b5293a8e651f41ff87b72526523e2138444a52751cca3e87b725262d7ca46c5f528ad522e04281caa8fb51f4a44c4270f665212a43d2470f1552161ff8444a8fb085c66a5473a8e651f286ac21721a951f6969947ca907060496354818da61e42a3fc13906e951f6303841f042e314c3798329199a51ee297944ea8f309141b9541987fe0cd4a0c54778a7e1632a3ac48f0cb951ce3db87a6a8df05041ba546d80ea00a2a34c6f32539519603c81caa8c712440c08590a8c3152c9e253d38c8a4f4aa2ec5f528b71edca2bc60b0c555156297931ca8a71ed42224adf842e2b7a223c4270f66111aa27c6d9253b4a743ce544d90e613e2a22c21504462a0aa21c60f24c950f636c8bc2a867107420f8b8ca5374a6c1b0542f87b20b82a15c441283f0f4c170541d828e48daa0cc423088d504e2fa901ca8231d443cd540b8f6e4fcaa02c6090c55500e87d84f2a7fb0fc42f380af27eb048c0f053f38be618aa9f7c1e110ee1fea426c84d11b94f7e15086e0a7ab014488053d38ca61b829e8c42124754f361328310a0cb17d441a4f018bea4e22778c42108893bb68328ef100d2019c7764ef1a0ca3c040328ef0a0cb016402d805d20c94d6602d84a50d3e020c9ac8482a57b132495e53c9a6160d6c97152ad807e4c2c95693caa78b01240a981d503ca177a9e1c6791ed54bd641782faa4a301cc92850558d3e097a804c10f06953d0e36783e482df01d482a4107820e3d0c804816f0a164bd29e0c615263d4efe20a83c585f620bc1e253bb806607043acd405279509ce01794610eb209ca9dcc1b527d94d1e2aa9346a76700cc6ef53a9a50222ac9cbc6930d754e563499330a717211441082c0a4cf00bc25890dea45b2114469878ca45312cc87a521d86b208f23dfc6870f7d210e3398842a40b1854927472d8e5a0d2a8f4c04d08e546fe333910ea2231a1c02992ec8d9f1b3c1545009a37e4022826c03301053ec6088854a8f7f014ca1a4159889e08ac02c802d114e229445592dd26864a0444b84830106056405387be82df05bc9338fb082df05bc91481071e8612ec82650dba1b6090a826d1bf20124134902816f245248b42849110a37f041c0728f42a31b12fca1351118e1a4872826d18d00560134025804923d244448df904c833f067c04151bf820e3d0c02e91bf250251328dfc16f24521994408910d237d463691681071e8601740b792290d1a12040838f4300ba21ac43487dd11564634918c1bd010546360b79229020e3d0c0188033005e44448f4904d0d0e4bb42b288c7246105be0838f4302de03f48c653858cf2132ca13526380a2498a87dc8770b81143e28790faa6c71a649e6530b86b64c2a0b7c1071e8605bc0788fb0a66f19cc233530b8ce2090a97cc34107394bde12192e3a5f20ec286dd0db024d450e2a890d082df46fc971922d04fa450c34c81071e86016c141911100624bdc985825f05ea4024284920502de4fb298ac8990fa94c2e0838f4300622074940808302de4c2c902416f820e3d0c0b7849d009a47a2985c1071e8614240729008a5ef041c7a192f581fe4872971c10703763d0a933c10701e23d0a899c4c108e9443e01b82b3267d443601e8359048512162b98484a21701941c09420a21301a43498665093644ca876c43907693bee01f849b1df6090a875c5c30b1d43760bb8116a16f108c91d4efba5ba229c9d048658a7e4eca164c53f05910e462e6862882d300fc33990df06b221843e48242820f05a48c68391240a42dc88881070056011c021804123d241347d884990aa20acc8684107820e0e4490290b721ba48a4432816f892a12640b74865820e0e4490290b721ba48a488888650cbe19cc8f484cf08e9219686e922922223bec884886523d2043401f904d21be21843e4824306b246fa77dd0dd245244440b4918d069a3bec0cd81c3209a46fc01d8439213e090a86fc55108d13bee036809304fe133c8a191e9007e090c44c880a90cb01b4875881710ca44248f4803f21da21843e4824321be09fc8a180690d3e232477d8482a213133c98b50eb80da221496e90ed23d2133c87580930486070c01d904ca1db00fc234854d0aa241340e18150a1d701b4267809321bf070c8df83592099437688886910946199c86e91bf0d76229c452888525ba))) (q (ReplayFast.packedGroup 6 0x36a277c3cd07be0b9471584ef1a651c5e1e683df05ca1c5c7158d331a5e13be6e682b903b2076ca8d84ef09e2388470c8455005208c43248475099a132c1464d2f9a6638ac1e683df05ca07640ea81db045e4bac0148e1909e226b405489508e2f0f341ef82e503b20f540ed950f2a221c5c1888dff045e4bac01484571ad234bc6928d391a7a0184857849b093a350c1428ce49ad30adc6b4950c9bff0f541e683df05ca543c38b83112a2237fc73d4d69aa3613c46fc82ed1ad139ee6978d251a560bb415a950c9bff0f541e683df05ca543c38b83112a220adc194950c8e2f54441e683df05ca543c28b850b03b2076c38b82b72a365464277845525d637fc73d802900061a7c0348649048211d440587bd892a1ef238bc50b0e2e3502a8dc1d903b626ac4d68028aa33546427784eb1a7154666a084f11cc154461e683df05ca07640ed95110052351c1178de3056607544989517815626aaa8ac0e11ae954461e683df05ca543c7028d4708aa115c7348e8300721a7c03495111bc60acc33989ad267e13b44058e9324be4f5c2858d74aa23544475082852a25544670284571d0601a434f84551cd2126ca88886909015446034869f03b6075c40e926b04be35d417580daaa1f07640ed82310052543c6a395111bc609dca89c0f31a2154460ea82b3135a02ac499550faa1e0ad436c89acaa1f1154a8782b7135a13c46ea82790e2a3992a87cd2b04f21c546a1550d83b2076c4cd89990051542e15a8d2a978f15d45e393e6a88b08a4a22550984ca0a42a83c45b08ae1632a82c67f0cfa159aa81c6150ed606342c75501846608c418840a18bee028404c85df079e4e22a7fc187031600a2a7ec36f29dd53ee2158615031a4c7aa7cc42b02f607faa7bc61502fa0802a4ac61502fa4c7a161c5d50b9e163a15fc2c307720afaa22c21f042e2bea418c21f12811a5634a944510612dee134839e906320c434a8acd041e2dea921c41f24851a564188b7b0d2a0854a4a54f58eca10b430b87aa92fb0fac18f897ca9e719f437194f18ca61d22a77c68504a953b630884910a450c663b186130f550c5618c83d30629539e30881770b1d537e09d8c68a9871014a614a078ec61fb24bec29705811a564188b7b12fa537ca7385f5266a17d4a298cb71806066c34a9321195d1a562928607083e300c5038a0b0c3a234c46d924110ee1f3c3cd94c90d2a1b6c19786ef0e4632bc05684f7255e1aec45388a9113a4b443a685b0a9d709941cf54e9a93a1e42a73c21516f553961328429073e028c18d8157018207e2a71c13b0ad153862fa926ea9bf082410a8b4aa9b7030444654bb884e1ed4a5b4ccf852e0c840f74be38256151c08b483190622dec4be8be3199d435619e83e4999f435420081ed042e304c66785e929b652ec62994dd88464a7aa5dc3f90db652ec93854db815a3332a6cd27105f620a4410545b8f6e50125f1c97d16f62f8c36d94d928b5535621194d4a9b317d405d81fd04122d5c05694d78f6e3ecaa6ac40129a1534e21194b4a9a31edc2224c11863a43f25f1c209162210042fa94cf182a1edc778844517fa108c5f180c90de64e4ca028c10a727181c20f87512725533e2fa87b5298d533629090c30735532e37994c9883e181c3ce54c78c1a18aaa62c4e325ad530e09c81e8a9831b64295929ca7fb0fdc9fe873b0ffe237ca5953dd8c9a4f72a5fc5ed0f2152f614b938aa977079c3c854b9864651a2a5bc3fd08894e4e0b3879f2487490c0fc4adf8f6a4e4a418cb7b10621edc56f543d908a208415e4adf841e2b7a418cb7b041e20c254ac4230889210630b8840906350f45bd897d15be10047788ac3082e2a542fa940515ba18140b38449088a0c7419b8427154e2b8406482970de620c417d543da87a2deaa58c7650f5550f6107820914d920c60fc8807106150ce94b81e0a5eb17cca024bab8f661b325bdc97d16f62eac5db9433296250f42208423084e4bd2a58cbab176e50cc224840115fa1edca5854b588021112a19c31d17562edc19b8b8d28664bd697a8bcaa94f209c3e881e0a8672eac5db842712fa2dec36d83f9286611142008afd24f602a446d80bf24e150ce5d587b3176d4bd64be8b7b171a0a5c36d83f90de650cc97a85b50f22492446980ed10520bea97ac6f30f3a4a7447480ed25e950f618e83230882108c5c65271852e0c8c1604bab92fa2deca22821d033608a457e8bc90bea49c4a1e83a5294e2eaaa59c6df0bda1e4aa53c5f528a62f2c19583eb266a149436d8bc3015a4c740f785ed0dda1bcc14a8791171a236c13284290fce02fc3e7831b05861c8c06082370d6e041403f828ea87b17d45bd832b28a650f45e554538c1a1ec4315543d87d6104c21d8851248a2f0c990c5ed264132c619f873b253525f6a29897d28892f1613793a49303104c3cd497da8a632c44be8229179125f6658897d1796514c30687b10c5617d410e8afc92fb514c4be821d196226045e4819b28a62bf496085f5178a49c41f48bc30bce0c74297943d24921bcc1998b8c930308a4a29497d8336514c658898112fa529c57e840725822f0c5e285e7066208a42978bc90bea524493883e9287a492437686f3171a0a7406b831528cb01bca3254a7843a514e65894a715fa514ca58c21f179152b62108440a8a732c45db90fd1962) (q (ReplayFast.packedGroup 6 0x13b471782311d1e35040578d4b0d8e125c1ef81d9079a076c13b82df29fa13bc01486470dc913be0018e49079a07541ed80431b2e0dc4277835901562c2a747c49701f613b4717849704fe54326a5c4972a163a3c6a1870f1a953a3e24b950b01f63a5c3878e8eaa1f115c28c550b89da09fc71754fd9a820acc00152e58306272a717c3df07aa076c0eb94fd1c5e0c4c06d4e2fa9fa125c71792e52a16145c38c8e7ea8371924a0d54fd9c5e125c07d94fcaa1b1c646a154fd9c5e125c0778d24a5cb0f341ef92e505be38bc24b80af01f653f2a85c0af0d8e0f341ef92e505be353aa7ec47b0bba174c38c8d431abe1462a0dc6570dd14b9627680af03b6076411780450052195485cc6810dc139ee1ef83d503b6075c06d8e6d8a2e0c4a717cd4101ee125a6afc6752541272e3b5839c8e2f06d41ac8ab689db272c672849709da1c5a4e5c4971c5e13b62768d5f21720f7c4e583cd1cda0b7c73d822f03b2076c22b92cca1730f341ef8e6d05be272c1ea8279062635a273dc5dd0ba6148a736c1fd015d15562aa835d185d38d6930825e939702bc36389cb1a9e13b46afc4971a8603cc6864d27809e53f24e5c4ed092e357c4e580f31a85277626b869493971a8405786c7079a0f7c16f8d270ba60f544ee89cb0f5609e471a49cb8bb21a840ed81d9079a0f7c16f92eb015e1a0411786c70b960f6c3bb85670e6a197400a877707be272a71ac3df07aa1c14285831093bb0f341ef82df1a4e076c0ec92eb045e172c2ec87730ace091c01489cba50607640ea81530d8228bc4ee89cb1295357e27683cd07be0b7c6938d0d0d823682693c1db03b24bac2838a991a0a12646804a998962129472e44ed815e0f7c0ec83cd03b613b46af8d271c6a4bac16f8a989c6b141c73684b3094e38d2736cd0509363402693cd5f09da125c7368ce51a12128468285171a4d39b671784969cc339b425984b91cc139b668484ab1a01357e6af84ed092e38e425c90b89abf13b424b8e6d094e03cc69e85091cf513b624b84ed0e1e4b946af8d4aa5cb125c07984eca1731c3c74b4e7b81ce03cc6924e6d9a2a1c3c24b44ed892e13b471cc70f1a2913b62768d01092e38e438c8d089c73141c682850b0c6a018c67344ed99ca125c0ec81db25d633c48df870f25ba345445381db03b24bac6788667274213b271ac5071cb938be07881011a81389602e84829c4307640ea804f029938762838d049b4b0dbc0a944ed9a0a1c642838d08892f34cc27684971b4a37fe1178231051536966d28e15079a0f542208e1c9b4b125c71280af1b4212bc6d28dfe9c3b06fc0ec81db0122387404780289c3b07540eb88f311f2082c4854e0988aa115c26b4dff892a12bc8808e189b4b011c70c4be78d1e1aea499c6750dc1125e69981db03b2125c6d280290caa02bc33a83df079a2f9c4994df380ba379a5f3c4571c3a115470c8039093209e41428df31c2a33e40348be71bcf07040414da5815e08bc1e683df05be195c6a7c6750dc534ae0ec81db28352f9e25887d70faa22149a193f9118a38d43b98e388adf192c3744497815e19d41ef83cd092e1b1c2b78cf9008a24ce16f86e4892f125c67c856f81e234ca24bc4971c3234cc1ef83cd0b961764022804305be36342b4855104fe38bc1ef81d507aa37cc1898d691ac60bd45f380a9164d125e05783df079a014c16f81fc81c315d49ac40af815e038469984971c32011c276449781c234cc71580af092e0ae46e6804509d9125e0708d331c5613c405783cd07be0b9424b84ed81e233e224bc1d51626010c0ef8d8c81c302bc01583cd07be0b942b78d471a5639a46a78d11008a010c6ff8de31b3a24cc07080fb1d26134475085512171038674180e11aea369474984ed092e303a6d2c3df03aa0f546b4850b0626369458880ab181d369624d827f1d4136860eb86949aab14246ba49338ade02bc6a78d11008a0f341ef82e51a5639a46a38dff008636744998e930a125452499c4ed1265353e2b780f31a8d34ae6a380472a25349e0708ce68e2f03ec684456f879a0f7c17280af0e2e03dc2b7493383aa2c4c0218045079a0f6c0458a9706e204745f8456f99ca011c02280431bfe1c546a1856f0eee35522b7cd271a5634e41e685cb07b617646a783790ade24ca38bc0f30e2e357e6af80e71a49357e080850b1a8134be27884b308cd272e39d81231b4924de028856b102924ce2aa835f17e51c5e05783cd07be0b9438b870b1bfe379c3368d4b0482204442f8933008e03cc68a44ef83aa13ba499cd4b0056075473684f1162611ac0798d150086022c6d0811f152d1c5e05783cd07be0b940ec81d503b64bac027870b1cda352c6d084f1056e13be0ef8b12815f07640ed871709de08bc6978029126602bc15b8e08815f0f7c0ea83d51a8e3abc6af83131c0a0bbc4e580af126d357e13c870f1d4124ce1e683df05ca13bc0ed81d9045e00a4323825503aa0f540eb896b126648ec10589a489df1c5c1e683df05ca07641ea81db09de37fca8d8d5f062608c40148e7b1c1213c47104e7b9bfe075449980ab1a8d357e6ff950d1ad217740ec85d303b6357c118802908ae148a710c4550e1639b2704c70b1a9537fe6ff950b1a8d37fe15982b71bc5357e6af82f105da38226afc5dd0ba6172c2ec8d5f05de4b926b4c1db03ae) (ReplayFast.packedGroup 6 0x3424b804b0511351e25f91009a8712fc23e4d418d8e19d46884d3985ae02ea688c2d10dc508660c181c6841b0834105821912c108364a2820d144929360ea81d7149908864bd892f04422642526ca4d12f608744974a4d841208544a2447983aa075c180c95d04122632139c1d903b6365a0acc1d903b6195432b8028815f02bc69c8e9304e634442638e8309a23a840ac8e690602378c3398495289602bc69c8e9304e634442638e8309a23a840ac8e690602378c339803f092a07640ea846921be15346ce804302a60d3477d427384e63a0c02e81591cd20c046f1803f015e125423c8dbd0356020c057807f04e6056426b8e831cd212543eb87d5110a4d0c9fc88c51a8111e6057807f04e6056426b80e51aea01cc23c82731d060174057849504fa381434f8e4888f30c041ef83cd03aa0b8405d849684e7056473483011bc600fc057849508f248c41398d9d0602378c69c8e93015e131475081591cd219cc01f849507c617740ec85d30bb21f5c44292dd08d2119c12188970a9a0d349e280ad1a8d11e669c84791d2509ce69c8e93015e131475081591cd21254139847980ae3552180c301008a344402580f11a8d0c060ac8e69015e125469c8e9306023a8426884c51a223a0c019805d1c9e09e40e08083262a3812180c22f02b239a40578d391d2607642e985cb0bb2076c1808d11098e3a0c23c8eb30ace153c6a18e21010e070c0148dbd2a0e29326a1cd391d2602bc1808d1102b239a42638e830d22350a23cc0af1a723a4c1808d11098e3a0c34881591cd211e46a1c7df1b3911e60ec81d506de02440a5430181e207540ed80b71a8d05660ac8e351a8d056669c8e93015e133468883011b3a06dc0ac8de303b60764975802d097e3a0c02e84cb1d421a4424a81d701061f5492f93431c4a0e542b98dbd00f23814464837d039a064a180c1591bc6014c69c8e93015e1334688802d097e3a0c02e84cb1d4212540ec81d50602020c94088ab118e3acc2b28da4860334e474980af099a34440e08e4e82b334e474980af099a344401683011b3a014469c8e93015e1334688802d060236742658ea10cce12fc7418691092a07546a18eb3118e229c0ac8ddf25ba36f40cd84790485350e1808d9d1a723a4c05784cd1a22132c7508667097e3a0c0ec81d50aca05340cd8dde860334e474980af099a34442658ea10cce12fc74181b71bbd02be0578da1060235d403b806b1d06129468849a78ce20d7c86d4301860239a471a80df1a8d0c060eb8695060212c4688494787024f22180c0af001a01ac0388d751d06126c750828507be0f340ea81db01be351c05a828705c102be6a18ea11ade351c05789471cd20c0406f8d74860334e474981db03ae142406d8e8306021a4424d8e0500d239224a3cd6f1a8e350c7508d391d260f7c0ec83cd03aa076c22a92eb05ce38ac0148e651cfe141c74184a3128e02a44d34e7f9aea08c470283df03aa0f54757831b05ea24d405489989ccb35bc0578e2b1a863a840ed81d908aa00a41188e050d2634e474985091d0601a42518e4983b6075c7244e2b83b6350c75080471a2235bc0578d4703ae38ac7418691094e017406e8d751c93036c1758301090241747024e2b808e34446b78d471a723a4c28480dd1ae935be6a18ea103ae38d47348d6f0082344425986949adf350c7508d391d2638ac74185071d5e1a3422b8e351cd219940ec81d503b602d469e80290a120aac702822f1aea378c03082f5007e35ba715cd431d42075c71586949c6b01349bc4e2b894e344402093789ac70f7c1e681d503b602dc05d804b05c1350e71583df1a8638d41e68e491b3a358c69c8e93270a39a401981d903b608bc025827900523814727845700b606d47324e499c6a34e474993851cd200cc1ef81d9079a07540ed80491c920b841178279048a00a4702814b08ae016c0cd8e659d0612749f64e4983aa076c05a4e359a723a4c9c28e690066075c1418de31c9e38d4408885f1c920ccc9da80e51ae9392669c8e93270a39a433981d503b602d402492671b3938d633981d503b64cfc88682ab1b3a012405a4d439a8e350c0788d109c5734446a1c3df079a07540ed8285050e125c17080410169350675987731d6d34f60ec81db046201f40144d399a8235d469c8d4726f2010469e4d419a8635026b7ce35267d35062928d411c5635bc03580ff1a2135be2ee85d303b6075c06d83090a31350e69c8d471a8238ac6a181db03ae01dc19980da9a83350469c8d4707be0f3418e8d6385c2350e0ea80ba9a8334e46a3804b26f134f60748d109a7334e407a8d109a73038c6ba80a500d634e405783091d5e1c341438ea09a73076c0eb806b01b534ce2f883fb0f21214e05f88529a4b349469980dd01c63422699cce501d23502692cce71a4a03d46b7412789463412005c00b024d13be0d5857726b113b624b84ed1a6603c406f8cf900d6358a276c0fd01ee03ac672806b1a49125e276849701220f340ea83d503ae11049c04497892e03dc24b81d70d2a13bc6b480eb1a4913be05784ed09de352c1ef83d51a7a0c5c18985091a7134f605784ed09de352c1ef83d50a16141c1888d3984fe34e46a1849b1a7938be72484af1c5d392672e84a31cc938be24c8e7e9b2f191c32480289a9719fc02384cd08e929362bb8a4c89df))))) (q (q (q (ReplayFast.packedGroup 6 0x1249d15055881a30fa1bcd05506f14b261f2928d05421972959c4592a1d49e600f8194a43b498412151438c3610cc3d751338bd249e2886c6ff0cb936362fb8d8c9df71b7c77d51038eca1fb286fc0c1249d436e37687e0a1a310ac1f2497d817e25f244dc4051135430e36c852f248e42be36c94bea0bb05042b642718cba1d7c138839aa0ab0f641734fb58d821e0a3afc75f0ed2197277dc0ad05813ade20292369d67184428f4eaf883a52e244bc49b112d02860ea80a09d43016c6f34df3894a37ca74bc6731df5144e25785129d2712bc9b84635893618d2747c41d29453a0e3318be6861f19c41874e7f8a8e539a73dc53f29c539a6202947e9ccb100ca3c4e6180764872727c03f21a1074e03093d68217074c08544df88a2137a6afc6071abd350620c8d408ec3185c3b04e49807e4cda71cc06920a938d62f494ae9c5712c49fc403d807a4d1a710c3f92965226e2fb941c80cf019c44d4e1d884a43c270cc40103d9277630c8d2486d31a044ee410f86d2043a325c6830c95385626793249c0b01f4861488b80a6222a6d0c42529293676307862a9b1b48dc9c48099257d357e20f879a9aab09949d24d418c06504269ec60d085a1eaa692c42f01b2081a690c40729213476215834102f61d941ce45bda4821e743cc85bd0712211204bc6950866342201ac51f0b8e189a005c097006a002a68cc4292799345630d84330f5534360bd842b07313426927869499fb0f641e4824505c133e61898317013251b267ac403285e51e23b0c6fd0ec21ea2678cb4b015632ba676c07527193396672851e99d710cc34a4ce78dee1972672d3b500ee1462607c7612819277602582dd04a9225e01986651bbe1a4433293a10066229c4528885268611a42cd8e24911f223c98f4843877617023aac0310cce377a087c10f0e591c4644292dd1085192e028935c8c87132499245d38cf244ca260c06d021a070c0ca430f86be090a093c1270c96190437080ae824f0c3c6868643024e12bc68041278c86125405781271a32498c33f830f1a1a11f42388475001a128c68284930ae633c467584c1015e34840fe8711101e4bbc968854d0ba60f543b887af19fa0d640dc83b50a1a16b2093c643092a02bc33f85cb0bb21cdc09380510ad611c2093c643015e0c3c68684c11a2a049c6a3870d1a11190e1878d0d098234543468159015e1d540fe80ae89830c3c68680af0d8e130468e868f0c86225c68c86630d76229c96e871103f9225ea1480ae8eab0b443888fb519e1190e057830f1a1a125409385170c8639849918d248c870c3c6868507024d130669084c1092a0c3c6868159015e4ccc1758303061233d467387710d26018468c825f0cc6190a388c30f1a1a056405782ab05ae0b446728cf1006e225a260c4c10a4233b428b8ce700be34841878d0d02b202bc99987710606141c67e8d1919ea342425a92c88bbb0e0413044c19a0a34841878d0d02b202bc99982eb060633d42518d74861f02bc33a9417061d125e0398198861f0c3c2ee85d30a46146424b8cf51a0a02bc0ed81d70982036c00680731b3a33b46808cfd0aab126431c449784fa0562187c15904fa0f7c1ea830f0a12125c283831a892f0c3c2628cfd19ea142467380610a0e345434c82f504be206c449849700f6148497f8d1d0ae60e0c3ab87271a421ddc68c449799ea0c3c2848ce70a0e345417a8cfd07aa0f6c0eb8ced07320e040fa8b88861f02bc0ac81db03ae0c3c03b849701b513b65ab80a9181d13060578159092f0ccc0fe430f99ea339c03080af0ba6177428f830f02b20ccc6af430f815e1b1c0ac830f092a13046808d4119e2125c40b8cfd255a4b6c68c87731a39125e96e8dbd0556353a187c6a5015e1b1c38287951b4249a43b1857319fa34741c192db280e1d520accd8d092e0c3c67c8ce702b203bc6844159861e363424b83df07aa056418b8e1d1b1a125c2aa8d0d061e0f540ac95010e2213b40eb847b094634f402689dc9a7b07640ed81d70052382434a4555815e0c3c1ef83d502b23f1418b4159861e363424b80af02b2355413c8fc509da339c67c85dd0ba634541788d210a4633f49c28d01079a172c1ed85d908ae34f4024877719d615a41b885551a3135566c6849719f2343471c8d8d092e3434057830f19ce1b1c2838d0500c6128c348848110d222ac46394291a3105663888d8d092e0c3c6738cf9015e33d403081591a0a355468684a3215d35566c68497015e1c441878ce719ea01840ac8d0519f213b49c28d01093242ba0acccf90a0e34543878d0d0cea35540ac86e08e231c44276430f89da0c3c388c00d26f10c3e6c6849709da075c9da82eb1c0a34241878cf51cf6341424f8d74861f381418787109c0b363424b84ed03aa4de42848e35017600ac024804b1a0a34041558ceb19e212648a14711892e363468a871119f1125e276849726f1378e0cc81c68e231c446844497801a010424b4d7580d235d234bc0690d2d36f601f8673267d368600d86a508ae19d436387051b421972187c1db03ae0c3c03a80da9b4b00749b74da18ba60f541ed85d90eb61eac3bb87349b1b36349bc84ec9b3b132c8804d8d801a125c02680fd1c3212c40068497009203f46c6804b1b9a013470c81691c29365e6b781b5256620426bac69f220535be339910c9aab) (q (ReplayFast.packedGroup 6 0x1f0c1a794fcab3b200c40287c3105e0cf4ace82f6ac871cac3a456419816332c625833b232158fe200957ca79b1b649e6563d84ca3432b1dc50b1f4d58e6124828aac6f0b7c36390b8ac6b008400d80daab730f0c19e95b905ed58ce3b193c6ac631d943d7562f884e5212b16c3a7071d1cce399854706950d261a4839aac570ccc1328429253158a6263809281f758a407d81011da9540621780d92a015106a208288ac533ea40798f3aac4f007c00880b6a5371cec2f481212535571671a8ca882e3180cae2416d87fe0ce4a56400782e2001c0b65625890e1362afcc7f30e9657e2b11c3f5215d58863b58780ac3f0cc41948c4aac3b010405b561b8db25132b0cc6410e094a4619c84252521585e0af93aaac2b0d1c1ce5605851658141484fcd8fc20c247d3476d885a1db21a8c6a50cb90aee1ac83511f9a0aea3fdc3f10ff5584e207841d19955846027828ea1bf1bcc74782fb0bf6437ab07d58d187e1064631560d8d820a42b05c42d0eca1ecc3d55609974a0e945d9560784ae03041885603811653ba6aac3471aa91b3e18686ce8ff71fdc3fd8845017e580a91fc265066e109491f5605808a53bab01c3c3069e0aea9d5c4190ea24eac6a05601866e1122affc26f06210bf617e80a2abfb1bcc8e155fb8cf60b8aafcc7370ef90b260c182c8abef1a8c3b755f58e861972af9c52f29510eb697783acabe3012c0248370a21b1be48865549abce552405c55ef8a46121c29c55ed87d60b02af5c6c90a450536006814cabd30dd40278372abcf005c00680b8abcb008c00a80b4abc713dc4269320abc319ec33b8376abbf14cc39155dd86620cbc60555db8db656b2aecc67d0dc5575e03c8314abab0a8ca6255d3846608c418955d18f9e1c72ae7c4e110c957361fc832f0db62334ae5c1e70f1957268a890bd05723dc2ae3c6810dc557163a8879e84e30d043a2874104e14d7e3c4935e8e031bec380865cab8706240c28028ab83012402583768d9f027c36755bf8a8e177aa90c40502865482adec0ad0dba56ee2f3944cab73095c1cc55b78db656d63798eb0a8eb147c28e84e128e956ce5208a450051547639b951cab634c840f395a6a96310b4a58552f8c3254baad7c40502860ddc02581e8a3231bccad7937f232156be36d86f3231e4a848c855ad87f20b040f38792a93710aca4d50d186824342ad5d58f19bd56a639b87930bd21d1c62d55a7815a1b7c15f55a59cd20f44a5b55a385160a4c03792c6ab430a5cac7559f8bde02aca26559d84ae0e6aacdc6bf051d5646ac88790aa171074414950aaa3f04f4a8f4135826a0dd2accc7b32a754f5e30b87ad0dee1bf49eb55978f6652daacac41d0de60beaac9c425249d56462da879cab1f0fe471081e71df5563620a841d1959562e30c9264ab130dfc422558791a64904a96558596e202a4613546d81620b5ca368028ab07151c2c65581853a0ccc170544d8a5e0ca420e86f3289955fe0bc92b0978b05fc5e2557d884a1112abdc6ad0e0955e61e88444aaef1bcc59545cf8b9e55d605892d6aae74a2c95855718a8a1d743a08734aadf0d041cc556d8a5e13e2ab5c1a31dd555a698f8073249d559e2018143016607a2ab2c8d324823502ab1d3530f1555862e185c70a45063e036818ea15b0dfc856555f890e184428c555d87b20b7aaadc041012554a6a948f8aaab304641b85557801e036aaaac54b0bbd339e37688408017154c00547618c2e1d8467387acaaa71bcca98c6d90a5e4a7498e871f0bf60ee445a924f105254c21b2c36507c942b620a838305e642b2aa8c2a126e1549e30c931f2a4e493aaa7c40304a2050c1b8554d8d820a3aaa5c06d032955260088194aa8f0ce491d55458672550e212923aaa830a4c145806f271940660379018aa7f010c1bb553d8d6e1c82a4dc18929354d1e2189346aa771d9468a55398a9e468aa96c6031d1d094e1a0825324ee1e1ca965537aa660652a9ad36b0e79235e30d843311ad54ce1a1810d06e154c606082fa8edb1db43d7552f87a20d0c945924eaa5b0d0493b84290f1209c2a95c17d038d05063a3814106ed54a606e8f1ca68f1bfc37c9346aa4f05cc94555258e8a09341bb42a5854a4dc2a91c48709a954861258370aa3f092c1bb551d846e0dcaa8dc3d305cd54660358073038904a60c0848d0b210496294845f09ed001609480050249545611a935caa2705f44ee5481a48a5202a88c3d106e1543e09c94a4aa1b1e2415083e484a7100c129874506e50e1e1c382f6aa1716f417c47d982f21f62a7ec6db052e0af2a73cb0501922caaa5fc2530e8a0ddaa5cc237051d52ce0b99472a517035494554af8a7e1baaa51d2450f21517e06b945ea4eb07641a19274a80f034ca03549184a204f41bb547fa27e42541c091b4a8f30914147546d851601bc149544b987e03245d9542fa76a00349d154298c364992a0ec131028600a2a08c40f08222e529d3d4ff263d4cde14793db0395235e46b8075274d44ce8578c1b22664cdaa06c3d907960dcaa03c0cd00514fe604882928e6b0d1439a53d7936626dc32e53cd8db6306a9bcc5ed0be22d923f8c7630fe14dc627086d0a6df42bc5e8535d868600a29a3c40324ea4a341a2865ca66f335c9908c1ea64b48dc9929388a66710442068bb2a0ab103c82a5325809202e298ad389246e) (ReplayFast.packedGroup 6 0x20b620d87652b3a0e740ab81f88f27112419b8c8d052e290436d831d057617c40548ce72b5a3dfc39b871d0eca1df217dc8270db6112419b831d0576109c68a87e10c363e9c3a586ed24ca4c7c060815705f63e9c67686a90eb649ca17dc6db07ea2cac5a38297082a0cfc7bf82fb0b7220ac4168883248a20e4a7e879306b60e3a939c1cf24e53da67b4835b06b250ccaef52738dda1bdc9b78f7f13a2273c9394f7f882a3dfa9b7ca0313fe49ce32e9133aa4e332e35f808b049e0a3a413c15526fa597415d84270c364c7c0ab8fa7018252dcb2388272cb63f342244827865e0fe43f086ed1a2a1d2c14b953b2cb20cfc20a83c505f6073c4168a75107258b215dc2bb104e332c10e8223042a0cc45b88af317be49ccb2b92c119c2101c52d8a5f0c32499465690df2266323a939c2bb104e332c10a8bdf06624e6461386db067649ca413c7a7104e0aec613832f26de4fd4ad5829729a6318a9face1919c21cdc39d95a5191d4dbe15d8af3041e2f7cb1f882785762dc41048bdf084a521415d8b7104362bcc1048bdf184e56141979399184e1b6c2f883fb18c649c414b88272b5a1f4439b81e10232073422482870f054abe06b8314a3230fcc2f593f4a0a3048c8284f7f852e0cfc1f883c501be4e2a520c1cf03a22c1246acb1904122e0a2dbc5c5123d0be61fa90c28577235415d91910b6e51ec17c8a41042a0cc44c6899117a214bc7bf4a41857646442db82f914822352953c67d0e912906a3d8cbd0db217b429792c119862efc5108a251efe03dc07580fd14821c3ca6488e510e6491427b878b08be1cdc7da86949483290479d92170122385434a845f23bd290629c80911dba290476a4f7f8666460429c80911e2603940788fe51efe2906059945f025648d217cc2f9042a0fbc1988bd12be62e5217ccc4b177e32f419496130de60be22dbd399255e0cc41f7821d254e583c8c888d50b6e4dbc2038a4128aa42bc37988d311be490442a8d410876317cb29949502720914a884a41a582101c5208a4518b2335c86f913319094dbe5b2957728a94abe46a82bb18960ca43798cbd0bda1b64a2a944d2b3e0fd40528b53298631e2953d58b11a9464646a82bb254e4644a3d936f255e08545c186db03fa2f448e0852f2c12487c09c92350a714abe15d88d5254e46449b795dd181632641fc86db03fa32f4056852f2642430c90f88d311b614e492088770f9e12546a084f7255e11dc6638487240d4dbeaee94b9042a0fbc5c186db03fa2f449b7852f294935560ba8d54a973577460583f90db607f465e852f26425296861921f11b61adc1328539017e0244a5c95a6a8f751ec10e8215160951ee5a98209177d464615d95dd2c820cec10a8b8323222e52953d399254d497692e8d40a54f0aecaee833b279a49ce0fe918e91ab0aec9cf92a711aa0ca49cc947a91ab0aec939939f27321b642f6852f28f6583c37988d4a54f0aec939939f08564e649cf947b06524a9aa3dcc4b04462aba953d6132aa549ce65e822315cd44ce09c95672a5e529286fc3ef074a38d4939934891ab5134a2a871f01be0ee492942bb8f4e0aea3f9c74728dd16de61f95f319490be6303947a8577112418e87f30b6e0aec5c18209083e181c58c84011c3211142118beb0de6032474788e511d2491441782fb077244ca15dc7f30b6e0be415d88d5084652dc2228ba5080254f246ac6db07f2112418e88d50802386422283d1254e58046188139298656941b880a52b5208dc86f52a7987e32a4ade8ca491ab0fe464696010e3b2d1c1048bb285770be436d83f908920c743f985b7066e583c15d8e1911aa58045ca8c5b1c6a234c46d92410f9e357c3a592a70f021c7434a48d5976630fcae280c911a90aee1fc82bb2c02323217cc7f308423bc4a5b840105f257f65d2953d84122cea86fc1e7057d0be6778840106fa1b6c224831d0fe60cdc646841d2bfa5914472882b116e0be2646cb9504122caa3f9c425088a100486f85b7296e36843f98c6d191a2fdcb2f8b3a8fe7112418e8425088a10041f390df0b6e368419b966116322fac61186f32a5a239447492450f9e1fcc39b8fb518261e0c299953cacc30aecb008b2b18be597eab2927a85771b6cb078b47187e02a42f88297057657f286fd58b0b6f437c2db83f926fa100422284490842108c18e965f2c022e541078aaeacbf2ecc1078ac8a1bf109486f94b72c7e591e55e821b1675437eb1f90deac031bcc36d82972a16208445a927101f21c7a86fd65d0db61094b0084492cb60c7420e82972bfa5914472882b21bd57f6afe96472381597654e821b1631596e595821b155d59665a3821b15914e9e0c0806b03951fee30a93a68577073c3fd82bb03c1595e9cc8c62acab10948544171883205c2916c3ff1de10d861f882af06b60d3c916429987d20d82053c299014e0b029f2c22d27ca0972b29cc31074a30fab28c3ef28a90be614b82f8ac9f0fbc3c8564d809a4e8ab25c75d0a8a162a785cf0b09463c1ab24c5f710c955fe945957f00514d3e357934eabdf0a5c1f887c29ba310046e855df87ea1e4aa33c6112bde3aca3ccc27f0f011c7635b95de86ab49143c688830f860d5415e42f98de654b43cc82f905f61c7c38e80c70a66519ab22c6db07f24914b2285b90f21591e95086c72c31591614b83f91106))) (q (ReplayFast.packedGroup 6 0xf3417255d38062000a431c06910c533e6ae98cf88b7b10642de54e987de53a2a66c07b299958d620c8c349883104c207840d188158be32386550dd158b69318370ac3f0fe43c75437830650dab09c76f0efd583e1f794a2a1bb04b486e56098d064bb2b00c6110b1957f6325940ca6df17349b755f580f6124aaf7c6b30cb90a9e15386d086f30de423955dd8c82124aae8c3d1249d57161e883c706e54dce9b98522ab5b007c00880b8aa2b08bcad650038452400a28cc57508ed05262e885db0a3104d6201813506e60ddc11a81492a5d04d620180d5019e08bc128928b2a2a04d2868c1d721a15706a0e9236ab5b08cc17055ab8a421dfaad4d5c1274543762a390dcab4b569458783251611569619583211641567615a82b31f49566e23e847110b61a0c1bb55858cee19ec1b94143828611caabbc24b00a20ddaab7cb55015632faaabd55715a2167c66055578b4a165c56953398a2a0a3a1bcc05306f1050e20281431d9f01340f44ec99d9e4ce407c81031d91554e202951506ea0dcc117941c8b0f08bc2c3488f8d624f6c4475511845e5442a9ec0ab15e943761a190dc8adf19042b7553b801e003406d55298452087c5a552c988064b22a88c231051153d633f8470a85b19fca1654f1815a02a457f4947806e251a409c7850682204aa73c1c3263d536609e812d25150de6201804d00a20de2a69c4930c9a152aa58c343296152e62bf850ea96304b408b407580e601d4ab754a581562c3aa47c53f10ca13fc2c6547f880a07549aed28d26ba0f92a25d245264150ce195832516e54fd66678bb892d7261c990896aa7af18749cf536f8baa148a93cc01724f1485e5499133954a333c5675003844a242a7f2c60502ce07e239fc73f2be9208e93888231d1d3ea6ae888e89f030fd47844f7f83f2055cadc4f65a57607327a1ce8f1e134a548574ed7a52a1e4273dc67d05f753c437042bb842a2e92089c113063a0bec15d86cd2c3e10047b24d9787ea515267ec5f71cf520b60198d968f2758d4416865c888f01acaab809282270aec366811286ff09940518d1882df1a0412a411382260aec1bf84470c2e52c43d49159232a05bc7f280e528963c4c1c190192249111e08982bb05f60dfc223939f0eca1d8c8ac87931fca03940768f132302024429c416fa32a0aec30b87a902de142c28b9125230245dc1c1853327d51e4e0898ced092e1e4c892838120e9144635e8780888f1004223437f85761b341bf851119fa044c9cf833b05f64b043c086c1050e205434a85391ba314cc8ef84b11e7533f619d82fb02264e7c15d87631ba2037c07280ed19fa1b0414385391e7533f69608cfd0a723ea479d9217016609ec1d08473227e47ec78491de9ba30aec3b18113273e0cec17d92c11ba233f434a85390f2614cc8018ced092e51fa6e8c6c1050e205434a8539039614cc24b8ed709623fb267ecfb5012248d40e5812b0c96066403d84d699cf0e4c1f2449791aa125a3c9cc99042a2eca288c2fb05761026200948e861b007c1a38f4282270aec219861b263e3e9c17d84091ba21f8468a81d50f0a1444b0f95dd0df20c34203928d07ca0e4c089956719fa4a2c367c6470dc1144615d878505f6186c3f086ed081237449b78fa719ce05bc219931f03aa14447bf84090a220aec17d861b0fc21bb46e8936f1f4e339c0b78433263e34540ea83930d9e101c3c986bf25424f348c7451188120aec68a875b08660c643c282fb0c361f843768dd126de339c98f95691f4e06540128115021a1b3428895250ec13dfea6184050e3a026494687d88d9f3e9c21987e10f0a4a341f28f7f0d9d339ea9d82ba8e6317dc2b443c5852e0f12288c1d50a1614448c085df0a5e17dc7c08ca48813339c18e82bb0fc21bb4219861b05f607543c284090e623e9c98f840722664a349b7928b271f02cc09b81e8a6df2914b288a2488130aec219861b05f61e142049569263e44cc939c4332a760c640ca5133880e0754089810d058e07a27c0cc59197a321486f8cd69e13018431a440999ce1cc415d43938726102271ed5291fd1339eb1f82fb99ce3f3471e947b02aa0aec7bf82fa9d9f4ce476780f71e113dfe2199527048e3dfa765cf8101f203fc7654f819f0203c478c4f7f9a2a1d6c30d92650fc23e9c0b784332a4e3dfc3b04fcd92ba08745104f7f8116566a71ec961043a2892673c2fb2c5e0aea46ac01f0032036a416cda50046036a413c5170a16134a3c9d6050f051cc67e6833a8813044c1a5437fa9ea0aea17dc2fb104e0aec3c2947b03ae34543f0861b08663e9c932931f02e61b3c204873106fe302c10e8b188e6351ec219861b263e05cc93287e11f4e05bc7e6871d0e6208744b0895d280d1cc65128a21280d1c76125808b05110dfe36d83f9057651ec3f08fa702de030437695dd06761c745a98b2b168e415414b8e3d22b244941bf83c48e3b08740548c990e3a312a204c409271d0d2e398834a85f7209c15d8427296e0bec5fb95fd16760cbc36d83f90fc2186c7d380a90dda49940608c6d08920cdc618871d852e1054a6c42fb85760bec46a8d15104e112419b861b24ca3e9c67684271a2a1d6c4d989b722664f5a17dc2fb08920cdc646829714820aec213844507920c741fa83190f26539c5b68b050c0a106c416871d067e059caf7880303f1) (q (ReplayFast.packedGroup 6 0x13407d857f050a0a1c13f9131228e42ec892966d007e0d6c9858521101e419c97781ad21d915fe02684950eea598c3ba804d1ba23c7407d857f0c6e09f42588f028c773c747c58f348c6f1dd43b9805f009a03ec78e8dd10afe12c47758f471e263bfc01f90e08aff44c479591d304fa14248b480e71fe903ee3ba877300be013424a857f23e203ec14382831e3a598c79590ef23a600c42908725279103ee07d91df092a45a431b8ff505da18ec0738f2a8c7706fc8f8828521de0d6c31d91d30a424224283932f0d3247ba31dce391f42206a31bd1f1092a14248e98f1d050a01acb30835b0c6e18ec049863d238a1c961c090888c7b45a48f88449038610e42b68377208a154c63a463ba3e2010c045856d06ee2aec8224637833606e40498043208915fe3ba877300be013424a86a3096212642bf85211c7a3cd49078285050e19bc2a7966120be00fc1ad930b1016203c92f88af25a2230439e863d0c761c940e98ffb0a72142c30e920b05de1bd412e879506fa1dbc2b981bf0b5915fe3ba805f009a126425884950c6e15fc14282831ba2598c77a8f351e2614241c080651dba0bb412d881b25de0ecc21c8f128c6f1dd43b9805f009a03ec24c84b1241e488c8528f470a120e0403281ad050e403c8c982ed04b6174ea2c881a8aff1dd402f804d0932153c2bf9661211e0d6c894457f8eea1dcc02f804d01f6153c33784b10afe00fc1ad930b2252202c40790951dea497c4608509050e1cf47df90750c76074a2bfc7750ee6017c02680fb04ae37c48308def00063bfc1c085090a0a0a1c95e8fd5219e141c3b5857f05da13fc18a8c3b0bbe17cca3340fb892a14946e88e3d050a09fc95e85210ae603ec25491f121de59d4844883d070201940d68637269a4f2207dc4a92261013602f87730eea3b5445f804d092a127c25b85d323863bac29091b5035a03ea775c28504f23c0a2e9cf3b04fe44da07dc643096e12547818eff1c0a174c1ad957700a243e477581c92cbe2aea026d13f04fe09f479d91810ba6013407d48bf9daa1dd445f8e151e7544a60d688a2917f1dd43b98ed5238644a424a8521236a017c0d688bf096e11f400148bf8c861dd43b98ed5238644a424a8521236a017c77f87bf0a9a228c1ae93c31dd5228e1c083b1107a22fc92f88a2a387488c25b86431e8d44a63ba8ed5092a148489491b4917f20fc41e88bf24be59ca8dad095096e190c77a512980be0e0489450f9a1f207242988abca253017c24a86bf0eea190c23a802b00a243e49e44ed5892a3b5498b50ad8de642b276aced5092a1dcc351800d00a2124c40a965f0a713b5670a8ed4a1c30d6c985880f1f434bbc8764ed59daa1dd49c280f1094a3e8276ad1b50eea1dcc89486bf00be4e1424a8ed523860a0c870835b0ce200dc121880f0fde205423a854d00a23bac0ef8004a38b4cb446451c39daa03dc78951b5837e017a894cf47094a483a79dcf3b094a12dc8fd4f3b9e76127c79a50f9838206e477550e19dfe129487c4e3d9c7a47ec25491d2a0a70d641ad9052a0bf45dc24c91689f1712c48e94f1d893212947954e3d88f6127cb3c4561806e4f2202fc56100be1dd435f8f8b1e3a12dc25291b5235a463471e4f8b8c860a14143827f235a43848ac9129093e01a434f91b51a964e148e08f8b0482202c92f81d326c63fa428591c28b0b01ac04945618eea017c2c28f1d0c8646b435f8773238a133c9b6804704fe44a4034869f254241f41ca905f10d6066c2b08093050e01ac12f915905da3fa2950c6bf00be1dd42c28f1d008e133ca1a8773238a01b40498285050e070c870814122b240e4224835f066231c22c2c7750b0a1dd402f9385254138f603f8f8b1c7a03d428491b4a6db15342a9943500a240e2950c0ff236916160788f8a80bf1dd42c28f1d00be03f48ac405f8eea468c3b991c50b0a3c7471588610fba00cc02f827d2252016c91845858eea161414391589cb31a7c9b645858eea017c3b991c5234654e435f858523820a14870803f27962164430925f0f921b0413f8e4f22520aac95091c320b64d8c8d680650a4259c22c2c7750b0a1dd43b995392346017c72782b50b0b0a14870405f8ee61dd48e291a30cde396472d8495096212a424c8f1d236a46b42848521257a3fa483e85070afe161402f84ff2386177c1439159050a09fc870912926c6205c96e910f1b7a0c3c7c582ab2072079405d567da35a12648d1567ba34a12648cc5679a3be12648fd5677a3d612649035675a34647c487790892cea44c2b38d0a520fa59c48305675835a0e041ad83b0ace71cf431d910aace300fc985536ba6d6090a777c1a71ddd59be47292451a6554e6a9c91c4acdb44dc24c9130acd73c1424c8f069e2f3c5424c8f16acd3111477884270edd599e3049476a437486c2a791d6accb55f434a414d80320532b31d663038212c48d156639e563c7424c81ad1e6a148477a5661a1f2126487747fb884a1fea0f8c5f503e1597e2f9924cacbb003c006808d1ec9585e19f9616acb714dc99a546f868251bab2cc42f0c363e9c98f8173280d595e9cc9444ac8f0e9421d53ad852e4eb47475641883e07e2a71c5f729c537ce0188df29fcb105c7f254b3825e52ca9bcc5e526f157562f98d9c861f00ec18746fb81a25752152c6fb05490f7e1ef81590da6) (ReplayFast.packedGroup 6 0x2214077868b0d26125c7a340ef84ee0a0401c86691a8e22a4968925f0f0e1e14077882724d650841be88570f4a2a2e357885d8b121dba3d2d34324be4d8ca10837d10ba49ac3c3878515161dbc35487a51d0d2a2e2b984831ada3a1c0df850b0b62188473e485d8f0e1e1472986a90ede15cc2c484831c8d215e01c925f26c6215c6b38e530a2e226472348578072497c9b1934325b635fc75f85170f4a3a2a413c0ef04ee00e49a18827090237f2413c277050200e43348d47114e221424b86ab1ac9125e13b8457008a1e243c385c90bae08bc245865d1bf61a141268e0d007a36240e1810d151503be1428277050200e43348d47114e221492f87890bb61e1c1f185d10b921e14117800101de125c22b86af0b1214849a7848b0ede131c342837d104e37ec9e58e0c904f49ac12e82ef104e35ac9e58d7c904f209c0818e98892f03bc0008277050200e43348d47114e221492f8e6d00d23c0c42b8df505de3a1c354848b1cbe142c24b885d24663a1469f82dd24a937d627583cf07ae110421c81bf1be9215e1f083d706261aa42458e5f0cca11a42a688572796365474481c325b139b613b8281007219a49a1804507c20f5c1178dfd00c635847368fa1062539b67758dfd09d60f3c1eb844108723c4c0318d6100da3d9c46a8e6d03213d9e21c80631ac2061494581bf12153bae6fe84eb079e0f5c22084391dd60ca46fa4f1387ae024434a8a0d2a4d37d66218091154903be13b8281007219a46a388a925de4d0c0778df49e0749ac0348d6c9beb13ac1ee83d707360f3c2e887850bae110421c8df51bfa383c6b88eeb1e06024456b87510b162b4a781c695196e2b343a8817d19653bae0d88d89098239b62b993449beb01a474583831ae306fc1d944eb9c8e01a46fb44979c0201a473e40ef84ee0a0401c866901de13ac24b4d658e1e382a275c5091e26142427588598e32392a275c3830e323a7224bc0ef04ee0a0401c866924be125c9358d7f0706359a24bc5d107ae1c6470084c71a1103be22b83dd07ae09dc1cd8281007219a492f878907c21e1c1178497062203bc42c926b05de35ec355848b0cba35ac3408507254a35dc2758d7090b3115c3c48787045e35841788e0b0d56122c32e8dfb0d02141c9528e0709d63802077c25d186e358426380ef1c01125e1ee83d704ee0e6c140803924be0f8424b825d1bee39b46b28c36892f0bac1ee83d704ee0e6c22b8285008a1e243c3822f10b237dc24b8d658ba2172404884c71c0218a431081bf1591216613b8281007219a417783dd07ae0e6c2eb88590986247c28b84c11cde1f7c6d14859850a09dc17583dd07ae0e6c22b80450f121e1c11784978efe1a1432e8457091e3d9ca9384968cd3497c1eb83dd1bea385c34985631b6219a4453888510b20e6c71d838325b6232412e80611c3e35943c28eeb1c36130c28b8ca30de638c2775c001008a1f7c96a93cb1b1e153471b836f03864cf242cd25f1c2e19a445388850ac636c49a187890bb60f8c2e885c9045e1e9470f84570d5e14849a7848b098e1a043428e1b1c4638b42328e368cd308bc3344039850209dc142822f114a00e47138df51c2e19a63348e3b0d264d9471b8789272a386c9ec88a11c5a1aa46a58e310e1a388a334c6930d764f643328e2d1c36122c6a58e23284a1c3470f86ab1c6100e64528859050209dc1428d471c9a380c01c8e81284a0a1413b8281114a351c42c80391d0219a46ba8e028cd30a1475482771c061e243c282eb05de3cec752448b8f121e1c11784550d0e1972232c6690a9e13ac2324039850a09dc70182810f120f842ed83e30ba20f5c2e485d7045e115c7758e6709163aa49a7865f0d021a1412485671d463a9c2a793cb08ca00e42758d451d22495426383111ae60bb4627448b850a09dc1408eeb1cce113422b8e031c9a1e243c383d707ba08bc3a5869d07060e6c245865d0cbe1a043428ea31d4e00f43938d9b1e063a947c58fbf85da145c6b94f8b9c060e0c34e807107c20f5c12e881b11261d5c2b992690982145c0488dbb062206b45514f0385de1b149f2448b9c060e0c1f083d70d560c4c75282ef186e122c0488c3d154615e40dc8dbb0982366a775c4571c0639343c483e10bb61e1c1f185d107ae17241ee822f0d0e130c9a7865d1d520e6c355838306263a941778c369a8f01143c48787045e3bac22b8f030d0e197435587150e1e1c647588d471d313c0e22b87890f0e08bc781865d0d161aac87a8f1d8e1e39ba781c6810d0a3c0c34987151c0d3c0e38a93651d693bae1f083d71dd63c0c78e82eb06223e2c7d0c7190a1638027c5cd75272a397a78ecf1d1c8e37dc38c8e4b0a1644146b34f478d221a4c6fe4f1d8f121e1478e8f3b8d521c1278ecf1d1e764e5473b4f3b87064e5c33293eb1cbd3c766fe88bf1bf53c0e3c48787045e1154343865d0d523c0c38a8e071a963c4e38c8e009e073c0c38a87191e2650947428d4b1cf93c4e0838d4b1d393c0e72b8be70cc21c6476a4eeb9dd63bfe3878e869dd71c3c38a8eb1117e39bc6a587191d313b567288d4b1c9537be7408e67093a343a6e8c6832cbd2aeea5b8152917f199424d93a0915f10040f4466f8a9e19bc39e47258f0a4d1a31ed31f0d2918de21995968aff183c212931e81f700cc3358468809b017c3b98775092a)))) (q (q (ReplayFast.packedGroup 6 0x345a3acc0ef050600e442e87591a1e33dc6778d1f0d26158c357925f091622949988d028eb3115c3c485db07c617442e4822f0eb2380c6d78e0f00b206a4357934f09161a146fd8e0d1a8e2b1a3acc05b0eb21a2c3578ea91b8a158c0d4881d24be4a0445284bb11312b1e259904c8eb3016c22b87890f0e08bc245865d0cbe1a1456387590d26016c2ee86bb1b6a370c65588a68eb32b1c6dd8e671d4e06a401987589a8f1f5c655c8851c552b1e25d84b11ccd2176077828307ba0f5c1cc803910ba122c2e98ac697f7129c2598e5e958f3bb46558ac71a1e33dc8598d02958f32ac5fd8ac699571e1c3c28dbb1b8a36dc6da8f470ede15cc24193cf117d2fee1c081a917f615c42b18e8097f71e1c3c2881b103a0dec94093b1010615cc019876f1ced2b1e7018daf1bfa37ec0d486652765217601c8eed01de0a0c345885d1c0633dc6d78dfd094e2fec56387d497f706a425380f1010634c401782cf1b12349c7069365114a2b1e9a1839490bb1a2c01c8eed01de0a0c42e86a91d52347c6e28e8b094e158c0d4881d24be4a04452889981e2020c9b28d53005e3b0c1678d271b51217634580391dda03bc14183dd07ae0e6435a885d070233bc6dd8db7094e1f6c44c485d8ba2175c2c6868b2842497c452881b25de190414180390f1232ac44c885d05d60ccc3718ac717f6343c68b87071a252b1e3458039158e343c9ec8d12958f190434581a91eba2b1c1d84cab8d1600e47408cab26ca3a343b88e88995712ec683485d8d16508492f88a5050600e442e889897f700e40d484a7076237bc1a6888a958f0d340158254913333bc6dd84a726ca37243b88dc290bb217424a863890bb17441eb885d1132345c75284a70c7922663c286f30aee32aa42ec577187903be01c82910d7a03ba413ce79093a348a077c22f07ba0f5c1cc8039052219ec07787890f0e122c413865c90af37dc6d98e47113e395a413c4570ba61b042e885d708ae16541ee83d707321e144fc8a3114721d4472b8e0f070237122e9c4651a06129472f4465893212c468340ef8f121e1c2e887850d461dbca83865c80731e242ed83e30ba217241178277050200e407784650ba6209c22b86af269e122c34084af1c361c54735482787ba0f5c1cc87870ba21e142eb858d0ede1aa42518eff1c3d1efe2518e468ba71194077803904ee0a142e98f47092a121425187bf1c8e37f46db8e8b0af2068495a8d948ba709dc23280ef0072125414080450ba2175c038858f092619042e947a5895e12d473145d3892a11d42578db51bf6390c70d8563070206942e94769a88a51ea2c9c5071cc511962c98039092a1194290845701de0a0414287890f0e08bc3bf86850cba1aac2578f1d1c35164e1f0828108ca122c3558039092a011434385930a4203bc14283cf096a1e946a5942705ca1da23d2ce230e1e3a623b4d30104a911961408277007203bc2328485091617442eb86698ece162a232c46507ba0f5c1cd849507c20f3c24286870946391c70f8dfd1d160e0c25a8e7d1a96509c2208e8505ca34fc21c82b717f5119624284650915121625184af1cbd119624a804507c20f3c2e485d70c82128c25784b50ed2397c73e84c10f7e352ca13856b05ca1d1c12a40ef80720a0413b82851c9a380c71380ef1d0201a434f84650cd20df41c18ea90f4a19043548ea526c620744348485098212541f083cf0b92175c24c849f1cce3a443df8d4b284e15ac1728747111519a63348e4c8f4b122c24c8e668cd3380c74088c910364bbc7138497887235c2232c28504ee380c0778e81050239346dd85710702206c9778e271fa63932077c281050a389c13b8e0308ca03bc7018e4d1b760e041ee83d707320f8433485170626125a334ce031c9a36ec1c083dd07ae0e641f087a488cb0a1413b8e031c9a00e424a828107c20f5c1ee85211d520e6c1c184650cd21e9618884979c4e39341e783d7092d19a6232828504ee380c7268039092a1484754838307ba0f5c1cd82811c4e0f841e785170626125e22084391869119614082851c4e09dc70180ef85de119201cc28501de00e424b8e80807303bc142803904ee2264701449781de0a1401c925f1c9a09dc70182811c4e125c6dd87870f0a19a46b982ed00c2074c12d92db0d160df442e8ea88cd30a1413b828101de389c22b803924be393470187890bb60f8c2e885c9045e145c752869905de09743348383269e3aa2334cea51c4e1a043858ea2892f01942b8838126c63a0412d84659f7e3a92077c0392686497c140827707ae0f743348d47114e22140778399092e1a4c935846500ca442c9b18d671ca60e5428b8e4688cb1e1c2e887850bae36cc6ad87a51b8a11946db858d00d21dbc9b186a91b8111963c485db07c617442e4822f08ae1abc9a7848b0d021a146da8dbf1b8611942848db88f4b0e0ca12825d1b6e0bbc28b8dc0892f09dc0778039268636bc24b8f47072a37f224bc0ef04ee36bc6fb83dd07ae0e6414080390cd2351c45492d1118617442eb84970d5e383c2c78579070a2b1c0488c9e892f1e9422b87890f0e08bc245865d1bf61a1470684971c1e0e1439385790ead125e3c38785092e1dba3d2c4570f121e1c3c2822f0d161a3c245865d1c1e37ec342876f1c1a125e2b9854f035a16ba077c277050200e43348d47114e) (q (ReplayFast.packedGroup 6 0x37f474584b9a80220749408ea0833f17441eb878507ba175c25c849d09de0e6c0cf86c1147227e43a8858b1461067e7078e3b07c20f5c360819f06263afc17789c689df12e424e85c90bae1dd43b986c10ace28bc2a78ec4897312e473b87751cf112e66fd9401103a21a44624465819603bc01c822f1a1e19ec35e848b1a060d442328d1f0eea348a232cd0719ee0e0c23293ea86a31e243c3845706a1032e077806700721adc148856f019633dc68191091a0e12e40308ce910ba145c68b404b80960b3c9d144b98072442468386930f0e1e149ca88a524be4b6ca108d1f06fa2a2a065c56f00721adc14880cb00ba18d425386910b2612ae253805d0fb5032e2b780390d6e0a440778067045e032c6fd8e5f00b613bca00925f114a198425c8e630a0e39bc38384aa8cc31a4c2c9d3d9095712ac73544ef9cbe1e1c3c28e770b26162435785210cbe1dbc24a837d04c1032e01c86b70522199425980cb110a229c35d93970d1a3d1c2558e0b1c0e141c3898e00819703bc06584b30cca198494088ab272e13ba330c0ef019613bc02d81bb158d13be7158e0c819712cc33280330f121e1c34284ef0d1e1aec45388a51156221492f928127fe50042a68749049609141b786e91b12381c0da80cb010634c402b93a31ac113be34284b30cca1e242ed878707c617442e4822f09de115c32e934f0d161aec45388ab110a4a049ff86610a9a0dbc3a444ef896619940198dfd272e22ac94084ee8cc3383c6d4805b036a2b1a2c9c7890bb60f8c2e885c91cee397c22b934e8adf03bc01c86b70522164c3a988990ade2a44330866309563ad2548c02d113f07046ef489991321594888456f80721adc148889f091619843318d511d6a0b3c2b7489f81de00e435b82910b261d4c44c889f094e4bca44fc4a70916227c0168d31059e222c6938e0d118e22949a188c51c1e1aa47058a912b52358244fc1c11a52377c16886631a4e383244cc8991b1200bc2558d2891330704253848b00a6227c0178899059e50949d18da91ab21aa434b8da29a53381c0e086611bbd33be7cd9364913f129ca114899805a00bc69448578e0e3ad23a9c59300721adc14880ef19ee00e424584a3284a347c35487528b27122c01c86b70522164c68386ab0ea7217468b459380721adc14880ef091612ac2c98dfd1d0a016c33087071d0e1aa43a98e8a8b27122c34384550f12176c1f185d10b9208bc9a786ab0b261d6675f8707020d164e24586ab0b263ac4705866100b61d4e25d87528b271a1c22e87070e1a226474a9401231a20746a49281005a13be25d8ea081df00e40778e430916164c72386a50d560a442778e4c8b2703bc721848b0b261af4726459381de390c245803919fe37dc02d86b7094e0a4434584ab1ca21f6c9ec40ef9bee03bc72385931c9a00e467f805b0c69164e01c8cff01de391c24e8df70506385c3ac86a10b251d6670b8df7033e164e82d8e52833f1e243c2870505d635d2077c7890f0e08bc22b80ef1c9a19ec1a840ef9bee08bc033803919fe016c0778e5708ae1adc148819f0d5613be7298707095639420cfc6650d3a00e467f844d00b608b43c487870f0a08bc32e86810d0a394472a92290e4e229c452889d24be1b1412f8e5305d61c12077c4570f12176c3c383e30ba217243c285210b121abc9a784950ede197c35f837d04c23932033c03901de0a0c0338cff1bee39346d9805b0d26067c72b859309de390c87a88ab250206ac56344ef807233fc1418e4d0b26016c3c485db07c617442e4822f08aa1a1c9a78e470fb6174411784550b921e242ed83e30d0e4d3c723803919fe0a0c72685930d26231c72a84ef05a24f6472844ef8ba208bc22a85c90f12176c1f18687269e391c6938d91005e13ba2c9c4b3094e390c72386af0915067e01c806719fe37dc02d8db301de0a0c726939d103a497c94088a50b2612ec7418e551a4e3644017819e8b2703bc14180671c9a0b442c987131ca1164e077828300ce39346fb8db3273a205c442803919fe0b441678e511a6e032c3ac84a70b26391a3acc74b10ae164e2c984ad8e0e394a065c02d0cc234ba033c0ef050600e43c48787045e1d643a580cb00ce380c6dd805b280206a440b881d250233bc733844d0066020c6f784ad08ae3a44471834d1a8e354c124889f0cb9354e34e822d29de0954753865f0d021c9c751889d0d8a141c7524d478096351406e8d438a1235ca677c2831c0606a43a5848b113e222c1a688e2913f0a0c1678d4501ba03d46b98e910a12142c35a406781de1d6403384ab113e32ae3838e06913f12ac065805b2802207494087071b7e06a4471834d113e2b1c735489f8956222c16780f11a9122667008dfb1a8637f2033c75901de032c34784ab1132381c6d78e0b0cc21c4c02c81a919561aec45288ab26864a040338ac7113d32ae25984a7113f164c6fe489989561a3c02d92db24be229444c8dc11b7e4f6438984b3094e164c6db44ab8f1212aa44cc05b25b6497c452881d25021a3c0d488e3069a12ec3a9808301e24f6432f802b04aa0b441678d488b271aac245859281970a0c01c8d0f19ee33bc065885d1a2e1aac68384a3113d21763c487071a2612ae16895c681974e7492f88a500721e243c3822f0916340c06588bf0956341c68584570cba1a0468987070a0e) (ReplayFast.packedGroup 6 0x2044977885f0ea611ac22b84af1d02115471783af092a1b3c8fe84f1113e3e723a9c19b095e15441d990470702070c845448b807e19cc22b84af075e19b432a8dbd09164c2c12182ab208e47fc1a687531f3a0904aec91fc8ea7191c00a8659004628c405a43af88ae0ebc5458499095e12a48f943af8cda0ebc24c84a9050a27e422a84570ea659ea1d7c3af0cda0a1c22a845722b6040c8e343af875e115c22a8e3c875f115424f84570cda59ec6538777050a09fc3ba91db13f244b48ee835b00d20eba653ccfb093e33a46538a8b08aa115c336967b050e10e48ae4ca7994e115422b8cef1c5e33a467d84a31cce1f6c680c4950a7133be00a8495003a19b4049819b19f633a4653843708aa0a1c142827f0eee1dd45268d011c8633ba680c439222e42fc8b2916707060d6c8e24cfb892a329c674845508ae397472f8cef08aa33a422b866d15160a1c8ad8439232d33a667484a9095e1264653866d092a115c22a82871c5e3a0467791f299d31264254843708ae293467491a50932329c24a84571c8e33ba674c437194e12642548a4d092a115c67484391c3e33be3ed853899d310e48b54ca78cda115c22a8ca70872417c1438ce90932128c8f24ce988ae11548e984af2405329e22b84552cf92fee3078bc78bea18aa54cc45508b60b4a548c45515221264251919a9523115c22a91a7095e465a545c45708aa2a2c8e484b5238d2a2e251849f23a90ebe96d838326560eba518c13b0e9128be2e19236913f14e43ed889e93f3115c22a8faf000522fe25284bb09624722459c6130bbd218624c84a31e4519b643084950a7219b2435c3832389218622a886b094a126422b85d30cda3404430489f802a008ca2b85f5016d22662578f2e90d719b422a84570ba621ac68288608d9f1954367486b8cda115422b85d3153212c43ed91d290c31f6c31d485da6ee26423eec60b25651f6e22c845b0c4618942ef475388ae11548e384af23e638f43bb804d23ee47e41ad86618e4e1982336c66d08ae11543a98f1f093e3c823a9c4a909323cb2336c4b10cd91ad62f894971a651a5e22b84550d0f1b0404884d68cf71b04269466f8f0a183493f466d88ae115425b84a5238d09761c182ef04b91986338803f26d619ba2b7c059006206a404144ef87f21b6c2f28790895710046c6448b86b200ec1218d6f0cda47246a591fc88d306e41d842218ad251f42b5420d841a0882233c6c72c321b82232c03f08d10da635788a0859f0e546d942799c3e15d471d424f8e0e3a1a0cfd3cb25464cc2004c57500122f1a080c7890f0a0c0cabd40ef8066227a033c0671a0e12dc73e4067894a127c685405397f6341c24d8d02807b12d424f8e808073014c033803d04ea387c07e803880a703bc01c803d04ea09e411780fb0d02014a073c05903522b1a029c0530202039c38a8e950a1235da080ce2d1c461c1c2838e3081df00e401e827504f203bc38981011c4d03be01c803d04ea03bc34081011c5903be0778067007a09d411780fb0e32387a07dc7890f0e115caf740ef80ce00f413c87890f0e08bc7408ea308ae1acc340865c8073019c01e827504f200e43c48787045e343c67d8d0708ae1acc32e86810e2a344a033c03900ce00f413c8d0f04ea33ec3c487152172344a033c067007a09d413c805280cf00f413a87890f0e1a44253806708aa1a1c9b384ab0f124f64077870f0dc23ac2077c7890dc238b2033c03d04ea03bc07d8e171c863954033824b048a03cc0738d372746359a07dc05d0c6a03ea033c6850f0e1d242a688bf2546019a07dc1c101de39cc01e82751c36129c348805d090221ac3ee808301e21c540178d3b1cd6364c1b7836881eb1e1c3c286b1072e1dba077c4a70d22017467740cb896a342a033c66509664ffa029c0fd1c4d00f601c83d707ba019c07780cb08ca067c1488e03007a0e6c75480f51d02122c029824f08ce03ec6cd424f859e093a245c457007a3aa41c187890f0e1e141178e670916092416882cf066619747518d450d5613c461c8ea50de6329a245c0331d52500440e928100b6119c6cd81b50962020a233cd270efd03ee0da88b311c63a9c1a694ee81eb03bc065819f1c0611940338039052200f47549401103a4a0402d847b01ea399c6f780331bcd03d60cf80cb08ca019c07780390522380c01e847b09161ad407d82cf1a8a03d406e8e910a1635ca07dcea911160d340dd88e2807b174401e822f0b921e242ed83e301f6399c22a934f1d02129407d8e6709161aa475285d1007a08bc2e487890bb60f8c22a934f1d02016c2338d9b005e4ee2233c6971ae601cc08692eb0132093e0788d4481f700f401c845d0066119c07d8ea10fae22142778ea30cd6093c9338d271b3513be3c48d1081f700e422e80fb08cf12542908dee81f73a9c0198e2b00b603ea127c03300b60b3c6a284f108ce03ee43087dd1bcd00f602d80390f0e1e1432086810d0a093c343824d1d463a9c733803301f63a046f7869f007a50841be876f0ae607049ac40fb9cce3a9c02d87890f0e1e142908589092a1dbc1be803d2842096c34c82eb0e0a3a9201ec033102e20744429281007a03ec0418d9b0a9a066c99e419f8d7a08bc33d83510506119407780390f121e1c245865d033e397c01985d30ade13ba2c9c607248515be3ba8e8c89df))) (q (ReplayFast.packedGroup 6 0x18044cb464f842e265a22cc64f0caa1164382830902964e6442e873112471004a6e473184521cc242ec4590612052c32a864f0e0a4e6410f8217125d122e200844088b30c240a5820d804e0074245820d0c3610cc42e87b308b123e61f790ae90bb122c80147dd842e089447c448b89160836114820d08121cc610b897a891710cc1d786970e611026213848a841b1e5430e820d0f66085c10f84088e631cc410f8229129652d450647318f6608a4506448b8f6652d222cd273263d052e522848b144a052c4b087311c32294432a864708aa1b6429786e108b2125422f87dc88b31164398c48b144a052c4b084011246083c4c884250882009c00e8015004656cc2458a2506720cdc4db8ccf13a105ee215817b25f1146e3a3905c8917146c1118922855b115c22d861509150aa6132828a82970ab44e882a903ba266c42e8647002a26dc3988655004e1b8c19186db2056146c0a5485d87fe266c104885c93370ab44e882a913da0fcc18e81130f66297c379945514890ab61568a5f12d71ecc08942ad82260aa44f683f3039e1cc432a8647002a0cdc4b58a03067e106496986e3136e09542f8927b0db6234c46e88450fa2078415782ad218d25ae19b84230c8e0054132844125a60f2412a839b0eea0a2a154c3fd03ba073c32a802304360824491899129ba075c21293771b42274418e833914ae26dcaf282a907ee02a414b896b0f0a204c1f28a03067a1b6c20a938a92d7193c32a89d114be1c14379841d0c06353486a93ac8e63146c491896b02421cc4528496b92d6258428d8923023227b410789911336088c512499b802a008c20081e92a8a02e2398c96b12c20464398496b8a36086c491473188aa116c398490f8866525243fd0af0db2236c43b84f68fbb14e48eb471b87de21fa337c3f5250a38d232cc52b145910264978409132d146e1d784598d2e28d21e6c5ff13010c261e683af0caa191c013801500460c2451686952732271c37083290db211642fa85f3129602dc10d821d0156243c5068f79084a1edc1438abb039911661d78309145a1a5436c86550c8e1b849cc89c703ae193c305845908b6514c2ef8a390e0a56d2184c60b079a1adc32a864708ae007400a845908aa008c29b965b09aa146c3ee85f50dda1b8405b899b01b60c24381871b0cde196238dc28505c519be336866f0a5e1c6a337c8b5116e4904922866f299225aa4cdc6550a6e18bc3ee864f2735256e6ce869492a3254407880fd1ef1254678680f71da1242e06f80e51da120fe76c80f11ea11f6e285862e8cdf292499089ba8cb32544104898688d73a8c758870f1c590f361d7883f08d6283432786470cb21a545268223043a1f6c307890f1296510ca7085f511a219bc93f83cd07ae07b4a4a87492c2520fe22b84550a6e134a3edc3af0d2a08743078bc7129511ae32386590f6e11ac30784250c5611142f983fd0ea511ae3db862f0a6e11aa3a9c7490f051b3e1fe87488cdb1b6436d89ac879b0f341e787da88d71a541d7c01d002a125433680930ea61b3c33683af050e43f21d7c75308aa115c71783af08d612642518e670fb61b3c00e80230f4e266c19b883f0c12368493f80db0bea3fbcaf280df1f2120fe235849908aa128c33683af0ea61b3c73384571c5e266c14090e70fb62a443d3864f0cb220fc2cc85750aee478c84181c3153240fc1ac966907fa279241fc75308aa115c71783af08d612642518e670fb61b3c327865913621e04b3484012bca256c0548f90907b109490247539a020eba367cca708aa1b3c512859d0b4616a450f8a1b0ea6242a367c6cf08d61264653866d08aa20f450f85a10b3215dc4858a1b1532070c50a86d9210920f665384570d9e0ebc22a883d0c4a285436c9676907b116c22b846b0c16162c251849908aa20f40268e2e907b116422a845b0bbe0134733448b82fa1632235c6cf091611ac24a866d075e0a1c87e8538891719b42358287091627e41428ca708ae2694197916f21820ae47b9448b88d619b4143883f09160ffca15448b802a19b42358495050e20fc171801d0126122c41e483f88d60a14336483d875e11ac22b8455232e19b4143915b194e125400e8015012609fc142819b21c620f483f81c320760d641da883f25ba398415a86cf239520f622b845522560e0403283b3107a497c9b1825b239a0bb42858fea88d7329c336849508ae007400a845508d64724049819b14620a0413d8a9121c644ac855903b038641fc2b18381289128c622a845708d60ebc8e4845708aa456c0758feb08ae1154285870f2399266e3ed84488ea733f410f894488d719b424a801d002a024c22b84af08d643cc2578ca70cda191c00a827705021d4c12a899b134a115c00a8023142a02e40568f9c9337115c8b6913507fa4ddca6e8457003a008c06d8ff705da0cbc4cd475388ae12bc8b683af0ea60ffc9bb8a3101d63fda545c42326ad28c600e802301b6142c21192988ea7115c257848b01ee3e72245cca7002a115422d8023142a02dc22f94e3143511ae22b84af234e329c3368015004611ac89a875309163e744fc8a15016e117c9608a1a93f3005401180b88ea7115c25791a708d644d43a98015004602e444fc64f003a4b4c0b692c68ea7115c3368f9d0917115c13d80f722d911ae01f8673194e19b422b848b101e) (q (ReplayFast.packedGroup 6 0x396c01c8df10f121e1c1e783dd0d461afc3b9804d0cba3b141b9835b13b103a613680e904d23a3470283d707ba272c1b4c5210f0109b6074823104d23a3407d8e5b007237c40e98d23006219dc33c8ec51cf24c2c408885f1c5509a600480e90462074c72d80391be21e241f08787079e0f741348eab0d4e197433b86790cea561413e8ec5104e3aec71f82e106b60ad45f74269807237c40e98d231cb609760dd875481d30df472d80391be2074c69183d707ba38441cd83990a4203a2061ce5b007237c40e98d2307ae0f74061837d04ba38441cc807b01d33a3446480e91039097613480c39cb6074c69187890f0e17442eb80c300fa01e47468dc9035209747638595070a15ec64f826d104e129c6d286791d55097603e8e8d1a4600e46f887890f0e1ac46d286bf0eaa3aaa061c00900aa006c72d87890bb60f8c2e885c91c22030c763825d1d1a01ec9a78dc90d7e1e0c34183811d563a4c73c425d81863b1c7088e5b0f121e1434f825d103a38e488582eb1b9201cc6c182f51e763b0212ece5b007237c40e98d2301d34a046f940c39c22015472d81d325b6207443480c300f603a474640c39cb6074c6918e1100aa4b6c40e8869070603a47468491018503a64628d22818737247088055007237c4018822b07c217441eb80771b06081c0748e9f0a0e3b0418d82f513822e2461e816301861f1a0e9ce5b07c217441eb83dd0bae115c71f81d300d601bc038806d1b060c447088e8d1b920e641768381092e3b1c2ca857b1879074e0e98e1106d21e0412e8231088603ea1b4c1d31c2214c402681d31c2214c412e82310f123aac2578e7906d21e0a298c3d70ba218f4118825d01f614843c084438cee1df212ec009046200e46f88e5b08ae38fc1e783d708861e241f087870ba2175c746825d08b614c42c586b1072e197413f87830cfa1a0c7558ebb05c239e415a8e9717fa0e9460145319d1a097422d80f50f31116e2e883d70c79097600482310f121e1c25184991d5639e435386790cb9074e72d845703a6372412e8e8d0ae218e440b92dd0a6109760048dc91cb60e041eb83dd04ae0e643c4878704ba1abc22d804d0d7e27d432e445b84ae00e4145425d84ae00e42e885d70b1e3f2c14541d384ae396c22b8e3f079e0f5c22183dd03a6206c449825d0a423b1c1cd869d07061e0400487890f0e3f2c35285730eae1c9c76286770cba10e44f8425d9cb6115c71f81d3103a21a440d92ef102e4b7412b83cf07ae110c1f08e8d08b60974760831305de14c421c8c428a6300e46f8849f0946126474f8eab1cf24e146a58d5704823aea24bc039186e0134aa0445b84ae396c01c8df10ba20f5c1ee85d71d8e0e6c2c58383098236ac1ac846884bb01a434f8e3f04ba0df424b425d8d521e1c3c2876f0ae6120c251804d1d55074e3c4878503a63a340348e3926c64b6c1758ec11e763b1a0e9c5211d8e1a7412e81d31d82145c6c1445788ae116c1438eab094612bc7468e790a0e352c26acec10e0e3aea22dc45b09aa0a1c75544d59cb600e46f886670d261aec45388a525ba497c8d785631b56372424ec04308d701b422cc1c30125115e72d8457050e3aac3c0845908b709ec7084459807237c433386930d76229c45292dd24be46bc2b18dab1b92043403685210386218c74644579d3e0a1c25a8eaa88ab14fc2b342e580120b941708099259901d60048429053a0d0493b927503b60f7caf8802900ea57fa184c3d907960dc20a5c0111f0d0026184814b04520022156c87d10e9002622c800908ae115422d83090296538c3988a1b055a165c50f44598012251410f896088af25840049002841b0fec0f040238652007620e946880130c240a5820d00121164011801d08ae0c240a586010a6a085c327898712de0ca420e86f3289d115e9488008875f0ce49bb40278bfe3a3a011c89f0011007621183352531005619b8f78801300540048309029608944794015802a0cdc1d780090612052c1068225122a23f448d89292b7a240200ac40108ae0ebc2008009004e007400a802313f222bc0a890b70882109406d43af801217dc0ea83af24fe0c240a586190fb9115e22c845700465584992400980120c2434b8538861710749d640f3880252b2004c3090296002407985310cb103ce22a866d2c5e475c22b91f509aa002400a8023061609fc13e8f3922f612740798fa5017a100422084250d290c2e336962f08aa475c32380030ce6116490c845723ea135489d806906160a1c8bd9363102e4b74887846b1f490c2e22a866d2c5e475c22b91f500120c2a323c66d2c5e115c8fa845523ae1354004828506173ce424e830a89ab195432386e90cda002422b845523ea475c908849b061728b44d48015004602e4185446ba4aa1472004c45508ae134c32a86470dca11ac24a845708aa135414280030cda25ec8fa91d70eee1dd433991b12436041c0df8008932f0ae4159917a92f7195432386e512f5264636e8eae92f719b490f446b861214d40a543af88b2115c0a483090caa191c37183af08b2115c22a866d08d63a147358ea30a72382413d863500d2381a1d7c6c10a4a0ebc1e783d70f0a26a451c8309029617fc36d8eaf253e271a42ec3e110b92586184814a91e7087c479494b87fa3f42497ced72991217601c82e080a7014c6f746018bfe) (ReplayFast.packedGroup 6 0x4c2c9b08ea0836b00c402e8df30fae1f5496e934326164f9c3ba8ec281d300f43bb805880cf00f407485d300ce4e1425280f11a7d03a601e81a900b21a943bb827d0f121e1c3ba86bf1b4a3f2c2b980e9036909e610e83b4836b06d42588e731cee22ec6fd41a9807a06a413c44979c960d6c74d446b9c860d6c73942798f0e1e24004951100dd06d672184b119fd06a601e805900720f3c1ee81a90eee0dca0d4c059007a06a403687770b92175c0da8679008e50d422c856a836b1dd43bb846b0bae17242b38279092e129c0da84391ca9129e21c8e42836b153c63e89e3093206d421c8e46892f00e46e78e371c76198470d42798bae17242b383d7079e110463a83d7079e110463889d50ba2175c0da858b0b3231da0dac6bf06a106a602c877708d60f5c1e784410ba217243c285d70eea163c3dc86290352159c24b81b518e231dc2cc8c74836b4af413c81b4892f175c2e8858f07ba0f5c1ce8e171b62125c71d41b580720f841e7832d036a0b845fa42798bae1ddc2e4856700720f841e78279036a0b841968bef0b322fca0dac789126506a695e9385036a352c0d48bf517da0cc413c446b8eee11a4021877508d61ddc2e885d70b1e4af413f85d70ba2163c1ee83d7073a129c1e78441007214c426a8dad1b9643dc21c927d192d14c62eb85d10b1e0f741eb839d1b6637dc72b838b0af20cc464b44d58bae17442c7835b1b8638347618439070215e464b44a78072385c6e7835b1c6d125e1c2857918d511a601c84691ba637ac1ae8d8688d34d541ad835f1b2106a601c81a91b9e34d415c8e2c88870e14707406f8d7a4fc2029c0391bda0d646d4403d80b200f4029844300de00246cd803907ba0f3c1b88dff1c4e39342e883d70b92110491b843903622cc455a81df0116351407582091ae62e6c04c87d9263d01be221805300720a2c6f08e4d1c4e0f3c1eb8043088201bc23482ab056a07f475144699c4e10e4234819b0072378424b81b51cce427c6de44978b922fb4075926f277a35ca234ce2701ee3512037c04300de024a221c0391bc23934029828b00de0d646cd84431cce11a41ad8ea70ba2175c24b81c309323a0470287710b1d125e01c8de106b250fc6cd4469808617441eb84590c79110e01c8de106b60d6475392631b35014e01c8292807b00e402c803d051e17441eb80530c7a343c2538443096e3a42029c2311a1e01e4029852101f611a4258849688d3393423484979cce1a0c3bf4469801200e46f085d107ae05a4234405380f208c401c8de11a1e00c47268e8100ba129c029819b01061f5c3ea92dd26864c2c753877127ce3aa2029ce4d094e343c24b8052894f3a042528d0e892f00e46f08e4d079e0f7424b926306e63a9c1ad81c1156d125e01c8de11c9a0f3c1ee83710e2e366a029c0091a1e3a0402e80391bc217441eb8e6700a620b4234cd9b021a03c46a2804908af00a41d6c0991a1100f601e83ad04f600e46f08e4d1c064cec0088043008e366c73383591ade202c407925f26864bbc22b954b092e3aa41c18468892f15cc2908e810932396222bce0307ae0f741be839b1192148474043ad807237847268059079e0f746dd83ad069a0dcc1b892631cce09ec339803f1c060194121880b24be4b6c3b88ea8875b36ec01e80391bc239341d6835b06b23a9c6cd92630086399c13d8e03012601c42aa8e80875b00f413d8dbb1c9a0f5c1ee83991c060e040d28ab2807b0eb474880391bc239341e785d107ae17241ee845703860dc46cd862906b21884640803d0a423aa413d8e0307360e0c6364457875a17441eb863d0a663a421d6c0391bc239341e783dd08ae141c7528497075a0dcc1b89263038609ec7338dbb1c0619cc01f8699243a442a24bc5071d4a00e46f08e4d0f120d6c1ac8ea71b36498c0e18e6704f636ec70186992216205c96e8dbd0556576436d8ea2875b0f3c2e487850bae0eb40e18d9b246e116c73385690aa22cdc64582090de62e849cc8c2e875b066c72685d107ae0f746dd931f04f60e6470183810d32442c5cc881b042a0eb222bce810072378472683cf0b920f742eb845703860dc46cd835908b6399c2b484990aa231f222dc04703a5115e74080391bc239341e785d107ae0f742eb8dbb0b1a071c31e8577093209ec73383991c06498c1c083731d4e0d6c635444381ca350a1f1c05d094a1b9a181c70f0e2a3ac42578d4b1cdd09b62e883d71a1109a601c86670cc637aa065c4bb01950976a25885083a717242eb92e6835300e40e981a91bc9074e15a82b31a9106d601c83e1079e0b7c991885c83530adc69640e98b92175c33c893708e903862848d088187148422d4059807237c472d81d31a46030c07480e11d56199c0d481b51d1a14846e484bb00b215bc2ee92811c2222ac9c686bb05261a341818ec0836b00e412e8df0835300e46f880e11d56199c07480c31cb6074c6918ec70d1e09b41348e8d094e1d549d0819b035206d44528dc91b564d0c08688cb1c4909b6070803903a60a3a134c0e10ef63aac07481d3007208c407d85150cfa0a4c18184d481c309a43be800904d23b1c0e98d231cb6070401c8df100621e243c3867704da19741a886a71d1a0384708426d84d23b1c0e98d231cb6070407480391be208c4708838311c627d41ac84b11b56498c73c42698012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c6838d1b1d2e4e841a688a7110a4b742328e491b7a15343a4867d0dbe344a065d2ad0cce038474480cb01cf229c5f387711d15032e0b480cb1b2903860b492ad0cce1e1c74b93a1069a229c44284650a9a032c6d3874904f619f40d040cb8ba20f5c31e807d821a070c0218710807b00e42ed85d10b92175c6eb8dd90cca00e46e9803d1b9e03bc13d8cf2807b1a4433280391ba60f3c1eb831d2742225c3ef88a519e6361c9a18395088236b40df843903862b32019c037000e00c401c803d1bae00cc6e7870f0e3237a42838002806700e411880fb04f633cc0198039020237a43468707033e379433e8dea807b001c11880fb006e00c42e883d7007a09ec03e8101019639bc38680e11cc5032e32f80cb1b7a204496e9281114e4cc45f3868d1a2e3afc07385211b81032e15581fd04da142436d8eb10e1a3a5203ece43007e0404729868d0e0e067c728867d1ca900f600380310f121e1401e8e1700fa1c3cabd8e5280fb385c1f083d72596216201ec0310d6e00e41498031000e08c407d865f1c0a1acc01b86b700b2032c01e803f00fa090c96e88a726621a340d4874501d106a671b8ebd0e32141c74d407d806200dc003823101f61adc065803d1c0a1acc02c85d107ae0d3403e80e982d219f400487890ba2175c3b8873f0b1e03a40d08043267906866cf87151b1d03a62eb87a30d2900f67398e1b0e2a00f2065c5d107ae1cdc03ec77f0a4218f201bc007006200dc3d284850a0e12ec2578d0304f60c0c70d40378062001c25d84a3096a00dc6838e7d1a963a1412781010e2a387a01bc4b5097608c435b80fb0cfe06840748037019609ec38a8e22806f01f470286b300720f741f083d70a0e00dc68b40e99d62141c07441a1846203ec33f807d1c0a1acc25d803907ba1adc1f083d70e0e344c0748037808e09ec96580372b4500f6341867d1cd500de9728092800f00c435b8039051e00c435b8039051600c402c8037000e12743b8803d1c1e362434787df08b637ea01ec007093a1dc401e86930342395c0da80470d064ceca1a819b035212d43df8e4b1daa141c25641a98a9a199c2e883d7272e342445492d10b6616bc31085751c96142472341a187ba0f5c003849d00720f3c1b88771073600f40d081a904c2011c99d8269096a128c6cc8d951a96141c6cf87071b4509a600483d713ea549c34a42618d261e1c2e485d71b2615a42578e93254a1d2433e86d91b3d06a61c187711b5106863498667235e06e41ac87df101e4b7497788a707624e5c1c184b509461dc47458e9d1cee352c2838758800f0f5c01e85d1000e37dc6d781ad0342362493181a91bf506868d78359101e4bbc1d887710885001e01e80071b6606846c88771060e395a0dacd910fbe390a0d0c5d107ae498c0d48e42800f17441eb8007034236149318db5035312bc31e41a1a35e06e41ac880f25de0ec43b883831b89001e0d6838100ca158c749881b06f64bbc1d98771000e011c93181d2800f39dc2bc8215000d00f601c8dcb0d26374c01e8dad093a361c3ef845b1bad00f63498039070201947498dd724c6361c0d087710af237b201bc0310072176c2e885c90bae09a401b8dd31b9600f4234849d1b5a0e040328e930bba375c25a84a3000637642838d4b1bd21c1c6f2403d8072374c6e5803d1b5a06b41c093e0807b00e46f583dd079e0dcc35b85db0ba217242eb849d0ad6361c2a98c7d09461dfc2908dd8806f00c435b803d093a11a40d4877f0a4200dc70685531b1106a62e485d707ba12742b5846900720f3c1b986b718fa56ac0d4403780621a4c01e826900720f741e783730f0a06a49cb8c83114e229496e925f048608fc01b83f90db6000412f826124e20a5c37985bd104106a624280472676070c0e9403d8062016401e83d70ba218f40d485250a0e12bc0da8e531c861c1c76a41b5836a382c6fd8d4b195506d60da8dc11b6a352c3838dbe836b1a4c0d683812216206c97783b108d60d6c6a588571d7906a603887890b921e140d486ab0e0a49a419b880d0f7106a63d2803907ba0f3c1b986b70f12176c3c385d107ae17243c2931f0c521ee43bf86af07423acc19c83370f2619fc0748067279a188424b40e9896a3a5201ec0310ba20f5c31e85d10bae16341eb83dd073200e41e783730f7e00f425181bf1d1237f46db88a307021664635403d894601ba018c03d03520a1c018406f9d120d6c72340678db61b645f84031807a01640d4803104fa019c3bb8d1a80cf33dc01c8cf319fe1e243c383cf07ae0f7439b835b06e6019c3ba8d1e80cf00243a583830736274c0374031807a06a402c827d007200c40da80e900ce37aa0dac0391b96374c1f083d707ba12dc25884a50006375c6ed85090a0e19e43ba83511aba0c6c6f4839b1bda0bd41c189be80cf00e46e5805b1ba6176c2e885c90bae4eec6eb867900ce3764a1287751bd9019e01c8dcb1ba60f5c1ee877506a20e6c6f6838313e900c601e81a900b209f4018806701d21dd425c81b51cae129c70741b5806206d43ba84b900720f741e7837309aa0704275835b11c512e672a8e0d09723b0a275ce0d06b64ab44ec8dfb0cf20d4226ac0311caa37dc02d84d50fae48c226ac6710f124b7499f82ab1a9e1b6c72841b5806206d47238df709d606f49f641b5806206d47448dfd094f) (q (ReplayFast.packedGroup 6 0x1ba42fa88d12582514c29286a7137e27eca548a048d4f31041f786f70d4e10ec1d289bd2952277a374c3ef127624e420683a50876214492290af1299125e05b83ef05624e646ff86b7071224d419290c312990e2632b8649080e1b84a8a42b1816e195c324822f07de1b8c39f8dff0d6e0cc410e84970c1e510c15889d3133e24ec36d8bc722a2431c3bb835b23150ac632b86490dc60fbc32882b10dd20e94a8089ef137a267438286f30db64622158c40d0cae1944118822f00be454485e911522b210ec70991570f62213c1c49501108a1c14158915313721bcc4cc44978662125a39fc0b70dfa08c4117833b0e7e0a3c9cc8755042a004c01080b90cae1924371896712e2260c36d83a5015a3e123aac231002608d401080b90eaa4e9410a821d038643944954755842a25d239fc6fd067602dc1f786b727321cfa353c9ef0d4e2814206843a8e7f0c7424b47318b024dca24bc215092d1cae10e892a816f1bf44ea872b0e6225dc32b8649045e1b84508852f0db202dc2fa840728a65604a8a8a2713860c7420f860728d11cc69cc89c3142217b436c80b70bea1ff4a2980a5289a289a05bc9410be20fd432b8649002608bc01086e1142202dc0558f691f091cae32b864913421b8c39589772732284466789c28e57268436d86490026008434b85f52cb611d450880b9141202b4a6f8f9308be285a37ec6490cb61edc87e86fd050e1e0c305863c8e4b1c5c10487198db6259a38bc6db12611bf63db81cd0dfa515a38ac90b107d1c4636d86f3245d1bf600980250df91c06810854f203d1bf62f985f502a51bde1f78851248a42bc51d8e3513bd1ba63d8846b09aa24e41d2893a8dcf17cca2946e5881a103c4df46bb8462004c00d822f288237fa313c5f30c4d1ace49880ad12991aae80a8fb88d4f289c1d28a048d2f085410489408d27060c9f4468f8c1614dc313468d8986162a336c6132c65199600980210171198636d899c8cbf0244aa6465d8116091c1444659815a02ac58d465590c23c7a327c017001a02da323c51b08fa050231ed40b0e9118e62f487ea8adf10bc87845318f6218343b1853128a618bc2e2856e8c0310bc28c431f863e4d222eec423066e48ea2cac4010bea3c042ca92368ba718642ded24f2ad203822d7c547030e163a2cac57f090a38722bdc4872c0115c614e80b101a253122b7c5070b15155622f84f28a63184c3d445198c1e43c4004931e89d714dc31744d58bea531a25cc6fd0dee00da256d30b0e4e202c461875689570e141c09122894f41cc1c19062892f430c4c14087811a021c014405b8cca016c9d48ac6890b0264024800888ef493c1e3938888d71d9469e44698e564c1c3a444658eca1e0222dc60906090026004925088b30024255445780125962221c0090ff50f76004965c87670024ae043ad8012554a1cac009259104d6004813486f70024a6c430780123d92181c00926b90b3e004947e84e30024a0e426d80121cfa135c0092b8509a6004957e84c300243ec4253801255ca127c00904e109060048700836b002488641a9801251d20d0c0090ec1067e004946c82d30024a934101801254ba07dc00928bd03d6004928a81df0024a0340e980121c92073c00904a503860048d8c8197002467c40c38012303a037c0091a41018e004875e80b30024a7f405580124aea029c009257d00f60049374806f002432e4029801200a2019d26d159a086c5a54031808e11ca003c033000e08c401886b7007a03ec341877f007a00dc061403d801200cc01b8007046200c435b80390f12176c3c385d10b92175c01e8dd90d22014c02c834d00de1ac432e88a10cbe11a49d08051114a4d0c1ca8e25090636b4679805500c64f6c1cb810d03863574a0392c480df175c2ed80390ba217246ec80531ba61e1c3bf868324c61d246c3854d03721fd42d74059800e00f42eb85db007217442e48dd900a600c401980370d6e0f3c1ee80590e96162c63f962d0efd01660048007007a175c2ed80390ba217246ec8053006200dc11887890f0e37b4358865d0cbe11da029c0390ae615d42bb8ded01ea36b201ec0090062001c0198037046200e43c48787079e17443c283dd0bae199c01e868324c619741b8868b0d621aec2c588a725ba014c6418c7f048609ac01d8c670ea236a2029c0090062199c00380370f0e1e241188033007a1a0c32e92630d62014c28c8e4706b23652029c0531cad00f60048031000e00cc11886b70f121e1c01e867f0cba1ac43bf403d8062199c00380370d6e00f47288e851d6a1a449d0835b114e229496e93430efe090c1ca80011b7e120c2b980f4807b00240188667000e00cc01b82310ba20f5c01e806f08d21a449d08051114e229445592dd26864a04120839500b234dc6d98079021a115a02cc35b1be6370c68d807908b100f601c83dd079e0dcc0188667000e00dc36d823f17de4b7442e88a702024e841274033801200dc0038231006201642e883d7006600f433380cb1c86397c34893a1114e229445592dd26864a048d783951be6364c6da8d03008601e4086827b0052386c8df83ad1a75032e0658e470d22199c44b93a10fbe33fc45388a51b2201f49a182ce8197199c95680cb01c2225c74480e7007e199c3c3888525ba11947248dbd048615341a687490cfa1b7c74240e18cce) (ReplayFast.packedGroup 6 0x1b8c471899312da1c444b348e38026008447189990db6402c06f80b91f65238e064900d20161bcc36d89b88ccb1994a6148bb846608bc20382e688df09b445d42738ab611bc13948cb80aa4b12462c53f0c22123c33448c384ce4aba45dc5f700a64932455c291008a0a2a453ca2f263d228e08489a69143142418a489f8dbe578a44bc77d009a1e0a0cac011001a0652449c11903c122164cb8f7490eb0ff4abe4861894a2182431c3a72c2d08d6191823490bf17cc34745af8c2a16ba22ac5f308a92176303964088d71ec423543618072373a15cc2b906c1067e059819e877b0ef4adc485986465912186c1d90619215e93c9548849f10a412741a98c2206a21bcd4f506f10ece20283b2907f0fe477d423587f253f20a1c89b0285040611a81008633109c3d98318904f150c2b447f586521fd418e838910b220fc413893504124ddc4b648278712209a41fc857107d216618e838907fe20fc18e838910af5404158483f8282270a416c233046a1e1421383e4904f08c40098233045e0ffc545937b05bd1fd618e816b0fe920462fa93248ff7195c3288427270d1fd602f89a08fbb129c3ccc535085e10cc3cc4299874a0cfc14c47d79f9a08a441843018602087c10b892a8f33289c4e187178bfe008a359c3310652270a34bc43704461ba449288ff2b76245a157c2af0d6519ce4e186f3144d161e30180228a1b27c420a89c2894f129c4bb82291319129e10b821514410f3649a86f312c50e663d88a26871f3ea4a6442ef8eca1f5a157c0a92a2d050610e807c817b1d2c48f407d80fa088c477407d86620bbc49d80bd0282254c1f784370ca2196c117822912ba125c158860f00fa1dc43d895c5292a1dba03ec6570c9208c4009822f0c5640b44a686e10db2430c8a291eb2382444c35b93950702154422f8587114e428403e904e82831d2c20683ef086e08bc0a08497127225741d2833f066210ec4279241106e0f341c7896302ae1d8c4ab816727c624aa05ec22f017a050421b8497073102f6177893b07de10dc4a985e9055e258c05e87370f1e234c9208d4112ae1a5c495822902fa1e8ca7b895d0b221714284880c817b1df41578437017a125c3dc40bd855e258c4a985e905de24ec20683ef0cae192411a822f06e657142018331094e257405e877f0dc61adc38b964f020e234c46d88df292a200492087cf10aa24aca6487230876181c3768525070a536c0fc44a78a1a0abe21b84a71a2a0aba253c7b1073308a44ae42ef886e08c411a8d0d055f1a5c49540bd927610344ab89530bd224c41f78231002608bc010805f063a0bbc21d839911a649046a089630f6202f4a0d894d0dbe3ecc8a291131d720abcac443998e2e593a177c851248a4c844a6405f82d619241188013003608d411780210d76066c6ff95110d8212ac177834d028250d433983ad2b8a0ddc0e183990fba129c3ba805f009a433c8c992ad22d119ce118822f0eee1dcc89290cf22b246548b483830cc319cc01f92f685df05ac6ff84970f320bbc3bb86608f331dd4330c22902250bbe0b584970d7612aca88823105de070c1cf84a7045227fa177c16b092e37fc25586c105de1ee43eb86610fea0e943cc47f5845227a2330c6570c921b8c1179155204642f48a8835f0cc11f7610e893a85df0bbc3be47d9867e4a6a3ebc231046a10b41cd47a983ae1ea2178c2f505e2446a3dfc2970de6542a3d4c78508664a323ccc99f0cae192411786e30db6462c863835b22a112ae198832f13410bbe0b5822f00be01344ec8a0920a60cc4867416b846a08bc17783c70f320dcc0b58dfe894f1ea425584a720d112ae1c584ab22291ea68ab84ab20e51e962f2961e8f331ea43d282ef08461084213842512e2264c4ba85ff12da264c4b386570ca2192437187050f321bcc36d8eac8f53085c3d2c02505de108c2108427084a26cc52d898d13fe273c4f481d10c0e1e6619f83f506150bbe17783cf08811dee36d86d913551d6610f871685df110420082ef089224c43db821f13650bbe36d82ee856743648a882b31f090bbe0ac928d08020ff401282ef283637fc11790c722a211243bb918b06b624e410f89e885df056494683fd080200940098021016a195c32486e301d6040c07b8fa51ea2142c11880f71ede08cc1898fad05de273c10f8934816f0e9419f93aa804b02dc24b86490cb61d643a4877b004a240c48b873b2a220c7419b833911fe23ec14b958f12211dee3db801300363ed40494025816e125c324865b0eb21d24009802502a21edc2248783050e1d7a3b0c53726811d7e0d981bd037e3b8a3acc4970eab182ca05473f836606f40d38ede8e5706f40df8f168dfb236c46f80bf10aa57b41df843a892f02dc24b86fd0dee1a9a37ec907043a23bc37bc5f52cb5125e05b84970dee1ec437e8903120e24941f483310dd251549cc86f311fd1bf605b80130036024c11189d507ea54442c3831d0d6e430c50846f7816e23d2374ca110446244224bc4970c1617d4a0281d5016e004c012865b27e605446ee854b246e0f3c20393110bbd125e05b86a7092e241a353c2230436250224bc21d11dd0ac634b872b12ed02de05b821d016e125c15883ef0d4e17d41c49453063a0ccc10a896d130657cc4c946a7842a24aa24bc0b7043a02dc1f782b12732510c37e8497063a))) (q (ReplayFast.packedGroup 6 0x1b944b2417182e2195c11189128feb016497047dd800e177a0b8c7dd0cae05c410e894f148e1ec45fd47a9886605020b8c3310fba087420993990c1e499432b89fd1392253c37988d129c227841f483a521be10ec51e884f0f5249040b88a3e8fbb195c10a89848faf11d422a47c18a4a4cd23d4d4f702fa14fc3e0437b880e1ff4058923701660dea3ccc60710911e4e2398471001a57723bdc12b0461196e22684510cb51c46226845112fe261449685270cb5082e29b820a8dd317d420387fd0ccb0ecc91b465787de17b43ac420b84160874374420b8cae1c4410586650dd20fbc4a78759889a114429786d9292e42ba105c6f721d21ba41f7820b125a25944ac875911e2510c49e8d411e12253a3acc2230dd11c9619293488e331714b0047118bda17a451e4705a6421b7c27dc8db10ee13ea374c5372682082c4bc853711a2250c3598a128dcb086c49346e3a1f613d2363c453089e1d442be46bb890e50c4aaf46658bea2032105c20b0cc91ad636c84fa8d4f19cc4a146658a6e596c31785c50b8e17842fa86b50c0e181433286a70d66291a353c5370f6a1a9c50e46b387f6113429786b28d6b0744226845308a2212443886b50a5e524a35ad34114251ace055887e8d4f557c3d0891e8417082c29b81d108a61144b2d862f0bc217d44a787b112ca1b6430394e88d2f17c42f6894e8ce71b64699466592861ed44b2465b8db21ad232bc5f32cb5194604881ca8c9304640e246018c2a51da1bfc3fd26d10bf6132842906fe0bf418d40b9859602e22edc3412a42526c01444e1918a17dc0ea848709c1174e46286110bee075429f858b123e1386248800710ca138427180128ba3114422987ea8b7b1c8445c94c88b2b2ea410b8c988a3301dc7e5450dab3a221225cc3331a3112ae3078233263d129e2bc857520f1125e2039388890b0f449474479916a22dc92092452b2111be9cc8694823f41e42ba907a823b047c08e8a6d02462b6a08ec11d02422d6208fcb33156e047c63e44598d8e57aa22bc04100d64dec037955a84870d7ca9a82428027004c23744438026232a1eec0130ba50ece0098484810f004c0434389802612e21bdc0130c010d460098518860f004c2de43018026165203ac01300e90b9600982e48013004c00442ef80261162167c01308ad09c6009844284db004c1ee426b80260d42134c01307650986009837a84a7004c183424f802609c2120c01304d908ce009826a8463004c134422f802609820dac01304a506a6009824e8347004c12041a1802606d20cfc013035105ae00981a082d3004c0cf4141802605a207dc01301f503d600980f481df004c07740e78026039a070c01301c1030e00980c280c7004c03140598026016202ac01300a9014e009805280df004c0374037802600da014c0130051019603293f680fb07a40f583c700bf170c98f4025834606e483440218aa600ec451401b8ec6450a009c01300be0502009c141045e009403e838902d626849cc89c3052e0fe4118807d0cae1924009823300360084180878508660bbc167847913e22754371833f0db613bc714934a860305ac9cc89c3052e08c451385ff06021b6c3cc43018c32289c4e1924f018219cc158c41d1ed908c60b587f5055612aa012c141046201f401294e10d7508c60b58a2100bf01f41c4805e845f0504117816b11e908be0a0816b00fa0e243328025094d05ae03e838902d505060a0822f00fa05ac1ff8449088210943db8300845f01f4118822f12821a9c41882b107f6241c510860f05160a2401284970eee540435985d0892f5714a73837688f31b9428643cd852e56521ccd2412995097612e843a855f0cfc3e140b587fe534203ec479079a02d432b8649055e087403e84070dc222ec05284970bb60e6224bc7b90f52129a1ccc21d00fa125c3d480251136538437486d90d2d0abe23c83cd016a195c32482af13860e6420386e1142222ec36c85ed014a513451387a90f62129a1ccc0b5055e270c23c87d7128217c450886d9015651341cc42af816a0abc05a9399094e176e9cc849791ea538424b4479816a0c7423c814112820fec15893990ba3176c37685d08bb71f8433985d1a8aa284223cc0b5079a195c32481d5080e1b8423c81130452044c50886d91d761f749464479804a53845fd88f4879b02d419d83cd2732129a1e6c3cd004200942028810879b02d419d82afa7320ac205ac6570c920abc21f83fd08020ffc37180b508f20f347d387e10a16009408985350eb2487a1e6c3ff08020ff401281130cae194438286490dc61d64917821f079911e69cc80b5855e0ffc200843f066e192432b86e30026008405a86510cb61e4c392900b01be3eca157c6570ca219243888479066e176c416928d0e0a0ce437182af12da264cadb8966855f17442e48013249e4e8c98a82af0ef635222edc6570c92176c05783390dc5176e0eb871908f30cdc0f987110cae1944324865b0f26176c064821708f21fec3da8d8110591fee32b86510e0a032410487fb251a07541e68d788ff71724b2d800688f3032432d86490cae07cc328879308f220b4946870514b61bcc6bd45db8bb6085c4e745db888a195c32887b50e0a082449a81d5251a17442ed80070a6e147a38cc3390e311c4632d86490cae109432884230f26109c3fd843d0672) (q (ReplayFast.packedGroup 6 0x48c050895f0bee04cc80e8a2303d648dc0528407136a290c2bf865a81c3078c0a2883b0766038403b86008267048c050895f044e078c0a389eb027624840a28133089e263c07a83dd1f4e20ec2158a5d07822952227c1230142257c09d820f1241089e09180a112be17dc113883514450f0626a8a00877715e48e842078c2a01641034227824602844af813b0427088c49040a18426028410b892d044e25642cb859d12aa25241148943084a09b40a042278142085c49682131b4208a44a1421381420894478419389225802050c3bb078202840c982130b4a167c52983191495084e49389190632165c48e419381421a5c2d2882c81430284200844d089e1884109892706321ecc48e963f1de2167434a88f7120a064c0b39089211e12fc84a42138b52167c109822713160c644ca42278bd6187a050c6970b52167c11382131416287405089788d2f08a4484461f946e028452c43c184520eec30f83c11c32284a30fc6210c3e1aea32dc6df0d65195e22684530e7638d4324d3530aad0f061e08a470632284a1e0c649081229642cb8a5287770f041dd87590b2e167c2ff85e50c42195c11486968caf196c32b46979432284c960869713451d662cf8758877728fc31083ba8d77179432dc6d9089a114c22884f310ee236c42187908c9328742cb8a1887831aec2ff85e508a611441e081ed2582537ca5783c707ce029439b94950f1e234c42481d10cb50f0635d88470b460f046d0817d292a102c3828649090e08a450546498bfe16443a5879b11ca491471a822913ad16de04c81c52a32010401443c18b460f0486e821712fe530c05281390bca196c058808703990f062ff85e508a611442db83c110f638d4469884903a219222dbc45308a2276c4bf8e3503a252721e0c5ff0bca1134229845110f638d439d88d311b24904424887d0782155c3cd81190e9616dc80e487b842e25ca423c6bb045228646d0821713111aee1128758891b1e6c3ce874b0dda1aea050c615113614fc2fb81d50142493491b856903d61d0c1e383cf08da11a498f809d00b1028630a853f0266051441d80a100b200a424686009077185429f85f703aa0804927847700b20f5ca284831852e0ac234bc6df0d2d02f605e879a8eb3188448983bb87761794226845110e2524a1ddc5ff0bca114c228884907761d62416c227143120460c1876b29d51fee1d9931e8fd3048c1148215044629544c7890f12411c160be8139038d1b9e2a3818702624c32359c44d08a213ecb27457f824617942bf46a7889a1144382465b889a11444b48705130905c611781708c9308a44bc45fb884a05020ffc42f01de07fa2f5c61b0415014e0298c688b831ee4089457f8bda290a26ac60308321d440af86c7074e0cfc41d420b880210941834171884a017c80e412382e2048c35985fb041615fc2cc8a3709aa25222bfc17102461acc3248a5909aa25620b8c12302e217ec324857f14b2109ca5d94d113ce0ffc51f93fd135d15fe2bf81f30bf6082c2cc86948aff048c35981710416170451b897f263213d63ed8e1c824717ec09184f5039e17ac32d85990c06174444081710bf6082c4bf857f02ae1b1c2cd89f72886243232dc20b03e61a5409185c18b3217ea27ac1230bf6082c27a8599145513d609181710bf6082c27a81d10b820c042cc897e8b8317ec1058599129113d609186030cb61b92091c1710bf6192409189590d4e13d42f38a3e89eb19240b883011316074483280a50cb6113422984510b8221dc27a8a3e8247048c0e7865b0c921b9451f41238c920fec2fd85eb0d66196c0b88607131621d44f38a3f0156048c9f787e88d671edc0b8465b82e21edc292862e82e317ec32481710416282c2cc8a1c8bf7196c0b885fb14521b9c50c465b8eaa17ec529945d12aa4c640e7864914964d042928a3d0dca18144c4850b1c3917ee2fd81710d6628644a181710cb625e430581d10c9205c450e86030a9214943728a128cb705c444d89d711a214943fd89090cb6284a3fdc8d10a4a183c3248171143a218c4f9842b263e43c437489a30db61a5c50946b38f6e52342fd875512a91a9e32486030c0e2564180898a8bf7192435386b30bf6180ca058a4a8d671acc35387551312107c3db81cf08a611442f887eb108e239446e95f90f351ace353860f0c924d04a0585251496180c3598a3c8d4f07740e7864902e2114c2288a1d0c06284c2f7884711ba05c435347e9889a114405585ef09e91c4628185de8d6717bc35946e5889a114c22885ed0dc9196e36c865b0d2e250c96089a28dc71edc5e346b3889a114c22881cf01561b8a32bca3d1c32244a324c6090c9217d431587b70cad1a5e22684510bda525c990465782e21a5c1078979142619240b89399138a17d42f68759199e195c1f389a313ae3c0491b9567016204c402c81b48d2f05c45098649121253844eb85ed0caf0fd43ac464982e2082c22684510d2e195c35989431416284c10d82090a5202ac484897909ea05f4a4a94f710e221ec21780c110521fa43ff89c50652565408283b900fe19240f046b384161fec10d82090e221acc6d089128ff71a5c105844d08a225244a785290db213cc43b88db0f161cdc3db88968caf05c43fd831912ca195c1048da113291fee4a18a2904360824484890f12f11b9636c94028caf) (ReplayFast.packedGroup 6 0xf041d7861f0f620fbc10e821516c62c0c86d94548c3f0ebc1e08b5107f61ec465d945504121bb43f08bbc87831e641d784d529c217d43538849042a1eac9c18525078214941f7857f0c3e14dc437461f8c3e0fbc62b8cdd0de621ee23c871e90df333c056889f218612bc62843c197d230941e08c188d4f53842fa87db080e01bc24b9237002e029442482150ef61a9a424cc4918ee332465d86f31b2d1e6622883af8ba210dc1d788490f322db4104939917b521262e88437075e085c10f879927322c0a3ccc5d1086e248c1d745d18cb61e642e888488f3308a432d45d1a732174232dc7990ba3196c43785d1109308545ed45d190de196c26a8c5f0b8210cc10e8b6d1092174230fc4130c3d21be114865a909305043edc407271d1e6666382170fb50ebe32d83af18be1e645b6820917b64a4461182970152211e93d81e783ce2332421c6f305611e6662f879917b620d60648cdb08121b1c671479998be1e642e8c5d118450ebe26a8217043e20d41d78b17043e085c5818b290a6a1b6c38b82cd16dd0ebe1ff83af160520d610b88350f56135441fc425028204dc41dc08b039920d63cc87fb8ff62e4a416c33909151fee5e7840917ba1fa629686d90e2d009e0138759a52a38d232dccc7043e2d4410b8bbd09aa196c624411781621714118822f022d196e32d8535080e32ec36c8717199210cc9c7814089bf137c3ac46398c721d623edd39917790b3621294290f66235c0b58ccb02810b1616282cd07c91f4e2e193148f8f1cecad047bb8f7602b40558b168f7730640548b628f3310943cc84d48f572e4c5e78ccf17011e6629481408e7b085c581457f8db21b6c60c4529826e02cc45744d5897e1cf426a8ae50a520854544452987de087453985f50afe2a6c3fe8407014202c40599237155a0d44192843315e217d4b2d8add0a5252a22bfcccf0afd1cf611184d48cdb1cf4460866c8ebb1e1c981437b882610445ee40a18bea0dea005c0a100151d6e05087ba8eb3028444847358142227231fc0a10c7d19b6050886e8c7302843e344d589aa18e4569892314e608249cc8a888c73135425f8ad3155a2b9431c8a7304122a2470e80c1076e1b1c376931915e118e61808a89299e032457886f3076e2b9226ac63909aa19b2372c6d92ad9135610d84d48d7717a439d95de89ab12fc5b184d5041e2c0a26ace1d01821aec5b784d50d8f1bcc1db46bb9c3a030498c87b50dda0edc3668b28876f1b642978329263a1c7c1dc83b724a51ace1908297107d19b631c821b16a118e631c866d097e535435946b5867203ca359d4cf20ca029410786a797ba2f3c5c985ed2c3519b631c866c8d2f47a442d90e48cdb083c5de4639a73212fc1808c49060218e432dcc09199e32ea31cc3010bea101c24b92371976029405880b30bda1b641a8944d0866332225fc63915de12fc1118cc68caf101c1ee4639897e08941148ad28c3f103c630460189c655d22f5c771228515fe9cc8aac89ab4e6459444bf89aa25ac26a8ce30afe135425f842518be107437983292a62336a2e8cccf19b5135626a857fa73212fa26ac4bf09aa114c112821f14e513ee11b868889ab08945568af1083a1bcc194848d15c912fe25f8bdb041e2bba25fc217044a2a22255c4270f661112246c5ff2981114e3d9963e88a317d4a29444f885e15bc98f817301dd11362fa8f01246e012421584ab013243c202fd56724de530c09c85c5016208bc02f83d1022e08c20b5c6170f561d6c0b543c18de6089a14cc7b10d9909c619a90b6844f0fbc193931c842710cc87887b104231f6c3f04171842200da091c68308e10286050821f024505163b3875d006d048e0918171014217c409180a1039e089c2e88881042624841388a550412263c091814514ba109430c931f24ca055c3638a0084e3048c050821312423684104898e844f048c0a28a5d0c0e263c3018a551b422484109c21b014108462a2873483d705f43364145824605140b8ca23043a02820a2c12312d504ce09581b48143048c050895f08a611440998a4f028a263c0e885e902e229542cc859b0c0a28cc490884911a638d44f58139246905c609180a1028a263c0b8892103d6297418c8211144507ae05081230266293c0b889210b4e28cc0a2898f03a2114c2288607083e18e4472848d0a4a1b945214171824602840998a4f0bd205144c7895f089a11440f58a5d02e221c44698e3513d6530c52180a50d6907ae09180a10632288c2b987e882e3074422984510f31051609180a10266293c4af814502e207a45218407136a02b40f541718232048c0508171144604cc527895f0bd2195c4f58139042505c6050812312be05140998a4f084a22bc41a85c3249e55a408c85e9024602844af865713d6033c1274145824602840998a4f12be051408c81e502e2288c2f4822714aa166c490926f0cae27aa113c4250c2a1fec41e41718246028410981230142257c0a281e5023204cc527844d08a649bc4f5861924ca28042f4873b0aae1f4c14c41458246028452180a10246257c0528133149e05142e285c303d626d405980b102e2288c1118921045e017c10083d1022e16da0b8c1230142257c05880b304e205c452a859b124107ae2f486a6828b0284091895f0bd2113422892371d6e101c4f589b50e761b7c27d8e208267)))) (q (q (ReplayFast.packedGroup 6 0x3d247ed179095e4572334c5c50b8619a2342c7810d0a1e0a47dc0472c1123de3208fc08baf17642eb472d8e5a0d2c3bf47538e521d4a47ac5010bbd23ce55585a3154d1a1634281448e674ed403983628baf175c39983e491e300a411d92d68c030a7c30048ef828a0d2ca86467b890e19ea471c4bb095e3c82465cc951926117c64848c182fa53dc13081c686f311c434183789177104c2068bb48e2f14d438b48b98d7e58e2453c04722011a26022868891470764adf489d8db2593a44bc28f2222135a448c6d906521c7a442c487286d220611d849690df171487548498a7e580241ac77106e920cea8686e086cb00e41b2482d88261074b1a4059816201621d5c3ab15960e9455f463f8316061c31f450f81ea151c28796008ff74bec02184d68ecf123c3b3859087570ea41d58c6e80b302cc02c47d98b8e4b5a39ed36f2c011a1e243868689c314fc27096008c270604309423b816208ea26ac1810b1a01c40e2439d80e258a2094ccb91c6a31ca013c61d09aa009c3b4821f042e0c6458392d315ee1fa457f402789aa04a4013892327ad04a601392d302510d8e2488590825308a410b84d5004e04a45038bc08253101c0f684d50452085c5dd873d1736009c19985ff0fb6009c14e84d50c3a1cec71a83f50b46234c46c8695248220cc3ec85950ed6060c2148219073a04a419e83628fb31f6c2038419067e1e6c3a5812906c648dc0f485c50b8602c42c7861382ee00a21b1c407023204ac1b18029046e02c416f40db82ee04ac0e340278c2613541128217004e036c39ed5670e79009e10b82250c26135401380db94f6089410b8a8506321fa454640278c26386418c821709aa036c5c78bd3173e009c5e640db8c26386418c821709aa036c3b6cbd90fd22e4206dc4d50c260c6410b80db170e2e5c71a85ff11a649042d18695090e50dc5c484190f361e743a586ed0252247c2e2876d26dd036e2f2852d0c260c6410b84d50c3a1fa45d383f51c6a0ca436c88db2186515443b86ed0fb2029405884f909ba519c9d380da8fb31adc3098e1909aa187445784970b8a171ca3387d90a72142448f960127b6070c26b911106720a223ecd55f0f93168c34a476da76a125a309c4d527ae1f6c309873d82724374a61872f816200a40c081c68c27085c11484d517364f5c3978bc10c262ee42f1852d080e07b45dd8b8b0c3a0fd471a873b11b2236c41988770db20ca498e94870dda1adc3b68595067e184c20387630f5e0f4c39e923703d217142e3858b19ca1424a33473d9cfe0fd43ed811906c608dc3bf873d014a02c427c802909ba4e9ca76473d880e07b473d82e68e5f085c11485af97721fa45c544d583ae1854a7d84d5080e16bc217829d249e4c7c06680590166559c0f48497009e172417383e527a64022373c2df05c619d49ef45af89aa16bc358c4251059038620385f7092e038491b4639874e1f622d7c5af044a08a45528acf0c721fa456b46a78dce559c0da80f5031618fe02c803d0c0118e67d387630182450c37683b68b5f18e426a40778fb653dc0be85910b5e1e8c03b85c50052026424b46398fb604ce0be81332a551746203950e89ab4a4426a45cf8f9218fa26aca6b02fa08a410f81cb0122022ca9483af0b462d3a1d7d49507a205f4a5981b486f70394787423b816600a211cc239047618e2133c72f022b04542a54131848a0d0486883092936553c14f8131005107fe1bd831d03fe099c87e83ae878b1ac43b743af865e0f12133c1ff06f60c7487e83af03fe0dec26a833127320c745de820901d603f45a894e1258201bc63b8cc104ce021439d829103961ba476e87771db50ebe1d7837a83ff173c1bd81ff065e308a2e7c5d106f607fc2e7873d063a108c24586a68e7b0dec0ff93990b9f0ca41978be883ff17441bd81ff06524b4c62f41ff83fe17441bd85cf0d4f087c39e45cf87fe0c749bb41ff89aa174429485fb03fe2f6c969883518bd07fe26a85d10a5217ec10b92d30ff503be217829d080e1f6c35381ff01de08bc2e7924e8d4f05cc09588a6878b0cc460443af86520cc46244389871217aa1bdc37b078a1a9c1d747bb80da06622bfc6f3052e542c46943c586f60ebc9a08525078a15fc3dd83fb109208245c994a9179d21261048bdc8f7715fc213860d29765344a0583ff04122f3c5ea8ba327fa2e022bfc7b703ba55f41ff80bb0f7607f42bf47c7a682142c98c457f8afe3eca1e2c3af06f61a9c1e247ab81ca3c42353c33721f90f161d7837b078a1a9ca2e8b2916de2d8c58180c90d8d1a9e3078301084a2ca45b187b729a2502ca5b83ff16d22ce43e38b16878b4c64a6794bb16522ce41fa83c11606074420d80c9299e52ec59c93190dda109c23594d1168a0ffc19f83c5162d0f0670e850b26810dee26a83af07820a64424821d27320dec353821529c24e641f78bcf1746515436c90af21861bb446d88df0d6e02fc42a843b0f560e945c08bb103de02b415f842904ca355414a823706360a3c04580fa90934e645de884904122d42424d4e118ee0fd42fa8cbb28aa14bc86186ed2cb632cc3d58c09015a12bc43f47ab80de1e6619988c28d4f0854581461f8bea1f6c203806f246e005c3bd43c18782187c353821d07de2dbc59486f328aa2d8a353c61f078231246648b510de60feca2a8cba8c3f) (q (ReplayFast.packedGroup 6 0xbf624382b1a572203214cc3f507f6299a128c2510051039e36f80e72641089eab2932081cf25f446d40e180360a6407380e1159e08745378acf066217d43fe80a11552101c2268ac5044e0354158422781622434134822715c50ac65678407089a2b1419880a1155217d491b87fd016202cc1a8843315d2596c56c85330de64b8431f90ff02ae13040ff80792a5a1d4447388e910721f3c43c872115721adca3c4227a1be2ae2070c01b0532039c070821315ae4e644b28aa481c3006c14c80e7273225541d1822705fa104c297821d14ca17d43fe84072cb602942268aa707de17b444e879910fe234c2dd845f24821e6c55580e112c5089e073939912aa103c15883ab0de614bc11343ab874612cc29785f50ffa0fbc2f6889d2cb6029446f887f10aa240c21d889b07550ac61d1860f085653ec878931f03fe030437484b30de6180c15883b91e850e8e3d887e10dda594217ec4b301422ac2073c2fd159e0eb45408ad7270217d420387fd01660294305965b0d2a17b436c8965154a039c568889b0c62243455a80fb07ea588c49788d311b61bb492088771abe1b943a584dd0ba6148c0ff8e0500f635041d18ac081cf1ff405285f50a5e1b6405881d508be049443f887107ea490455a8d5f2992039c134874b0dda2b0406b875103fe53b42489430875b11449c042fd875a0bf23ccc3ef0dca213485743ad842a0cc429793810ffa02942fa965b0d2a259c54683ef10fe52a498e845f075a1bb454387991219259e30587fd014a1ec49f983ef10fe117c5434479aa4a068a14cc01b053211e4567896727322a924b3cccf152511e61f7833112d22a5c36d821d14de17d44b38ae908264e6455486f308f2596c38f853315b1259e54b86db0662259c9cc8aa892cf07f4175896692d325a44b68a9f12ca4e64547496da7320fbc85788db017e1b6419881fd067614bc05690c32b4e45ec7bc86b7046e14dcaf3955b052525a60fe896892d71ec43f04969a7321b6419889678676259a4aec52f12b912ce10e8a76863f0c7c938429980360a6456782fd842a2a1214cc29915260cbc056852f07f24e042fa90c3113e596c257869485331b642f693810bea0fbc198889d11a6236c92087e710ee085453c852f015a333c86194550dca1bf427b83ad0dda596c2dd82990d2a2a3409284b313022a1c082874b1136030417e8a7e92cf1ec48c748538de624ba1d6c21514f50c7e429831e80372b9c00d83ad0226259c9698aae92cf25943d98af292cb17b436c86c701be51321d6c01b12ca4e64491937c8037259c4b48ae7155e0554203939f0b82044c56a83270c3610cc9f18fa7060e55a40608aeb076e1bb400d91430ee21d940678ac9032a437c1d68abc92d325944b3d399273d25965578a9d199e2b9a28cc5190a3d258e551875115590d26307940a80c710a41328063069125861e582a32649256605686dd12b2208a4afca612b3e29ea4aec02312b316d4a264957a3aa12c479b4655917e19524aac32906622a924a9c0ad0156298a157c3f5055d253e9cc9132929b186c4a4c43327c655a4a9b42438ce2090a4a2c3fd1de104c63c2813092830a8c4a046578856195a1dfc3bf017a08941148ace8823104c2088bd2817b02f411283bf043e29ba05ec9230179178e1148a92877f02f49cc93d70632085c1128a8d043e29842008217044a009c53c86dd065e14b42ff821f14c202b42f184ef07f2227c0f790c311a649241df84af24821bb43cd8a830e96121c48f936f0b8a4c52462c8c50481250621493689257117c5ce40bd92560c6405e8945128208945544945817a08945744941817a24ac2ff80270a5620f40608225152e169614b8321108514ae10b8225150902f629580bd044a2ac205ec52b125617fc01388f30c2a53ec41e822515462a3c20c821f14ca100410593150b8a4c8446985a5248202f2479c217044a29ea295c92b044a14ac41e80c10d8e009c479452b844a24ec2ff8225004e25042958990891b1bcc191848c9287087c5334941842e29e249ec21f14c524ee10b8a8c91e7333c54f45a9815a54f22d2c8f30b521694627490395c2117c57644e19206162a1b5c0ab015a2c22009c1d50bee13841b5891b0316138c00948f1807a23c2098c407026124e61978efa8dcb17b4372445788ae49523bdc1370ef524de93e905892530cc4494490d880e24321b5c1d52c910d961b58364926b100c94943cd86460f321bfc42106fd22ee20888ba89570ff425544b9853a12e2398c6110e6111a6341846892631844a4746fd87d61bf20b4c2dd02d100d6305803480eb100c03a48ef881e104c2088b9685e31dac47742ed8182147428a82f1200245f428e82ed0a2a44f2336c7270cd924ae114892a925b0fbc7a1431f87d60c7a495c225004e485a494c329065e2f82493cbe1015a3112492c32f18091f6692783d30fb211da272d5710e8a00da153c4e5054d24866068ccf197d016e259805a922b0a2c14880450125004e462801287bf056448a83de923b011c976491b8f12573a48cc6130af5245e21288fe922b1b4c6b148b38f0a22ca489c6752bf5244688895fc921b18c411d4909848a0c261849282920b14fc483890501250a7e14f92d6920f011c0218568920b01b4038947692074f6c2c64901890e4d422b5c7710ad523fe308931f030e) (ReplayFast.packedGroup 6 0xd340f3817b109a4e649eb417b88f205ea31bd4c32bce56b409c86f90342378a23cc34d120505ee497889b03ce085c1a6847902f61e6431b8597199e2dfa31bc229177111e649786f90272071c31b94c3039a495493785c70c3a55c409c847928cd250e10f8229169d04f609e8941811a0732497c1e7069a240ca224853843e08a45aa41e7869a079c2ee884c83cf0d3448181e6901b087c58a41e7842e0d344298139115e0294255892f02f620340f38b7c925f248c429490d87f24eda429c21709562434490834d09de234c92085dd02f63a3c4294921843e2bd2486c5ff10a5240e9cc804a91e748d434a47f1900220a47bf8844814709d405146ff81761bea37cc139080a07541a0842911e652820d0d5710ec61fc437f86f903421394af0877e917f0dcc01c88ac8b5316a4a788b7c915b0d045e2874501c1227603995d68e8b076c4a04637a98656b4af3819881a71d043a240cd819a034c31b489986da22b2430ccbf1a82324a32ac655117e218444c47458e8a22740d087e091e74d7c0d448e387b20f2caf4489d8e8a1d043b8889c9183092ca9f489d8342450a438c3fd152921363cc804b042e0894225889b0b2e2a1a3f9c6450c821dba3ccc1ff0f321c7402587f3042e2132429c21f160d21360138319101b333c3f48b848fe7085c3cc871d00961fca3e5c7cb09dd1fce013831916fa1c5c5e947c7864220c23dac3b30395079e14b832303ce13ba3ccc1ff04521c7402582170f311ea635f877e8f4b1b6c1fc88528f33009c9fa8b788eab1bcc418471d82f6012c10b8b8682f705ec02582170e3a18fc70c8b910eaa009c2cb8b928eab2e3c2968139115e029470c8b9116e6227c2cb85a308ba2e4c3438b8c8e3b085c1148b8a8c7f085c10f8af68c6f03840e640b9abe2026c05c417b809623ca098c32d1611012e1148131009605ec31b821f163918de0988229009605ec41f8c2a82f718fc0bd840503da1c1462384bf8b2e07fa0bdc21f1641012e098804b044a2a82025c17b02620efc112821f00962992246c21f14c905ee0988229044a2a92098c17b091a08a40988027252231dc31b92c10b2e31d2246c48d02f608a409884bf059a18de10f8b30897f1234098822908122fb46678c72891b05ec2468131107e087c585871716791236098822918f62fb420e848d18e505ee31b8131045212fc229817a8c6f04c41128ab90fd22afa2edc425091512fe112894282f7089455a4131897e05ec0b58130897f05ec31b813102f60cec68e88d708660c0e38e8140859704e4a6187a900820732098c17b095605ec30d84330f0a075c5358fa727c655a420280cf077e093c0f484bf0262559c18182cb129912fe42b95ad0bb505ee25f8229043e05ec31fc5fb027a20ea318d26f0272530c02f85c30c62564a2cfc2970642563c080c737020105ee2cf8b5502f6009c2018b510c3a1ee431f875482f717fc58795a5052e05ec59f88c116a2350447292450f4a1cdc3cc951f02811e664608b5107a20f1c3f987558b2e2d3a0bdc41d068253e40bd8d0d01821d2c12b879b24ae0bda2cfc05f12421c1420281ed03fe165c3f48cb8897f08a410f84bf044a2b5c3f48ace897f089425f859f017a012e212848b07fa1864ac9931f2ad2033c12788af00963f1ca9b47178db61c5a2cfc4250e2e1b6caa38a62897f187453b889b0b3e02f425f459f8b3e165c576438980824ef20b5cfa7086605ac0a08261292252fc3a083888dcb524437241019cd256bc08046e582023992366cb1b1a822c3231fc7470fe651bc3c1877d068a57da0b5c43302d652fc09e87a88c6349540e645ef85321bb47a64355a0560d641ae90c729de462a1a9c3f506a90d3e469882b108a185c7a6833f0dda0a6464c42bd82ea585215cc2970db60af41a782b907810af6a1e83532b960af22decf1b035e40da2aac7e10eea450a226c44d11c6255a226c4a9096a12dc791442b9e6e128c79643eb80f606421a3c347025e51ca1e0c32329790eb60318036840f138c10343ab8a4e155218fc3eb063d0e8e209925c853310b4b1841678eea4cda070c12d027a00a200dc01b01c20e8c0b3829907562ba41808a6f1c3a18249cc8aa90de61edca0588750c5e2b8c55c814f0a16414214cc16707460eb470e80c106024e643db92f5280a21d431785e10a6e0a6436c86c70f2229945558aa711b602ac43b8124875b387418087c714ee17bc05586d90f6e4bd4576887508562afa17ec53705f90e8e22683a3150a082453743a3889a0e8c3db86d912ca0eb4a0c83c112bd0e8e226816706320e8a27ac6f3065216f2259c5f528b511362fa945b02cf1d540b381ff15c61134301945d14de082454287b710ea2ae471a88d311ba49043e88e8f23222aa40549419152d11360b38ae926321ed4a678a6f041213d454241678eaa059a21dc50b15bd059e3db81670602109436c94850759059e0ff81670c061edca2e86d9075a5064297895f00460f061048a6482cf1edc0b3830110ea17b436c83ab15da29dc21d8abe87570f0498c41678f6e07fca2e83a30c1a582c25586d90756179c366844d14c2299453381670c0a106c064873b293e577a226c5e7041229f421dc0ab08571cecaef92972321059e530816714d10eb60fe80bb12a63eca1d5ca87041229c21d1ca7704122a321a8c0c92725))) (q (ReplayFast.packedGroup 6 0x14f449c95a7078608e40b1811b021502f600a81d10192106c05e8e190b820ca49608c0b052e1b6c1a988031056185c7f28224817b005420d80c90c0a07441fa82170452102405e8e3511a620049208fe504da3a3c656426d884203cc18e826c817b005405e8ce084db005420d81d111a6237c4009241105207e40ab83bd10960a5c7478c26845300541fa85c1198624a46058e35052e1b6c1a9834e844b17bc64c4217802a032430283f5042e102410f8e3511a620047f286b5195a3d0c652421f802a33847a18cd6842f005406483f50b82330c1948e3511a620047f28c99197a14bc98e86ed0e8502f600a85a5183d012e0648754804f044c00ac229043e0054013804b2732112a025c22504da29dc532896514dd009e025892300964e64013404b842e005411282bd017a07fc02583f5084a10042cb8307077e0f7455543bf817a07fc2fe842508020f747a18ae2860f09b41ee8aec857b089492d852b12ca09b449d4217802a0af4013804b07ea085a15ec26d044a2b5a10bc5ff002a08945678f431549009e9eb801588a6009c183801525a6085c31f8aff04da085c3f48b06804f0af422983bf042e0054960802703fe12342cb8bcc891b085c00a92c104da1db400a8027097d114e229965708a609b45aa8b210fd22d32229c015004e07fc960845301de1232229c453057a085c2d74453842e08941368ad7057a2f021dfd2d300290b161d282c4817b368405e4307a5220052128c4030e8a22b41a08fc7178a0942136c30708a629ac1df843302820c1c22983bf121e07fc2cb859d128609b4a9443bf860e114ca22430784520efc22981ff0c2e14d421982bd0bca0c1c2038225129e178a2f2c45303fe14d415e95568a6b114c9eb8015258212362cb8962857b045c00a417f857a08ec0bf8b7a877f0efc013801488a72eac11294890c8a114c00a848d002a179449e83230a6a243437687b3108119163d98427296a005422541338256075c30c81b50ef604cc04e8f9e822f045c095877b0c42005c11d41178fb605041e8840703d2045c91b46218c3204dc095877b01ea1f622dbc1ed0276537c1e381cd246a49542db85a28c3b529460242ad855a13da2e6c61317c600a22d1c5cd29bd159692287f907f634cc0f086d3014a42d2296c6d10185143e47c8b8e8a1b20b462684151935007e00f80e1126911962a3891887571b641d2949885db179c1d542c58bd232c2147c3e912a500e601c82c480c7191403142558e3a30c2121c1d70a1d05463fd815083cf0bac176416f8076090a00ac1e702de14b400a8e19042e24820b7c21702dd05ee286800282df14b400a81e702f605bc18c87b303fe112419b859d0d2a09b491a86c11f6a1194a778565051d05be29680151c32079c429852d066e05bc4a6816f0a5a0cdc00a8e190c3a188429c800303fa02ec286416f8a5a0cdc00a81e702f6222c2d1813f1a4e09540b786bf0efe1c5c048950909ae121c3f947178db6187434a86210a72484425791d68b47222c0e696030ad9005600a81e70b46085c5bf45a3842e00540f3852d0b4605ec5ba8409170a17fc71a88d324823a3c4918b728b47079c4908015842e005429687c90812079c5ec84010e2e168a3e4c01503ce085c10f8b00802b1f2400a8535065e1f2c35b88f3097e121ca1b8091246a1a1c0e58897026e4ba4a4148f3924614b200ac2170a5a079c00a8853063212fa429c21f15ee1c5c583401583ce14b40fe80bb29e20cbc36d80148f93079c3e447b58f6a07322d1d4dd172114b60f382291282079c429822912be23cc2d183f9015a14b443f845d0d0d168e34a89570b46258a479c1e70452214c0ff84bf12c604ec4794963842e2eea4afc22903ce085c5dc4957827614fc2e68c6892ab16ec2794953881a591a4a6c6c127f1250610b8b78925f046491a48f38b3a23ca481c53b0a7a4f1430881fe868f48448ea84f11f4505d60ba834685331bb414c485383ce5112426c57903fd20360c081928e8710b43b294088dd7060ca7541eb82a60764a3541e783d64e6416681e6864f0d548a841eb864e079c219861b03d63e9cab494df019e0ebe92a825283d70c9c0f39399067607ac0ff80bb086618740a083af0b3a54a40468ec8875f10cc0a0826d0a71079e19381e703fe14fc0be819329ee033c02a81c501160eba2e6c13b0bee1bac2b48743284d079e193861d03ce38640fe87b9101a14d490f82290b9a20fe36c8c04901b07b41e3813b0a7225040a045cd8a6a1b6c90f41e7843e079c2fe85cd084a18649cc958b249e2d245868b1f018216922e6c1e710a618649cc9265163e1c5c58641e7843e079a147c0910d820a3c28a84d683cf0c9c30c81e7084a17ecab4800f0116094a0f3c1e710a516de2e6924e88f30fa423c4327864e20342db939908a6213441f8ccf0452301a41fc22919712036193883f064e203403e81fe901b16dc9cc880d109a012cac58903180e2ffc1f7832508f1240e1148ccf197121361148c46901b308466c8ccf18b916de2cb81ff064e01f6a7b817d0266004409b85b700f91d663ac8d408f33030442146f9881e104c59644ef96aa350459f4327864e203410f8b612732333c5934327843e08a49cc8327169a2c3c6678b2088f30e941d143279b4212fa0f3cd4111ca491411484ef161d04c6193813082f7) (q (ReplayFast.packedGroup 6 0xc740808113a63a08545e94101a8aa32fa06bc05b00be029c2fa93350c1615cc06b81fd054a0402053d0e51e021bec09b812b014d040602f85f500b62584214857303aa56b408081cd026e078c988875d28c10406020931100c6555206bc60b085217d40ea8407053a01bc3ae83e5003209bc06b854b11ea1212053c02907922f1202fc01500be016c9cc80a718da02f463c8e1925a610246448bf7191e17a40998d40814f016c49180a680bf016c49180a700be016c9cc801507ea4ccc10a8bb317a20cc410f40efac0e0e32061c32b0dbe02b437e932080bf017c1fa805b004e02e600a8c0b065e170465e81fd015a42bc29790c3113e236c35b845d017e1fb415295a70ee213ec06140a7802a1704881805a80bf005402d80ef177e0fd42e09103197a005464c8431215e234c4008fe501821c0c961405b80b6517402d94e1014e017c6158451186608545c3944318523504472924511f230b202fc05b28ba016ca7080a70172180c02f861f11a224a4292841d00ce51a202fc0b90c06016ca7080a700be4b040808b9b125a2e7a080c603042a059202fc0b90c06016ca7080a700be53840cb8f4318e502e602d845129c2029c63d80b90c3e2fe46678c868173016c22880a729c208545d340a38dee24aa02fc215173e333c5ba405b802a029c02d825524de31642e185e101462e54932863100be0b2c61f8c4b17d6318c3a8905507de1b7c3018ed70f35028e00a889b18b649bc2f08c592986029410a8c4b0812318c08986d90a5e028c61f8d4111ca21cc92284f70a9e1e2a051d26f0b9204e420281d506823f1c079837f106a028a02dc015014e02e40808e190812016c3188c6d1912323c08b85e91a822fdc099c8e507f21b6ca51405b802a10240cd81332986029402d89650de62f441a88ca480b70054ac68bdf195a016c66f4133802a31b45d28c8f01921bcc9c94101817204cc12e805f24de1784165827502020fbc192829904da0aeeab2878e84eb005465e859f1815097609980a7002a045c6428ccf17ed04ce00a80a7017204cca6180a5080a04e40f6825d042a2f5c5e8801507de14bc43f845f246a2f2212ec015033616545df8cbd082a016e0648fe51006201443992450fce20bc3e783290a5e1b64857810509ee1c8c1dc805b05ed02e605380b908021024778842101e6097409c83411f8e20d413a839a84bb00546478965190902e6ac58015014e04cc2e0840502720d047e381d5102602e4a614133802a31e405ec0150575029e05380bd0602187c494845102660af4a21822904ba07b4a6f82032bce02641d7425d98ba11e461d422984523e046224229986a35046264133817a17d40538301045224a419d873b0a9a1bdc12e8007026e188409580f5036a04cc7f181c30f550af605e80a708a208a415e88d10a4a16dc183858719b2333c61043078db61b6460b42bd857a08a405380bd08a20c04a2186f7125238d486f88d30b324904a968ca2857b08a405380bd08a20fd415e83010b6e3314603895919710af605e80a71c6a236443e88d3248217a439d853d0a9a114418094430dee097408c85570b32232c6a08cb684bb17d437b90e5246e080c22b81cc84730f1c98a40bd802a02f415e8c4b047241541a6965307ea029c08b8beb0656097462c42bd802a02f470c8c5b0812318c11c8759187d0a6600a8cdf2b42309a136c015194a333c6004239ab16029a05ec015014e02f421b85c1081e50a49f18fa702ae0304192823921be0a3c4278829106e21e43a591430dda3d341db801519ae4b0460d421f8bda0eaa05ec01507ea029c13685c11c32562c05e82990c06350447292451c6a087a14cc015022e309c6678cde817b005465680bd195109b600a8409197a333c08b8c0a847300546528ccf022e3002114c117014d020e24a8082824b2f342cc8bc2814f04940538437069a08a409d823908a2439496088ef014a50cc19d826d16e61b6c0e6850f03fa01041aa86fc84db114496083f504da54b4476885505321c9211cc015027610dc1fa9411172a0c9496094df17060cec05282970db6573418f835d1b160ae2114c125014e05fc1148b910dee16645c64229814e0c94092817f08a223bc1fa82290e4a0a3c11c829984da54b44b288e510b22df2136cb85199e2f4a11cc06f24b22eb44b28bb48453213c4289241248a38d4a968bd882ff005421b83f5069a50445eb8b950e7617a419285c10e36437c5d9817f17060cec15c86db1c6653cc714417f802a1d94216817f17a2125ca2a85c30531049610a80a6823717a439d84e709d2192435d40a7814e517408d80a707ea311429786d92c46236c43b86f7188604944948be1124e089686184af113d04963fe92c1014a0494623411b814e517408d80a707ea11445e086031e862ee208dc0a728ba046a10bc2972bb5046e0648605014e114410b82250236537a112c929069a0594112873b198908960b28cbf2b42303210bd2c10c0a0d340b2816382c633120b2c9651d1e4a5409441638b321bdc65b411b867624a40fe942f1fbe042e36d883e814f00540538bbf172a38642048bd717be02f6ac38e34814f005430280bd1896273470c840918b6318c71a841f11a6236c4009241017e35046af94c9187e1d3c3a686ef01e60c7435a8beb18b2029c0b280c503f1029e36d83f5014e) (ReplayFast.packedGroup 6 0x58ac25c8265053a0264327962726f658741728247282e19d414641e7853a58dc94441e38bea49bc0514017802e138c13941978dd24f8a0bfc7870f1200da0b1c3c7216104ee00a8c4b043a2caa099c0710925031e05e81250ed205ac00a85c1017b0ce495b816d0f4e4b4c1e980bd048a571491c877711ee568a05ed2d3256e109c0b6929106720494095832902661bcc05e80c702c604ec1bd8fe082c70054092929125a604ac95b842702661bcc19483390522583435b8695039a14cc08c84f50e422c1445b85f10ac904ee3569465258d031e06393b51d92142c78780f11ef5031e039948a817b0054092929125a604ac95b842702661bcc194840b07a605b419c83ff01221a5429980bd216a0b7c369828504ee031ca34871f0b6a181c09d88b7160a3dd40ef85648277142423e850b22c6461424d9170826700545ef820916e1031e34a812b06523d24099847d0276037c0638f70827712bc7ec40bd824a4a4404886950a660214969812b06524adc213816d06724ed429c8015148202f47ed80c9160a2ecc5d28bdf07e6079c85690192235031e00a83291482031c0648b0517662e945ef83f30de642b489091170a0e18d488c4133802a29047ee914f223a03245828bb3174a2f7c1f990ac8257005464641258186016c2e8813903fe0d0ca6187db0e5d046e18e82b3056a0adc7b141178a4e4c72080c01518462faca968c268147016c0ff812b0c1217d4051811712ad028e09585f5266a1494061812501461bdc34a810117762ee45bc845f07f2078a080c0c300b607fc051812b0bea4cd422881250dee001c34b869503fa149408d8c05197e31cc4928cb9025217a439d86db0f4a234c46c88db290e3114920887d017e357c3a594631cfe04cc05290e51e021bec09b810082670afc257919d1f26128c1ac813a823714940b18bed180e0fd409986d908be236c43f8877014a0bb487285bf0232046a0b1c52507f202b444f832f095e430a09dd0410aae472c27f89028257005405180c300b607fc0ea8c0b18f232f409d812b198504ee00a86df0d76236c05f86b31896281c2e0412b8bee044ca57412580b607fca7b82392929028e02d81ff0186028c30485f5266a1144315852507de1bdc03e81fd12ae1a5c10a8695066204945be8b8516fe2dd436c94a908261cec337845f16e60e948f38b770ee21baa092c12508222e7c5e98bcd0bd219bc48683a50de62eb44088b8e824b02b411241178186016c0ff81d5295e07b4a6f8cfd08da0f3c98884688147016c0ff807d00ee1d8c50385d30145044e48d88c4820700546478e3519c104061e485cc81db00546058cbd199e312a061c05b03fe01bc06d85291c321e9c19c94ab0f6e030c11d9111115e1a1c29c80ed03863b22076c5391b42072c14280e981d2040c34a80f71f1e12bc7d140e98d2a14cc47e40d7825605dc0e240c3880e00f411d82de8143040c9ad406f80b607fc05094ab00dd02f67eb80ed2299028600a805b03fe02843b185c08143016c0ff805f0fb615c473f861306c600a202fc11700b607fc02f876b0ec610d402d81ff00be1d8c20381d500ee01bc00c82f126fe06043088491032617549d3852280ef00542e0405f80b607fc03b805f0c221ccc24b85c50b1621bc284840703d2070c48f87fd0fb607b4764831d01421adc05180a7802a31e417c8cbc814311cc05080a3817a08540bf40a1802a113465a405f80b607fc3ed84070c02184c2c882c310de48dc248805e813b184407d94b92b05017e09b812b11e1016e02d805f00f21014a6e407980b64e6400a807900be538402d86370b8101e600a805f00b6538409c81d5297e530c93795670b86171c2e485c1053a10c4074927501964c3c16b852c80bf016c02f94d500f2027405081970142017c22880790bea016c0cd9399266a149410a8b9f174e2dd419880ad044e030cad8866110fd028602f87fd014a4b0402d80a100f208545cf8ba10a5e0fbc051887e813b01e402f8c73013a2fb40568197065e14bc861889f0dee12bc638409da58231d437b859918e101e602f805b29aa017c053805b0ae6035c0809399013a01e408983e902761a5410a853316ee049410f8bae82770cc423c41138266234c9208d411922166464a409d8276537caf3811280f3017c08080d7014e114412e80790bea016c2b980850116059430593350a4a044c09580fb0139044e87281c72b5a066204ec0070ae6075409580290df602742ef94d326de1bb40b1407987d217d402d89610ae607340e58137025605940cc801700e601e499283c706220c6c99a831d0dda1494089425d996e33146068cbf0a660fd410fc45f03c702b443f41658c1e113a06bc05f00de021402f806f039601e403992c1020217d402d829d01420ccc188889d08161bb406b87c102c70fa4198931d042a049206bc05f2582114406b86030f3a23949228133ac4604a2080c6f700bd035e9608162814f016c214805f288617d42b980a70c06035c09d92c103da537c0e381cd12c20f240ab92550dee168ca66853b26de4cd41328d190dda14941cd831d0e961e5c47388e90f9a1f3c2be869509461c8206bc05f0dee001c06b40a780be016c214944308a217d42b986f70c164cd40038525014e035c09d92c103da168c0e381cd12c20f241f385d524aa53342918d190dda))))) (q (q (q (ReplayFast.packedGroup 6 0x53eca898da110b608740534013a73253ec009840e814f103c00980a702be029c195801303fe0a3419480b90d824aac1a1852f0a3645e20afc28d065202e40af852f0685057e19586b709a6145426d81ff081e0a3428d915d223609643ef809120520d3c260815f20dd146e19582810122000c1a7859b1c9e06fc8cc40a780260a341948533014e1adc22688fd04f6125425184af225a471c8cc83a107064772053c01303fe0a3419485a10b320d3c1df851b014d15f66a086f311c1004e009805f80ee243c0aa401381720b2c353805f05f20d3c03b8785002618e41df4571a8aa0d0a05cc2ab004e0fe405c80ec82030404b3781308adf23e415944fd89fa15bc8de8713237115be27e856f0e1a46da2b7c70909f90d1620183450e820dca215c42b096e12d424f8f2e885710ac25d84a523e50e462e283908acb1c9c2e744a7894e46aa29ec5750aee426229ac3c72a3514b63ba891e85ab0b54419452b8b8e4c12294c86f266903360b2856f01160332289d66b096212948ad440b9e16129425d916c857f1ec49f94131857e102c57a860f02622c3c1098a630a56502c3db8b150c56166c31c85c5162e540c586421388162bd41098da10a51084e58b840b15ea0afca21852b04261b3447292451c6a2c541a48513161d14ae27c8529961e04c61f781308a2723e4589413184262c6c2058af527322c2409886f328aa2c4a27ccb0b08162bd415f84e18f6e21d2109c40b15ea084c15f44dd868222fca50440b88160854587440b857e137420585f3162a4d0418c8b170b3214dc58844dd96260afc58d841f0c0e1b6487e9341063a1494a3482728817514c15f43b98d2609eca0743b78be2350415d88e50e6e1fe4449837686d70b7cad88362866b0aa4104835486030b7c10482be85830fdca5382c085ef0d8c10482b2853b491c69940b18162184c0e3426f863a0cdc19c8273090a009c3d9826f05220a64095821b24f611a44698da1248207fc6a0958b08610a46242800905ee12141fc86db08da0a740fe852f0bda4c8444f945511b61174376887709f21374148942f28ce07fc02d820f08d10a4614e852f1f4a14e4107846900b61a1c14842f7815a0a72139c2f706720cdca2e827303fa02ec5f2836b29ad0bfe7ac81b91f090bde3db86db06720cdc17b800903fa02ec7d9836b01522c9217bc60b0f6e2f1c3db8339066e1b6c0fe80bb1f660dac5c78209164909ce36d86d917c9097632c80a916cd082e36d8b1283d31b6436d8b7c83631ecc013400980120c6418081e9084a002430a81b11b42005410594fb08160edc31c954705ed07a600481b1060207a418c824f84e6333c12e41afa05606bc78641e98362002441e830101b20c6413741b1801220f40d88239122d06c60f480091b42005430a84252ad220f4a7d830105fe0cd425f81fd0362033c12780d9086218e412a433580121854105830127320ee217fc5db03d200246d080150c2a082ca7d8301066a10c41dc86390d4e09520f4c6b10012109441e88ff03d208e60218041115d07a60048301080220f498a85c5084a23fc17580c11b42005430a820b097e07f40d8804903d2121c36084e1112d07a629c815101021b1c11c41519da203e479c400983fe016c0a8965524f21ac417f84010c32215c00481e885ff05440ff805b084a10040ca8fcf0fa64c7a0a8c42502a242a2177c46905da1f1c246415183fe016c0c2818905fe07fc02d8185031200541808151115e08ec92a84bf03fa06c62de81bb03623ba20a8c6b502a20ecc0ff805b002a0bbc03f81bb1d950bbe18081ff030a0ecc0a881fd097e016c00a82ef01f203d40218ed085df06fc8d8415183120bbc0ff805b030a0c0429c80cf0a12093c360815080131094ac98009263d0076301801c84671e141a0819b02aa4e44a90840527c63e9c119809f21a1093625f81fd22f505c6126817089f70f24aae44f587de5262274c4cf008e50d2248c1b9092112b696f845080030e0c39384ad0eae0004a23443b8be610ea00dc30103c5005600a801a87c700541f144e7802a290225fc0152799124600a8512891b005454e4485802a2faa236c015172911a600a8aae88a700542d54451802a16b2227c0150b61112e00a85b28863005461f442d802a2d1a209c0151949104600a8ca0881f005464c440b802a32b21eec01517ad0efe00a8cc28773005462d43b7802a33821d7c01519a10eb600a8bda875700545b6437b802a2c121b1c01517a10d7600a8bb286ab00545d24351802a2efa1a7c01515a90d0e00a8cbc8657005465a431f802a2fda18dc01519090c4600a8abc85f3005463c42f7802a323a178c01515910bb600a8af285cb005453a42df802a2e0a16cc01518350b2e00a8c0a857f005458c42bd802a2d4a15bc01516e10ad600a8b5c856700545b242a9802a2cea14ec01518b10a6600a8b2a8523005462f428d802a312a13ac01517bd09ce00a8cde84df0054631425d802a309a124c01519a908e600a8ccc844f005462941ed802a304a089c1132499079e0f6962b0666079c35089131f8a08e20f3c1ed2c560ccc0f3822705b609241e4826508520e6c3548239854a0eb2113c33305510896583821d178107b60f68429080e0a740ea875d066658ac13288b9034507b613281ed05b20ccc25c8289043f0264b0e41ed8666) (q (ReplayFast.packedGroup 6 0x4e6412a434382ae072a183c3fd1f8d0b3e14b8323277d034e069951f059d080e2fa90e5246e556c035820285b70b6c17c83ed05510b6e1f483f305790ac603e81fe85130b2c10e813084770d0c10e82b282930b140a482d884670d5400482a8815b0524056800906c50676210826f088105c6272817106e503b60aa92650ed1029e05380ed00264e7a076c077014e05ac2e185c50146061c86e813909aa08ec0d080ec82d705544878768826b02e40b582ca814f196c05382f900ee170c09a8079273e08cc0ce41358ed217e47d3819d0e8e04d2053c077004e0d341fa828901460af43b493e31f4e50a40b983430bf214bc055887f273203d422e813f014e15b428585ea85130d3c2cd83bf0bee0552119c403048a031c1a7939f04662522134c1fb002909769f9814e840f3f2486241fb829e1d7a08dc11b2b9106769cc80ec8317016c38281fe830f530c0514149815a02a4159412185560972033c1490fad017e34c9470809b004c026851d0a6e558430a85230242003c0338433084a10bc1e383d100fa4ac40c3940528621dc40a495e90066053c02f41879e020164992415f833a40e2026c04d0026019c17e81fb024210cc212842f078e01f4b0085c5246e00cc91b805f28ad0136009806705fa07ec0908425078e010c02880491e0216440c6804d0ca9048609080130c2a148c27187f48243019c0fd80f5023b151cb00406780ce23fc0338615040e148a012c025202206b48114117858a18740548b4c80cf004c15894fb001a4e640c592c70026045c30a931f21e20bf40c3807d002a057c08e8269080a1ba45fd8929067607f403381210eee50fcb08426980260bf40c6c07d0065047600483fd07fe053c08e80bb031a06be16284ec831b1edc7ad415f8316004c08b8615030e0f2c03e801502be00241fe83ff029e07f49b8818d008e1d7a0c6c1fd029e00540c6964b006e1afc3448654831b592c31e8677081d057e0098615263e43c40c3818d00fa004c17e849d001a556c872815e831b004c17e818700fa00540d7807d002a06343bb875f00a219520d7c63b102a01442bf418da9f600349cc818b258e075c0098117079e185498f90f10a060f2c1e486250bbe592c2c187a9006e1b440fe82d505b60a220c5c1d70026045c1e78615263e43c4281818b0cd2177c2c186bd0efd019e00a8033080a1ba4494833b024250fc03381bd1e19019e03383070e7606f47884121a1ca115c0d78067031a0484183418d837a3b820c5c669030e004c17e864103ae045c1e7861521e2140c006800f079601f400a84692c8609a42708899072600ca0c3c117079e004c0eb851b21e2140c412414988aa0144b2f4117802643c400983f709fa14dc9e0818b030e06340a483e100fa18540eb80cf01b203d428184650a36045c1eb8ced0b2a165c2cec75f002915fe04081b30afe3b922cbc14f24961dcc4714595893a556c222803302bf011c00a815f002a169c111817c822f075c00983e10a06146c0678465030e03d406c807d0f6e14dc2ca87b70a6e1274019805f802a0e4c111821b022e017a2cac3d9006600543af8051029e19543bb95e88aff06cc2518ee687ef4f0400983f721e1057e0d9815e8a3717cc43244fd8562004a125d55b21ad05261258149002613e629b80068497004c8788615263e033c232824b09f24ae4312844489f3004c8788615263e033c232824b0f6e11a600986150c5511962fa86e92649092e00982b1002643c430a88ff05fa55a4a7d807d002a092c22d858b07ae175cacd8033072650fc39540018d3a00021c9c75f11821ddc207424b83ae004c30a931f21e2140c47f82fd2ad20f9403e83930b06177c2f98625049600ccacd801508ca50fc31d446586ee1dcc207c1b3037e40c4251903487ef004c0eb91430fc2160c98d85030c4a22ca1ebcf770c55017e10d8b208027017c0048012864b01f412c42ef886601da02fc32505660bbc02f83d706320ada1ebd62311b61f3c1e6939905310f3629786f311210c9603e82f184360052177c24300fa0c4410d82a8858b02ac05681308487090c18c801380fa004c12cc2230029090e03e8077084a002441e939929f6030447f825905e20b14121841907fa092c19281cf0436123437983cd07ee02a414b82ef10561f0c2da87f9067a55640f04325a4760c741a684f9052e210c2da83f903910bc6aa28076858b0a6410d846884b310b410d82f084870adc10d82ec83931b6c2bf879082fb32e40558b4e82bf3d4c24c84a91eaa14247ab40d590b611cc02381c880fb243ca89817d1b421854a7d94f7292a01f40e581c70182033c06a83d70232015413080430462090c73f854708ca1784b0093130a2e057c317821f10b61dd43b88259058a08741928cbf18e632bc65c86f30a661cec910432587f602ac0f087ff11be19ca162c21d1856311c6228c430e7602ac22f8f9684b309645908b1f164e0b1458e4259822e09645a186c71691045e5988b55169a2d2c1fa86f30652045a12cc325081e0e9412c440f864a2ccc59e8b350a660fbca54425987d20a3c27e948110a1057ea7b817d0396071c02180cf046211942a396010a2e098403e8615262653ec48795131b42057c15e829905520adc21682b5074a1bcc29991b282bf53dc0be81cb038e010c067823108ca035402a86152626) (ReplayFast.packedGroup 6 0x14dc48044538412114a144c21d051111be1448469842a2bfa232cb4f042a2c02231c047044211ca230c46106ae0cf48ed4461a39e05ac8fb42218be6088222fd0f3067a439a229c21d1775113e2bb8575214511368af833d22d9112e1b8915a8877446419e9116886302c403b442fa33e0cf48d4442b892a114a213c495089d104624a844a881f1254241440b892a1202202c49526890fde24a847e806712f401943ed896200ca1ebc4af00650ebe2998032875b118c01943a388c200ca1ccc4b700650e562d08032871f16640194375894a00ca1b8c4a300650dae250803286af127c0194351893600ca19ec49900650cae25d8032864f12d401943258d7200ca0a1c53d0285048632c8120816b002405a4207a092081a18cc3fd06e10c1e1f68768838b066c0e2405f80c2017a00fc019003d0c06620850c80c7194c03142678b06099a17bc67909d10ae61fc82b8859b0d3419342c182fe0e5215fc5f521ca010c6ee42b58296157a0c5c0330a262054205416b895200ca058c531016104e62b68e15039902c6009831902d602c418c80a3273d02c62988319027205ac75b80a7042a088c00a818b0161090e12281fc82730c64298813904864e7a09cc531063204e40b54291aa660dc47e395d103310a265dc8209169909ce10e821504a31b6457f4249a682009a11dc593299108be2bb857520e5089e906908d0b22213210bd06d0af245d20a1d08b0af2480209ec5e92ac6155a095c64b09ad040630483d6810302040194097812e04e40fe84bf29860404095813d091609bc175942f016a03247db8fe7063a12ac91a824f02861bcc1c784911fe104f604b812b020204e475b85e1080a0f44213842306ea1cdc25f80b50f160a444698399049d04ae04b810102723adc05382150161040602d824303fd025e04b8289012e1da40958097199e08ea04bc101027a0bdc6678096827b1094108813d028104061808da12a8609bc17584ab097e0402109c0cf045d08460198149017607f425f85390a663e920f6c26d086107860e580148243048460e41c583aa075c9c041af839a1672066c1c50199068622684db006506762938032832f17542a3829f0051065603884ff0a36124a0c3c1952675051e26c842b006504ee32a803282574e6409d40e7818e0cea059c45f006502c605894c30272016c1d68363014a0d44073846d034201da058c2df017a04ac09c805b075a061c05980b082570b7c05e8351086e1da205fc2df07f2248c2368297064602b401380bf119a1ecc1ae88210f7e09d205ac0b508da09bc07cc423091502d616f80b506ba0c8c44d83dd07f217a40e484ab04e902d616f8323016a08dc1b540bf880202fc14b819c817f009c36d832f07f202b420088cd017e236c3c885b5295a1ecc137882304e902d620083070682051c1b9894527a21ad41ee8737063a09bc16f82970f6609d42f495cd07f21b6c37980f92491025e13790b7025501e693a8250806700cc03c832b016a32dc3d8807900660cac05a8cb70c1a025c1088694816b01e40cb803319e20c946574033806600540cb821680671a546d0821303da11240ff81972cca0ffc4ad81af28860fdc2f083e700664e6416685fb016a022c139841d0ea2180c0e6811903c21fdc92086f30f3d084e01381ed8d2a1edc0cb80331b42084c1fb81ed075e49ec46992411a821ecc12441ed817a07b2109c21329f61a52109c7b7017a07b40cb8033075e1ecc124927b11a64904a96822704de52b41e4963d0d29065e03c8197057e0caa0cbc2130f6e01e46578079058201e434a860f12ca333c65b8c03032e025a109c07904260ad41e38f01014a0afc6578cb7064b1b644ae82c188de310a15ac2b5057f002434a42b5842601e46578cb70d2a43c406080d90d8e310a109c5f500f2533c3068ceb0c5a1eb40f1850b002a3e9c1078bb680f31a541928259086e07fc03c8212816b1a5405a8ae1044632dc0048217843600ca05accd3016a32dc02d8213843a00ca05accd3016a2f2c02d8209006502d61248425016a0924a2183f7001200cc60a80a9065e084c9cc8c5484271b6c2f883fb039e105414b821707820b0439b8357067a046464183fd06e906361628b610152305a066c73f002900ce0198b4b056a0afc57e80cd00662d2c15a82bf15fa06345ad821316be103c536944307ee350447292451c6a0e8a207c03316960ad415f8afd031a2d6c2cd83a386922d62109c03316960ad415f8afd1c3a06345ad9319042629b42cd843b16b10afe0f98694831b1a540198b4b056a53ec1fb8da114da38740eb8609000e06345ac85f30a7e1c44412418d80662d2c15a8639019b13845994033886e00cc0c6869480672d6c21b8033019a2d7c109c2b504262d5a066c43700660ad434a860f24ca0fdc1f78603057e0e9459980cd16463d0c5ab42bf886e00cc15a86950c1e49941fb83310745084e3d8821316960fbc198945521b61a52109c60d057e2d6420788db017e109ca6890fd07fe084c359826e881f23e436c8b4b0d7652ec599406fa9c201ba1fbc3f71922104434a8425016a0fdc64884110d2a00245a08c9d0db214bc0558e1d03fa02ec7d2850b27324c647d68c370de6328a1fbc437044608745618b4103c610421f9c4751ba211ca1f6c30107d302f49be4291817a121419782908727))) (q (ReplayFast.packedGroup 6 0x3bc14c815b06f6532c472924100c60aa491d83e90309018e031842d01de0a6420a83a710b20b9405e813082b7036415b8063085a03bc14c8415084a110491d83e707fe0aa41948131057216e40e440d9856e03641bd84252476109415483f500c610b419f80ef053211041ff83290262384c18585b50391036615b8063085a03bc14c860701b2532c475880711d220bc1e181f3082a03241838321070e07e206cc16d055207cc077829902b602f406c813082b705b415482b70c0e07cc031842d01de0a64172815b07ea3a3c0e8841511ca239c47587c31072201c1c682f310b905b60b683d103e60adc031842d01de0a6420a84492996239c9208839030a02f4172815b071a095c1228e650eee0a2a0c2c3c707a204c424c818482db07cc9be81f301de0a6405e923b0262036415440ef80c610b4175842304de06240b688d311be200441b85dd05520cfc9cc84e706f6105c425829517560adc0d182e5074e056c077885c83470624031842d0bba0aa419f939909ce05b446f837b082e212c14a88d324822004175826f0846181c6a0879d0f360eac376874b062e39fc06080fb03f2022c1a1418987ea126413882a882db42bc15940e380260eaa031c0630196225206cc29706461b6c1bd841b01b1018e172842102da038c14c8d55295a0f2c03182651a320c4c07d81a30d7e22aa071c42102da48ec07182a882db02240658027017a1264098837b09ce1084137843f0836032414b80e305520d040c28829108a05b41de860503060eaa0c2c6db1042234c11a951d0f1905b620d87f081c702f4098829701960dec20d80890db60366273835311ca532c0d882b68197032c14c826f01b22774132923f1a3206240c282a30052009c3ba88aa8197566415b80130756180c74788e511061bcc194816d02620a5c41886db119a038c75740bf87ae0cf48fe40ad85be02fc13780a906f5023e16f832f06c602b436e8f79199e11b4211826f05be0cbc36d83f506c607f4ad6852f03de56c4a2a90c322f60a5411b86ed0d6e14e4065808f0525072619181c882b710b40ad837a815302a414b8323108d11361ba833d1e09112e22683d70895113e1e39414884f109c2bc85751f75109e7fc85771f7910465a780b31699103e79f83d71e55102e2058feb07ae3fda205c33d06e23fba202c04926f50ede7a583d71e9d0e5e1c58f9d067a3e421c5c37107ae3e321b2cf8f07ae3e8a1b0cc1101130c5405e801b063a0224197842309160c1a18ac01b040d08a602d81fe840f1da40928097014504ae229846481ff0dc419e91e281bb0d940a9401b81ba03fc18e9399125201f40ff801b27c605cca2188d71f4e197407a401b86620ca49cc80dd003603fc0e0820712520914a2180f70255081e198939901ba03fca218329045230aa0e0c329164104ae61a8c4d07f60eda07fcc1101bb4e6404480bd06620ca4146408986520cbc242402f8f6a3b342ba8ed2805b00bc77b802d038242f2016c02f1dee0224860802d002902260178ef701ba42fc1f68089218a131407f40dd811243140178ef70cf204ac1cc837500064304a1385091ec203747e1412b805e3bdc04490c5099603fa044c02f0d6e0a4a034c1bd002900be01781bf217900be01780890986430426790c50d2201a4213838b110d022603482f7005e19ec0ff4069a17a0bdc2b98089000600bc03490c10992145c1034069805e15d42bb90cd20ae04ac1cb8405214e2074034869f081504ae01780910256103a17bc02f09a2131c26690c5218242fc85e8491202e0bdc2ba8577025643347be905685ef00bc26890c5099a42fc26390c10d224cc401790bd11524b440df8426825715cc2bb84c120ad00be85e802f21820dc486290cf0eea433413f90a70706232401790c106e2431419e90bf219e1dd4866857505ee153440d92d1037e1142017c3611b9a01c401780030a0e432409585091f86020c85f83d7218a4af42b9827f217a429c18a82f500be206c96884110126066c34984510a9e154405990cb202e30e43b981c3126d1046021808b081f405c1f1c1b90029020e0238082825700bc29c8002810711d40188641032900be0b58327217e190c862402d86ea00b403f81ca805b0f8c85f805d08f601fc0cd80ff09964314348802d0256405c017844f010500b607f83e3217e132c862869100ba066c8658663118e22944548ddf26864b44015802f005a103c20890171ec2016c2a6810d285a02ec67a8152880b0df41cb840481ff03fc001449b8eea051a1f1c19b07c611ec03f845d09ae066c3b990cb0a9e38ac954841087c70f8c86644059192429a1c5d34308090196032838b2875113e3de87d487e310dc111821d002a078c09842cf867e0fc4167411f823e15dc25343c18c1217cc315853f2cbe15a43418771035e1a341e04227889e089a176c2ed041e09d21eec21b04650f0623a9263120e06ba124c49b177609245ec948916fe0f74a678b010152073c306960b175e12643db8449095609bc5d08415067e1b6c1e0424987ba126c5dd87b70492126c5dd83dd0f6e1494224831d04de0ce420e86f316fe0fe436d887a893f14dc24384d2893710dc1ee821d04462c040f18a8680f310a403c449987f60fe4098440b90d2102a24ac86f2809124e10e8b0089072bec0558bb88903011c1f9447facb6) (q (ReplayFast.packedGroup 6 0x4c188805d010203e412a4081817a0c7c667831a80c7004c21b8431002a08a403140138436012c0408069041e086c02580810012009c00981ff06ba08bc004859b10c6092444d83548103086c0258223040e02e420380a700ed004e009819b26fa0774058820f004e1ee404080b503fa023a040c19b041e009c05887b900ba02041ee827506c6588c46d87cf079a11b401380b125a61ee2040c2e506c501a6079805da8ba0024013843d06720b0c02e8229032602041d780688103025c114804908020754048865101ae48d409b81fd097e184c6898ed9013e175c1f2834b123d01a619c805d00120b0c13782eb009201a40fe84bf0a723ffc79c942f038622ba034c33900d207f425f8539212501a6137805d0452064c004833905860b7c18e804903ee01a408280a504da07f425f853902a246c413d8381227501a619c809704de38643f187e52482491474784090205017600483390586017416f4049809208a4034405d80ba09ba024c04900fe06f4119801480bb009c3d982c8809301a404086110ae6012403f8401001207540cd8e19011202f404b80d7004e14e425f81fd090e0174161843d246a072c09b861309c6030c9c487150b8a172404f8ce7123d030e3da809b1aee175c9e2405d80fe45bc072895100ba0fdc7ef8867262a593496881e522c210ac2a8902a8103012403f84010012020470c8089017a12fc0fe80c3075e093413782c301e20baca558fff276a3e92061d6252a4619e497681371d9d0206024802700fe002400a80812c4a548c33c80c325da3e24028873e818714fc296404985da005403f82290bea4cd4a46823306c2188c83294130092030c9888e1929c210040ea81cb0c26026cb2d8007034616042eb843d03150bb69a08537010108cea078228815b085c0758426811f08cc056808e85930ca4176820f0c0e1bcc418848c858709bc06480ac835319fc48e4079880601e426e87890351099e0f1812a82fb0efc0f1817d00fa33041df93990592099c662860305850b2616483bf03c62d3c00d807d1982510c64a8537197234cc1fd88d32482350466284330282023429790c310fe1adc22e81a085931b6465c42c3988e078c5a78cc507f63d0c65c4267877e43a421983bf0c1e075c87893e30a16140c3d687af04ce068a0c9c88501a905d690983d723b504f68bf816b22c9035618b818300de05d429f82c92cce20942f9819309fe001c9fd81db00520154483928680df0c5c10c8119281e022c0c180d500fa18440cd837d286e1a4c3b58e7f01a65014189876729d609dc13f82c30a52163c3db877f0a0e142429d8737004a054c984834d09ca0f4c36886d303fa0aac09e82f700de06b440792ef07620f5c8a4406fa29e01bc8af413d827a04ac190832d81660c8e144846e864303ac7f7413d87ae04f4095406fa5c636f2012c06f1252009218bc4310772108422083c925c90c4e13d86928617483c19e91f0860f0cac1f691e486070e641ab816b1e3d0a0e3db83fd0e8e0d044a5878305060dca179c50b0a12013211fc07d002907c61b180cb082506e68dd91a306a246b20d6c667047d038e2fa965b004b009470a81f1002a038c11a81b9035a0b2c24e906b067a41b2165d027067a4092012c02503e317d4305862b0f6e078a012c5f50c16075400a839503fe2414018844b00e250fcaad81f1079e09642c0802484b309640b583d722f109668ae832722bd030ea7080c281c701c495e8015287e080c049955b04fe07c401283c9078e3e242c4839a81970b2cacc80cb0596038c179865704b202e2179d4290597562c16582f100950b2e0048076819753ec0ff958b01960054111859b077d02e605c82ca81970024065821b2b160052103c207273d0b9e2ae8fb085ab0b9c33e82d485cb4e7c0d8923b05da108c4b292f0845f1ecc13a4217845e085a053c009014e4e240048fa727c6029c33242df80120ce405642bd8436088c5a642b98116059215bcf5f035a3e12073c0bf01ce0dc48e542b381b208240f441a7834e0052154c1bd07da0dd400a8e41232e0a640e542a3a33a0fb478d42998b0257d214bd19907da3c6214ac70b24160cf48f74293a2d20cf48bb428f878e507a138d173067a459212bc25706ea0fb48e942579e6a0cf47954237846e3c9c19e8f32846f0dd41f691ce846b452419e914a83e72e2c1048b2083df113c54a40658d3a01920e8c1d11e420dd48e341d187da0cf479641a38c4a1f720c4c33d2411061601682871df105b624d858a82b7056c1b8832b1e61056e79e837523f905560aa8f2507ae3cf20aac3ed06564782077c0ef1e620cf479240ef87da0dd48e540ed91321d22073c0bf23c100fe00195d3007e3c8206cc1310dba082a069c5c30b8a1f12063c76b25f9018e10e804b80960af40aa8769062a018c15480c7285210b41478851248a15ba063c04b018e036421640c7856e012c15e831501a5018e025815500c6031c09840638096018c21680d90ed1038e0aa94290ed1036630c80ec81a711e4071406386fa012c15e806307520e9417282a900ee1da421980d301ce235c18140638db6012c15e832d081a4de427a404b804e1ecc031831d01de0a6415b804b01b204c414b80130c320eacac986030f31036619c80628097018c18e80ef05320dec18386070095018e0d880d9056e) (ReplayFast.packedGroup 6 0xc0f8832282eb154c095416b87ae465a0b0c0f90f0103a60b0832701d105860b0835702d647220b0c18323a904f609e833d07ae411a09ed03f06e240ea064c371232d03161b891e4813748ac1eb91ea812b0ccc37f4003812200c401f82ef033a02541438285018a02cc001828f05c65254b0e809b05c20ffc095400381220bbc01f8031033a02541438285018a02cc0018573033602ec0bd84ad1b7903160628f8f05c60b12062d15d043e03ac7f64095812200c404a80c5007e02440ce86d923ad031604883d6812b0bbc01f80910062067409e8175068e47547fe961d01760eb4059809500fa0924062913904f6067a062c0c9018a02448ea833d23e60aac11681a9000636f4405925f0eb6096c12f81610d3a42442c4921483530244140819f81d609620bac517043e03a41a3413d812200c401f82ef028205d409e4183867a47ca09ec091033a00fc177961d027905d60ce84e30a3e087c09ec34707ae476438391d681d30dc41eb91c681bb15440954017840e084429f8141101a15ec02a8007002e019a069c01700a9028629f82d2809f0a5c0b583991e2900fe0a880a104ce00fc0d081c300fa07f40f8804f059a05042c6815105de15ec199812b075e0c8c05991d522ba1c3c07591d90a2e3fb2027c2ef02a202840a48267007e068407981c305ca1dc4027807d059a05042c6807101a623dc17581f10592066c96384670af633940958323033a02cc001817506ca466489689472101013e03e80a102a2099c01f81a1038607f416e8281059a15ec074403f829203cc0fe82eb03e202842e58151059a0bbc33a87750dc20b943d186cb02ee060c01f804f05ba03741218612807f03cc3ba82e502ee02840e182cd028205243d181510b920b24177803f278a054c33a86e10ca63f140fe819f2a760ccc764403f81e61dd417280a1038605240cd834d02a2099c2f095230cea1b843298fc50d6e07f415586d3075e067c01f8003052e0ecc11e8ec9101e0c749778723076a583c45b40a181e604f43bb821901e6054409e87710cfa02840e6952b03520bbc0cd81f12ae207f4a0b815102560aac1a6808f033e0ebc10f80030612222413d823d101e4bbc16083490166087423442c1a332477489683830761086609e867d014207340e3952b043205242e5804506ce184c0f882eb2ae207f447b82c105ba090e37d8434827b0284121837681430734a9581510352050407982cd05de15cc0f88e7b05f609fc33a8fc5050a1dd4370858b0ca613240cf8287043e0d0c050813c869304ac20880b305110d0e09585530a9e1c04821902f0002406a17dc1511cf607c40e6952b038e06a417782fb02561dfc29084610aa6153c81d903d06d640fa17dc1cd038e05440d484d30b121dfc04f82fa84cf014440f4221909214fc0e182208013099c0044025804a0022141c2830011038e07180088347068c00442b9857200221a0c3c100110cfe2408008866b5234004432188fe002218fc49500110c6e1f880088107020c00442218442002218bc46300110b4e1698008862b18cc004431389d60022188c4b300110bf63b08008857f0afc0044195832a0022080c10100110be698d800885ef0fcc00442efa75e0022033c0670011097612e800885db146c004420384060022175d0e900110b96294800885bf189c00442db8692002216cc4e100110b3e4b58008859b0e4400442c98a5600220b2c1650011078e0f1800885870bf4004428d8d2e002213ac6e3001109b65e3800884ab1524004424f88ae0022126c6e9001108e642f8008846711ac004422f88b6002201ac0350011084622a8008840f597c00441f7a81600220f8d341001107b6aea800883cb501400441dda5ea00220ded3f3001106c6a2980088357515c0044193a1fa00220c5c88d0011059e872800882a320940044149a66a00220a0c609001104ee3058008826f17cc00441358c1e0022082c5370011040e3d8800881f31edc00440f38c5e002206bc62b0011032e31480088187189400440bd8c46002205cc5f5001102d620e8419171613745d440a989f20022053c21b01b1028e27f9430813f19d433e877e8093012400a40978b12018a047c49f0011022636c8bb881030204ab58ef4810306dc0d5901280ef141c45040698b0243fa031c4d7027501260df804880bb1ff400440538d1e0022025d65b001101260de8eee807308ac33885652615009e013844d22b5009e22683ed1e0d004e7e5800d262d003e007800d0082014a004c013002a009c0d880390092009c05e80890096017403480270096122c211800901020d340fe84bf011e41c48a881ed03ea0e041c28fdf223e33b40834049804e02f40448081036207f425f8039009601740248f0d0472070c1664039804e02f425f81fd011202040e781dd0422052405d8f7904de093c4ae80910412242c37981f1059e0b62013c063004e0a349cc8206804f081c1778077012e0bac065861b00c602e40eb8081069a004c1a7802727c605cc04f86ed0aaa1ebc39681410072022c0b3409f80c602041a68013069e028c16d83150ae1025e17580cb11ae018c05c8013069e1974031801302820d3a040c0630026009c0408097069e081c09a87b8812f004c00a8081017a025a040c06300260be418880bd063e0204025833501520e4a040c06305f2)))) (q (q (ReplayFast.packedGroup 6 0x424e802f017a4f4c369801f0cea1ddc14381390dc2056436481150345007e0818001005e00dc24e80c3114e4f4c47b81fd00aa1dbc3dd877f003e209c73d405581f207f4092810303fe0ebc36981e7009201545c5821d15ed015610a81f28093161c0144037800200e401780c3017a03e4024849d068201bc0bb88a7006e07f4092952b033601b447b80070116036404f86e108b2093c07d92c700aa0a1c140809b019101561a081fd121239ec09580a50652013e19881f28093000424e834100da00e447b81fd01f2040caad809300ba01140248909009e39ec13f877f1efa55049cc9380809f0004036955b012601140fe810301f223dc01c805d009213ec00889150dce1dd47e283c7009a0e6c0c7404986663e0c0269380807300bc06180bd0002229c47b81fd0da6001c23d850900e204cc27f80371146220401c85210532075c1ed83d502b2063c13d839a807302f407c8201270100be1d78001005e01c447b8133007e50fc8198014805f000445380e8800306bc9ea800103423f140d793d50242013c16481a10276146401f802b837e0052000c0c3017a06bc9ea83af03fa03e408186d3000e01240ab810d027e05c4092802906460004060850900e6018c35b86750eea1ddc37082370d8600ac017831d0e4622d445b8801248a21744b2850f171500be06181af021a01cc2848237005654ec09284052652140c05e8007004e4a0c0f5806703fe03f407b802e805714240928323035e034419980fb00aa009c0158247025602cc07e80391e3d049e0ac83331ad100060fe81af27aa05c4092832311ee1b4c0b5852100f657d414c8573281e076c0ac81270886038416882a9066604ac73d933904fa02cc6fc8e751ce200046ea417191ee07f400a9381038a093414c816b88b224cc031413f835e040c47b93d327aa02f40618049021a001c0eb939905323e0c031804d0cea07fc37086c908b2068c07a854b027e059e1ca80148093072c024403986ea0cf47948ef91e2a1a6c01c40e981d23f1417c4145828204dc48241218606074208cc137029101fe03f80a7047e07a2044c223041e0222080c6d9064503fe1ca81fe81db06248f640db827606f2064c28700ef01dc19e919a814b09c42a982ca813703fc1b8833d08f6117c81f912f06b221aa03bc47b06a2032200bc0370122022c17b84730c96070c00b403780fa000a014c225042a08245aa400982d6469a001c003004a00240198091010a022c0a08037024a026c00380db0a0e123c27f8509114600a40ed829f0b024fec2ef80a5038e1dfc29d81190e6e01dc369811b0a4a04ac19185e7055a155a06dc003001200cc04d8037024a0aac04880250116066c09583230166465c8e480db038e047483f8153069a091487181ad1016203c92f92ef0ac60ed4895843904f6112a06dc0092392465c0488007000600cc29280d50116066c0e180d92076474406d80ed087208742258af904f60e0c89540ed95f6077c1fd887e81b7085410490ab167e438c1c182772255026e0018009006e049401280330122030c04d812b064602cc8e9409b8a0e142408d91e523de3fd4075870701be45a404d8d391f310096048808b004a088206cc1410c26160c04cc1db05d100de01981e303fa024401980d5017600dc0ed84e30df60cec494844b0a0e14242478515054e5314ad183d907960f8434280c327f61dfc0b89604806f050405d8091010a022c3098029038e07642a3811d025e13fc0d1812b064602cc7cc81fd0b5201fc04d4033816202440a0827501f2064c19c826f0f0209ec01b85090a0e16240fe80330566450480282f5244900ce05d81fd006616a409086f300fe401c0fa909c80ff082406c4033876e00cc17a87071edd01de0148153054e139201bc0911b420ce40fe82b301cd00ce1eb8f94804b024404281410a7e0b4c0e18055000e4f1c0ed86af032900261438091032600cc004807d004a0c8c059812b03ba1ddc1084009801200cc143819304fe000c04882b900ee019410880370256153c1388439069100de13f8287010a022c05c833501b61dd401485910386059c91b8099089d00260198287032609fc0018091006e0ae403b8065042210bc2a7800880cb1dcc3bb8100806f00cc35f86bd02fe0a1c0c980b1050a000c04880d5028215cc0cd80652c96434c722914b006e24a415082ab00fa36f421a880f25a211442a6854f0aa210bc076903080cb01f4012806500fe0f7c0ca811b865a04aa03fc1fd125202ec0988f7122a213c41444065855607f405d811a80670a1c13f8285000601fc0cd80330ee61ddc18f8101038614248d18065030a3f64812911722ce0d64030943880cb03ac7fa4033850e000c01991cf22ca14240758ff280670844001828700ca00cc8e985091fea03ac8b440338d7e1af40a082870da605640018091010a1dd405181a30a8a00dc365808b018605fc03f86b70a4a00cc4368873032601f40fe8125064613dc0529283032e07ac28481752075019635f86bd02fe09fc1428003012202140458573028a030c3ba817b2342465c8938e410e4e019414c9076828b0a1c0c986bf00061df40a282a50306554449491688307141c285915b01d63faa0bdc17f028215cc06187750146228c01481db0346151401b82a70a0e438c895800123a1000e03e815105de) (q (ReplayFast.packedGroup 6 0xb9c01e8749026e00bc12a403d821e0034096836f06da03841458095067610d401e82c705a9012601c805b0eea016c01c827f1c2a000402a800d0b220e7c0ff8229023e012408d8077050a1aac0818777020200a4113810706b61d44632821d165d016e01c80010276015402d81ff28ee00c4073800d03c6040202dc1c7000e010c02d808500d5016e02d8055001a00e4000810101cd01ae09d847301a611d202ad2b1026a4c7c1e380550172049498a4055a562087c0488039001a04d4692931f000201f40ff805506760a0429a4055807200040e392b100d604d4692931f2b1600340b1892900aa1454447821680ab0034494857300aa1dd495e821680ab0034145847d1a4e00641d0877e807300e44ee80f3020a04ec006807b03fe0cd40de8054807306ac03d808b012200340ff83350b8a04dc03f83a100aa562c9f181b50fe652c43a986a3050e00e203fc0f300f6021403f92ff0f0101fe0488137006201ec0ff8049023e01fc10b82870f0101fe19a800d026e046c21c838f02f900e609b8031007101ee00b81e508f61c6201cc76f27ba4f4c01c400d801a07c2028c1fd01760acc7d2400d820a0032019c3c92af100360198193050e0032019c13b006607fc114805100f607dc1c7818c80f70ce40c94051801a01ec28480330452064c028813b00fe0e5a03dc00d006608a40c98051012e01ec1d08160812f04ec006807f83ee00c203dc40b01be0e5a028c339017500360198229001a01ec02581050b92172c09b81a1028e12240e681cb021a01442fd8153033224441bf407b801a03e40b08783039a072c325852100c5003603d800d01f20bf412b400d83e2132c006407b80f613140f8407b8d4a00ccafa81ca806700cc0c980f9050e0bf418887a703fa01fc005403380f603e46d081f1012e1e0c47d8032812f005c23d8141026e14fc0ee83051092070c2b5407b8396073403d82fd02c2216c04b407b8396060403d8141026e14fc04c825280f71724054814880ef04dc025864680df07f405382fe80d3108491e40678406010c24e85852561017e19e80c480af04640184021841e086c128400b8016056c077800da78606ba005c00b001a11740aa400d8d4a02bc006802100ae344c14c8ef300bb072c0d3405780160084352800d08ba02bc00382a3053206ec0f0402180160fb400680c31e89003600683af1e7100361f6800b8042002c7518e6b0cf209aa005c00d004202bc03784ff00ee017402b848f05da002c40a80690532030c3bc4057815e017423e85090a0e38143c9801300ce017a005c0af00ba11f428484ff05da47a442d88151f56412c8839005244e425c08481b70456015c1af800a80ef01bc284800d01ca3fc2037c06f001a0e648eb406f801a0084057806f00f60bb440a807680df0034010806f00f7004c03b405fa20e40149129141244e412c02f9261061d01be2e3800d004202bc037807787324842037c8152786044a006c021015e3c9479e8d130cf211c423a8137001a3f2c43284ff02910086057832b1e4a344c1938f3900423d0402ec123027613fc9834021864e3ce468980af00ba041c28285211de611f477e84ff00d21e4c2ad81ff1dd20e54010406989fe1484176885b0199017639383271e72344c057847d1dfa01742a6816f1dd2019e09d84ff0ab5017623e8efd10b63ba42a9816e805f13fc017403985260a54903833d23d500de183840e805f068c06b401f82964cea00cc9290676112a004c0770011000e03d850900d10006000802f017a007c00c800303ae4ac428181a32562033c04581c7022208c2001c001114e00bc01c801f003207f409280c327a623dc07c8103006e00a4191800303fe1dbc02480b30256019c3bb8fc5050e04e402e856701164dbc10b812f0ea203ec07686f3009d019e1eb814280bb03e40fe8019024a00044538039003e0c8c00181ff11ee040c9e980370ede01241d6819b0eee0a1408f822727921aaa024c0490aea15dc8434049877641fa001c0f903fa00640928001114e00bc01c801f0646040c0148037018602f41d786d3000e1644b00947700061d2c3ba8771038e175409580430166179c0f5840300ce1a04a06805d009222ec20f80b480bb047445383af11ee07f4369805d01f61cf420586ed01d61c7a02ec3af0da63e0c39e824f25060c7402e4067ac0217642c8874b075e07f436980070dc21b2c22c824f013a4a0c180831d009201761b88722809322d445b924110e625543cd4037803e000401b877504fe0e7a01bc01901aa07fc0fe8125020603e447b8001005e02f401c8037003e071c1be819b0186229c1d793d30da602140f38f8300ba140c09388d50346152c2ae877f0e96019c140844b0092013a033c02900ce23a43e783af0092013c391838b06e20f5c00491cf0ac2438a033c6032a5a357c4c08b8a80bb11649b786e12a0a01561c7812a806f093cb0e84b909c63e0c2914019803e00e401780c3017a00040fe80f9002a00dc02e805503ce111c22c86e10cea4e0424b955b003205a202ec0f90b2204743ba938102d2125a02ac10303fa23dc9e98001005e00e400f8015006e030c07c81ff0ede4e0424b824f05ae02b201bd2b105e603fa00fc03703fe059c01b8001007200bc05e93d311ee040c00f817324ca1dbc04f86e108b2022c07a401f806e) (ReplayFast.packedGroup 6 0xebc06580d70362004419482bd064600540eb807d2b16017403181ff043a055c0b98b671686007405b857d04162cd435b8077048a0de41a280050a9613fc0d140098e961adc39b877e8007012c001803b001a00540ea81dd02a2010c0a2800109fe1404005804d001d000e09d800d007a012c00a828d01ae032c000800300120e74049806700da16443ba80e7001f00440444003827600f402580d70002003400a828d001600443af80890276032c0258007001a07549cc82f308ee08040018059001d00f6025803b801a00ea01cc38f03fd00de0828001015e002c083858100720cfc3ba80e6806b117404780b28067018c1098261107500ae7d382cf0a160baa013c5bb1301003e494833b004d00260078008804717c4106400d801a078a010c3f90391007e36c852f0e461adc3c080010016006409882c507ae227a00cc333118600f402040138412202410a86070a5e1b640118b2100260cbc09881e7167e03ac7f240138c0e14bc36c802316424a74376801307ea126459880790f2a2cfc2778fe511ca030406f887300ee062c27b81050821004e29786d90c0e4a74376802316421e5485788d32482357c277874b29c9004609d80f9037a0bf409d801901f209b4006801f029e053416c80f9002200349628012803f03e400f80190ebe0a1c224401f82c203e4023801f0056008410282f303e100ae1d08004804303e400c804700b604ec07c826d001a007c02a80710126011409d80f90e521e0c00c826d001a00cc18c81b3004200ac9539036803f03e402380368023003400a813b01f200443b5877d245a144400f813705be090429f822f0146141c0fe88ce803f007c07c80110ed60584143827f00d1007e09d800d01f209b4008804903f50046008813b01f209b491680ba802303e4916813b006a007c00c80f904da07fc0fe8053056e00440f440538b5200440ff40358276006421080f904da003410282db05b211140ff826904ba0ffc1c4806f0b36063200fc01f01f2041411c805300e60c5401a85c900d600341f58421046603e495e922d00fe3ed4394830d26fe1b3a039c0f9001a01cc0c888d52832007c19b88710d820994b028fb4803f003400f806a80ff0cdc13281ee80d700643af813b001a052c07c826d056a0a0c9934063805e072a030d3990645017602b8cbf03c6040c19187e12c7603ca02bc1e30646078c5a685f107f6562c649841900ba2394922878f0e6e1e4436a86d711d21f3c00d8135039e283c02b9399188a1bcc030825500ee149463987210e720abc14d86b7026e562c3ca807d009607fc19286030efe137c3f587f30a7615ac7b5856680c3078c5a685f107f6017447292450f1e1cdc3c8810b0dca04a202bc1e3169a17c41fd805d11ca49143c787370f22042c00d81ed01e604a4292805729221bcc0b28c4480bb562c3ca88610561015e47288e9248a1f3c3c787210e6e1adc3c1401182ba0042023c81502461e0a021c137000e2192020c24b012500ee0b381fe8027066c02080f30076004c008804700860e740d281b8808f015c0084041802201040238057834a057a023c013005e0052020c013007200540098039050e010c2c28011034a45640758fe88077004c02380db08e50066006801480270174008c019212a0414008909b003242546e38dc907ae0dc41959089211e020c77a40118032425400984d11c2a422419e908f0022005c95e4013803242540828ef51b8e37241f683752112423c40a8013026e24c200cc52501e50046008839d0086404c1f1907c80233bd41f6832b2112426c9e18081002900260088041057d00160ff8395000a0054114806301d603dc205821f072d001603181ff0012001401c8166800b0184031844b000a0a0422f400580c204f401d83590896015c02d81ff071e01ac19e85772106018c13d912f238a0df40c38229000a08f4155801905721eec095807b8a860b4a002c05b027a07fc1c78359000901ae8e4806b08be0d646b78005901e1fbc9778279000901ae140806280c3016c031844b027a0f5c1b880610502438a030c1ff071e46bc1ac90ab101e1fbc10e800480b706fc0044057801a00ac0044055829a50fa024c94b0842588413e80c6805b02440248525005a015c29282588093024401ec02d0072012402a9179007a0dc4023847522d61904099405580b6015401c804703a60c5c2ec808308e615042ea85c508fa04ec024802d00c2148c01781ab05163df43d083c480c300e423e804708e60c5c2a180fb05164f6c017405b80aa00e4023831708e61564016877e80ab00b422585070a120124016844b02661a2c70283a103fe23dc02d83d700a9016e8af91851fba461c88e914f23060e0c116806105ea098c40b8819116219ac36287350e9a1bd202ad15f22c645a4383800122c101260168039002e0cfc23d844a805b00e4006802d03fe005ca958e1508f60284024805509a2038c09580650149015600682ef22ba037481440498a4a0ebc07982cd0a5900b670a80910ae64af4016915b0aea459c3ba8292805b024419e8573257a00e41658235033609fc21d8285005a0d646b7880f25de0ec41c191770eea45d201ed15d22f2453424890288073070c017c09100aa00e4003804908f601c400b82291c0a04cc7e583a10c9a190409d839f02061dfc0e380431a56))) (q (ReplayFast.packedGroup 5 0x409b85e101720014003800980560bac058812b020a00e2003c0070a5e2d54ab78cc500521b641fd887f00360a74924845d01661adc37681050342062c0468213005d001e00a9381043600ac5aa400581720af402e80148007000409b85e10172000c10e821504460cc400a8005064609cc24983ef0a5e23e44b290c3263a234c46d8af70d6e1bb492088770f9e001c0ff82c3006a007c279874b004d001e47c88db0f9e234c92083310a5e0fbc98e86ed21861adc3018d4113022be43a5842904ca1dfc00f839b259e197a002c0010006088c00a8331043a178405c939900fa562c0ff83ef000a00345a1802108f20aec18d8b350e6e1b92002c21d0039000e0008003273200140038014800b02e415e821b0009001e00193990002015c03e958b03fe00b4002c0b90081000e00081370bc2172405c9381064604ac29786d912ca07cc0018afb000a046c0318157000e030c023838f03fe002479580f101ca0062004c063093a005c822847b00be154c032830a800f1b642978007001600c48eb4005817204dc0018afb064625940f9852f2702041400785c500c6001400481fe801f02e408b8050801304ec18981050642121c0bb80d1010e05b2002c41f0db214bc3ca85e10b9202e40024007883e1b64297879503fa00fc0ff8005802623b446f800909de588c18e80751661000e191852f270202ac1fd867310fe237408d87d1125e008a000c13b000600440d8804b01ae032c0008007075e00140078025007a4e04014810100c602bc01b8afb090600ea01bc1570bda004420f8607253a1bb40048809002607e40ff80c10e621d2c01b400991da237c45e8d5f0f160024391403d801e00140d8801100064e6401e8b5500832594590403d804a001402583af01561b6401dc3fb053a0f5c43f402d92ca19ccab28c34804b04ec00780050096035c00080cb0362004400180252732006c17881c0804b03dc07583af270200a408080630d8e013c197800b02ae127400c820907f62de443f81e708ba046c03d80250f7500662f6893f15f6107c30381f90476200c40386f10dde21cc92288eb09ee588c3c58d5f074602cc336400f866204ec0258223002a018c10a821d000a0ebc06b800103620044001800f005a4e641f78273215e4c74861800b11b61bb435b87cf0032007c2d48521017e21fa016c215043a00b44b28af6805b088c00a821d00fa562c0ff801d92ca2c7cab288f8801f04ec111801500c6085410e8225273201f4ac581790db217b437c8b2d1692002c27a8ccf074a00b424e8131167a0a040198403052100160088003000a00360308b25043a3112002c13b0096) (q (ReplayFast.packedGroup 1 0x171c05c8003000a08741118331002a00241f78b6700522dac86194552732562c35b86ed165a2d2486f8b3d00c600cc28f9561020a030c1b440058006) (ReplayFast.packedGroup 0 0x4409d8001026e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41018 : (runProg 6 (evenMask 217) (s41018,get4 s41018 0) p41018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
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
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h62 h64 h72 h80 h84 h92 h102 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s41018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,Z7148,(R u1 Z3 1)⟩,⟨(R Z772 u80 80),Z4495,Z7785,(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),Z5449,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z6420,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3718,Z7354,(R u8 Z159 8)⟩,⟨(R u84 Z1027 84),Z4926,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1788 u39 39),Z5612,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),Z6580,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4068,Z7543,(R u8 Z372 8)⟩,⟨Z1180,Z5066,Z1180,Z1180⟩,⟨(R u103 Z2006 103),Z5990,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2832 103),Z6809,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z547,Z4216,(R Z7666 u64 64),Z547⟩,⟨Z1368,Z5216,Z1368,Z1368⟩,⟨Z2230,(R Z6166 u64 64),Z2230,Z2230⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6984 u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z7224,(R u65 Z29 65)⟩,⟨(R u16 Z793 16),Z4534,Z7812,(R u16 Z793 16)⟩,⟨(R u93 Z1580 93),Z5493,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6462,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R Z7391 u64 64),(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),Z4966,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,Z5667,Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z6654,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z475,Z4103,Z7574,Z475⟩,⟨(R u8 Z1204 8),Z5104,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2028 103),(R Z6026 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6840,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z568,Z4326,(R Z7695 u92 92),Z568⟩,⟨(R Z1411 u92 92),Z5240,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u44 Z2251 44),Z6218,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3242,(R Z7008 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,Z7252,(R u65 Z62 65)⟩,⟨(R Z906 u20 20),(R Z4602 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5531,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2506 113),(R Z6494 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3847,Z7503,Z300⟩,⟨Z1119,Z4991,Z1119,Z1119⟩,⟨Z1847,Z5732,Z1847,Z1847⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6700 u64 64),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z501,Z4146,Z7618,Z501⟩,⟨(R u93 Z1281 93),Z5128,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z6070,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2976 124),Z6875,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u44 Z585 44),Z4375,(R (R Z7726 u64 64) u92 92),(R u44 Z585 44)⟩,⟨(R u29 Z1475 29),Z5267,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6280,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3320,Z7082,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R Z7319 u64 64),(R u1 Z100 1)⟩,⟨(R Z960 u20 20),Z4904,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1724,Z5576,Z1724,Z1724⟩,⟨(R u49 Z2523 49),Z6538,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3880,(R (R Z7521 u64 64) u92 92),(R u8 Z356 8)⟩,⟨Z1143,Z5020,Z1143,Z1143⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5846,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6752,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z524,Z4172,Z7647,Z524⟩,⟨Z1330,(R Z5158 u102 102),Z1330,Z1330⟩,⟨Z2180,Z6120,Z2180,Z2180⟩,⟨(R u124 Z3030 124),Z6947,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z696,(R Z4435 u102 102),Z7754,Z696⟩,⟨(R u93 Z1497 93),Z5420,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6380,Z2329,Z2329⟩,⟨Z3385,Z7114,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3467,Z7165,(R u1 Z11 1)⟩,⟨(R u16 (R u8 Z779 8) 16),Z4514,Z7792,(R u16 (R u8 Z779 8) 16)⟩,⟨(R Z1552 u126 126),Z5458,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2409 109),Z6434,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3726,(R Z7361 u64 64),(R u84 Z177 84)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4931,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u103 Z1798 103),Z5633,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2574,Z6592,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z408 1),Z4079,Z7553,(R u1 Z408 1)⟩,⟨Z1184,Z5088,Z1184,Z1184⟩,⟨(R u103 Z2010 103),Z5998,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 Z2843 56),Z6821,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z555,Z4227,Z7678,Z555⟩,⟨Z1375,Z5223,Z1375,Z1375⟩,⟨Z2235,Z6184,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6989 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z7230,(R u65 Z34 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4551,Z7835,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1590 93),Z5509,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6473,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z261 8),Z3797,(R Z7490 u92 92),(R u8 Z261 8)⟩,⟨Z1091,(R Z4970 u102 102),Z1091,Z1091⟩,⟨(R u44 Z1829 44),Z5688,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2612 113),Z6668,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z485,Z4120,(R (R Z7587 u64 64) u92 92),Z485⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5109,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u8 Z2043 8),Z6036,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2921 113),Z6846,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z573,Z4332,(R Z7702 u92 92),Z573⟩,⟨Z1419,Z5247,Z1419,Z1419⟩,⟨(R u44 Z2260 44),Z6228,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3258,(R Z7015 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,Z7266,(R u65 Z66 65)⟩,⟨(R u84 Z922 84),(R Z4620 u102 102),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5536,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2510 113),(R Z6502 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3856,Z7508,(R u8 Z308 8)⟩,⟨Z1125,Z4997,Z1125,Z1125⟩,⟨Z1854,Z5742,Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z6719,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z505,Z4151,(R Z7633 u92 92),Z505⟩,⟨(R u93 Z1293 93),Z5137,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z6084,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2997 u126 126),Z6889,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4387 u102 102),Z7735,(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1485 93),Z5272,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R Z6292 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,Z7086,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z7332 u92 92),(R u1 Z104 1)⟩,⟨(R u84 Z970 84),Z4909,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1736,Z5591,Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z6550,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3884,Z7527,(R u8 Z360 8)⟩,⟨Z1147,(R Z5028 u102 102),Z1147,Z1147⟩,⟨Z1934,Z5960,Z1934,Z1934⟩,⟨(R (R Z2785 u102 102) u126 126),Z6759,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z533,Z4195,(R Z7651 u64 64),Z533⟩,⟨Z1343,Z5172,Z1343,Z1343⟩,⟨(R Z2184 u108 108),Z6130,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3034 124),Z6954,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4450,Z7761,(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),Z5425,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6388,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3399,(R (R Z7127 u64 64) u92 92),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7176,(R u65 Z21 65)⟩,⟨(R u16 Z783 16),(R Z4518 u102 102),Z7803,(R u16 Z783 16)⟩,⟨(R u29 Z1556 29),Z5467,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6448 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3733,Z7371,(R u84 Z187 84)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4953,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u103 Z1809 103),Z5653,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),Z6608,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4086 u102 102),Z7559,(R u65 Z441 65)⟩,⟨Z1195,Z5092,Z1195,Z1195⟩,⟨(R u103 Z2019 103),Z6010,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2850 56),Z6826,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z560,Z4236,(R Z7684 u64 64),Z560⟩,⟨Z1400,Z5228,Z1400,Z1400⟩,⟨(R Z2239 u108 108),(R Z6192 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6995,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,(R Z7239 u92 92),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4568,Z7846,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z5516,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6480,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z281,Z3821,Z7495,Z281⟩,⟨Z1102,Z4978,Z1102,Z1102⟩,⟨(R u44 Z1833 44),Z5710,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z491,Z4130,(R Z7596 u64 64),Z491⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5116,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u56 Z2047 56),Z6052,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2934 113),Z6851,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4348,(R Z7707 u92 92),(R u16 Z577 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5252,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6248,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z3296 124),Z7029,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R Z7289 u64 64),(R u65 Z70 65)⟩,⟨Z926,Z4656,Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5545,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6516 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3868,(R Z7512 u92 92),(R u103 Z342 103)⟩,⟨Z1134,Z5005,Z1134,Z1134⟩,⟨Z1863,Z5774,Z1863,Z1863⟩,⟨Z2731,Z6726,Z2731,Z2731⟩⟩,⟨⟨Z509,(R Z4156 u102 102),(R Z7638 u92 92),Z509⟩,⟨Z1310,Z5142,Z1310,Z1310⟩,⟨(R u44 Z2151 44),Z6092,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,Z6896,Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4404,Z7739,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5280 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R Z6358 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3337,Z7092,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,Z7338,(R u65 Z118 65)⟩,⟨Z980,Z4914,Z980,Z980⟩,⟨(R Z1759 u102 102),Z5598,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2531 49),Z6558,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4051,Z7531,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1158,Z5046,Z1158,Z1158⟩,⟨Z1943,Z5974,Z1943,Z1943⟩,⟨(R u56 Z2792 56),Z6770,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z537,Z4202,Z7656,Z537⟩,⟨(R Z1354 u92 92),Z5186,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2188 u108 108),Z6140,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3079 124),(R Z6971 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z722,Z4470,(R Z7767 u64 64),Z722⟩,⟨(R u29 Z1505 29),(R Z5434 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6400 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3422,Z7132,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R Z7204 u92 92),(R u65 Z25 65)⟩,⟨(R u16 Z787 16),Z4527,Z7808,(R u16 Z787 16)⟩,⟨(R u29 Z1566 29),(R Z5475 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6454,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z7386,(R u65 Z221 65)⟩,⟨(R u29 Z1050 29),Z4959,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1820 44),Z5658,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2588 49),Z6616,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z4095,Z7569,Z459⟩,⟨Z1199,Z5097,Z1199,Z1199⟩,⟨(R u103 Z2024 103),Z6018,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 Z2859 56),(R Z6831 u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z564,Z4314,(R Z7689 u92 92),Z564⟩,⟨(R Z1407 u92 92),Z5235,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 Z2244 44),Z6204,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7000 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R (R Z7247 u64 64) u92 92),(R u1 Z42 1)⟩,⟨Z900,Z4588,Z900,Z900⟩,⟨(R u16 Z1623 16),(R Z5523 u102 102),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2494 49),Z6486,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3829,Z7499,(R (R Z296 u72 72) u102 102)⟩,⟨Z1114,(R Z4982 u102 102),Z1114,Z1114⟩,⟨Z1837,(R Z5718 u102 102),Z1837,Z1837⟩,⟨(R u56 Z2634 56),(R Z6685 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z497,Z4138,Z7606,Z497⟩,⟨(R u84 Z1238 84),Z5121,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6062,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u62 Z2953 62),Z6858,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u44 Z581 44),Z4366,(R Z7719 u92 92),(R u44 Z581 44)⟩,⟨(R u29 Z1470 29),(R Z5259 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),Z6264,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7054,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R Z7309 u92 92),(R u1 Z90 1)⟩,⟨Z954,Z4691,Z954,Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5554 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6530 u64 64) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3876,(R Z7517 u92 92),(R u103 Z346 103)⟩,⟨Z1138,(R Z5012 u102 102),Z1138,Z1138⟩,⟨(R Z1869 u108 108),(R Z5801 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6743,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z516,Z4167,(R (R Z7642 u64 64) u92 92),Z516⟩,⟨Z1321,Z5150,Z1321,Z1321⟩,⟨Z2170,Z6104,Z2170,Z2170⟩,⟨(R Z3024 u60 60),Z6912,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4430,Z7744,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5297,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6366,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3355,Z7108,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,(R Z7344 u92 92),(R u65 Z128 65)⟩,⟨(R u84 Z1019 84),Z4922,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1763 u102 102),Z5603,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2551 113),(R Z6568 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4056,(R Z7538 u64 64),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1170,Z5061,Z1170,Z1170⟩,⟨Z1948,Z5982,Z1948,Z1948⟩,⟨Z2828,Z6796,Z2828,Z2828⟩⟩,⟨⟨Z543,Z4211,Z7661,Z543⟩,⟨Z1358,Z5211,Z1358,Z1358⟩,⟨(R u44 Z2199 44),Z6154,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6977,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z750,Z4476,Z7774,Z750⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5442,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6410,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3452,Z7143,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R Z7151 u64 64),(R u1 Z4 1)⟩,⟨(R Z773 u80 80),Z4496,(R Z7786 u64 64),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),Z5454,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z6428,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3719,Z7356,(R Z165 u20 20)⟩,⟨(R u84 Z1028 84),Z4927,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1789,Z5616,Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6582,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4070,Z7544,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1181,Z5067,Z1181,Z1181⟩,⟨(R u103 Z2007 103),Z5992,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2833 103),(R Z6817 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z548,(R Z4218 u102 102),Z7673,Z548⟩,⟨Z1369,Z5217,Z1369,Z1369⟩,⟨Z2231,(R Z6168 u64 64),Z2231,Z2231⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6986 u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,(R Z7227 u92 92),(R u65 Z30 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4535,(R Z7816 u64 64),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1581 93),Z5494,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2469,Z6464,Z2469,Z2469⟩⟩,⟨⟨Z244,Z3774,Z7395,Z244⟩,⟨(R u93 Z1082 93),Z4967,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1826 44),Z5671,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2603 113),Z6656,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z478,Z4104,Z7576,Z478⟩,⟨(R u56 Z1205 56),Z5105,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2029 103),(R Z6028 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6842,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u44 Z569 44),Z4327,(R (R Z7696 u64 64) u92 92),(R u44 Z569 44)⟩,⟨Z1412,Z5241,Z1412,Z1412⟩,⟨(R u44 Z2253 44),Z6220,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3245,Z7010,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3586,Z7255,(R u65 Z63 65)⟩,⟨(R Z907 u20 20),(R Z4603 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1654 u92 92),Z5532,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2507 113),(R Z6496 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3850,Z7504,(R u8 Z302 8)⟩,⟨Z1121,Z4992,Z1121,Z1121⟩,⟨Z1848,Z5733,Z1848,Z1848⟩,⟨Z2681,Z6704,Z2681,Z2681⟩⟩,⟨⟨Z502,Z4147,Z7625,Z502⟩,⟨(R u93 Z1286 93),(R Z5129 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6078,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2986 124),Z6876,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z593,Z4378,(R (R Z7729 u64 64) u92 92),Z593⟩,⟨(R u29 Z1477 29),(R Z5268 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6284,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3323,Z7083,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,Z7320,(R u1 Z101 1)⟩,⟨Z962,Z4906,Z962,Z962⟩,⟨Z1725,Z5580,Z1725,Z1725⟩,⟨(R u49 Z2524 49),Z6540,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3881,Z7522,(R u8 Z357 8)⟩,⟨Z1144,(R Z5022 u102 102),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5856,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6753 u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z525,Z4186,Z7648,Z525⟩,⟨Z1332,(R Z5159 u102 102),Z1332,Z1332⟩,⟨Z2181,Z6122,Z2181,Z2181⟩,⟨(R u124 Z3031 124),(R Z6948 u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z714,Z4442,Z7757,Z714⟩,⟨(R u93 Z1498 93),Z5421,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z6382,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3392,Z7115,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R Z7166 u64 64),(R u1 Z18 1)⟩,⟨(R u16 Z780 16),Z4515,(R Z7793 u64 64),(R u16 Z780 16)⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6436,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3729,Z7364,(R u84 Z181 84)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4932,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1799,Z5637,Z1799,Z1799⟩,⟨Z2575,Z6596,Z2575,Z2575⟩⟩,⟨⟨Z429,Z4080,Z7554,Z429⟩,⟨Z1186,Z5089,Z1186,Z1186⟩,⟨(R u103 Z2013 103),Z6000,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 Z2844 56),Z6823,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z556,Z4231,Z7679,Z556⟩,⟨Z1380,Z5224,Z1380,Z1380⟩,⟨(R Z2236 u108 108),Z6185,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z6991 u64 64) u92 92),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3538,Z7233,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4555 u102 102),(R Z7836 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5510,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6474,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z262 8),Z3799,Z7491,(R u8 Z262 8)⟩,⟨Z1095,Z4972,Z1095,Z1095⟩,⟨Z1830,Z5697,Z1830,Z1830⟩,⟨(R u113 Z2613 113),(R Z6672 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z486,Z4122,Z7588,Z486⟩,⟨(R u8 Z1215 8),Z5110,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u56 Z2044 56),Z6046,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2927 113),(R Z6847 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4334 u102 102),(R Z7703 u92 92),(R u44 Z574 44)⟩,⟨Z1425,Z5248,Z1425,Z1425⟩,⟨(R u44 Z2264 44),(R Z6232 u64 64),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3260,Z7022,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,Z7278,(R u65 Z67 65)⟩,⟨(R u84 Z923 84),Z4651,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5537,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2511 113),(R Z6504 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3857,Z7509,(R Z326 u39 39)⟩,⟨Z1127,Z5001,Z1127,Z1127⟩,⟨Z1856,Z5746,Z1856,Z1856⟩,⟨(R u113 Z2714 113),(R Z6720 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z506,Z4152,(R Z7634 u92 92),Z506⟩,⟨Z1304,Z5138,Z1304,Z1304⟩,⟨Z2133,Z6086,Z2133,Z2133⟩,⟨Z2999,Z6891,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z4388 u102 102),Z7736,(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1486 93),Z5276,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6352,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3331,Z7087,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,Z7333,(R u65 Z115 65)⟩,⟨(R u84 Z971 84),Z4910,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1737,Z5592,Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6552,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3885,Z7528,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1148,Z5037,Z1148,Z1148⟩,⟨Z1936,Z5962,Z1936,Z1936⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z6763 u64 64),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z534,Z4196,Z7652,Z534⟩,⟨Z1350,Z5177,Z1350,Z1350⟩,⟨(R Z2185 u108 108),Z6132,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3035 124),(R Z6958 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4451,(R Z7762 u64 64),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),Z5426,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),Z6392,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3401,Z7128,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R Z7187 u64 64),(R u65 Z22 65)⟩,⟨(R u16 Z784 16),(R Z4519 u102 102),Z7805,(R u16 Z784 16)⟩,⟨(R u29 Z1557 29),Z5468,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R Z6449 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3735,Z7372,(R Z189 u72 72)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4955,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1815,(R Z5654 u102 102),Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z6610,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4087 u102 102),(R Z7560 u64 64),(R u65 Z446 65)⟩,⟨Z1196,(R Z5093 u102 102),Z1196,Z1196⟩,⟨(R u103 Z2020 103),Z6012,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u56 Z2852 56),(R Z6828 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z561,Z4250,(R Z7686 u64 64),Z561⟩,⟨Z1402,Z5229,Z1402,Z1402⟩,⟨(R Z2240 u108 108),Z6196,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6996,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R Z7240 u92 92),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4571,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z5520,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6481,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z290,Z3823,Z7496,Z290⟩,⟨Z1107,Z4979,Z1107,Z1107⟩,⟨Z1834,Z5711,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6678,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z492,Z4132,Z7597,Z492⟩,⟨(R u84 Z1228 84),Z5117,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u56 (R u8 Z2049 8) 56),Z6054,(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R u113 Z2939 113),Z6853,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4350,(R Z7708 u92 92),(R u44 (R u16 Z578 16) 44)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5253,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6252 u92 92),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z3297 124),(R Z7030 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R Z7291 u64 64),(R u65 Z71 65)⟩,⟨Z927,Z4671,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5546,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6520 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z343,Z3873,(R Z7513 u92 92),Z343⟩,⟨Z1135,Z5006,Z1135,Z1135⟩,⟨(R Z1865 u108 108),Z5778,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,Z6729,Z2734,Z2734⟩⟩,⟨⟨Z510,Z4162,(R Z7639 u92 92),Z510⟩,⟨Z1311,Z5143,Z1311,Z1311⟩,⟨(R u44 Z2152 44),Z6096,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3021 u60 60),Z6907,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4422,(R Z7740 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5284 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),(R Z6360 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,Z7093,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,Z7341,(R u65 Z125 65)⟩,⟨Z988,Z4915,Z988,Z988⟩,⟨(R Z1760 u102 102),(R Z5599 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2532 49),Z6560,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z365 8),Z4052,Z7533,(R u8 Z365 8)⟩,⟨Z1160,Z5050,Z1160,Z1160⟩,⟨Z1945,Z5976,Z1945,Z1945⟩,⟨(R u56 Z2796 56),Z6774,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z539,Z4203,Z7657,Z539⟩,⟨(R Z1355 u92 92),Z5208,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨(R u124 Z3080 124),Z6973,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z724,Z4471,Z7770,Z724⟩,⟨(R u29 Z1506 29),Z5436,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6402,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3427,Z7134,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,Z7205,(R u65 Z26 65)⟩,⟨(R u16 (R u8 Z788 8) 16),Z4528,Z7809,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1567 29),(R Z5476 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z6456,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R Z7387 u64 64),(R u65 Z226 65)⟩,⟨(R u29 Z1056 29),Z4960,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1821,Z5662,Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z6620,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z469,Z4096,Z7570,Z469⟩,⟨Z1200,Z5101,Z1200,Z1200⟩,⟨(R u103 Z2025 103),Z6020,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6834 u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z565,Z4316,(R Z7691 u92 92),Z565⟩,⟨(R Z1408 u92 92),Z5236,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 Z2246 44),Z6212,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7001,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,Z7248,(R u1 Z43 1)⟩,⟨Z901,(R Z4594 u102 102),Z901,Z901⟩,⟨(R Z1628 u64 64),Z5525,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2496 49),Z6488,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3830,(R Z7500 u64 64),(R (R Z297 u72 72) u102 102)⟩,⟨Z1116,Z4984,Z1116,Z1116⟩,⟨(R u44 Z1838 44),(R Z5719 u102 102),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6688 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z498,Z4142,Z7607,Z498⟩,⟨(R (R Z1251 u72 72) u120 120),Z5122,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2083,Z6064,Z2083,Z2083⟩,⟨(R u62 Z2965 62),(R Z6862 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u16 Z582 16),Z4368,(R (R Z7722 u64 64) u92 92),(R u16 Z582 16)⟩,⟨(R u29 Z1471 29),Z5261,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),Z6272,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3317,Z7059,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7311,(R u1 Z91 1)⟩,⟨(R Z957 u20 20),Z4706,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5567,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3877,(R Z7518 u92 92),(R Z347 u72 72)⟩,⟨Z1139,Z5014,Z1139,Z1139⟩,⟨(R Z1870 u108 108),(R Z5802 u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6745,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z518,Z4168,Z7643,Z518⟩,⟨Z1322,Z5151,Z1322,Z1322⟩,⟨Z2171,Z6108,Z2171,Z2171⟩,⟨(R u124 Z3026 124),(R Z6916 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4431,Z7745,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5298,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6368,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,Z7110,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3679,(R Z7351 u92 92),(R u65 Z129 65)⟩,⟨(R u84 Z1021 84),Z4923,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1765,Z5607,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6570,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z369 8),Z4062,Z7540,(R u8 Z369 8)⟩,⟨Z1172,Z5062,Z1172,Z1172⟩,⟨Z1949,Z5984,Z1949,Z1949⟩,⟨(R u103 Z2829 103),Z6798,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z544,Z4212,Z7662,Z544⟩,⟨(R Z1359 u92 92),Z5212,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2209,Z6156,Z2209,Z2209⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6978,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z767,(R Z4478 u102 102),(R Z7775 u64 64),Z767⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5443,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2382,Z6412,Z2382,Z2382⟩,⟨Z3455,(R Z7144 u64 64),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,Z7158,(R u1 Z5 1)⟩,⟨(R Z774 u80 80),Z4510,Z7789,(R Z774 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5455 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z6430,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3722,Z7357,(R u84 Z175 84)⟩,⟨(R u84 Z1031 84),(R Z4928 u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1791 u39 39),(R Z5620 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2557 113),Z6584,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z376 8),Z4075,(R Z7545 u64 64),(R u8 Z376 8)⟩,⟨Z1182,Z5068,Z1182,Z1182⟩,⟨(R u103 Z2008 103),Z5994,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2835 u120 120),Z6819,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z550,(R Z4219 u102 102),Z7674,Z550⟩,⟨Z1370,Z5221,Z1370,Z1370⟩,⟨Z2232,Z6172,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6987 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7228,(R u65 Z31 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4536,Z7833,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1582 93),Z5498,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2475,Z6470,Z2475,Z2475⟩⟩,⟨⟨Z247,Z3793,(R Z7396 u64 64),Z247⟩,⟨(R u93 Z1083 93),Z4968,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1827 44),(R Z5675 u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2604 113),Z6660,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z482,Z4118,(R Z7577 u64 64),Z482⟩,⟨(R u8 Z1209 8),(R Z5106 u102 102),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨Z2893,Z6843,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z571 16),Z4328,(R Z7697 u92 92),(R u16 Z571 16)⟩,⟨Z1414,Z5242,Z1414,Z1414⟩,⟨(R u44 Z2255 44),Z6222,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3246,Z7011,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R Z7256 u64 64),(R u65 Z64 65)⟩,⟨(R u84 Z920 84),(R Z4604 u102 102),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5533 u102 102),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2508 113),(R Z6498 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3854,Z7506,(R u8 Z305 8)⟩,⟨Z1122,(R Z4993 u102 102),Z1122,Z1122⟩,⟨Z1850,Z5737,Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R Z6708 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z503,Z4148,(R Z7626 u64 64),Z503⟩,⟨(R u93 Z1287 93),Z5132,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6080,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),(R Z6877 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4379,(R (R Z7731 u64 64) u92 92),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5270,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),Z6288,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3324,(R Z7084 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,Z7323,(R u1 Z102 1)⟩,⟨(R u84 Z967 84),Z4907,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1733,Z5587,Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z6546,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3882,Z7523,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1145,(R Z5023 u102 102),Z1145,Z1145⟩,⟨(R u109 Z1917 109),Z5954,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6755,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z530,Z4187,Z7649,Z530⟩,⟨Z1341,(R Z5160 u102 102),Z1341,Z1341⟩,⟨Z2182,Z6124,Z2182,Z2182⟩,⟨(R u124 Z3032 124),Z6950,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z715,Z4444,(R Z7758 u64 64),Z715⟩,⟨(R u93 Z1499 93),(R Z5422 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6384,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3393,(R Z7117 u64 64),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R Z7169 u64 64),(R u65 Z19 65)⟩,⟨(R u16 Z781 16),Z4516,Z7794,(R u16 Z781 16)⟩,⟨(R u29 Z1554 29),Z5463,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),Z6440,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z182,Z3730,Z7367,Z182⟩,⟨(R u84 Z1038 84),Z4936,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1800,Z5638,Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R Z6600 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4083,Z7555,(R u65 Z434 65)⟩,⟨Z1190,Z5090,Z1190,Z1190⟩,⟨(R u103 Z2015 103),Z6006,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2846 56),Z6824,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z557,Z4234,Z7680,Z557⟩,⟨Z1381,Z5225,Z1381,Z1381⟩,⟨(R Z2237 u108 108),Z6186,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6992,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3539,Z7235,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4556 u102 102),Z7844,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),(R Z5512 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2485 u80 80),Z6476,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u8 Z263 8),Z3800,Z7492,(R u8 Z263 8)⟩,⟨Z1098,Z4973,Z1098,Z1098⟩,⟨Z1831,Z5701,Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6673,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z488,Z4123,Z7589,Z488⟩,⟨(R u56 Z1216 56),Z5114,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u8 Z2045 8),Z6048,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2928 113),Z6848,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u44 Z575 44),(R Z4336 u102 102),(R (R Z7704 u64 64) u92 92),(R u44 Z575 44)⟩,⟨(R Z1434 u20 20),(R Z5249 u102 102),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6240,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3261,Z7027,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7285,(R u65 Z68 65)⟩,⟨(R u84 Z924 84),Z4652,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5541,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6512 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z340,Z3861,Z7510,Z340⟩,⟨Z1132,Z5002,Z1132,Z1132⟩,⟨Z1857,(R Z5756 u102 102),Z1857,Z1857⟩,⟨(R u113 Z2719 113),Z6722,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z507,(R Z4154 u102 102),(R Z7635 u92 92),Z507⟩,⟨Z1307,(R Z5139 u102 102),Z1307,Z1307⟩,⟨Z2136,Z6088,Z2136,Z2136⟩,⟨Z3011,Z6893,Z3011,Z3011⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4401,Z7737,(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1487 93),(R Z5278 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6354,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,Z7089,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,Z7334,(R u65 Z116 65)⟩,⟨(R u84 Z972 84),Z4911,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1753,Z5593,Z1753,Z1753⟩,⟨(R u49 Z2529 49),Z6554,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3886,Z7529,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1154,Z5041,Z1154,Z1154⟩,⟨Z1937,Z5966,Z1937,Z1937⟩,⟨Z2787,Z6766,Z2787,Z2787⟩⟩,⟨⟨Z535,Z4198,Z7654,Z535⟩,⟨Z1352,Z5178,Z1352,Z1352⟩,⟨(R Z2186 u108 108),Z6136,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3044,Z6963,Z3044,Z3044⟩⟩,⟨⟨(R Z720 u80 80),Z4452,Z7764,(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),Z5432,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6396,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3413,Z7129,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7202,(R u65 Z23 65)⟩,⟨(R u16 (R u8 Z785 8) 16),(R Z4520 u102 102),Z7806,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1564 29),Z5472,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R Z6450 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z194,Z3738,(R Z7376 u64 64),Z194⟩,⟨Z1042,Z4956,Z1042,Z1042⟩,⟨Z1818,Z5656,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z6612,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4088 u102 102),(R Z7567 u92 92),(R u65 Z447 65)⟩,⟨Z1197,Z5095,Z1197,Z1197⟩,⟨(R u103 Z2021 103),Z6014,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2853 56),(R Z6829 u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z562,Z4251,(R Z7687 u64 64),Z562⟩,⟨Z1403,Z5230,Z1403,Z1403⟩,⟨Z2241,Z6200,Z2241,Z2241⟩,⟨Z3211,Z6997,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3570,(R Z7242 u92 92),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,Z5521,Z1604,Z1604⟩,⟨(R u49 Z2492 49),Z6482,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3826,Z7497,(R Z294 u72 72)⟩,⟨Z1108,Z4980,Z1108,Z1108⟩,⟨(R u44 Z1835 44),Z5712,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2626,Z6680,Z2626,Z2626⟩⟩,⟨⟨Z495,Z4134,Z7599,Z495⟩,⟨Z1229,(R Z5118 u102 102),Z1229,Z1229⟩,⟨(R u56 (R u8 Z2050 8) 56),Z6056,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨Z2942,(R Z6855 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z579,Z4351,(R (R Z7711 u64 64) u92 92),Z579⟩,⟨(R (R Z1439 u20 20) u60 60),Z5257,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2297 45),Z6256,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3300,Z7039,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z7307,Z88⟩,⟨Z934,Z4675,Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5550,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6524 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3874,(R Z7514 u92 92),(R u103 Z344 103)⟩,⟨Z1136,Z5007,Z1136,Z1136⟩,⟨(R Z1866 u108 108),Z5782,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6730 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z511,Z4163,(R Z7640 u92 92),Z511⟩,⟨Z1316,Z5147,Z1316,Z1316⟩,⟨Z2156,(R Z6098 u64 64),Z2156,Z2156⟩,⟨(R Z3022 u60 60),Z6908,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4426,Z7742,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),Z5292,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6362,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,(R Z7094 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3674,(R Z7342 u64 64),(R u65 Z126 65)⟩,⟨(R u84 Z1016 84),Z4916,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1761 u102 102),Z5601,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2549 113),Z6562,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4054,Z7534,(R u8 Z366 8)⟩,⟨Z1167,Z5058,Z1167,Z1167⟩,⟨Z1946,Z5978,Z1946,Z1946⟩,⟨(R Z2813 u39 39),(R Z6778 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z541,Z4206,Z7658,Z541⟩,⟨(R Z1356 u92 92),Z5209,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2197 44),Z6150,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3083 124),Z6974,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4474,Z7771,(R u16 Z729 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5437,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2359 109),Z6404,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3430,(R Z7136 u64 64),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,Z7207,(R u65 Z27 65)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4531,Z7810,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1568 29),(R Z5480 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z6458,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z227 65),Z3767,Z7388,(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z4961,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,(R Z5663 u102 102),Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6624,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z471,Z4099,Z7572,Z471⟩,⟨Z1201,Z5102,Z1201,Z1201⟩,⟨(R u103 Z2026 103),Z6022,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z6838 u64 64) u92 92),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u16 Z566 16),Z4318,(R Z7692 u92 92),(R u16 Z566 16)⟩,⟨(R Z1409 u92 92),Z5237,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u44 Z2247 44),Z6214,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7003,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,Z7249,(R u1 Z44 1)⟩,⟨(R Z904 u20 20),(R Z4595 u102 102),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1641,Z5526,Z1641,Z1641⟩,⟨(R u49 Z2499 49),(R Z6489 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3832,(R Z7501 u92 92),(R Z298 u102 102)⟩,⟨Z1117,Z4986,Z1117,Z1117⟩,⟨Z1841,(R Z5720 u102 102),Z1841,Z1841⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6692,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z499,Z4143,Z7608,Z499⟩,⟨Z1254,Z5126,Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z6066,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),Z6869,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4370,(R Z7723 u92 92),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u29 Z1473 29),Z5262,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2305 45),Z6274,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3318,Z7066,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,Z7312,(R u1 Z92 1)⟩,⟨(R Z958 u20 20),Z4707,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1712,Z5571,Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6534,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3878,(R Z7519 u92 92),(R u8 Z354 8)⟩,⟨Z1140,Z5015,Z1140,Z1140⟩,⟨Z1871,(R Z5806 u102 102),Z1871,Z1871⟩,⟨(R u56 Z2750 56),(R Z6747 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z519,Z4170,Z7644,Z519⟩,⟨Z1323,Z5152,Z1323,Z1323⟩,⟨Z2172,Z6116,Z2172,Z2172⟩,⟨(R u124 Z3028 124),Z6924,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z671,Z4432,Z7746,Z671⟩,⟨(R u93 Z1495 93),Z5302,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6370,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,Z7112,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R (R Z7352 u64 64) u92 92),(R u65 Z130 65)⟩,⟨(R u84 Z1022 84),Z4924,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1786 u39 39),Z5610,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2553 113),Z6572,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4064,Z7541,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1175,Z5063,Z1175,Z1175⟩,⟨Z1950,(R Z5986 u92 92),Z1950,Z1950⟩,⟨(R u103 Z2830 103),Z6801,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z545,Z4214,Z7663,Z545⟩,⟨Z1360,(R Z5213 u102 102),Z1360,Z1360⟩,⟨Z2215,Z6160,Z2215,Z2215⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6979,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z768,(R Z4479 u102 102),Z7782,Z768⟩,⟨(R u93 Z1527 93),Z5444,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6416,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3456,Z7146,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,Z7163,(R u1 Z9 1)⟩,⟨Z776,Z4513,(R Z7790 u64 64),Z776⟩,⟨(R u93 Z1534 93),Z5457,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2398 45),Z6432,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z176,Z3725,Z7360,Z176⟩,⟨(R u84 Z1034 84),Z4930,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u103 Z1796 103),(R Z5624 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2558 113),Z6588,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z406,Z4078,Z7552,Z406⟩,⟨Z1183,Z5072,Z1183,Z1183⟩,⟨(R u103 Z2009 103),Z5996,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 Z2841 56),Z6820,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z551,(R Z4220 u102 102),Z7676,Z551⟩,⟨Z1374,Z5222,Z1374,Z1374⟩,⟨Z2233,Z6180,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6988 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z7229,(R u65 Z32 65)⟩,⟨(R u16 Z796 16),Z4550,Z7834,(R u16 Z796 16)⟩,⟨(R u93 Z1583 93),Z5502,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2482 u108 108),Z6472,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u8 Z250 8),Z3794,Z7489,(R u8 Z250 8)⟩,⟨(R u93 Z1088 93),Z4969,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,(R Z5679 u102 102),Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6664,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z483,Z4119,(R Z7578 u92 92),Z483⟩,⟨(R u56 Z1210 56),Z5108,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2042 56),Z6034,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u49 Z2895 49),Z6845,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4330,(R Z7699 u92 92),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1416,Z5246,Z1416,Z1416⟩,⟨(R u44 Z2257 44),Z6224,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3255,Z7013,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,Z7259,(R u65 Z65 65)⟩,⟨(R u84 Z921 84),(R Z4619 u102 102),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1656 u80 80),Z5535,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2509 113),(R Z6500 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3855,Z7507,(R u8 Z306 8)⟩,⟨Z1124,Z4996,Z1124,Z1124⟩,⟨Z1851,Z5738,Z1851,Z1851⟩,⟨(R u113 Z2708 113),(R Z6712 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z504,Z4150,(R Z7631 u64 64),Z504⟩,⟨(R u93 Z1292 93),Z5133,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6082,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2988 124),(R Z6882 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4384,Z7733,(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1484 93),Z5271,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R Z6290 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,Z7085,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R Z7331 u64 64),(R u1 Z103 1)⟩,⟨(R u84 Z968 84),Z4908,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1735,Z5588,Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z6548,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3883,Z7525,(R u8 Z359 8)⟩,⟨Z1146,(R Z5024 u102 102),Z1146,Z1146⟩,⟨Z1931,Z5958,Z1931,Z1931⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6758,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z531,Z4194,Z7650,Z531⟩,⟨Z1342,(R Z5164 u102 102),Z1342,Z1342⟩,⟨(R Z2183 u108 108),(R Z6128 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3033 124),Z6951,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z716,Z4447,Z7760,Z716⟩,⟨Z1500,Z5424,Z1500,Z1500⟩,⟨(R u45 Z2334 45),Z6386,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3395,(R Z7123 u92 92),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R Z7171 u64 64),(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z782 8) 16),(R Z4517 u102 102),(R Z7795 u64 64),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1555 29),(R Z5464 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z6444,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3732,(R Z7369 u64 64),(R u84 Z183 84)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4952,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u103 Z1808 103),Z5646,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2577 49),Z6606,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4084,(R Z7556 u64 64),(R u65 Z440 65)⟩,⟨Z1193,Z5091,Z1193,Z1193⟩,⟨(R u103 Z2016 103),Z6008,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2847 56),Z6825,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z559,Z4235,(R Z7681 u64 64),Z559⟩,⟨Z1383,(R Z5226 u102 102),Z1383,Z1383⟩,⟨(R Z2238 u108 108),Z6188,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6993,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R Z7238 u92 92),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4564,(R Z7845 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5514,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6478,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z267,Z3818,Z7493,Z267⟩,⟨Z1101,Z4974,Z1101,Z1101⟩,⟨(R u44 Z1832 44),(R Z5708 u102 102),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2615 113),Z6674,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z489,Z4124,Z7591,Z489⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5115,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u56 (R u8 Z2046 8) 56),Z6050,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨(R u113 Z2933 113),Z6850,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4347,(R Z7706 u92 92),(R u16 Z576 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5251,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6244,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3263,Z7028,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R Z7286 u64 64),(R u65 Z69 65)⟩,⟨(R u84 Z925 84),Z4655,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5544,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6514 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3866,(R Z7511 u64 64),(R u103 Z341 103)⟩,⟨Z1133,(R Z5003 u102 102),Z1133,Z1133⟩,⟨Z1860,Z5769,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z6723,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z508,(R Z4155 u102 102),(R Z7637 u92 92),Z508⟩,⟨Z1309,Z5141,Z1309,Z1309⟩,⟨(R u44 Z2150 44),Z6090,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3016,Z6895,Z3016,Z3016⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4402,Z7738,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),(R Z5279 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6356,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3335,Z7091,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,Z7335,(R u65 Z117 65)⟩,⟨Z979,(R Z4912 u102 102),Z979,Z979⟩,⟨Z1758,Z5597,Z1758,Z1758⟩,⟨(R u49 Z2530 49),Z6556,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z363 8),Z4050,(R Z7530 u64 64),(R u8 Z363 8)⟩,⟨Z1155,Z5042,Z1155,Z1155⟩,⟨Z1940,Z5968,Z1940,Z1940⟩,⟨(R u56 Z2789 56),(R Z6768 u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z536,Z4200,Z7655,Z536⟩,⟨Z1353,Z5182,Z1353,Z1353⟩,⟨Z2187,Z6138,Z2187,Z2187⟩,⟨Z3051,Z6966,Z3051,Z3051⟩⟩,⟨⟨(R Z721 u80 80),Z4466,(R Z7765 u64 64),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5433,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2338 45),(R Z6398 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3417,Z7131,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z7203,(R u65 Z24 65)⟩,⟨(R u16 (R u8 Z786 8) 16),Z4526,(R Z7807 u64 64),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1565 29),(R Z5474 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6452 u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,Z7383,(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),(R Z4957 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z5657,Z1819,Z1819⟩,⟨(R u49 Z2587 49),Z6614,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z455,Z4094,Z7568,Z455⟩,⟨Z1198,Z5096,Z1198,Z1198⟩,⟨(R u103 Z2022 103),Z6016,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2856 56),(R Z6830 u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z563,Z4252,(R Z7688 u92 92),Z563⟩,⟨Z1406,Z5234,Z1406,Z1406⟩,⟨(R u44 Z2243 44),Z6202,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6998,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R Z7243 u92 92),(R u1 Z41 1)⟩,⟨Z883,Z4587,Z883,Z883⟩,⟨Z1606,Z5522,Z1606,Z1606⟩,⟨(R u49 Z2493 49),Z6484,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3827,Z7498,(R (R Z295 u72 72) u102 102)⟩,⟨Z1111,Z4981,Z1111,Z1111⟩,⟨(R u44 Z1836 44),Z5716,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2628,Z6682,Z2628,Z2628⟩⟩,⟨⟨Z496,Z4136,(R Z7604 u64 64),Z496⟩,⟨(R u84 Z1232 84),Z5120,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2061 103),(R Z6060 u92 92),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨(R u44 Z580 44),Z4352,(R Z7718 u92 92),(R u44 Z580 44)⟩,⟨(R u29 Z1468 29),Z5258,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z6260,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3309 124),Z7048,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,Z7308,(R u1 Z89 1)⟩,⟨Z936,Z4676,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5553 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6528 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3875,(R Z7516 u92 92),(R u103 Z345 103)⟩,⟨Z1137,Z5011,Z1137,Z1137⟩,⟨(R Z1868 u108 108),(R Z5797 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6740,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z512,Z4166,(R Z7641 u92 92),Z512⟩,⟨Z1317,(R Z5148 u102 102),Z1317,Z1317⟩,⟨Z2161,(R Z6100 u64 64),Z2161,Z2161⟩,⟨(R Z3023 u60 60),Z6909,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4427,Z7743,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),Z5293,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z6364,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3352,(R Z7107 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R Z7343 u92 92),(R u65 Z127 65)⟩,⟨(R u84 Z1018 84),Z4920,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1762,Z5602,Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6564,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4055,Z7537,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1169,Z5059,Z1169,Z1169⟩,⟨Z1947,Z5980,Z1947,Z1947⟩,⟨(R u103 Z2827 103),Z6794,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z542,Z4210,(R Z7659 u64 64),Z542⟩,⟨(R Z1357 u92 92),Z5210,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2198 44),Z6152,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3089 124),Z6976,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z731 16),Z4475,Z7773,(R u16 Z731 16)⟩,⟨(R u29 Z1508 29),Z5438,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R Z6408 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3451,Z7139,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,Z7217,(R u65 Z28 65)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4532,(R Z7811 u64 64),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1569 29),Z5489,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6460,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,Z7390,(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),Z4965,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1823 44),Z5666,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2591 49),(R Z6628 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z472,Z4102,Z7573,Z472⟩,⟨Z1203,Z5103,Z1203,Z1203⟩,⟨(R u103 Z2027 103),Z6024,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6839,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z567,Z4322,(R Z7694 u92 92),Z567⟩,⟨(R Z1410 u92 92),(R Z5238 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u44 Z2249 44),Z6216,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3237 u61 61),Z7004,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,Z7251,(R u1 Z45 1)⟩,⟨(R Z905 u20 20),(R Z4599 u102 102),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1647,Z5527,Z1647,Z1647⟩,⟨(R u49 Z2505 49),(R Z6492 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3843,Z7502,(R (R Z299 u72 72) u102 102)⟩,⟨Z1118,Z4990,Z1118,Z1118⟩,⟨Z1845,(R Z5724 u102 102),Z1845,Z1845⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6696,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z500,Z4145,(R Z7611 u64 64),Z500⟩,⟨(R u29 Z1255 29),Z5127,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z6068,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2975 124),(R Z6873 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4374,(R Z7725 u92 92),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1474 29),Z5263,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z6276,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3319,(R Z7067 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,Z7318,(R u1 Z99 1)⟩,⟨(R Z959 u20 20),Z4708,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1723,Z5572,Z1723,Z1723⟩,⟨Z2522,Z6536,Z2522,Z2522⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3879,(R Z7520 u92 92),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1142,Z5016,Z1142,Z1142⟩,⟨(R Z1894 u39 39),(R Z5810 u102 102),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u62 Z2754 62),Z6748,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z522,Z4171,Z7646,Z522⟩,⟨Z1327,Z5156,Z1327,Z1327⟩,⟨Z2179,Z6118,Z2179,Z2179⟩,⟨(R u124 Z3029 124),Z6927,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4434 u102 102),(R Z7747 u64 64),(R u16 Z682 16)⟩,⟨(R u93 Z1496 93),Z5306,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6372,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3382,Z7113,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z7353,Z141⟩,⟨(R u84 Z1025 84),Z4925,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1787 u39 39),Z5611,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2554 113),Z6578,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4066,Z7542,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1177,(R Z5064 u102 102),Z1177,Z1177⟩,⟨(R u103 Z2004 103),(R Z5988 u92 92),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2831,(R Z6805 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z546,Z4215,Z7664,Z546⟩,⟨Z1362,Z5215,Z1362,Z1362⟩,⟨Z2229,Z6164,Z2229,Z2229⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6981 u64 64),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4494,Z7784,(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),Z5447,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z6418,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3458,Z7147,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41018 ok41018)
