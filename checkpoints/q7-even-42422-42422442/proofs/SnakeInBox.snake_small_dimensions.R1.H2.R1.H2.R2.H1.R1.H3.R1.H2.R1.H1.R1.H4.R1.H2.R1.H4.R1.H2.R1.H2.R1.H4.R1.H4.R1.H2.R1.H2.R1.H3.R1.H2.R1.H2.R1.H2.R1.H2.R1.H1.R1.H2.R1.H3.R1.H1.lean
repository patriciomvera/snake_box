import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s35049 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 140753863868484) (lf 57349)) (node (lf 11745452171) (lf 8264952085320225423400) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 936833944174329870) (lf 130306155323533) (lf 130306155323533)) (node (lf 909415) (lf 7305586271203111387150) (lf 909415) (lf 909415))) (node (node (lf 11342520453) (lf 13087637548) (lf 11342520453) (lf 11342520453)) (node (lf 64324987412517) (lf 117659287601196) (lf 64324987412517) (lf 64324987412517)) (node (lf 134155184283796) (lf 1107975678689460260) (lf 134155184283796) (lf 134155184283796)) (node (lf 66528440279095) (lf 936845489449074708) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 3556941843) (lf 918828887084204048) (lf 3556941843) (lf 3556941843)) (node (lf 1564827) (lf 9298122882434240004148) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 1130538759688732742) (lf 8389369933) (lf 8389369933)) (node (lf 141303889002688) (lf 1153030366324899862) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 15033958558) (lf 7379454321087469649950) (lf 15033958558) (lf 15033958558)) (node (lf 97926681115943860034904130) (lf 123159530176596) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986815079) (lf 8707800026287440527368) (lf 7986815079) (lf 7986815079)) (node (lf 3375413) (lf 936857585956028486) (lf 3375413) (lf 3375413)))) (node (node (node (lf 873778601320824964) (lf 3162487) (lf 9076843033735778336848) (lf 873778601320824964)) (node (lf 130304007577765) (lf 7896161319033439420456) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 137998641856532) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 891809492772634638) (lf 1990771) (lf 1990771))) (node (node (lf 5167489035) (lf 963880284506996808) (lf 5167489035) (lf 5167489035)) (node (lf 1098981675319574692) (lf 8265006131814288850990) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108003719927611542) (lf 129754184507500) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9150697582724241866934) (lf 1062930883168206868) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 47830836371463) (lf 900818886352863248) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107765) (lf 116560447045686) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 1071986464089030764) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 936845490522816548) (lf 3514795) (lf 3514795))) (node (node (lf 125905692598437) (lf 7084333437505344225310) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 1130493675550572552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032807) (lf 8707529812508821061644) (lf 8121032807) (lf 8121032807)) (node (lf 3440961) (lf 140753059053672) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 1153056760375722092) (lf 11074117765)) (node (lf 11142328850567594852366) (lf 7084360466799689891884) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750363153) (lf 138000521674774) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727597867061) (lf 1071934784022282254) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 25840603766799) (lf 1135024766928781398) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577454263) (lf 9298122879135705120814) (lf 16577454263) (lf 16577454263)) (node (lf 1549304248285167688) (lf 138004279394360) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 141303956283625) (lf 792723704437309462) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 118209782145171) (lf 918839882200645648) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309023) (lf 8265096213702441074752) (lf 4228309023) (lf 4228309023)) (node (lf 942187) (lf 140754334695542) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 140748494766116) (lf 3293461) (lf 3293461))) (node (node (lf 15503646895) (lf 105563719991326) (lf 15503646895) (lf 15503646895)) (node (lf 7047094345) (lf 1130537656016338952) (lf 7047094345) (lf 7047094345)) (node (lf 1117020816129196200) (lf 76970377805836) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375437) (lf 1098987168514752568) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355835527) (lf 878294296917508126) (lf 13355835527) (lf 13355835527)) (node (lf 105564995961004) (lf 8265006130714777223212) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430134419) (lf 90170355810340) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028021) (lf 1153052356020912142) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 44531361898505) (lf 1134993975837704208) (lf 44531361898505) (lf 44531361898505)) (node (lf 11511308769138242388008) (lf 8265006135112823734324) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 2056415) (lf 138004547862596) (lf 2056415) (lf 2056415)) (node (lf 141304224653533) (lf 140749300744214) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 156136825651212) (lf 1117009263874179088) (lf 156136825651212) (lf 156136825651212)) (node (lf 17248559295) (lf 123158724870216) (lf 17248559295) (lf 17248559295)) (node (lf 7047258181) (lf 891809492369981448) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 1153056755543883812) (lf 3178789) (lf 3178789))) (node (node (lf 15637749925) (lf 9298275992726942973982) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 1044920335097200652) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 9076861010750892507148) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3293529) (lf 936857579513495620) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 548871) (lf 3244397) (lf 9002947965552190685254) (lf 548871)) (node (lf 11068316684945203691532) (lf 100066832859176) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898132620) (lf 1062934733740933134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 9002686725987477143566) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1138699) (lf 13087653934) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 9298276000423524368428) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667543) (lf 140754334023716) (lf 7986667543) (lf 7986667543)) (node (lf 13798705064518622036022) (lf 1098975076034707476) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 12147925139) (lf 1116987273641295888) (lf 12147925139) (lf 12147925139)) (node (lf 2056371) (lf 123157382692916) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1062963871671484496) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 1153035863883120662) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 92369580261406) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 136353804124246) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 9076861008551869251592) (lf 7986798663) (lf 7986798663)) (node (lf 3424567) (lf 1098987172541661254) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3309943) (lf 1153051260938453072) (lf 2483101701)) (node (lf 130304812884133) (lf 117659019165736) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223433) (lf 1044920335634071572) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 1107982274886811662) (lf 16577896691) (lf 16577896691))) (node (node (lf 5167751181) (lf 13423370312) (lf 5167751181) (lf 5167751181)) (node (lf 1098981675319459988) (lf 9150485876150976970798) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5839167561) (lf 134152231018612) (lf 5839167561) (lf 5839167561)) (node (lf 8121147509) (lf 8560226080294565445652) (lf 8121147509) (lf 8121147509))) (node (node (lf 10256777044239291965446) (lf 1135006070465789968) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559221) (lf 136351656640566) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 1108015261108060268) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211529) (lf 1098975077108449316) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 9150368773764572102686) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 137997836550152) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 7305649320498383061004) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3547567) (lf 140753327489132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 107213658325008) (lf 1006706695) (lf 1006706695)) (node (lf 11879702671) (lf 8264952087519248678956) (lf 11879702671) (lf 11879702671)) (node (lf 123159329734856) (lf 137998776172566) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329169461) (lf 8560181040999756775438) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 25840603750407) (lf 15033172035) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772813353) (lf 123156980039726) (lf 31339772813353) (lf 31339772813353)) (node (lf 761931) (lf 138004682096696) (lf 761931) (lf 761931)) (node (lf 140754200477928) (lf 7674584207470803320854) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 7896026205551422750854) (lf 12885426192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575583) (lf 123158187999296) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 1152998479547695112) (lf 1990885) (lf 1990885)) (node (lf 3326231) (lf 1153030367264423972) (lf 3326231) (lf 3326231))) (node (node (lf 126455515512966) (lf 7896125284738862252062) (lf 126455515512966) (lf 126455515512966)) (node (lf 114912455614601) (lf 140754333794312) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 140746884055052) (lf 15906726091) (lf 15906726091)) (node (lf 3539277) (lf 1098992666072973368) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 109962706092076) (lf 3691421747) (lf 3691421747)) (node (lf 5704933445) (lf 891802896575283236) (lf 5704933445) (lf 5704933445)) (node (lf 139104664461525) (lf 8559964871516177481748) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1225023080250851336) (lf 819747494782369808) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 516147) (lf 7896107282434980642868) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 138005219033156) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131228) (lf 1044917583901818902) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1288081172555022350) (lf 1117010363385823248) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17248559281) (lf 9150539935839179931724) (lf 17248559281) (lf 17248559281)) (node (lf 7315693605) (lf 1098975075229401096) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 127555160834104) (lf 3326245) (lf 3326245))) (node (node (lf 97318121808009) (lf 7527046293573482151976) (lf 97318121808009) (lf 97318121808009)) (node (lf 42336231399437) (lf 1130534357749841932) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590605) (lf 5534689832924518449166) (lf 139104127590605) (lf 139104127590605)) (node (lf 3473755) (lf 140750776483908) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1153049061244076102) (lf 1204357)) (node (lf 11068532865973856010252) (lf 105564391079976) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436399631) (lf 1107970730014720014) (lf 5436399631) (lf 5436399631)) (node (lf 7449976937) (lf 738668408778031118) (lf 7449976937) (lf 7449976937))) (node (node (lf 9597722763) (lf 1008913531129298998) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 9297969756748374245422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 11812429892) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775440087) (lf 891794094777892884) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14295408773) (lf 819750793317302288) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150015983770) (lf 9150449851752004452406) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 140754334384208) (lf 16980353229) (lf 16980353229)) (node (lf 3285391) (lf 9076861016248450646038) (lf 3285391) (lf 3285391))) (node (node (lf 29140078338053) (lf 7379472335485979164702) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821732469624815622) (lf 138555109113976) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908967) (lf 1153056753664835592) (lf 1908967) (lf 1908967)) (node (lf 3309881) (lf 1062963873080770640) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 1153056758496673872) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 138549740404776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 663569) (lf 1071941933398343700) (lf 663569) (lf 663569)) (node (lf 16577880243) (lf 936826793187803150) (lf 16577880243) (lf 16577880243))) (node (node (lf 94567463469188) (lf 1008918479804039244) (lf 94567463469188) (lf 94567463469188)) (node (lf 11437260579666835947542) (lf 9150503890549486485550) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 8120885321) (lf 17181311131) (lf 8120885321) (lf 8120885321)) (node (lf 8121131113) (lf 8707908119275567382548) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671546503) (lf 918834384642424848) (lf 10671546503) (lf 10671546503)) (node (lf 16980091061) (lf 9298059838636526469184) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474257) (lf 1130537662861443182) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178765) (lf 891802890870915108) (lf 3178765) (lf 3178765))) (node (node (lf 1026919682362613892) (lf 98966650126366) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4899528713) (lf 1130512367248523272) (lf 4899528713) (lf 4899528713)) (node (lf 136904835899593) (lf 96766418944012) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260741) (lf 140753998577782) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 116561319460880) (lf 4764852231) (lf 4764852231)) (node (lf 12819226767) (lf 7822239236948668891180) (lf 12819226767) (lf 12819226767)) (node (lf 15034097864) (lf 1130533258909286422) (lf 15034097864) (lf 15034097864)) (node (lf 112434676557187076642734132) (lf 8560226076996030562318) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 783713206178758790) (lf 774706000279355408) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524279136297) (lf 7379517383576880857140) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696389844770111562) (lf 17181925432) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2056435) (lf 96767090130966) (lf 2056435) (lf 2056435))) (node (node (lf 1220745) (lf 1008916274136809488) (lf 1220745) (lf 1220745)) (node (lf 1581121) (lf 7896125307828606435400) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1152999579059339272) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 9002947946860493013028) (lf 3473693) (lf 3473693))) (node (node (lf 31338833158153) (lf 9150539910550412492830) (lf 31338833158153) (lf 31338833158153)) (node (lf 114362699792520) (lf 698140415009931276) (lf 114362699792520) (lf 114362699792520)) (node (lf 15772246187) (lf 8560181039900245147660) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 1108013059601662008) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40134926016521) (lf 963877533915988008) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282388627) (lf 9298077842039919706156) (lf 12282388627) (lf 12282388627)) (node (lf 7852433429) (lf 1044925283906158628) (lf 7852433429) (lf 7852433429)) (node (lf 9298276040563618513108) (lf 738671707312914452) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10134659219) (lf 1008898681950502928) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751533025017898) (lf 8265060178308352278580) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810525) (lf 1130517868967493702) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 1062931982679834646) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671546511) (lf 1135030259721961488) (lf 10671546511) (lf 10671546511)) (node (lf 581699) (lf 123158993305676) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 891787497708224520) (lf 15906709733) (lf 15906709733)) (node (lf 3391789) (lf 17181311032) (lf 3391789) (lf 3391789))) (node (node (lf 1044931881915941000) (lf 9297933724652820332584) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 59928551661581) (lf 698139315632504846) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 7305577264003856629774) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3473761) (lf 1098992666072973380) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3195253) (lf 1153055658313941062) (lf 1597575)) (node (lf 130303739125925) (lf 9298059825442386935848) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449665551) (lf 1130493676355878932) (lf 7449665551) (lf 7449665551)) (node (lf 202317522370664) (lf 8781388847497343172622) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 13624270987) (lf 918844280247222307) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 9297978763947629002798) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 114361021718608) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 140747420925972) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1237015) (lf 1135002771930857488) (lf 1237015) (lf 1237015)) (node (lf 532541) (lf 7822338321638029361206) (lf 532541) (lf 532541)) (node (lf 794719) (lf 1130537662458789992) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 1153056754604359702) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414891845003001860) (lf 8264916051025648255006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575462789314) (lf 1130484879457419272) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 8559928838321111941132) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 140751448440912) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 1153056760107286632) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 8264925065921484406828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223437) (lf 140747891441684) (lf 6510223437) (lf 6510223437)) (node (lf 68727597867123) (lf 140747018272782) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 918828891447050372) (lf 963886881576763476) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388631) (lf 9150539919346505515054) (lf 12282388631) (lf 12282388631)) (node (lf 8120967241) (lf 108862053597240) (lf 8120967241) (lf 8120967241)) (node (lf 13872496543863466164280) (lf 9003074038853966594068) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642887) (lf 1116992771199516688) (lf 14429642887) (lf 14429642887)) (node (lf 4362592311) (lf 8265060184905422045248) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 1130538762775740532) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457297) (lf 891802890871013412) (lf 3457297) (lf 3457297))) (node (node (lf 15503581353) (lf 7527136360068471586846) (lf 15503581353) (lf 15503581353)) (node (lf 44535120437257) (lf 1130533257969762312) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 1062946278478807052) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211591) (lf 129749620391992) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 138551552344080) (lf 1122439) (lf 1122439)) (node (lf 106114751783085) (lf 100067101294636) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 140747891458070) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 1153049057485979662) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95668115988614) (lf 918821190502694928) (lf 95668115988614) (lf 95668115988614)) (node (lf 66524816023593) (lf 7379562419573154644020) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056413) (lf 138002668585028) (lf 2056413) (lf 2056413)) (node (lf 14020088513050138345532) (lf 1062946279149895702) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269899) (lf 1008918473160097808) (lf 1269899) (lf 1269899)) (node (lf 175926223028284) (lf 9298113886230101524552) (lf 175926223028284) (lf 175926223028284)) (node (lf 1089999768121016514) (lf 7674584199774221926408) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3408159) (lf 1153049058962374692) (lf 3408159) (lf 3408159))) (node (node (lf 1333096278779002888) (lf 117658348077086) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1663051) (lf 85221546852364) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 9002947933666353479692) (lf 8389501005) (lf 8389501005)) (node (lf 3490135) (lf 140753461166136) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205152083120300038) (lf 954870334929666092) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1482805) (lf 9150539918246993887276) (lf 1482805) (lf 1482805)) (node (lf 120960574963860) (lf 1071946881670430756) (lf 120960574963860) (lf 120960574963860)) (node (lf 9298262528114529304756) (lf 8707601874500905631764) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14161207443) (lf 783720896249823248) (lf 14161207443) (lf 14161207443)) (node (lf 1548443) (lf 9150539922645040398388) (lf 1548443) (lf 1548443)) (node (lf 794717) (lf 1130533262130511942) (lf 794717) (lf 794717)) (node (lf 141304157634784) (lf 7674737329858134196246) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 8191210140077751713934) (lf 16912449552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 9150548947436481200212) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 7674737322161552801800) (lf 15906676901) (lf 15906676901)) (node (lf 3408175) (lf 129754184122436) (lf 3408175) (lf 3408175))) (node (node (lf 90068884478223274941366282) (lf 9150368779262130241576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323595) (lf 85221681168398) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298226494919463764140) (lf 6051207674188580175886) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3162467) (lf 1099008059235991620) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 140753998102596) (lf 155653)) (node (lf 15772016811) (lf 9297969753449839362088) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472298815690) (lf 936826796073680910) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7449927727) (lf 7674521152677973508110) (lf 7449927727) (lf 7449927727))) (node (node (lf 13490004101) (lf 954870335063883822) (lf 13490004101) (lf 13490004101)) (node (lf 64324987412501) (lf 9150593961442522431532) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 1130538757407031332) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 1044931880506163220) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3556941829) (lf 954857684640038928) (lf 3556941829) (lf 3556941829)) (node (lf 2056383) (lf 117659824472116) (lf 2056383) (lf 2056383)) (node (lf 761933) (lf 140750777180230) (lf 761933) (lf 761933)) (node (lf 1157563659344150720) (lf 8560226081394077073430) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 303139) (lf 7822176178857304195102) (lf 303139) (lf 303139)) (node (lf 97926090784102505085681668) (lf 136353669906516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 9076734907762302648328) (lf 7047274567) (lf 7047274567)) (node (lf 3391797) (lf 1044943977013116998) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3211639) (lf 1153049061915164752) (lf 1089541)) (node (lf 103915728511117) (lf 9298113868637915480104) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223437) (lf 137998641954836) (lf 6510223437) (lf 6510223437)) (node (lf 7986913395) (lf 936845489046421518) (lf 7986913395) (lf 7986913395))) (node (node (lf 3020038157) (lf 1008916280780783688) (lf 3020038157) (lf 3020038157)) (node (lf 1098981675319574676) (lf 105564793733166) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108007568553853078) (lf 138004548419692) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1117028512710705334) (lf 7674737328758622568468) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 47832447049751) (lf 918833285130780688) (lf 47832447049751) (lf 47832447049751)) (node (lf 499757) (lf 117659958689846) (lf 499757) (lf 499757)) (node (lf 15101321375) (lf 1130534364192292972) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 1044931881579905060) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 7822203200455068467230) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 96767426232328) (lf 1646665) (lf 1646665)) (node (lf 8121032777) (lf 7674521151578461880332) (lf 8121032777) (lf 8121032777)) (node (lf 3473729) (lf 1071986465498316908) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 1153056760509939822) (lf 11074183301)) (node (lf 1360147564766552078) (lf 7379508371979579588652) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 5436416017) (lf 85222217941014) (lf 5436416017) (lf 5436416017)) (node (lf 66528306044981) (lf 1107963581578117134) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 2080514063) (lf 14362894422) (lf 2080514063) (lf 2080514063)) (node (lf 16577388695) (lf 117659421818926) (lf 16577388695) (lf 16577388695)) (node (lf 1549304248956272712) (lf 129752774836280) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1153058410315284712) (lf 738672806019235862) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 100615985488007) (lf 954868679756480528) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228243487) (lf 116561118134336) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 792710509358055432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162391) (lf 7674737337554715590692) (lf 3162391) (lf 3162391))) (node (node (lf 15503581319) (lf 9150485867354883948574) (lf 15503581319) (lf 15503581319)) (node (lf 5436416009) (lf 1107970729612066824) (lf 5436416009) (lf 5436416009)) (node (lf 1117020815994978472) (lf 936825693676175372) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391821) (lf 140750776483896) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1237127) (lf 900827138461597726) (lf 1237127) (lf 1237127)) (node (lf 105564995961000) (lf 105564659515436) (lf 105564995961000) (lf 105564995961000)) (node (lf 16309182611) (lf 137999715598372) (lf 16309182611) (lf 16309182611)) (node (lf 136905641205973) (lf 9076897040647423164430) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44531361882121) (lf 10603446288) (lf 44531361882121) (lf 44531361882121)) (node (lf 516157) (lf 105565196386356) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 130852286480452) (lf 1826971) (lf 1826971)) (node (lf 141304224653501) (lf 82467935944726) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1279072875734794252) (lf 1135023662652096528) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953559217) (lf 136352864600136) (lf 12953559217) (lf 12953559217)) (node (lf 7047258149) (lf 936845488643768328) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 11811717176) (lf 3195173) (lf 3195173))) (node (node (lf 11879653513) (lf 136350046027806) (lf 11879653513) (lf 11879653513)) (node (lf 15772246155) (lf 1062934733606715404) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 1153051256375050252) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342681) (lf 1044943972181000260) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 9076734941847163109446) (lf 77978150488493595035746308)) (node (lf 11068532865973856059428) (lf 7379562412976084877352) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1062970472097464460) (lf 1130533258372415502) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407344877742) (lf 1153003977508569102) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1006739467) (lf 954870335466537012) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 136350985551916) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 11812429880) (lf 65426780905495) (lf 65426780905495)) (node (lf 113038991888536552793096246) (lf 1107982275289464852) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14295408787) (lf 1135001672419213328) (lf 14295408787) (lf 14295408787)) (node (lf 1400987) (lf 136351522422836) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1130533262801600592) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 8707908120375079010326) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 6420241643651337650206) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 138552827412566) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1153051256106614792) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 1107994371796418630) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 3342711) (lf 1153052360450097232) (lf 4630585349)) (node (lf 130303739076749) (lf 9298167911833444024360) (lf 130303739076749) (lf 130303739076749)) (node (lf 663625) (lf 1130531059751780372) (lf 663625) (lf 663625)) (node (lf 16443662547) (lf 140749300678670) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000834017446539126980612) (lf 954875276826345507) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 109962840309806) (lf 1499191) (lf 1499191)) (node (lf 8120885333) (lf 138005085290612) (lf 8120885333) (lf 8120885333)) (node (lf 8121147497) (lf 8707800032884510294036) (lf 8121147497) (lf 8121147497))) (node (node (lf 10671546515) (lf 12080021520) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 138550679928886) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 1108015258960576620) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260681) (lf 1107982276363206692) (lf 3260681) (lf 3260681))) (node (node (lf 810742502202318980) (lf 9297942726354516951070) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 40136939708425) (lf 85221278515208) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 7674584201973245181964) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178821) (lf 1108016362028974190) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 109955994902544) (lf 1543577607) (lf 1543577607)) (node (lf 16040468655) (lf 9297969755648862617644) (lf 16040468655) (lf 16040468655)) (node (lf 123159329734856) (lf 1044920335768289302) (lf 123159329734856) (lf 123159329734856)) (node (lf 112434676557187077582389332) (lf 8781541969884674048014) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3154370575) (lf 15033983072) (lf 3154370575) (lf 3154370575)) (node (lf 66524279136309) (lf 9298276001523035996206) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007709) (lf 138005084799032) (lf 1007709) (lf 1007709)) (node (lf 140754200461544) (lf 8560027923010472411158) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1237141) (lf 918844280247222288) (lf 1237141) (lf 1237141)) (node (lf 12819292335) (lf 136352327729216) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 792711608869699592) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 8560226089090658467876) (lf 3375389) (lf 3375389))) (node (node (lf 126456052383878) (lf 8265060166213724373022) (lf 126456052383878) (lf 126456052383878)) (node (lf 128106595147913) (lf 698136016963354636) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 891789696731480076) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 1107999865461932088) (lf 3359055) (lf 3359055)))) (node (node (node (lf 22541129293831) (lf 13087522846) (lf 22541129293831) (lf 22541129293831)) (node (lf 12282405043) (lf 7822338316140471222316) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 1130512369127571492) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 8707538824106122330132) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1225023080250834952) (lf 900812289282998288) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516139) (lf 9298059832039456702516) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 17181139012) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 140747555143702) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1288081174635470870) (lf 1135024762163740688) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1153027620231151792) (lf 116561923440716) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564549) (lf 140749300629512) (lf 7852564549) (lf 7852564549)) (node (lf 3457321) (lf 129754184122424) (lf 3457321) (lf 3457321))) (node (node (lf 128104984289445) (lf 7822194198753371848744) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162629) (lf 1107970729880502284) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 6051198666989325418510) (lf 139104127590573) (lf 139104127590573)) (node (lf 3318163) (lf 1044949469739221060) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 9076861042636729712710) (lf 1597573)) (node (lf 97318390292645) (lf 7527172394363048755240) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747471) (lf 140747891392526) (lf 7449747471) (lf 7449747471)) (node (lf 7449976913) (lf 7305649321597894688782) (lf 7449976913) (lf 7449976913))) (node (node (lf 11476770955) (lf 954870336271843392) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025196665124454420) (lf 98967723868206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116164759) (lf 16845766724) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775440055) (lf 936830091722686484) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14295670933) (lf 918829986595848208) (lf 14295670933) (lf 14295670933)) (node (lf 1548349) (lf 105565330604086) (lf 1548349) (lf 1548349)) (node (lf 1135030266232471756) (lf 1062977065811017832) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3293443) (lf 1153051257046138902) (lf 3293443) (lf 3293443))) (node (node (lf 55528894341157) (lf 7527046288075924013086) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 1130480481410842632) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 6051171644292049518604) (lf 16577847527) (lf 16577847527)) (node (lf 3359035) (lf 1071971072335528016) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 9076861061328427384936) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 6641611587432091074604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 1130534358286712852) (lf 53331750395977) (lf 53331750395977)) (node (lf 16309182643) (lf 1044913185855307790) (lf 16309182643) (lf 16309182643))) (node (node (lf 112159649513604) (lf 1117004870861127756) (lf 112159649513604) (lf 112159649513604)) (node (lf 11437512784544570728498) (lf 9298077843139431333934) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 6510256201) (lf 17181925552) (lf 6510256201) (lf 6510256201)) (node (lf 66528306077753) (lf 9003056024455457079316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282224791) (lf 954863182198259728) (lf 12282224791) (lf 12282224791)) (node (lf 16980091053) (lf 109964048269376) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 1108016360619688046) (lf 15101305041) (lf 15101305041)) (node (lf 3244301) (lf 936838887815708708) (lf 3244301) (lf 3244301))) (node (node (lf 1026919682631049348) (lf 8264961087021922041886) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259986953) (lf 1044920334828765192) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 96766419042316) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293509) (lf 108856349327416) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764917767) (lf 117660831105040) (lf 4764917767) (lf 4764917767)) (node (lf 16040452239) (lf 8264961094718503436332) (lf 16040452239) (lf 16040452239)) (node (lf 123159329734856) (lf 1071941933532561430) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028083) (lf 8781587005880947834894) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86871016292486) (lf 783713199668314128) (lf 86871016292486) (lf 86871016292486)) (node (lf 35737953542185) (lf 7527091336166825705524) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 108862053597252) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 891809493309505558) (lf 2056427) (lf 2056427))) (node (node (lf 10067542152) (lf 1117002666804314128) (lf 10067542152) (lf 10067542152)) (node (lf 1441187619047702584) (lf 112163608428616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 7674521149379438624776) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 9076734923155465437220) (lf 3490077) (lf 3490077))) (node (node (lf 57728185999397) (lf 9298113863140357341214) (lf 57728185999397) (lf 57728185999397)) (node (lf 127556839325832) (lf 738675560435449868) (lf 127556839325832) (lf 127556839325832)) (node (lf 9224444023324234301610) (lf 1153030365653811212) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539279) (lf 140753058463800) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9740205138888510980100) (lf 783720896249823267) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16308953267) (lf 112161729380396) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 1130531060825522212) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513076) (lf 7305649324896429572116) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013707411) (lf 1116985074618007568) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 9150503893848021368884) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1044943975603830854) (lf 6510321749) (lf 6510321749)) (node (lf 141304224751841) (lf 1071939182068793366) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 14966579351) (lf 15033171984) (lf 14966579351) (lf 14966579351)) (node (lf 614467) (lf 136353133035596) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 936823494653018120) (lf 16443580645) (lf 16443580645)) (node (lf 3457325) (lf 108863462883396) (lf 3457325) (lf 3457325))) (node (node (lf 1400875) (lf 94569274638376) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 738675560569667598) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 7674512145478718750734) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3490145) (lf 140751447654468) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1153056757825585222) (lf 1204363)) (node (lf 130303739125901) (lf 109962437656616) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322848423588385046542) (lf 96767426330644) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 202317522370640) (lf 9076536752677232869390) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 7453250302387237781643) (lf 918844288233209928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460773) (lf 100067235512366) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553951430) (lf 138002669371472) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117028513516142806) (lf 891794094777991188) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 30238650327059) (lf 11677319184) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389140541) (lf 9150503894947532996662) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 1130538761970434152) (lf 6510338079) (lf 6510338079)) (node (lf 3416479) (lf 96768029556772) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414894044026257412) (lf 9150359766565317345310) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963880284776317062) (lf 698140414741495816) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2023655) (lf 9076437672385918910476) (lf 2023655) (lf 2023655)) (node (lf 3350935) (lf 1062977067220303976) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 9076870070726705397868) (lf 10000343173)) (node (lf 1433647) (lf 9150368781461153497132) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 140754333892628) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528306159669) (lf 891790796243107854) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 112161729912964) (lf 1008922877850550356) (lf 112161729912964) (lf 112161729912964)) (node (lf 16577388723) (lf 9298113871936450363438) (lf 16577388723) (lf 16577388723)) (node (lf 12691900407449786155080) (lf 138001997414456) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 141303956300021) (lf 9076861015148939018260) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14429905047) (lf 1135007169977434128) (lf 14429905047) (lf 14429905047)) (node (lf 4362592303) (lf 9150503900445091135552) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 140753864188020) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 936838887815807012) (lf 3522833) (lf 3522833))) (node (node (lf 12282306695) (lf 7822284265248361283614) (lf 12282306695) (lf 12282306695)) (node (lf 7047028805) (lf 1071941932593037320) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425576) (lf 1071953477733564428) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260743) (lf 17180426296) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355786375) (lf 286736) (lf 13355786375) (lf 13355786375)) (node (lf 106114751783081) (lf 7379562415175108132908) (lf 106114751783081) (lf 106114751783081)) (node (lf 16309199059) (lf 140754333909014) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 9076861011850404134926) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 783713206178758790) (lf 963857187447488528) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11511308769138242404404) (lf 7527136372163099492404) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1810587) (lf 127553751547972) (lf 1810587) (lf 1810587)) (node (lf 114852565098911132447113276) (lf 1071953478404653078) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 156134677839884) (lf 1117004865827602448) (lf 156134677839884) (lf 156134677839884)) (node (lf 175926223028280) (lf 116561655005256) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 1153011673687425032) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 9076861023945032040484) (lf 3440927) (lf 3440927))) (node (node (lf 10920940896786378424328) (lf 9150593953745941037086) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 630859) (lf 85221546950668) (lf 630859) (lf 630859)) (node (lf 8389500973) (lf 9076734909961325903884) (lf 8389500973) (lf 8389500973)) (node (lf 3178841) (lf 1108019656671526968) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205152083120300036) (lf 1008913530458210348) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339638579237) (lf 9298113870836938735660) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364884) (lf 1130534359360454692) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040562678857908) (lf 1153011674492731412) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14161436819) (lf 810742494416699408) (lf 14161436819) (lf 14161436819)) (node (lf 2056381) (lf 9298113875234985246772) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1071965573368102982) (lf 6241820749) (lf 6241820749)) (node (lf 141304157634752) (lf 8560181045397803286550) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1581215) (lf 6346436652957855711262) (lf 1581215) (lf 1581215)) (node (lf 1728707) (lf 9298122900026426048596) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 8560181037701221892104) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 130853695766596) (lf 3457327) (lf 3457327))) (node (node (lf 11745468587) (lf 95668786282536) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 137998239301646) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413527748780) (lf 792716007318929422) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3309923) (lf 1108015258624950340) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 8560226107782356140102) (lf 155655)) (node (lf 1417261) (lf 7379517376979811090472) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 1044920335231418382) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 909359) (lf 8559964868217642598414) (lf 909359) (lf 909359))) (node (node (lf 13490266249) (lf 1008913530592428078) (lf 13490266249) (lf 13490266249)) (node (lf 31339638464533) (lf 9298167914032467279916) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667591) (lf 140748495478820) (lf 7986667591) (lf 7986667591)) (node (lf 65428660084791) (lf 1062946279015677972) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5704687637) (lf 963864884028997648) (lf 5704687637) (lf 5704687637)) (node (lf 1466539) (lf 9150593965840568942644) (lf 1466539) (lf 1466539)) (node (lf 1024093) (lf 140754334302278) (lf 1024093) (lf 1024093)) (node (lf 3162371) (lf 8781587010278994346006) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 8264898036627138740254) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 138552693194836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 1153035862943596552) (lf 7986864231) (lf 7986864231)) (node (lf 3424565) (lf 1062958375522631750) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3252619) (lf 9003074071839315427408) (lf 872488965)) (node (lf 130304812916909) (lf 116559507521576) (lf 130304812916909) (lf 130304812916909)) (node (lf 663629) (lf 891797948303196180) (lf 663629) (lf 663629)) (node (lf 7852679219) (lf 1044931880103510030) (lf 7852679219) (lf 7852679219))) (node (node (lf 5167521805) (lf 13422362659) (lf 5167521805) (lf 5167521805)) (node (lf 1098977826827436180) (lf 7527172397661583638574) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 130853696135278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 8560181044298291658772) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10256777031044682629126) (lf 954862082686615568) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107757) (lf 9298167919530025418806) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1099008061853302892) (lf 14967038111) (lf 14967038111)) (node (lf 3383707) (lf 1062946280089419812) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 7895990176750040891422) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 138000521560072) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032745) (lf 1153003977374351372) (lf 8121032745) (lf 8121032745)) (node (lf 3506497) (lf 1099008063262589036) (lf 3506497) (lf 3506497)))) (node (node (node (lf 738671712145571973) (lf 3383707) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 11879702699) (lf 7527082324569524437036) (lf 11879702699) (lf 11879702699)) (node (lf 6510223377) (lf 137998776074262) (lf 6510223377) (lf 6510223377)) (node (lf 66528305913909) (lf 140747018371086) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3154255887) (lf 1117015865977405536) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220161174) (lf 9150593962542034059310) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549304248956256328) (lf 138004547862584) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 140754200477940) (lf 738672806824542230) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 118209782210711) (lf 1116998268757737488) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575607) (lf 117660629778496) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 630578718380752904) (lf 1892581) (lf 1892581)) (node (lf 3211543) (lf 8560181053094384680996) (lf 3211543) (lf 3211543))) (node (node (lf 100067236446342) (lf 109961766567966) (lf 100067236446342) (lf 100067236446342)) (node (lf 7047028745) (lf 1130538755527983112) (lf 7047028745) (lf 7047028745)) (node (lf 1925227) (lf 1062926485121597452) (lf 1925227) (lf 1925227)) (node (lf 3457357) (lf 1044949469739221048) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355901063) (lf 918841536971112478) (lf 13355901063) (lf 13355901063)) (node (lf 105564995944616) (lf 7822320301741961707564) (lf 105564995944616) (lf 105564995944616)) (node (lf 8929188018558074372242) (lf 90170355908644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205941) (lf 792716007721582612) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1224988445433233416) (lf 774711497837576208) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 499755) (lf 7527172400960118521908) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 138004682096708) (lf 1728715) (lf 1728715)) (node (lf 141304224522429) (lf 891795194289520662) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1302559) (lf 14227767312) (lf 1302559) (lf 1302559)) (node (lf 141300197728433) (lf 138551887888456) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852630117) (lf 1044931879700856840) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 108863462883384) (lf 3260709) (lf 3260709))) (node (node (lf 15637815465) (lf 138549069316126) (lf 15637815465) (lf 15637815465)) (node (lf 1053954476615417994) (lf 1130533258238197772) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 1153052355886694412) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359067) (lf 1062958370958917700) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1153035867104346182) (lf 1106053)) (node (lf 11068532857727317475340) (lf 8265006128515753967656) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062970472298815628) (lf 1071941932995690510) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16040935598) (lf 792723703900438542) (lf 16040935598) (lf 16040935598))) (node (node (lf 2885787659) (lf 1008913530995081268) (lf 2885787659) (lf 2885787659)) (node (lf 93089501971846011145191444) (lf 138550008840236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038389123694614) (lf 11812167736) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775538391) (lf 140749300727828) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 117110136283283) (lf 11543085072) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056363) (lf 138550545711156) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 1130534362313244752) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 9076843001849941131286) (lf 3252619) (lf 3252619))) (node (node (lf 24741763391493) (lf 6641602572536254922782) (lf 24741763391493) (lf 24741763391493)) (node (lf 5839069255) (lf 136354475212896) (lf 5839069255) (lf 5839069255)) (node (lf 16577798375) (lf 1153052355618258952) (lf 16577798375) (lf 16577798375)) (node (lf 3211577) (lf 140750777352262) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 9076897076931306881104) (lf 1409392645)) (node (lf 130304812884109) (lf 123156577386536) (lf 130304812884109) (lf 130304812884109)) (node (lf 794705) (lf 1062934734143586324) (lf 794705) (lf 794705)) (node (lf 16443662515) (lf 78069889433614) (lf 16443662515) (lf 16443662515))) (node (node (lf 112711552835723) (lf 954875284275494988) (lf 112711552835723) (lf 112711552835723)) (node (lf 65425170178103) (lf 7822338317239982850094) (lf 65425170178103) (lf 65425170178103)) (node (lf 6510272585) (lf 135251742646390) (lf 6510272585) (lf 6510272585)) (node (lf 66528440295481) (lf 9002947938064399990804) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282159251) (lf 864791188308672528) (lf 12282159251) (lf 12282159251)) (node (lf 16980123837) (lf 7527172407557188288576) (lf 16980123837) (lf 16980123837)) (node (lf 15101321425) (lf 1130538762238869612) (lf 15101321425) (lf 15101321425)) (node (lf 3293449) (lf 140749300858916) (lf 3293449) (lf 3293449))) (node (node (lf 1026919682631073957) (lf 95668115193886) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5436416071) (lf 137997836648456) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 8707601870102859120652) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195205) (lf 140753461706862) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 109964249595920) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221903) (lf 98967589650476) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027423944) (lf 1130531059885998102) (lf 14027423944) (lf 14027423944)) (node (lf 112434676557187077582258228) (lf 9076689875064563744782) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 96217938911371) (lf 16644595832) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737953558569) (lf 136351119769646) (lf 35737953558569) (lf 35737953558569)) (node (lf 778315) (lf 138005219033144) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 8781388851895389683734) (lf 1024123) (lf 1024123))) (node (node (lf 10134659209) (lf 954873077803057168) (lf 10134659209) (lf 10134659209)) (node (lf 12819292319) (lf 138551351017536) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 639585917635510280) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 8707800041680603316260) (lf 3391773) (lf 3391773))) (node (node (lf 126456052433030) (lf 112160789856286) (lf 126456052433030) (lf 126456052433030)) (node (lf 128107132035209) (lf 698139315498287116) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 936825693676273676) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 140751447654456) (lf 3408207) (lf 3408207)))) (node (node (node (lf 40133315338247) (lf 900827139132686376) (lf 40133315338247) (lf 40133315338247)) (node (lf 12148170899) (lf 8265060173910305767468) (lf 12148170899) (lf 12148170899)) (node (lf 7852433477) (lf 936838892849070116) (lf 7852433477) (lf 7852433477)) (node (lf 139104664330421) (lf 1153003977911222292) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1204243) (lf 918826688060915728) (lf 1204243) (lf 1204243)) (node (lf 1007679) (lf 109963242962996) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 17181925444) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 891795194289618966) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1288081174635470862) (lf 14362001424) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1597507) (lf 8265105227498765598796) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 936823494652919816) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 130853695766584) (lf 3162411) (lf 3162411))) (node (node (lf 128104447385737) (lf 8264916056523206393896) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 140747891376140) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 792714907807285262) (lf 130307497500845) (lf 130307497500845)) (node (lf 3375457) (lf 1062963868517138500) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1153051260267364422) (lf 1138823)) (node (lf 97318390292621) (lf 7822320299542938452008) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449698375) (lf 698140415546802196) (lf 7449698375) (lf 7449698375)) (node (lf 7449944145) (lf 7674584203072756809742) (lf 7449944145) (lf 7449944145))) (node (node (lf 13624254603) (lf 12885450816) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 8264961095818015064110) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 108863463579718) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775308983) (lf 1044916484390191124) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117110136283269) (lf 954858784151683088) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575925) (lf 7896107283534492270646) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1130533264412213352) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 1153052356557783062) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414894044227608610) (lf 7822194193255813709854) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 118210990497927) (lf 698136016694919176) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 792711609138135052) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 1098992670099800144) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 9076897090125446414440) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 6715398563727063498796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448841) (lf 1130537656821645332) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 1098956382189060110) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891447050372) (lf 1135019269370642508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 112161863598126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967253) (lf 10402431032) (lf 8120967253) (lf 8120967253)) (node (lf 8121131065) (lf 9076843000750429503508) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429708439) (lf 963870381587218448) (lf 14429708439) (lf 14429708439)) (node (lf 1135012671898681516) (lf 7822338327135587500096) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17248821469) (lf 1130538762373087342) (lf 17248821469) (lf 17248821469)) (node (lf 3375377) (lf 1098968476816965668) (lf 3375377) (lf 3375377))) (node (node (lf 12282355881) (lf 100066161770526) (lf 12282355881) (lf 12282355881)) (node (lf 5436416069) (lf 1130531058946473992) (lf 5436416069) (lf 5436416069)) (node (lf 128108474212521) (lf 936845488912203788) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342661) (lf 114354578554936) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 123158389325840) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715651726) (lf 9150404810258172526636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1130534358420930582) (lf 1728595) (lf 1728595)) (node (lf 136905641320661) (lf 9076734911060837531662) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 95667109314694) (lf 864777994168942608) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524816023605) (lf 8264961099116549947444) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810643) (lf 138001997414468) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 936845489583292438) (lf 2072701) (lf 2072701))) (node (node (lf 1302683) (lf 13422362640) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 7896161336625625464904) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 1153003977105915912) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 1153035864822644772) (lf 3522845) (lf 3522845))) (node (node (lf 57727112224777) (lf 116558836432926) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 96767426265100) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 8560226075896518934540) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 1108015258624950328) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605864921497911300) (lf 900827139401121836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16308920467) (lf 7896161321232462676012) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206549) (lf 1062939682415673380) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618382004) (lf 7674584206371291693076) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14161191059) (lf 1134999473395925008) (lf 14161191059) (lf 14161191059)) (node (lf 1548467) (lf 9298077846437966217268) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1130531063107223622) (lf 6510321741) (lf 6510321741)) (node (lf 141304224751809) (lf 1098960780235669526) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 12819095695) (lf 1135043453861691408) (lf 12819095695) (lf 12819095695)) (node (lf 680003) (lf 138552156323916) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1044909887320522760) (lf 15638241445) (lf 15638241445)) (node (lf 3506477) (lf 114361021104196) (lf 3506477) (lf 3506477))) (node (node (lf 3154485291) (lf 7379481348182792060968) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 96767426281486) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 8559955861018387841038) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3514795) (lf 1099005860212703300) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3309941) (lf 8707908152260916215888) (lf 1597579)) (node (lf 103915728511141) (lf 7822338313941447966760) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920488879407054862) (lf 138000521658388) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 202317522337872) (lf 96766553161742) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1155085) (lf 954873077803057187) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 7527136368864564609070) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917328870719638) (lf 127555161251944) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1117028513516142774) (lf 936830091722784788) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 47830836371475) (lf 819754091852234768) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074925) (lf 112162400469046) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 140753058881640) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 96768029655076) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 9297933719155262193694) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035937878814244998) (lf 1130485978969063432) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892551) (lf 7674512144379207122956) (lf 1892551) (lf 1892551)) (node (lf 3375425) (lf 1071984266475061352) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 9076897092324469669996) (lf 11074084997)) (node (lf 1360121175480811534) (lf 9297942734051098345516) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 5436448785) (lf 738675561106538518) (lf 5436448785) (lf 5436448785)) (node (lf 68727329415221) (lf 936826793187901454) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1171471) (lf 1117009268907638868) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 116559910174766) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549291054145634376) (lf 138002668585016) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775554793) (lf 1153051256911921172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100615985488019) (lf 12214255632) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592287) (lf 112163071557696) (lf 4362592287) (lf 4362592287)) (node (lf 942181) (lf 140754334679156) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 1044925280483311652) (lf 3195157) (lf 3195157))) (node (node (lf 15503646889) (lf 7896071241543333707806) (lf 15503646889) (lf 15503646889)) (node (lf 4899512329) (lf 1130534357481406472) (lf 4899512329) (lf 4899512329)) (node (lf 1049465172316979368) (lf 1098975075497836556) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293511) (lf 936857579513495608) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134610055) (lf 548880) (lf 10134610055) (lf 10134610055)) (node (lf 106114751766697) (lf 7822284272944942678060) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916691) (lf 96768030367780) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028069) (lf 1153051256509267982) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9346855575561) (lf 1008893184392282128) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511308765289750364200) (lf 7822284277342989189172) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827027) (lf 138004279394372) (lf 1827027) (lf 1827027)) (node (lf 141304224719085) (lf 1098975076168925206) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 156136825323532) (lf 1135019264605519888) (lf 156136825323532) (lf 156136825323532)) (node (lf 175926223011896) (lf 9298122893429356281928) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 96766150508552) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 1153051257985663012) (lf 3473695) (lf 3473695))) (node (node (lf 11879653541) (lf 9298167906335885885470) (lf 11879653541) (lf 11879653541)) (node (lf 876619) (lf 891797947766325260) (lf 876619) (lf 876619)) (node (lf 7315497005) (lf 1153035863212032012) (lf 7315497005) (lf 7315497005)) (node (lf 3211609) (lf 140753863868472) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11342520455) (lf 1116999921515298860) (lf 11342520455) (lf 11342520455)) (node (lf 31339638579221) (lf 116559775957036) (lf 31339638579221) (lf 31339638579221)) (node (lf 134154714497172) (lf 1098968479434702884) (lf 134154714497172) (lf 134154714497172)) (node (lf 2023543) (lf 96766955913236) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 864785690750451728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 116560312827956) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1130534361642156102) (lf 8389369941) (lf 8389369941)) (node (lf 1157563659344150720) (lf 8781541974282720559126) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1843359) (lf 6420223629252828135454) (lf 1843359) (lf 1843359)) (node (lf 46734412161093) (lf 117661971955796) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1153030365385375752) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 135251742343236) (lf 3506479) (lf 3506479))) (node (node (lf 11611234443) (lf 7379508369780556333096) (lf 11611234443) (lf 11611234443)) (node (lf 130306960662733) (lf 891797947900542990) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 675618013189423118) (lf 1957999) (lf 1957999)) (node (lf 3342691) (lf 140753326932036) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 286727) (lf 3342697) (lf 8707800060372300988486) (lf 286727)) (node (lf 59926403915789) (lf 8264961092519480180776) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697804) (lf 1130531059349127182) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040935654) (lf 8781325797102559870990) (lf 16040935654) (lf 16040935654))) (node (node (lf 900812293645844612) (lf 1116999921649516590) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64325255864357) (lf 123156845821996) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839052823) (lf 140748495216676) (lf 5839052823) (lf 5839052823)) (node (lf 65427854778423) (lf 1071953478270435348) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10182981059645083369476) (lf 1008900880973791248) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466523) (lf 9298167918430513791028) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1130531063778312272) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 9076734915458884042774) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 9150341752166807830558) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 123159664394326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 1153049057083326472) (lf 7449927751) (lf 7449927751)) (node (lf 3359031) (lf 1071965574777389126) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3277175) (lf 9076861048134287851600) (lf 1409359877)) (node (lf 130304007577741) (lf 8265105207707556298792) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448785) (lf 1130512368053829652) (lf 5436448785) (lf 5436448785)) (node (lf 111830139851395719213236274) (lf 1071953477867782158) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 42334217707533) (lf 13422362691) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857884217955877012) (lf 7896107279136445759534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510272597) (lf 138004682637422) (lf 6510272597) (lf 6510272597)) (node (lf 2039929) (lf 1153030366190682132) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044238822162438) (lf 1116991671687872528) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1024061) (lf 123157516910646) (lf 1024061) (lf 1024061)) (node (lf 1843297) (lf 1130537662727225452) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 1071953479344177188) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499013) (lf 8264925058224903012382) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528773) (lf 85221278416904) (lf 4899528773) (lf 4899528773)) (node (lf 7047028777) (lf 792723703766220812) (lf 7047028777) (lf 7047028777)) (node (lf 3522881) (lf 1108015262517346412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 116561319460899) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 7822230229749414133804) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 85222218039318) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329300533) (lf 7674737325460087685134) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 2080497675) (lf 15033172003) (lf 2080497675) (lf 2080497675)) (node (lf 35737953558581) (lf 9298167915131978907694) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 130852286480440) (lf 778333) (lf 778333)) (node (lf 136905708437736) (lf 7305649325995941199894) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 118209782145159) (lf 1135012667535654928) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575599) (lf 9298167925027583557696) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 9076428662987640897544) (lf 1925349) (lf 1925349)) (node (lf 3277079) (lf 8781541981979301953572) (lf 3277079) (lf 3277079))) (node (node (lf 126456052433064) (lf 7822338308443889827870) (lf 126456052433064) (lf 126456052433064)) (node (lf 128107132035271) (lf 140747891343368) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1098955282677432332) (lf 16040960235) (lf 16040960235)) (node (lf 3490125) (lf 1062963868517138488) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1630343) (lf 963877533244899358) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 9150485875051465343020) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 137999715696676) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 7674521155976508391444) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1225023080250851340) (lf 810740295393411088) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1007677) (lf 7822320306140008218676) (lf 1007677) (lf 1007677)) (node (lf 2056403) (lf 138005084799044) (lf 2056403) (lf 2056403)) (node (lf 139104664527037) (lf 936831191234314262) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1288063580368977934) (lf 1008923970718318608) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17248559293) (lf 8265096220299510841420) (lf 17248559293) (lf 17248559293)) (node (lf 7315693637) (lf 1062946278210371592) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 114361021104184) (lf 3309861) (lf 3309861))) (node (node (lf 15637749897) (lf 7379472340983537303592) (lf 15637749897) (lf 15637749897)) (node (lf 1679437) (lf 1071941932861472780) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1153055654421626892) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391835) (lf 1098987168514752580) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 9076843028238220197958) (lf 1138821)) (node (lf 11068532865973856059404) (lf 9150449844055423057960) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449747527) (lf 1130534357884059662) (lf 7449747527) (lf 7449747527)) (node (lf 16040902830) (lf 738668407972724750) (lf 16040902830) (lf 16040902830))) (node (node (lf 2885804043) (lf 954870335600754742) (lf 2885804043) (lf 2885804043)) (node (lf 93091568025198314593337380) (lf 8264952088618760306734) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164807) (lf 16845766712) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775538359) (lf 81368424316948) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12147925125) (lf 810743593928343568) (lf 12147925125) (lf 12147925125)) (node (lf 2056347) (lf 8265006136212335362102) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 1130537660848177232) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 1153049058022850582) (lf 3260675) (lf 3260675))) (node (node (lf 29139809902597) (lf 7084324430306089467934) (lf 29139809902597) (lf 29139809902597)) (node (lf 6912794631) (lf 138553498501216) (lf 6912794631) (lf 6912794631)) (node (lf 15638257863) (lf 1153055654153191432) (lf 15638257863) (lf 15638257863)) (node (lf 3277113) (lf 1044949474571255888) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 1153055658985029712) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 136350717116456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223377) (lf 1130533258775068692) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 891790796243009550) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552835717) (lf 963882483530252364) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508503) (lf 8265060175009817395246) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967255) (lf 138005219508342) (lf 8120967255) (lf 8120967255)) (node (lf 8121147449) (lf 1153035863748902932) (lf 8121147449) (lf 8121147449))) (node (node (lf 14429642899) (lf 900819985864507408) (lf 14429642899) (lf 14429642899)) (node (lf 12685058221) (lf 7822320312737077985344) (lf 12685058221) (lf 12685058221)) (node (lf 17248821471) (lf 140754334613612) (lf 17248821471) (lf 17248821471)) (node (lf 3326217) (lf 90164517339172) (lf 3326217) (lf 3326217))) (node (node (lf 1026915284316102788) (lf 8264952079822667284510) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7047028807) (lf 891797947497889800) (lf 7047028807) (lf 7047028807)) (node (lf 128108608430249) (lf 1153011673955860492) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227973) (lf 140753864360052) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543626759) (lf 112163272884240) (lf 1543626759) (lf 1543626759)) (node (lf 11745452175) (lf 7527091331768779194412) (lf 11745452175) (lf 11745452175)) (node (lf 15034097868) (lf 1062934734277804054) (lf 15034097868) (lf 15034097868)) (node (lf 112434528969722038816768052) (lf 1153030365788028942) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 96217938911367) (lf 16913031292) (lf 96217938911367) (lf 96217938911367)) (node (lf 66524816023607) (lf 138550143057966) (lf 66524816023607) (lf 66524816023607)) (node (lf 680011) (lf 17181139000) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 96767090032662) (lf 2072827) (lf 2072827))) (node (node (lf 1237129) (lf 963880277192015888) (lf 1237129) (lf 1237129)) (node (lf 12819226783) (lf 7822338331533634011208) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 9076437670186895654920) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 8781587017975575740452) (lf 3440925) (lf 3440925))) (node (node (lf 1384489) (lf 7896161313535881281566) (lf 1384489) (lf 1384489)) (node (lf 127557309112518) (lf 1130484879725854732) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040943787) (lf 140746884153356) (lf 16040943787) (lf 16040943787)) (node (lf 3440975) (lf 1099005860212703288) (lf 3440975) (lf 3440975)))) (node (node (node (lf 22541129293829) (lf 954870334661230632) (lf 22541129293829) (lf 22541129293829)) (node (lf 16308936883) (lf 9150503889449974857772) (lf 16308936883) (lf 16308936883)) (node (lf 5704818709) (lf 1130517866685792292) (lf 5704818709) (lf 5704818709)) (node (lf 134705544077493) (lf 792723704303091732) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1543675923) (lf 954855485616750608) (lf 1543675923) (lf 1543675923)) (node (lf 417835) (lf 7822338320538517733428) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 936857584546742342) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513899808129212) (lf 1044917583901917206) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613777367054) (lf 1117015860944044048) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 117661435084876) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 140746615619592) (lf 6778560549) (lf 6778560549)) (node (lf 3375405) (lf 135251742343224) (lf 3375405) (lf 3375405))) (node (node (lf 128104984289417) (lf 9150359772062875484200) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928820162573) (lf 140754333827084) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 666610814739972110) (lf 139104127393965) (lf 139104127393965)) (node (lf 3408225) (lf 1071971067906097220) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1153052359779008582) (lf 1204359)) (node (lf 95119232770189) (lf 7896107275837910876200) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862215) (lf 738675560972320788) (lf 7449862215) (lf 7449862215)) (node (lf 7315726417) (lf 8560027918612425900046) (lf 7315726417) (lf 7315726417))) (node (node (lf 11476787339) (lf 13087801408) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 9150404811357684154414) (lf 134702322573477) (lf 134702322573477)) (node (lf 122609976533143) (lf 138001998282822) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805995245751) (lf 1062930883168108564) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 954862087049461892) (lf 1116988373152940048) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575917) (lf 109963377180726) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1130534363923857512) (lf 6510338135) (lf 6510338135)) (node (lf 3326211) (lf 1153055655092715542) (lf 3326211) (lf 3326211))) (node (node (lf 88255274378863047984037892) (lf 7895981169550786134046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044231) (lf 698139315229851656) (lf 127008023044231) (lf 127008023044231)) (node (lf 1958119) (lf 639588116658765836) (lf 1958119) (lf 1958119)) (node (lf 3473723) (lf 1107999869354557520) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 1153055660595642472) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 7822203208151649861676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388905489) (lf 1130538756333289492) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 1107963581578018830) (lf 2007157) (lf 2007157))) (node (node (lf 112161729912970) (lf 13691805772) (lf 112161729912970) (lf 112161729912970)) (node (lf 11437512781245968695318) (lf 8265096203806836424750) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8120868937) (lf 16844881976) (lf 8120868937) (lf 8120868937)) (node (lf 8121032761) (lf 1153049057888632852) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159239) (lf 1008906378532012048) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 7896125303430559924288) (lf 1564735) (lf 1564735)) (node (lf 17248821457) (lf 140754334629998) (lf 17248821457) (lf 17248821457)) (node (lf 3408145) (lf 140748494667812) (lf 3408145) (lf 3408145))) (node (node (lf 11745435783) (lf 7379562407478526738462) (lf 11745435783) (lf 11745435783)) (node (lf 57729796874309) (lf 1062934733338279944) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 1044931879969292300) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162439) (lf 127550328700984) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 136352529055760) (lf 10134560903) (lf 10134560903)) (node (lf 97318524526761) (lf 9297978762848117375020) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167571) (lf 1130537656955863062) (lf 5839167571) (lf 5839167571)) (node (lf 136905641320629) (lf 1153035863346249742) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 95668115988618) (lf 900806791724777488) (lf 95668115988618) (lf 95668115988618)) (node (lf 66524279119913) (lf 9297978767246163886132) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810635) (lf 114359611818052) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675216444) (lf 1044931880640380950) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269907) (lf 954875276826345488) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 9150539933640156676168) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 792723703497785352) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 8707908128071660404772) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999369) (lf 9150548917749667250206) (lf 57728185999369) (lf 57728185999369)) (node (lf 127557309112456) (lf 138000521592844) (lf 127557309112456) (lf 127557309112456)) (node (lf 8389501035) (lf 8707800028486463782924) (lf 8389501035) (lf 8389501035)) (node (lf 3424599) (lf 140753326932024) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205152082650513412) (lf 918841537910636588) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1089971177462849682) (lf 8265096202707324796972) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134155184283858) (lf 1130533259848810532) (lf 134155184283858) (lf 134155184283858)) (node (lf 9150688575524852891828) (lf 8560027921910960783380) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12013723795) (lf 11274616848) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 112162266251316) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 1062958374113345606) (lf 8389402717) (lf 8389402717)) (node (lf 141304224555201) (lf 140747555242006) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 14966579343) (lf 16643981328) (lf 14966579343) (lf 14966579343)) (node (lf 1630403) (lf 8265105231896812109908) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 140746615717896) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 127555160834116) (lf 3359023) (lf 3359023))) (node (node (lf 3154468875) (lf 8264925063722461151272) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947084) (lf 85221681070094) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 8707529813608332689422) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3539297) (lf 140753058463812) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597587) (lf 3342709) (lf 9003056057440805912656) (lf 1597587)) (node (lf 97318390243469) (lf 112161460944936) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920488879407022094) (lf 85222083723284) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 202317388120144) (lf 96766553260046) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1140957195) (lf 954873085252239432) (lf 1140957195) (lf 1140957195)) (node (lf 846776247694688404) (lf 7822284274044454305838) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108007568553951382) (lf 138004279984232) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117028513516011702) (lf 1044916484390289428) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 30238650327047) (lf 864790088797028368) (lf 30238650327047) (lf 30238650327047)) (node (lf 499765) (lf 8265096208204882935862) (lf 499765) (lf 499765)) (node (lf 778271) (lf 140754334580840) (lf 778271) (lf 778271)) (node (lf 3482023) (lf 891809494249029668) (lf 3482023) (lf 3482023))) (node (node (lf 95119098552453) (lf 94568603549726) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466154191170060422) (lf 738675560167014408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 1108013063494090856) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 1153055660864077932) (lf 10000375941)) (node (lf 1360147563759878158) (lf 95669054717996) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 6510223433) (lf 96767426347030) (lf 6510223433) (lf 6510223433)) (node (lf 68727597867093) (lf 1044913185855406094) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973575) (lf 14228676692) (lf 1140973575) (lf 1140973575)) (node (lf 12819292311) (lf 8265105211006091182126) (lf 12819292311) (lf 12819292311)) (node (lf 1549304248956272724) (lf 127553751547960) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 141303956300009) (lf 1153055654958497812) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 118208171532435) (lf 900825483422728208) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 7896161332227578953792) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 140753998405750) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 1062939679261229092) (lf 3277077) (lf 3277077))) (node (node (lf 12282355847) (lf 9298023791147809767454) (lf 12282355847) (lf 12282355847)) (node (lf 57729259970569) (lf 1098963530357309448) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150634525732254580904) (lf 140749300662284) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 1044943972181000248) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1171591) (lf 1597456) (lf 1171591) (lf 1171591)) (node (lf 97318457409704) (lf 7896071249239915102252) (lf 97318457409704) (lf 97318457409704)) (node (lf 16309215443) (lf 138000521789476) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028053) (lf 9076870019049658892302) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44531361898509) (lf 1116979577059786768) (lf 44531361898509) (lf 44531361898509)) (node (lf 11511308769138242404392) (lf 7896071253637961613364) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827019) (lf 129752774836292) (lf 1827019) (lf 1827019)) (node (lf 141304224719037) (lf 1107982275423682582) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 156136825651220) (lf 13690830864) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953575601) (lf 117661166649416) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 96766150606856) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 1153055656032239652) (lf 3490079) (lf 3490079))) (node (node (lf 11342749833) (lf 123155906297886) (lf 11342749833) (lf 11342749833)) (node (lf 15772262603) (lf 1130512367516958732) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 1153049057351761932) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277145) (lf 140753998102584) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13490004103) (lf 1135014320024813612) (lf 13490004103) (lf 13490004103)) (node (lf 29140480991253) (lf 9150548925446248644652) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 1130537657895387172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528440377399) (lf 891809493175287828) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1220629) (lf 900814488306286608) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 8265105214304626065460) (lf 1564843) (lf 1564843)) (node (lf 761941) (lf 1130537660177088582) (lf 761941) (lf 761941)) (node (lf 141304157438144) (lf 9076689879462610255894) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1843393) (lf 7084306415907579953182) (lf 1843393) (lf 1843393)) (node (lf 42336097181701) (lf 9298167936022699835476) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449944167) (lf 8560226073697495678984) (lf 7449944167) (lf 7449944167)) (node (lf 3522863) (lf 17181311044) (lf 3522863) (lf 3522863))) (node (node (lf 15772000427) (lf 7822230227550390878248) (lf 15772000427) (lf 15772000427)) (node (lf 121510062301325) (lf 1130512367651176462) (lf 121510062301325) (lf 121510062301325)) (node (lf 909419) (lf 675618013994729486) (lf 909419) (lf 909419)) (node (lf 3178857) (lf 140753461166148) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p35049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8c3ec48098a1a11e23ecc7070e9a267c4e6851909f20cac20d90a50f9617548638725106e1b623ebc51909f2106c87487ca8fab16643e7c37707411e2e26684c905da0b8c8734783a1ca14a2399c1fb214a0c441fe84ef0c6718cc07d82768e0f096412d897a8d030ddc313c59d0741133e2ce81cc87d305ec4c243dd8f5a20d43c642e98a12111c20242b7904a1cca149c3dd07d2133c26684c901c601b43838293056e0bb417482e30096189c34086d9106e20e4392871b0f0e203c85f861e8c4f0bb417482e3009a012435b86af0d6a1b5c41b88390e4a1c6c3e58817101e107c313861f0c02159c82a474d93be05ec5a4473f908a1f2a391c80b0e7d1c8641288088e1b07840e5448d8c5219c215bc2930e0e0fa407182b70d6e1abc165848c8c371424202448d87ba0b8c036804d009200240008723091a187c2b390ef0bc1123626784cd09920b8c025804d000a0004406880f0e4a1c6c3ea874d091a1c340af42b785261c1c1ee83e9099e133426482e901c601b434082e905c6012c02680090002186c15b87870f161c94390874b0fb2057c246846f0706435425e461b85d20b8c00280010d521aac341861b0c3e15bc407871b0e9a1e0c0af828f0e1b11bc08384bd0d0b434c39e46818096013402480090002159c1c287ad0e161f7430d82b70f0e1e243c587250e3a1c8441687cf0fb2107c2468611097a11b435c461b8cfe1a0482a42938d0a0ab403683e90e0e438c236846f07ba133c26684c90672038c0358009000e000430d82930ace176c1c287ad0f661c2c38a878d0ece0b840cb90d0852701b4871846d08de0bb417482e300d6012c02680490db61f5c41b883d083e1c9438e86010faa205c3c2848d0c4e0a4a30dc06d00d6038c17182e905da0ce426684cf07d20f743838685055a42e4386861aa173438c236846f00960134024880d101e1c9438d87cb0faa205c3c1841f091a189c3008293898641543f0856f0e2a0a4c3c882e08e1b01b41f490e308da11bc26784cd00d6012c02680090002159c1c287ad0f5e1c2c386878d0fba202417084c30bc2123410390b88d0b0ba426684cf07d20f7438386850ace158403690e308de132417180e30c3e432c40750f98a1643de19890f58d9e1bba871c0090002131486a83828d0f20d43d6468580da012c026800900020e143d6870b0fba130c87186870d0a4152879c59d0395186e30d861f21e3180486250ef870a202441287aea1730a4c85c87d4a1db42543f750eb8e3e1f423b8c83b0ee143a639287ed0a51439e29486d921cb418c3f747d785da0b8c036804b009a1f2c3e787250e3a20dc3eb86db091a11b486c50e3856e438c246470789921c1c39287ed2091438e3ec87f50f151c1e26487070e3e1fc482450c184b60daa408c009000e00042b7838503321fe63d987eb0ecd1c1e036806b07d2038c26484cd099e0f748608049009a1f2c20f8601218a205c3ea82ed05d2012c4088707055a123486c846d0c4e1fe482a50e18a22102a86fc32b214943762ea861ea1b716dc1eb50d9801200041c190d7898243563d690d3906a1f72868c2e905c60a4c0af90cf8f0a20c43a750558012001c00083850a8641543d54707902201b403583e901c6132426684cf07ba4304024804d0f96107c30090c50f0e0ba402582b70e0e1fe62b3861e8e0f01b41f480e30992133426783dd218218041718009000e00041c287ab0f5a1c1c38587f90fba150c34284c108de14a4866c7ef21971c6c3a6815ea19316dc36450c793ca17bc4cf50c5801200042b083850b52430e3d688351001430617682e9009601340248009000e000425a852907061fb43f887ab0e4a1c7c38387870f96205c40887f9083e180485f861f0ace150c33f86270d6a0ada85fc6b70d560ada39dc15502b2034a391c0a3209e039c26384c90e761c8c20d50bd8c820c8436b50bb8f0a20c441e50b9908a1e0285bc58d0b7142d60fd85ed2167068411845c38a8a1a722e0c5c10a8a170a858c54f0aa6181a857c5450a8e181a856c753108142ae04e85d5214942a62c9869ca14f1c7c40850818646420284dc31f21351c8e39187d2a14b07ec11a50a387c213ba850c6cf066617bc378509f8b4a1872307c6cd0c1d427602a8087001e034a84dc6cd0a0a190436b50998e3e1ce407350978f3e425641d874ca12741d41aa476d865e07ec12b819d2122100411841f98e0e1db40fc5091833a0cbc117508f8f3e423641d8782a1170de41bd84eea11321340105085815e069c11b499191fe2644842907aa10f03fc31b847aa10b030c4c850838bb6083a840c5050bb61b6283fc26b20f141f6061907b8a3e417a83cc1fb065e0c4283bc50502bd41d6831879ea0e708d4838c19d04c5183e28286d68c1b18342a6860e81af035c00a80d8a0df0d543d3c7230f4d1dfe391877ea0db1c1c3fc85428ef7204c3bd506b868e1bea3bbc8450eed41a60788020a0cf116423d50658c361b644079063907620e2830c05501a5417e19e835920bb05b482dc79d20b321143ab475f8fea1d7a82bc32f0461415641987f8a0a70cec828c31906b2028c3d281610ea71c843a9504f81460584826c0e720971d3441d873694df412c53780a51211412e05180a912b54126216835d8a3214a21adc35d05c60d6a823c4f90632057a822c3df0805) (ReplayFast.packedGroup 6 0xa5c14d8310981f303c149804d0092390c8638e3a9c87303c149804d0092390c71d50ef80d601b4026804903ca07747248e1321d30a1477f4e438492390a869c1070e7a1e3277fc007000215fc35b856321a5390e0268c0f05263dca607c2ab008e133c15580470b3a072c14980e300d601b402480070002052c6078e431c4637cc718824b03ca07747298e511c2a1adc2bf90e89c8709247ba4685800a0004342473d906a1cf2716c3290301207638a881c981f0aac023859d03960a4c0248eff0492079471f82ab008e16740e5806d00d60a4c77f81dd0492092c0a580491bdd30366078c0d09dd37be1bb8047000e00041d084991bde39047168e111c86161435b90e98ac60a14869c5a90332434686c88009dff012470f80470b3a0ddc024817104a61c9482a8af90742125c2488c931ef63ddc277853307fb18447bc83fd089d11563f587b285270a4c155806b00da012c026804708aa434476981cd038a166c2cb859103ba3bfc77e8efb1d8e434c77250d185560a4c86850e780d2054a22ac14b21a2431c22a473388de1cca342c1070d0a130286cc8350ec5434e356876888ab01ac036804d0092011c6f88e2f039a11bc2cb85911c96115472450d1808e133a863c17101ad41ee31486a0a0ab0f1c72fc58f132138ce07983109beb11bc22a8ece8ed315fc2b08007000243c42d480a7100e065c38cc7190ed125fe035806d009a0124023824b0492392c6f88e2f08de1154724859103ca072a04dc159013520f623784548f9b091c122831088ab002400085610afe1adc41e4293855611543e6829302fa113a3e6c0e300da013402487070f9a25fc1248e4692ff011c3e5497b8ac220f62d490c3070d1f36034804712fe0f5a3a6c46f0d5e1cce05290d88e0f012c0268069008e00240008f811daa0ddc0a5859d1d023d9c4c883a1039611bc1eb8483093207847cb8f210d5e15bc313c4c121aa0e1a149c4550526189c024804b089e14dc1248e0a8c4f0a4c22a814b089a0aac03480470c4e25fc1e94627855601a402383c720aa092424c82ab00d601b40248069008e1ccc1cdc0a504960e6c3838e33107a37d21cdc2ad1cbe1d3471b429388aa01ac036804b009a0124023829308961f3429b85330a5a052c7c6804706ee0e6c4c8858f0fa10a4e149804b0c4e060429b8ee0904b202c3ef480d8c5a09da313c04d029625ec29b85330a5a3e34035806d0092011c1bb83c70c4e1f4624184990922029402387250fa22094277880d15f3026406949a185122be23e8ce831ed23e7c23786af21b1115615580e3009601340248069008e11543e889a1217205c409a907b1c8e42fe1bb839aa173092470149a193423b523e8c17d08a20f9c03480470fa242e41a78155049205e42929054a17301a4023907b826a415639981b903ca1f3c1e947d180d601b4025804d0092011c4d087d09efb1adc76749a182e204d43408e2088ab028c22a499186ee0e7222ac2930556038c04e845512f525fe0f2873288ab1424035806d009a0124034804708aa25fc202837907c2034c723859d03960e740f283d692ff111c4bf82571416260418c907a88ab0134024804708aa26443e58f809323011c02484550a6e26423e6ced306ee1f324c8c04d008e1f2c7c6497f94b60c644c8497b852606023e5c3770f951c1e12481dd03ca385a149c17b013a01b403580e30526028c0528706907b0a144084825855a32ba392c73b17e91c7e14b857b0c5a19e2386c19f00411c1e024804d009605fc38382ab00d2011c38f8725065607ec117844f0e191c960bf899312f629b238fc049009a012c0bf8707068e0aac03480470e3e0cac0fd822f0e4a1c367c083770b3a1c341ce4725809601340248069008e114439287d19da637ec76783c704a63b5c3a68eda8e4b1c94399476d8b2a181a399c1cb0b2216741e94725a14a179c2f6872503721b444128c968e4b42941fc81fb045e1db40cf81b903c20f4c1bb83a1025e125c01081590e651c7e026804b009205fc392883d02ce1d7438f87d10a3e106a41ec7d713311c960bf87248eaf20f43ab4725899a13240258049133e059c3ab87250fda14a4543470784b21c1c12d89ed12f7059c27c851b101d1c3638683d69073106c875875c901f43a43ab445585d2111c22a480d855a38a23a6c6b721e11c6e2e38606855b1aac2c090c48527038c035804b009a012402382930e9a0d0419f83390e3625fc4d080a3131e095c15647d9849237fa38dc0a3154620e438d47cd9da61f2e2ce839c8f17166c0e5474d86820cfc0bd89ad014605ec04e80a506820ce40bf870705da0b8c3a6899f139a1f6419590a50baa1e2c86342ad9ee60ddc156471b9c3e05c476842ad9ee63b447b1859d055a0e8424c8f7c85270d0419f833901c601ac0368049008e203414980a3013a02940be89b712fe26844c789b9088e095c17484559c460f840694293901a0a4c1a0833901c6013402480a505da0b8c3a68b3d0a32203c27c841b16861f2c3e6850d0e4a1c6c3a587e702be134407f845508f120f642287ec9073298c12b8a10905b042c0888020901b05fc406482586ee156240bc5530ce52036024804d00d6038c149880c901f0bb428c84f308d3106c3e6871b0fce11a4268480d81460d0419f809d014a05ec40687d7134d20361a0833905da)) (q (ReplayFast.packedGroup 6 0x1c56367850f0cbe1bc2377c5110ddd1c2e394870980161c2c38447118b9a0f92313c0650e21002600480010c4d1c461bb84990b320e821eec4991ed90ab67b486af1f3d0a4e35b86ab1edd03662ba81e10b7901b62b18196800f012c0268049055a03647008ed30492001c3068efc800f0ab402580d9009a011c76980491c0209247d58efb000e1adc7724007855a012c06c804d008e3b4c0248e0104923eac77d857f000e3c041b48262800f0ab402580d9009a011c76980491c0209247d58efb052601ac036800700020774763878f1dc90366156829301c601ac036804b0092011c06c8ed5217216747d581c91e0607747648ee70d6e0f743068f0488eb1c543a043dd9e0615fc2b18ee7000e00043884175849a183206cc3dd055a012c02484750e6603643068e0681b311d415683dd008e0124025873301aa026404b80d902ee05d42ce873b03920774267806b00da01a40a9860d18aa3b344088ef28e6709241258e0688eb0f74156804b1db60ab402580491bf6094c30643dd855a012c02387330fb23eac1ee86a70ed211d478747698d4e1adc775847586d214dc38043dd8e66011c2ce87d9039207747d582ad052601ac036804b0092001c00083dd1c0a37e46fe857f0f1d0f7639980470b3a1f640e481dd1f560ab4035806d00960f747718ee90ed23b0a1eec0470fb2035404c80970036003c06c817702ea16741bb83a10e761ccc0e481dd1f56133c156829300d601b402584751d96313477783dd1cd2204600d800f008e16741bb83a102fa25ec15d848f062213bc408850d089d204600d800f022e09e4198881107ce144a23ac2ad00d601b4025806902fa054c4bd848f181e3b1462484ef1dfe09e4143811708ea3bd2607c57f181d25ee162849f04d6116408b47d98e660ab40258049008e09243ec86a71bfe06d44bd8e09878e17026ffc59d039607944bdce050d6e37f23ecc73304921f640da82ad00d601b4025804900d2011c82a8e050afe054c6ff897b0ed211b46fc8e091beb010c2bd829d03611f66399859d055a01ac036804b0092011c3ec81cb03ca077470287691bf11cce2ce8377055a012c02480471bf641541d08ed709063b4439980d5001e006c7be82ad009601b40358ed71bea39942bf897b0ed2119c2368ec11dba0a7408b4733855a012c0248dfb00d601b412782511efa15fc6208c3f218a25ec3b4873307e211b47608e651db23b74021829d0aee06c40d981b504520c4441ec0f310190ab6071804d0092011c156883d1c8e3e040b890209be3149c0c0483d855a013402480471d16388441e8e4b0496165c7d581cd039239241618e2f1c9a16043568e3a92ff16440e5483d907a0ab402680491d1625fc1618e2f0d5e39324bfc83d055a01340248e8b1c4201340248047029637c471786af21de1e2c726483d855a01340248e8b1c42011c4bf8fab1c9238bc026804900d601b40a5883d1be138ee0268049008e38847d58e49052601ac0368007000207747098e2f0f1f158c388c5a91002200c38587110ec61e3c0cb82df040a0d44130497f809a0ab40248e8b17fe2ff4710829312fe0ae40da8e2f0f9a0d8c026804900d601b40a58df104ca087470983dd1c7520f641e8e3a92ff0ab402680491d1638840268049029625fc71d4e8b808e05c48108e8a9f5716440f281c89edb0b0c83d4e8b809a0ab47458c97192a011c0b88fab218e034c128801b02920ae41888f6d030214dc7c64f6d86ce3e32745c04702e240847b682ad00d601b40268047029604ec73f8f650d6e3e0c7c685910a6e072c0f08f1f1ee60a1474588109edb011c0b88f6d2043092406c4fab812e093c0684f6d89060ab4036804d029639fc3998f729d0f1a2c29e85a89be715cc2dd4def8036034a4bdc009000225ea6f6c27306211e3628684088e4b203c0b4439b86360d62156c2ad0b3a0e6a383c7071f8a1aac7e547078d6e1abc8104491a1b21e32156c491055a1674071806b00da012402384cf0396092412581e503ba38c47298e511c2a052c8748df289230ab407184911ee9125e38887df098112460718049055a388c86380e300920ab471181711932326c2ce829300d601b4034824f04a2124416181b505723d9c7cb831106ee011c0a5813b1d020e7c23786af07ae0f747908575092e09e40d68229065606047c8852707e2438a24bc0050002434c16e4491855a038c0368706855b0ab42ce8047099e0e6e1bb804707350ab602382ad0b3a0ff61bb839b82760e82156c2ad0b3a011c0e581dd03ca092c1cd83fd00d601b4024814b1bde38fa1cdc59d06ee011c1cd83a087bb15bc004800108de0a141c383dd05b90e6e24c82ad07fa16740239055073604ec267439b80d601b4024813b008e072c0a5839a87fb092486342ad80920ab470f8049055a16740368377008e41541d08e250906126471486ab02961ccc6f642ad8b3a0ddc024804702e2431c57c87250742094c24b8491055a3dec64984ef0a6641541fe8f768fa30d440c0474d90161e3a156c0470b3a0ddc1d090c704a605c424c84970906011c82a806b00da01240a587d10a661d341568f6d1d0e3eac35687328e9b3a0c7b4874d1f3d303e74590c4855b303c1568e8b87ce113a607cf6f107a3a2a149c04b009a0a4c6078eed05561f660258049008e133c3ec8ed09c87) (ReplayFast.packedGroup 6 0x1eb488e8df31ea145961248faaa2c7154401051619e4244f689e8faaa2bf05c4156515d8f5a20d43948076a2a300ac79d514d891e13ba078c03f016501ee7a5807b229a03c42c89150a29b4534078c0f11eaa3cec360856b1ea1456e0269132a2331b7437d40f181e23dbe2c7911885830aec160831081e303c47b751198ab6128c2dd4f6f9ede156c7a1804d22313dbe7a685671e7503c62c68f6e80f73d2c078807aa247012c8914ee98b123ba28acc7eb1051455e2b881cf0b7545562c685baa2a700ac236911d0c96207640e87b281e303c48a6858f22a3073c0e48f21049238540248f3b005601cc39488350f5a44748a7cf510d823d521d0c58f06ee073c0e5869507414536078858f039e072479082491c2a012489c85731e763d44891c02b223a446e1c280729dd301341b884871dd20e4287fc09101a941ae2a485ba9dd31edc3dd883310161c9c3a380730006049a3dfc01b017103c67a181cf1e42164489e81c880f73d2c078807b0f7d1a8e79d836f0056446a03dc07b00f21ca441a87ad1e7600ac7aa836f070e11b43608f5080f73ccc03c8729106a1eb43518f530d5e163c2b88c6f18da3ba415584cf0396079479d836f005644741c38f5108ce3d548a691230dba08b410d90ff20d60c4203cc079000201ea774c7290e5a20d43f587ad0f220b7413c8ee906de3cea774cf3b005644741c38f5108ce3d5436e85fa8d473ccc3518001009601ec764872909320b0c41a87ad1dd11a8e2b880790e521cbc41a879b0f5a1f8c8a786a31dd2120c26084671e7600ac88e8f51226a3d52351c0790e5a1fac3c88729106a1eb415582dd04f23cec1b786a2a29f15c435a8f551ea244d42338f3b06de00ac1c3514b8b8e182a3dfcf4b229e3d0c02680790e5e1e6c3df91332295453e7a585911e8601340788571223301a403c872f0f361efc8a781cb223216e28a7d1331ea616441b8857105863b2424383910b0e3d3c2e38ecd036a182a8a6d1230dba07ec84885faa23f447c2f851358c521b7433840f19e9603c489a514ba25e3d4a078cf331e9a03c425190f2a28f11b479d5143a12a1d628a0c20306213ba62c786a10c52451a078c2ab2282450c7648f3b005603c403d83859dd21eb2078c36f00560e1c1c2846f00f6119c1f88e750e5a36ac07887eb007e1e4416e8279022d450e155804b00f21ca4397872d0e4e20d43cd87eb10661eb441587910e860b7413c914322923d4c344c4891eaa1b047a886230d11452635e91479ea23cec8a2c02b2239450e0258f3b06de00ac1c383850d46119c23783f11ea639d46d58489007e049c07681168d4700ac1c3911d08ce3d442b986a2a2831a9c35a8f510ae644e4790513f8ae619da89ad1351e9544f6898824922773d3c20c8e14a273164489bc1e50b753dbe7a1804d1ea63dbc89951359e86013403c872f0f361efc8998f530b2244d476482c30946072a89ac371090e0e442c38f4f22623c82899c3710b1212141c8513184963eaa897c6bf1ea944ae89580591ab144ae895912d83ae3cca895c3c500ce44ac7a1858306e2011c03b872f0f361efc1c88063090e3b22895cf43004e39d42c18371008e3ccc35b90f10ffe20cc3db8391090e052c764512984460854188512789be100a892c5611e7515762ae85a8a2471b74890c5f3223f154c338511d86de15ac88dc46d070d44661ea84a383ca3c82250c4a109ba128a3e5c0670f95445e22c849ea22b054473a511388de0e1a888c04b024e000c03b510f807e4192886c029004a36aa885c3710722049487e87baa21316242458390a20f43c40269105900a01dc881c7eb0e5944062cc805b073d38ee0c18e3aa1ff19c413785fa87330ddc1cc50fd90161d1a154c06107390a9615482f5054943ce03390f292fb04d4292849e835701040d5467b818603144be46759b6e36d430a8dba8bf719ec2a486748bef17ec2a385f6a1f7111c284840c8ee7204c3b950f18b0616a27e4c0910161375e3148672814f029c6eb4e539f92394c87841978862065a878cfc91f89394e35a901e832f03143028e52805f060c0178207032d3f2635b86b11f9143be31490a8a1d3024406850e38d9e1bf2869c4e106211a8e31486768d3f1a7c2a786a29f273e447c986111f1d431e2cd81cc8e670d1c39950c581aa07f404882368f330bc43d487988f1320c43c450b9846208e40fe80b2a0f71a7434d82c30939419604880b2a04305640594fdb88b618d27cfc83510310ab604880d285270a4c1564f7d83fa00827b7cee300f13db635886b71fb53c1612682629e071d9440dc80b10353bfe13583109dfb165c2ac4e0780aa381a320c641125218fc49246418c8219144b14ef580ea1d8e3b18ee9906a1ca2772c0751dc71edc41987269bdf005c6f74edd99960a1461a4ed98d9a4192766c58b0b7520be0c187f903351c7638e882e9d8b0dbc1c24ec390661eda745c4db09da1012734c183032d39362c585b88c571b443154e4b86de15841db83848c5718ac2774e3b850a158c01981989c5f15841dd85a89c0f07ec04b80d09c0b19b43764e0187b613d41fa40bb826a14940bc40b7816e003c05d4dff8a1a10126fec343019605b21cdc33b0735303e33486590ab1204619285df0db11f6618d84f70a2e1e3e294876986b21d063f987f50f491cce0fd825904a9))) (q (q (ReplayFast.packedGroup 6 0x183a372c0630dc920862cc882098df017c8b244cf80ce133a24ac511214101ae24a814f00d531b609580208f6f078c043474987761d221cec7010cbe1bfa035cec900d6014c7a18495009e38542ce8f21047301640f18249039101ae24a80590f6e01ac2ce839c846708cc17b82388947447486a84c486cb0eec251406b80d63c843db849503c643cc1558ec91e661adc79d8f510f6e167424a805b03c607241258f4f048a43cc6378c6d058201ac3088f4d1eaa08941b282649ea33d4c24491489ceb016c4c84dab806a128a6acc595132120ae131907904c91ee61a5907e8f6f12540a887b688130f8420447b79e8601ac79986b7075e39d42c183710f723b2424383910f6e20cc3ed84c108de3cea3dcc14f09291e2e2e385588e9300d471790c309451b96161878a8d471c243dc449580d6356489684948c573dbc09344959ab201ac1e2849489470dbc2b09112892b1a8c2418f211ab201ac79986b7220a1254023804b00923b2470a859d093209247a981cd05560514415879b0e5e01e400390e91b551256251814b1e66441403386a300d63ccc35b91051ab23b243a48f530b32123c24a8f2118de31b4315857f1e9e092c0e686950c12173c2e682c109de3d541b186e50df518ae315806a900f05940c044a39e6644146ac806b0d6e1a8c2418f211cea3ba4397879b0fc6201c25184c31ea2149c0a9849900ca3d4c2c0882b0aba0aac7a690f30b3a073412d8f550dba1bfa882cd5900d61adc7a18583009a18ae3158f3a9e97425c1a942df86e20b7a315c02b220a38ba07cc62b09de03e42324aa7844e09923a4c4890e911ef600d81168d4720d46ac8f331e861a8c76487bd154e3d4a3dec04d00d6160c35b91330f7a1fac4028e2f1e752a9e7a18f2122224452351cf4300d6167c1ea8f21090e1a8c8888aa68e931ab4157874910571604415438786de0e1a351c23b00d6160c1b88d59009a0e443db88330e4e01e403b8003221a442c7a5816501821a8a892c5932295448e06e8074a22b018c16190c6a2230924125913a9e9701ac892912a9d0f15dc89a482b900e20ac74347498f361cbc3a491109dd3009c03b4b1580c21f3a41ac0670d0120a624a914c873b0ddc1ce482186ee019424c839e8fc3143423d439d87460e72035cf4b0fc2163c1bb806b0746019c1ce481983de16f23f0cf4300d60e9c79d47df83ce16f23c9c56b08e6193a094c8450f260bc2035c06b00ce01ac0948f4a8e8f03bc3a1c46f006a041a251c47109810e86314869a8253016403183d11ab23ccc7a184a307423d0c7648487008e017c70a85c1225e3d4c250915b055e1eec58a880b037e1d1c55380c102510e8676480470b220e842df86a70e863d4435e8f53055e3ba23a1c48706e2451c26087dd0fbe1f6c41a880b106620643dd872b0e860e4403c80730a7614fc001864f0592049a1d0c5731e76448c7a8406b9e9601ac6ac848107411eb61b787ac874301ac6ac8f4b029e3d0c1d08f3b010a3b24029848710421f8435391488fc33ccc7a183a1010a3b24410848700a63cec1b887e122292086155897e8fc344fc03d855b10410e861d0805303ce021c01d8f3b1cea1f8435384870b22072c155913e8fc3079c043803b1cea3cec0298371090e16440e585bf0556156c03d448186ee163c1e5839c88fb11f426a84808f5b11bc01a84c10fba1f8441a87eb0f5a20a41c3853d0d15452688a913f81de11bc09384c11edf1d243cd87e290471a5425048218d5e44fa3c8c4e509be126a351d0e91c290e860a78ec885bf121c1c842478a921a6a03dc03508de03bc1c381270f5601be419874280d73d2c03d91671e663dbc353882300de31bc63682df039e01ac79083a11f5643cc12387910d463b223c8c2ab1ea614f429d811909120b14345826b04e2208441588330f361f6c3a484c1024e119c0778e750e5b00fc08b42df9ede208c8a8806f0a7a14ec8a48ec905be453c03b42df8d4e163c6378c6d0e5a1fac3c88f2103ca3eac0e5824705560ae489482df06a209928a4c6a722a2012c03b872f0f3620ac8a48f53055e122434551498e5220d43d69148a2b316dc879514f8092457c70a4f6f80de3dbc411513d8f7a45643454823a2c23d0a344c5910b7501be34481cf18de31b4790859122d63eac0e58dab048e01bc351c2b90f9a44a48b7406f8d123c848988f4f00de073c89e8f4307423d4c2c2859103960aac3538ec90912453c311868b104620d43d686a28d133c848b486891e6545a602491688d1345ac6d5806f22c23d0c8a8807722e63d4c39687eb0f221cbc3cd882b0b1e128c79086a718de31b40e58fab05560d2c16f83510d123b2415c9175a2520992344c6a70d1145ce39488350f5a1af43518f50a2e31eb423788350fba1312037c06f22cf45ac6d5513fa2aa3d4a3d9c0ef024d01be8b3806f039e31bc63685910392072c1a58f21226209147a78f3b22e61ecc15c917106211ece7a985851d923d4c24482ab1e660b14357826b04e645d43d987ad0fd620d441487dd0d161304311913ea2eb0dbc88e8387227f3d44233913ea2e716440e781c9048a072c6378c6d058245c6111916f86c609928b3d167009601240038ec91c2a457c6d55167a2a2459a8b6c17101a545ae06e8f2122d3459470a5167a2c23d0c790807703ca3cec2c78729106a) (ReplayFast.packedGroup 6 0x3642de90130d4e3d6c2ad857321e640f415582870332124624882dca30f10346c48049230b31bc72d5183877a3fea8c0d027207631bc2098e5aa2ff05c402e82aca2e745cc81d517d874610346c483b1202645ee2c785bca2ef018c7ed5173881a36248b9901322f6396c8bb806708264154813517b80c2073c7d3824922f316740e45173881a362420c8e5b22e645de81981d71fa945ce6378fa6a2e310346c483ab1ff545be10f91509dc73b8c039516b8e0a1cc40555169806a0a140cc51678af606c2868c0370752066486890f0a2cb09ac1a582c4a2c3134c24f515f865e42928adc11320cd454e09780fca2a315d40d7514f806e15bc8a682850f6a1c640cc514d88de0e1a170c49105c110362068fa6a21b121c1d683909fb716442ba8e13839607240d887b9035d10367a7903b081a396c7098f4f2076078c02c8fdb1bc200e404383cb079240cc30a90269fb7078c87982ab00b2054475d840d1cb6022c016910d079242fc0438483007a04ec7fd8f5b1e220dbc0c1804f01de3f6c093510d9e9e40ec2068e5b0826409a782c21f035d120602d84809d0f0b7c2438497892e1eea351c0ef011600b41b886a305bd384e20c90129a5b016c72f440d9faa10340e780551a5a34a47098f5b007a08e41248545038a06bc0d8826b043a084c188834d01ad384e0e98e12881b078c0a88ebb1ff600d4206803d1eb615bc7ea828503321d9439187472299103602a808707461034709cc6f20651036206857d047110367098de11e0a409c2068e1721863a1a782cf05202601541e487b69e0b160c8864e139e0a384c8134f058122015478281cf229e3d6c10f80d302f609928a7c1d31fa93c1602a80390f6e024402a8f05207615fc1d183c920263fec886d10d1d860b7c8a6c14f1e2144362b087ff1c3243c27a3c53708a13c1612680d49d0f07a47ea8f5b0d6e158c2d44e1b8b52386635b8fd49c27015430a903b1f4e384612690fe881b185481d90411f4e0da47824407880e135c2064e0f806a44324b4c96912de129c4b04df984a6165c0e64deb84a63a1a03dc0591e8e01ec3408e1291330da40c0407b9e8e22641d1808500f638642c3814f1bf2014c24382df0f7643f402c81511bd6383c3d982ab055e072c2cd8e1a80f702141b880590746165c0e582ab02a2053c6f58df900a6121c3d990fd0f760b7c29d807b1c210b7e02982dea297194c2ac47ad8d5e1eb28a4c623223a1a2c3f387b0a28f0d141b5513f8ee60bc289dc487029e3b0289bc6151e4d442e135829e9e8f442c7a3512f8b3607227a3cf47225e3c7a89ac2030ab13d1e02c806b03c63ccc3408f46a25f0164340512d8cce11da895d0af1d9944862c591138ae216ea888c3eb1c9544362378382a217104403551098ae6163435e85baa20f20943dd50bda266121485e5105a1621a92880c50b0dd142f63dd8825098542d62ca87ce9e9b45c43f44f398a0e11e208ec11d0e093cc686a83809d8f14242014e73821a03f270bc0311e9938162b583869b2712247954899913200e46d490811c0a053c0358d931bf2385c7098583090e014c1c887bb104a39cc222894e9ce7130c35b8e0e9b2701648408899007201ac04381e31b253816702806a9b53079c02c80869b27104478f4b518b1a1af41d0489d84e203f244cc14f00d6381444c8d931c2237e41f690811c26121c5a881511bd611bc8508b54913301ac702814f1e6241fc0a88ec7009e01ac2088f391b5239cc1b7803101160fb4077846f07061eac3828899113a4286286908388f213942024f3180d63814840815108223ce47a28da91ce63cc40188f4d08de1adc3d88825085a13127a7c1e300b23cca763c4111d8d3816702805b1b563d3a840c05b217d41fe02d8daaa0f7162c2de4f478822104c7a3504f87c2026a635cc6918d613ba7edd0fd00153dbe34383829eab0fb47624f538ae216f27a8c7050f553d3e1e083b51e790e7e2ca839e9e9b0fb47254f438d9618a43644e4da15e393279dc2ab0d493cce1258e878b2e0722702c3b5075a3ce2700c723001536ae2c7839e81f3422c07c48458b3641ea41dc3bd22a520ce1d9910690630c8c8274827864a420a409c571226d20461b8910880db060c036480b8d9a20423fec6cf1c091fee2118e008db71b3436d4195830606520cdc183033506660c1819887030dbc1c0438386de0e0a1c4c36f07110e461b883908feb095c85a47f38d9a42023f5c6cd21791b5e36686d68db31b3436c47e9877636aa3d4c6bb1d0d1d563d487548f8f1fd43f9479b8fea1f1a38bc79b0e2d1cbe3cd872e8e271fac38947c590261f123b5c8130ed51ce640987388f0b20c43c2479590761e52387c83b0e1d1f0e41d87c28f2f21143cb4787908a1e1a3f3c80b104d1c1641987048a871ff42a147e58ff6150a268c7e909a11e5e3f284d08f2b1f9c26842f18f2e0bc2387c79505e1002e387800a8e0b1c1400547138e26002a38bc71700153c8636e857722413b261bb91009c770ec48ad42a986ee0aa22b4c6d11fb500be2b4802e8177055405d471186f21c42377c6cf0ddd37f628f8dfc9c2b074c71d40d98b22036207ec15701f918d6368863487cb0de41f245d38da6174a376c6cf0dd91bae36786ea8dd31b3c374439f86ee0e7a232c37b08c905e60aa81788de31b3c378460f864e)) (q (ReplayFast.packedGroup 6 0x11bc00387290d0e383c0f080a511dd485620c8bf4943b00bc2b88a1d079a16443ef4a1d992200ec60d846f09d2136c23c8bd519323a2c1f681e7143900be0178c909c330744645402f97aa328490a802309da136c274856707e2102c017820718ba00f40218ba3183611e41de8e1908de1ed45a7872f0146001c03981cf009a012c64a8c3f0d020e4c09d81ca805f136c276840b17aa32841f8921505f20c2c11a802f0086486a911c04d01c601ca90dcc1b09b613a490d402f89b613b42058bd519420fc490a802305f20c2c11a921d174631741f885671916074401789e90ece07c422a8ec507460eac72f8c94a43b317401d8c1b243a0a14645521d85f20c1c90e5221905e3b1290fc3a300f1487614f8a44a43711e42378a6a98fb32143608c7ca4332eac01e8c64a42f16440e4521597aa328417c830b046a13b40ab84db02b200842058c9107e221dc051884ea427055c0ac81af0a960082908c33d06ad1ff628783310ff9125e24284972265483e0548160a41b044c0a94953896612d44a9520b86f60ddc24e47898a4a1a540a2849e85630ce415883570f121e82904c115240f199c23e520588b211e2901c29d036548061bc8402a3ff13d41fb51fd8cb619ac2ac51fb8a2e2d128fcc54f0a8a19da8fbc3d707a2163c3e751f589f247a28f9c42f0a3247c627c91efa3d247b68768528a3d70e4c1e7421189ca137c24f420d84220b9410651e98646028c0b051e78a3627028f2c451080d478e7f58d7f075640128f0cf63077a35728efc5c907c947762a98678836715ec0d951db8eee08f28ecc1890411475e2cd81c6a3ab118407e51d3865a43d28e8c05f03891e163c2828ea39f15e40d7477f84821dfc20e519f81fe467a8e6c5010db1472e31784648ebf1d7c120477d8af206b23afc75f0ef947263bb8240a38f07d4107480b8a02202a85dc64921750fde1ed83f6a38b1bcc8e1c6610dd9470631b860ea2e7210c8b951bf8642192436b51bd84d60a8a8dbc65f236d46ee2d28f6886ab0d548dcd0750db146de19986f322bb142c37643f3a2ba0fca85dc32121761b5a0b7c3410a3a048c341816f056a1d6e3c4875aa36b117407e51b3845e46c62bc81b0a35f169430f51ad864e14148d5c5d50db146a60ce91a5234f1b7411851a5833a0a828d1d0a70c39468622c849ca33f18dc151519d87b610728cdc05f004146662a490d6a20b164c88251978b320e628cac5d5046942ee85d8290a3270c14118519188b211da8c7c2ff0461463604e8162a31713f431f86d6a31313341fb51738c7e183a1fac7c507e91dfe3bf87d28f8b1f143a8516d8b3239d28aec79b1081448e2bd81aca1ff08bc0ff85f0a1af154c2f8507fa1d6106a834c575035940f603290bea0771ce43ae503388de00d486b8386a02715d47fdc03d035d3f561e5907e8923409c14384909cb715cc72d4fa7806e409c3fc911c9eb701748344f1181ea008275dc0f304ed37e602f8df8800f001c03b42f18ef60bc272dc58b0d8216ea721c02b22ba447270dc0271dd20e141b24e0588e6381204bc00f012e390c0d84deb80be37aa70cc027077a4532704c041035d37863b181989b1307840d84d2b83921ee40e541259f4e0494125860d02491ace2a985470ced1056124825e881b00940249122824b1acc20a81251bc245cc2068d891a56001e00380789a5710542068d89024a3784012917300ed1ace7fd9103100a40ec70490330afe45cc70c8e2e88af1c9c20bcec305bd10567049033081a0f146c441259c1240cc2068d89078a3e9c2068d89024a012472d8047027f092487f41259c1240cc0928f5b0ac6105c81d857f22e610346c480772206201470d4125882e45cc2068d89024a396c024807708ae3e9a092c041082e1054809837722e610346c4809100c2008407682ad02ca34ac03b872700de1acc241813f024a3c42695c40d1b12012c788813f0d011ace030868088af0104881880508ad105e2068d8900563fea20ac415008200fc7fd8f5b1d7645cc2068d89009a105c8818ee8882f3824819856122e61d9c8b48fd4882b40ec20a841688af40ec70490330afe45cc10f81dd035e156c2bd8fd50b521acc81e44178832396a20ac40d1b1210540148f5b1f92087c7d344159ff610346c4804d22e6457470490330ac210346c4804d013a40ec2bf91731a5601dc3938ec30722105420b840f08ad38267048fa689f701748b64457870e3b1427d845707ee1f142684fdb83c23f6a8c3c4830f9d409e1439026a30b15cc36085b89c130794704518380ca397a8bec56f1d89409e2b681989c1310346c491831ff610346c48e091bc200948c3917322ba409a820c72f00ed409e813840d1b1238246f08025223a40f42b985bd0b1e45f2813d0411eb6409c1d1840d1b1238246f08025230e45cc07180750e521a1c7fd8f558ade3d52820c5910aea16f48209027a04e0f1c8bed013207610648c250419ff645f42ba840d1b1238246f08025230e45cc07183ed00ea1ca434385bb1d8a15ac82086c12079460608982a2a2fb15d48be517187be174a8b7c26b058938262068d8903ca3824011802922de3d6a704cfd5230207948c39173207610346c4859118de396c8b880770e561d3420c9013078e382487980d90b7a1a9c1558f5b0ae60b74143903ca2e316441d191710b82) (q (ReplayFast.packedGroup 6 0x1fc0a68021189e482c9094f5181a234241b7884b176e23fc69286b119be0f2467b85830ac20e8c0ab82f9060e05646168035229a1d243d581cf1d860b7c62780570042152c15181b091ff0dbc0688d0910962edc1e48cf70b06337c2b083a319861adc47f8c2d0e9240cc0e78485090e34a4650c6e5189d23fe0428df49097490c034859f06de0e2c1e9440d8d6e330a1b7ccdf19420dbc2068059176d1036661840d03ae074468980d918e910361b7802b081a011c03b87271d860dbc0318c4f00ce33dc27184e9090e0b7c24e8583142e0794689440d881a0ef45db440d86de016c1d38cf686df10346898cdf077641045f1840d1a26337c844873b1812022c2b0803106de136c276840b06160be49228bb701ba23fc42582370086069c6168921020a04041c380491ea149168448cdf09b613b4820840b17c60c2c17c84e9007600f423c8c2d046e11bc5a780a914c9422639d8cdf081a344c0ab8159181242241d48cf706ee0082844ccdf208200bc5f1815702b2422406e8bb7010e073c0f48151198631d48a78c2ca47b23ec0548922a08310346898cdf2082008c01c8041007e2edc63a8c2d03aa0d9466f87b50e3248f46615041a082490e67b924186ee0ee2820c40d1a26337c2b081591942490492183e7208202c4102821f18ea00dc8be87b50e3239a40e781d51dea2eda820d24119be1584011803900823b145db8c750f6a01340ea9040a487490466f8159016600e4020803f176e31d4616804d03aa386a920c3a919bd348618582f902b202cc05b8041046110360688d0920aa103467b8bb71a42490466f83ab005611341f38ca119be073c0f58c75198645f43fc923ca48334840f2802e9a430344684840d176e415467b84db09d2337c1d5873b18121064690858b0b7a15cc2ba8d2518ea11dc2368cc303a2285291ec56f02b239a48b48205185a00fc058440d89da136c2068ef50816113277ac039010d103618582f902b207b40f78007046200e405843b982ae05640338020849b3bd463a40d18842136c276840319be0344604923d18ea10345f1923f2042081401c8bb701c20ee4024824d1deb0744661424d8ade00dc77a8e6881a305640aa8ca1049a0184068424d99420554920824d01ad490667b840f1a4148fe27684db080602da91ec40d17c601040ac8ca1043e02c291dc1eb194148de0eb8078881b02742069237181148e639d8c08a46f05640aa805f005e034612480d081b7092406d4f5582b20554830440d881a2edc04e8059005e3d3c91b440d813a103400380672471103691b8025078648ec0e781dd081a31d439486871eaa337a91dc24b246248e62088cf6a46f104c6905235874601ca06dc15902aa017c06d52338a0a0c9c36c523180ce45e2917c5050db10d562828354980313b427184db09d23004606840f17f948b60aa81809c033804083522b8b8e0c04183857122423bf434782c497ab001c5ea805f17ea037402c8ba2a45303144d24cf3a4520eec679522999a60ebc66d4cf3874e33ca912c37709c6136c2748151029e11e460f849d188632d465c846f2427121c45c4bcb81862f2a5f5c13b17bb1a5416248ff929602a447f48e591da02a44724bdb8276054a5e6cbdb17ba2fac5e6804d08de125a40bc8170be541a617c830720d24894909522785f20c1c2c881e10b7641a49098661244b010c151521d87620ef46694bd3805200945e952038086480a772c04d1dca38ea90dc58b0c0d458e42984a710a132c635f8bc68b27164c38d478b809a0e422e2c5c71df9001e0178bd50b8a327464586b719622e8c01281d7078a001c39491030d0e20143c58377192232542c18e2e8f171adc6488561223a38bc4ab8ca90afa15fc65685770c521e2c6524cb18b8a32746458cb122c61adc0ab815900420ddc6488c950ac205440a78c1b187e121c8195163807a00ec6488c5d1836074c8a74cb1877632424abc5810d5616a22e2cbd5005e13b40ab84db02b217140108c9112ae326420283ed192215542b884db09d232c42f886dd195211dc23688ac92af2f540ac81570b8a0084648803106ee32542aa8621005e15c418582f9074e255c1178c5d0bea15bc1f38ec50f6a1cbc8b18ba31dc6322a8b1c15702b20f3443a80a321113b8e0268b5583a201da4abc0d912ae07842dd495786ee32541e68ba3009a32441d3803102b2055441d807301ba034c5fa48ef874616f2310c15702b2458a2e2c02f11de073c31085c491573b8c71d483b877a1ca439386871d86451471d8ca90d7a32b2310c5710b2216f41e38c950e761c6c5fa841919491716648895717460ef447781cf0046004c017857117aa326474583ed0b2217142e391210ab217c435386210daa194c654856b10751716648836f0ae2136c18384e9194a16ec65886c10d7e32a423b8635195a15ac236911d0c4615642c288ab0f5617148364957805e23bc0e78c91007a00ec60d82f9061608bc5ea84db09d211bc23c8b5519323a2c1f6921d0146255a5aac57109c613a41e685bd0b1e163464a8cad09360e9c2428b54943b01341de87290e4e1a1c7619145226632a43148cac91df324450e8ba3077a008c0178bd506160be44778043045e31742b780070e521a1c8a28ec519520f9c2fb86dd196123be6488a1d17460ef40118bd509b613a460d804508f2) (ReplayFast.packedGroup 6 0x1a2c0e784ed09b611d42c288670f5a036c1bb8067078e0ee466381d118f201042028b9e8f5b073c43385850ae216442dd868b0d7a214c03c8221001a41a206dc585039e219c67d824d08ea2e6c27680db09b6138c2748c0d07461a2c3d68bd30fcd219e2c88f3304960064031922b038d1f9e0248be71a66037445547ad88ea0e8c06d84ed09c6136c2748079008600348988c0d19f634cc6188ce3198e01242378ca08b0b2e5c2b881cf0b2216ec35384750746036c34587e700f208840218041001a008c5cf83e71d1641a41e386bd179a219c5fb8c1117fa2fe45f88585090a1eb2433c04901ba10640398c2519a61ca42378f6e8fcf15c40e785910b76036c34587e710ce019c87986950f9d219e27684e309b613a45ca47e7972e15c40e785910b7611d406d84ed09c6136c27487e717e6219c64085850d4e0e8c2c8837700ce1f3c1dc8c650906008c8a48c7c8fcf138c0e7859109d21f9c03390f30f9e04ec24f47e78d16074406d87e69737089c05b840107a12e5e3458591039e0aac0e3824b0396003403c885309c613a487980db09da136c5cac7e703a22fcc433c41918d5214e63c81d1198d1f9e65c841917ed1a2e2b881cf0b2216ec35384750746093406d84e309d2214c5cd80630dca44c40e58bc317760aac2c2868b0906126c1bb83b91756008c8a48bbf0d822f1a345cb950b221f3c5d7848522622eec2c286a7175e014489987bb0fce2f1c34586c10c462efa429c1cf0b22093406d8b9510a643cc0e38baf049610645dd4853849a073c08c85710b2216ec180830719620b1220ac415005d212e1138401016d105612684150d031a0442588668d032e9c4298bb2882b09340e781890af201e411080430082003401181ad1e6610545db9219172a2e9c5cb8bbb1766158435b83bb2066120c20c8681175d2ede5db804918022f8466d8c29077a0374039872f0f6a383c1f38be30bed300602483c503ae307c5ec8cb50fd2037488d4be385f20c1c15186dd1a3a075c6674bb7980a075c5fb4b9f844215e491385f6870b05641c24793903a1e4a433ccbf03aa3182425c1d71095214e0e981d7173d212e5d981d118e111d62c88f52870b089c05843658af208ac0d7424d829e05441b2838502ae138c274815908ea212c1e683cb093a0164010886710a613a426d8479039e3054623846f187e0be4183824c90cf13a426d8479039e0be41838c2519a611bc64a824d849a2edc14f82851115214e27484db08f205640ab80590042055424388b910a6219c5f18f4f18de030c6004be3983611bc6484bb7849a31bc03d484b870a36a223acda9183e310c0ab84e309b613a40ac83cb08f232d424e8cb908de121c45c807f00410e160e785710b22020c2de4365870a00e401e8023039e11d44258c43183e003401c80071e9e331c2bf8cb500460d941dd87ab1d8601bc16f8cb922f243cc34082490556120c5fb88ff809e1eca425c00d007a01a40e98c3d182e48642b086b7077640cc24184870d0231a223ac2f9060e0a7c6258c29197e31c45f080ef050a336c2b78c2909b613a423c874308de11d449287670146066a1c2c1cf02ae0be426d830709d205641c28c29197e3274126829f18e20a1402c802119b611e4237888a870b073c1c2815702b20164010800706ee0dbc206c3cf010d0e160e7815702b209341c281d300b24894010438589da055c27184db09d2056461e8c1700b2008423c8c6506ee482c237921318d50dbe2009020849b00f403c40d18ae245ea03cc221239d00be0688d0906de00bc63a8079176e0f34689824d03a6330a126c36f01a2342403c8bb7079233dc1e68d1319be00bc63a856f074609343438801081a43c2126c36f01a2342403c8bb7079233dc1e68d1319be00bc63a856f006e0e8c0ab8387229a119c616803b022e09e466186b721a101e603c8cf719be00bc63a803706de0e8c27184e9049a12741c28ee319850e161b7806900f20f4c67b8cdf07461ca439386871d86451471d8d2516a234a2126c385005e09321c2c07919ee013466f802f18ea15bc01b836f0746052c616914d070a3ba203cccdf005e31d401b836f0746034468483c71a26075403c8077109630b40178c7501a234241b783c71a26075466f856f006e0e8c0ab87290d0e43641c38ec5033201b423382790e5a02a45f1484b805e31d40688d0906de0f1c68981d519be0e8c70d8079808e012491c402f99be0dbc1d180d11a12212c0068023008200f4021802f176e30b447f8cf7078e344c3f48c4f0f6a1cbc03980790092073c8bc82491811313e425803d176e00340208c4f17c523fe425803d176e0134006804117c6008c1b783a311fe01cc627c0dd247123fe425800d008200bc1b7803d07160f4c0f5857519be010c616846f176e013401183a30e521c9c3438ec31c0a38ec6928d29189e4552425c84b1a2623fc7a8923b1be93d464258d1324760dbc1d1884b1a26034468483c719ee0f345db804d11fe30b466f846f189e15d46618ca122aa34a2650c6af092d313e35386bd092e049247fc84b1a260dbc0688d09078e33dc1e68bb70746337c69291450f563b0c71d8d290f6a1cbc3d8882508da01340158cc30d6a01dc26081cf090e3282425ccdf06de0344684815709c6136c274815910962edc1e48cf711fe349423b846d1ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x45ee1358be2a0e741cc1525179860a0bdc1858f6ea2ef10c40745169860a0bdc1505157819a00828a6c5b70d95302613786348f271e4c604514984de451615082a3226b010c0d7513386720d6288fc87b0ab1446e36c910d9986210a871d07517a543461368020a113468c3d150698a1a32e423b475f9bfa0d0c3af504198e20d043a5905902d9140619285010bbe1b64420875317e1404e78282549edf44d41884bd1867a030c5e84f6d818626ca7a8c04122a13b8e19d8ee29e9b01841e94f0580be072a772d09706b53b8e19c8a949c971c6c2ac801d01a9386e13783109c3328745b34e0f958a03044ed42a790560a9a702c9f71bfa26124d3c0c50186269a700c62f0ab136262278f989a670f5c1e7805b0f9d34a602c81c483b71ce43b580eb03b602740c482369a4b030c28f816c9a2714746674427884e0fda22dc45b08ed34260ff917099f7183c07f8cf78c6e11f2679c09d173d33be28e816c99c70cf40b64cdf86ae336e3cf90951439333e061905e85670acc5844cc38f4e0d6263ac34d062118fe0ff85d285672e3c5a482b3171a18fc63a879f198531d62ea8b49063631d2663c0411e09330e1ad839b05b20b3c5648a2d036a2c9a65fc1230a3a05aa31fcb8d197e18dc31f8c91170132fe5a4831b0a0a31e43078a871082210c19787530f4e05841ad839b013a0b645648a2d04ae429265cc4e5080532c6282815f194b03fc23e4c998bb24732648c11308f932065438c718a0a47a2625c26b02660b12159cb8f16921bfc1598c4b18e231f65438c798fe6141485691e898e32d242ea831b0d961b142b885b7145a036c6388b2717a61e7c63ad063245d31c619788cb04d6313c5f186d30f3e1ee41cd8ac898970c6c46586670cca195c6258b811082210c3a987a707360d64564833d0672277c593815518d21b4c3dc8bd9150d31a60e0855890570c1411b4787852a08da159cc7116921b2c2db85b1145a1e1c15982f505e60be417d832f10551e1e5a4833706760cf419c8c6915910ace362867d06360d643ce879f0f0e2f8c133826b164e0b341594c7196920c6c3328c4b10861e9c1cd835915920cdc19e833918d3277c5938155026609ac46581b5058a313c36987b9105720ac54385db1f513186119823703f6098a625c6370cce312c36b4c5383120832627c68f0d261562625c4fd1701311e0ce81f0812f056404b4833875220ca621c3b11dc530f62b790d0986307848bb4c2d87763d32614c42323fd309619791a4983f014c88641f9830a07e260dc32317e12efe1988bbe973f0c9c5cf413f80be04fa429c05b10a5305e01b917c88eb079423a4c1589fa46fa608c3bd2289302601a8e04980b15d46c448138b22204a408c053102120f63558f6c85330a6441e4c0183da404a5fec067217d2fde27a8bf5887214a25f8c503241d2f9e2818357212e483a5f1c3270a0a4254831815f233e183a5f0c331022619b41514bd989fe47a250ec50314392f4e166835a97a305b481d80e8979b022c0168e009787134c26e912c977f19843754bbb860a0bd40ce8230976f0954048919a97670cbc8c982a0974f0c6c8c54b9f8a0a05825cdc43d01cd2e5e28180a501ce1cd439b90590f8646240b64b958bde1bba50ec0a502c1253e8718d108f6f01643db48ab807a07a403c4833805615842c1807710661ca439386871d860e1c255878a8f7f00a42b188328e5b00fc3df872c90a70f2477a406d82ae0564036483b8b8e1db23d6c577223d0e1629386fe80af197c376402f804a00bc01f8384804b009402b8ba287730ee467783b519a50ee61d383ad19ad015e429802f00ae0e8c3d6800710760ee23d6c07f00af138c27488ab000e2f5402d8057093a1eb464a8c3f19e6121c4a747ad9156001c017868b00b61eb2455c85311564904017883b14390dbe2b7836e943b33cc1dc48ab90a636a2433c14f093d214e0068039000d20ee0ac822b01610dbe01b836e87733174648803707711f9e01b856f1cd11eb664a8ca500aa48523c1c1e106c91c6e00c85588773036c0178159016602c41f38205045631742b7836f9d8a1fe4734402586de326401783b9192a00942078ca50d17162c38d436f805e1a2c1dc8c950f0600942b880db19220dbc0158c95009a138c274800717aa01d4772883b143a32b42c685bb0376018c24e86a08f070eac64843b986ee0ee4345cc91077a0034003803f1836010462e8c9101b6453c64545858be202bc2f944578ade45a2012c68b004a3272036c04100410096012806d001a00fc06d8c911836115c5fa80491c35115e0aa82ac80db009422b8783005e0564058806d0ff216123c1d021004916161f384011932392c648406d81b600bc102822b00da317222bc02b19210096003805f0b0a3254003804717aa036c64e83b300c6115c01280750e4e3b0c5fa800700c600bc20c878318a6171c2cb86068f07160c16f44578b060ecc5e88457246e2f62345cc9d077e32422c2c067000d0c063c186d881b700bc06d8301082a09345d14415993a075c64543018602163438d8ca5039e10541b2800700ce325402f921486030c040e7841506ca018c00343018b22073c2b8841506ca001c00681b100320c2c180830709d20b148ab805f038e09542e385590cae18d21b2c04106c910561268ba31c32317206dc02f082a) (ReplayFast.packedGroup 6 0x25e8798213065e09640bd81fb00be3c142a2859b0b220ab411780d3012e42740a9829d0d8d025e00d81490d8e025c27384e10935427606986a7213a053c1d186c7012e325c6578c4100a642f2829c3a91af138960068015065e06a4118822f0bda02ca711c09d253d365619385052499352e90a8b9e93ef210c36d4621a0a635aa109d2771692084c5c78fab04262e3c0bd86208cf7352c6ca80e31c451886197836b253619ec1358621058a28b42cd81c900be00644fb8e251aa316ec1978d509c4b269c5d1cd4b1c4a38724fbc26b065e4a7434a86bf24aa27dc20ac41517451886135929b065e018c0a5813b025a072414f89f70aa216440d38f7d0c420c44714cba5191e075c64f467b838e475c0e291d10b22018c8ff8a070cf637ec91282af1c5147fe4d391fea53734a402c826b2549495e6a58d4301be358a8ffcd4b244a38960eb8e249f57067419783271f56309414f863701fe183c85690769f5714141938305177642442ea925693ef47fc4fb4e0f934e4a0a609c17b01ad084e94d92a3255609ac51692a906d23eac162859b0392006402f805904d60cbc1098c130b7635460d485730541304e109826b065e4a7435e92550542087c340d2b51825084e135832f0d02495494e92b31aa20c4470782130b4a361c7e981d11eb14a76135929c8d031a0410f8d51256b2f1c06e8bec9f574a8c1b4929b255628b413580631f5607240a792b4a56f334468f81d319114ad6197814b053e069c109862106224ace6688d1f03ae2f22955d29b038e34a48e88591255228b495592b1934e35466a88e5903ae38e20edc1db1b914abe07f829ea55b163434e5173864e41dc3aa9172a5570da495152a982f64a8a953c29506214a960e4859b029e0b12951d29b04c54a8607f8152a53f1d4c5cf529da496313a94dd27704ba2d2286ec59f21b94a6601c822ea52f06a42dd52958f7248dc0ac802517aa00842ea80af1a414a4e02c81caa52334a46b7528fa12a0572946c3a30b514a2e0f88059218d49de1a881d8a4d711b47dd52698d2a05141625267a3ae133c0e28063094131b6135924b0f721b446364ee381fe3b8a899c31b0dad414e6df80dd1c553b8e04e815a98db1ee43698c6898a7199c53bc113054920ae197882b053d076e06e8d6e83b349a493b81d9150e0c5c19886610146076c3cf8c53164e09ac15182a114ee06243a8877304120bac1ac4c538cc22a1c0ed879f062e44ca0edc0a3062e0cc484a877124ce29dc62941d9a4d23b8c93b81d924d6076c6368b2683b7198424a8b710632076c50e4ee3a4d20764771826b171e19841988be1054603fc5648b8106320cec27f91cf02bd3b8e771926924ee19841988ac925162a1c0fa80a306320d64829879f09e21dc437885d5041d4a2e18c8661092a450c5b8528788624a1a944c43d16d94a1e69280c321314a0e06b8e1ca4e303048ed526983b249ac938826b24d20d2c5c7833117c21c046368a8717020c640518bd9245a1d44188877303e6083c2ea85dd0dde2dc2934d27104d649dc5f0928324d14a163ac8ceea50749dc3808331172a2b245b8927986320cec8a1d1cf1439417e8a18a1c944f147482f49f7944e27da938d27924e149fe8a18d24a4e307649388701171e1ff45938a8717020ce418c927ea50310c4418527f86a6425c5ec527d83460a9293dc5e90de129de07f811302be056c27f80a314ed49e659382cf171949de0ec8b8ea4eb027411b52678a22143c9334c538de20a942ea8c52a4e719b423e527183b20cbc5c78b27171a1c045ca82cf0632336e5b88cdb06b549be052904ca4db10c4073526b8d9e2e3a934cac9150e2e0427f905297cf0c645f352678632386450e8bd914d9499618c8a1ca4c713fc0b05261867a349292fcc791331076663c81d9150d49763e584a0a4b704e41ca84a0a3571e7482c8d249a231354272840a99030d3c05d412b822609b409542b383120a920edc339239d07660ec86d504f20acc5b084430dfe07ec197831b0a0a3444593833906b21e7c6408257145a169c03881da9a2348b43dc84511a21076e18d8bd3059a1e7c3d181db20c646aa92cc3f11f69495e04e924d8db242b45cf4c81a0c642542828b9f0db202742ea915e98db48b43dc41d983b245f41cd879f212a32040eccac907361e7c8319095065e0c6c636850517c641dc5cf86d9060a03fc04e85d5249a076292ac6d303fe0c42925c32f035219941504c6d86760cbc135924a8ed704c463641d987361e8c3b5879f20c61b5413c82b303b2183c0c486370549494e02a808683b32c9c5b08a2d059a01c40ec52518bb607d4105524b8636492c1ac524fa39e41da926c19d046d492e5f1879ea13342643ae52498baa1b6a923cc71147149166388a52825704ac8da524382461474920c3532477416c0b54a27930a33bc513478d813a1e3291cc34302d9467e135919ea46f055c1369078a4571414193921502bd455e0679156a44f069c08782a4a44b474470e50418186147c8204cef81820d0c677521980be035290ad0ad0c1d484e3b98750a41f42541978cf2a3ff2f8c3ac4f6d9366147c4d98f6d02d9473e84b8358a39b143420151bf8f3e0d6a8d2c0c31061468e1978305052a08ba8cfc32f17c5466e286908aa31341646fe517d98f228e2679ccf3060a2f8a679ccf30469)) (q (ReplayFast.packedGroup 6 0x9e44cc89851b8e1dd4014856d1b820ef488e846d0f62206c3284775841a1dd43a991e8930b05ec0a186f5012e0cc4330914504d61bb42889257133213c45df85d523d21d443b9820d03a2281c84c89849333025c4cc909914a537ee04b814306621984376851124ae1ff46fd912924bd4a6e21880ea9bf7025c6fd4115822a202223fc50d0816139423f51d9a58600f414f4b7f8746305a0a1d2d5253605ec96a929b25aa277496a81430652025c542826b221e0c8c06184311062039c27f87350e6e2dfc82c87710226349414f82eb23b14b5604b8c7ca28b451415085750d954b4e1c983d483b30ce41a9414382860762968c5750ae60a92967d09913b944a62188bb29bf726646fd8a52a08344a48208a86a59b116440452cb8dfe3dc2964c5770be54b1e12a805f05594b160ea8d5ca5870a7c93e81aea583015415652bfa15e06ba95ed059164e4acc4ef52bb8af217ca0ecc1d9012e298463c8b4698d3199432b8c68a2831b4c8a0414382f6050a926c4592353143423b4143812e44a40a18b25221e4266061843121324aca0a1c097235249348209128827b050c09e8020a573018c95452b5a0b24ace1a08d249c371b4470d52af807e010415252ab93da47fc51552a984aa165c0e5525781460294536467ba4ae19ec06e80e11b694a9631485c30ce14a8e18b8358a53707645a35269869a49a2458c8b10041382693e8e09053d4a064d380d706d2387293ec29f0af60a8a0b9c17301f131d61358c74968307d43af4ab7854215e48a24aa183e201640e6433f80d203a2159cab706622a84564924d0646028c0fa82b31682099c135833f0252132c8f487510ee6471c2ea85dd0de214445b852159b621ad46de420fa426083a8ddc10f24f90ace191874b0ede056c159820896830c8c15082a3031203fc5a0518f814607d4104517d8b2207325a0d1bb02b50ace07f82b2956f025c90a917d158d2a8655b918f25360764550866d168213fc0629280a537025c0ec8a60a52f41d4307529587d6305a938c525028a05e255bc17b156d0cfe19f8b26956f2adc8c7475f8c0a1d7a931c5d50ddd2ade9268ab70cda44844ef81f524e21d2c5ec8b80a4bf0c8c5ec8e18956f49343368ab701462f643a88739134e49b2926c097150d491e2cd869ca31f025c31b9215231d1c2e3858076a42b025c5c78827950e07d40518c710ea21dcc41351ffa42a31c28ddd213041146a663c8a52a31f2b1c51c92470a0a0c9c2ed89f78eaa27da894d25f13b944861a189dea21f028c5424e2581462a1a702c4e709b211e26cccac71472491c6a8c0a31a9b1d443b9820c9a3b038c6a64c9d83f6095c1184bb3a09603aa5d1c31924c52e5e23886b8958b06249574885860a0a5c11840979f56025c197888504ba0674562834703f60dac8d49091046209bc2f585ef0dba0a9488780f104aa00742e24ac5865e025c442825d158a0dac5cb826b184a46a432d866b03fe06f47124b97812e2214197825d158a0dac0ce8b970bde1b748b482a5249a42425cbc19d065e2eec1188bb3053e07fc32d866b02a207c42c8871b03992b160ce825d065e0bf417f8345053e46a48488b9524992a568c7836a93b715442aa8606910b28b404b888504b20cbc1a3836b0dea1b3c4ed826b0f7235440df9295118a169464e49db812e221412c832f068e0dac37a8a9504b2276c8dd8b8c952b07ec2c88a9520252abe19781a725312a561978ecd224206a411849db971a0b4459349cb8b2e1822442c17b1109224682c8e04910b2e8c1b48a2d174636641af8097065e2e543678891110a276c4d989cb014a16941358d1c910b025c1978b951b322e8c1af88850686030459388cb16e209ac21e80a5172e039c2ea87350dd6474c82c84db02ce33bc92a8119170e47f434c82c491234a5c135889123fd221604b832f172a1b3c4428a95155e47fc13580a5158a169468ecd1d1aa316446a84d1d9bbe34748944d9993be2e8c1b48a2d05562e8c0e391d1038a15442c88015001a025c1978b9523fe02cc5648b71171a029406085a51b314a5e1978661177e088415051ff865e19845df85eb0bca0884150826f0d9615642c686c49747277c51691ff012e0cbc95186f506c22c9c1358ac911962e3406085a525364aa40e492a500be0a8494b8ba2a553166c2c88292a54b19ac19791fd0b76327492a52a386d60d1459351ff945a0aac0e391d11a5216448ff506b8b1a41ac34e4349814a057204bc09706920d1c1a78180a53f0c9c50e529d853e470693b8755108647021a4c3491f5549de07f909d864e41da1a4c097068a0bfc17e832f213a0d240ce9091184a08c414f8577033a133c92685e7080205440f883d10b2207342dc86570e350d2604b8345069228b40e391d11a5216441b092b0a49b03c400a81cd02a216440f84c0988be1a3432b8c08a2ef1b0437c509d86be025a7d5d2771691025e93b8097169137ee1a08d250eba1ce4109c0c322ed025e1098b8f012e09647d5409784260964197836b0df2084c12c8097037e07046fd86d30aaa4a526fdc26b24960cbc6fd82c502960a8c32b8e25919615626fdc8cb2539025e109832f04b205ec0fd90f3012e09542cb81cb0032018c02c8e252162181c2e286d30462427425089df164e2e1c06181231bf542763528153052a3dbc27484e30939) (q (ReplayFast.packedGroup 6 0x42bc0d8416782ce2e3a4f6c1fb214a08c402087358aea06c22b4c2730caa15a236dc0af015a00844168271025a46d20b3c16718f90d9e04e81c5818649b20b3c1670db60da41b381c5068a1cd24eec15107ad1cd60fd8097064e2c2439a88410ea64a7c83b8b9f038e2dc407f809d17022f54852822f0bda06c401e8e0502a61d3e15c83108e6b2c2446583270a0a07ec36c860f182a32642ea863717022dc48528231015e06c423e810b215e2eda36dc167012e1b6c58389dd063e1d3c12c8a85221e062c061843101ce1cd439b90590ee2349417582088e9f025c58381c5068a0dac1958a85221e062c0d5cdbf03563cb236dc1670db6096463e46db838a0d141b5832b18f90fa60ea8f6884870fa4584416782f6059c5c7423f84860bac11f41678e9e0da40b38ac913be030406b8e3882cf071488f8ac902ce1b6a413c695027648c4250474f82f6025c4f68827160e2b1c54289dd063e1d3c0fa80c10686476c3b74827904e28e42ed8a8e93db2e3c0e2834506560dac88f8ac90df2059c70749af846a07cc3874167a242277c19380c113da41dc0e382890c1e20dc82c8cef02da26bc0b349ed81821d2c3aa9059108633bc0b68167182a26be5c3851502322e0434a91168e9f062c8c746dba23e0fa616b8b8c838b025c0e286db140228ac50383e9141a0b1c59286db07d2281c506809714020b1c96543e98db628ac0e2832b13da31c43a59059140e4acc1f446db971e071404b89af066a1b6c1898cb115aa2c3c3a7821d06b61e7c84a906320ee183c14586ff1e6d32c60e289af012e1b6c3a7911f164b1bfc04b8335043a0c4c79b8cb120ee0a2c30788430f4e07645a44a53807a054a3a7c74f135f071404b832b06c62c940e2832b062626bc8208a53248a062c051874b0ea241643b9820905d605ec7b65041838a0cac1b38363135e0b247b849af812e2924638874b20b2025c56a817b256626ba1a9c35320ea426a592cb07164a0b2482051d1968e1d6495941c5838a28b20e3c31f09fe04140af41c5838e1bfc0e250bb8a0a041485d50e38f3e0762855c5910d8d2d1e1938505212a418c5a341c7838e2e3a820cb07150a443c0c58db103563c6a0e3cb27038a0da40e3817b20824af46a84dc7a53e42b464c4cbf868232fa6a8c3270a0a1d2c41b8b47973e42ac36c41c7838e098c3a7c0970db64b2a0e3c17b038a4a043a78b26838b28b45c78097038e1b6c0e28b27012e2c241908fdd0c922d1a658d0950f3e0d6c5a44b4797022d2419c83530f3e425465841c7838e0d1c1b58259168e443c0bd92cf1649352e2c686a4968f071c1a3836b04b205ec820809715aa294c92285db03163542547c097168e2a3a0e3c097038e098c6a54d9983aa3f4a5a3ca39031636620e3c1c7164d1d6e84a906320ee0a2430741c782f61d3c0e342b58246147415a875b02d5071e9488069038e47446e3474f8592447a0e2c637038a4aac0e286370e9e294c8ff8b248e9f025c0e291230c6e485436d874f160e2a145a3826903160c7419c878586a6423c147474f812e1b6c31b8785064209a43a78a6121c6183a90ac6370f0a0b2490a8891150948560bd90409123062c79b474f83161d3c6384785812e2c1c8ff8a488e9f1e143a741c58c6e025c0e28891242a28045068a2b140e0c8416383391c11485604b86db1ee243cc1248fd984963f0c71c84191fb145162b98672912307141318890a19f0c6c704d29706a522460e280971122025c6a5c6db1ee122465008a0d140e0b1c7b846db8db62b541698b0e8db70b241668ae0838b0714178c34704b20daa0e2c17b038908f68678290838b07140f98b8f164e2b2489089df0d9a030488f823d064209a417841c58c6e025c0e28d4b046e17547048a0114560c8428286db112220da88fc097161138268e88e089f57198c2ac4d4b813a18dc6a58b8e9c1334a40e38dc78b224ac20e2c097038927de04e8505064e27dc5cf41c5a2ce00340e24db7846a08c402091669adb137c202465186f611da326c041007e0a7a29ec6510a7a19326a1cdc31ada0374718420b862e082a04bc0971f552ade1988ab70de121ee151804305411dd64ed8efc8cd7005400680b4856742644ef40978566025c0da8dc68287007400980b0812f025c15981430d9e0cc41a38dc71c1209ac3ba8ab70cb619ac36e887b0bc6350c05191449a870acc1a381430662025c1358ab70dba0dac3678e0917da1f3243dd2570bea2fb48a04775812e0acc0a186cf06620d1c6e38e0904d61dd492b85110dde1bc41b4865b0cd62f540e091410146447a3bac0970566050c3678331068e371c704826b13321dd443d85110dde1bc41b4866b1b62350c6db8a2ca28b070488f4e0984d63824087814b01620b140ac8201058121ee04b80b710f636c41b48dc890f7025c05b81430662371c135899917c21dd415983470d9e45141b48bd51a860c440f9887b0646497c3a88a2d0ee60744104487b8566050c198826b17aa450404b887b150607048fe9214a28b0cc413583470d9e0dac8e984db0f99371e04b817b1b8d36de0eb86891b6d44a6198866d1bf7143c3784dc793be2c9c7129098933305448ec498580721eda3bac09702f6050c19886610dea45141358dfb012e050c37a83310cc21bb42889257016e451413584f1177e1754353817b0daa) (ReplayFast.packedGroup 6 0x380615d87cc9bf711840f94de39f9a37240718d6e857b018c0e640f786220af407b4daf9bc6037472e41db83b638e266dc03920c92c1e0078b06990f15e40d88b1f801e003406949b3a116380427749a784ee0c423bec5eb0cba1baa1afc3d308a10ad614382851d1109ee1328f708487028c19e928681ef03dc0f9c63104ed06ae1a082b482cf143c23b40f38cce4602072c097223e2c2451680f313be03945a48315067a0b4c6fd40e581e6277c04b8b09063e059c0728b9516e210f450e80a50ea21ce406180e681cb059c196911f145a025c5848a870efa062c6438f3701ca090a0b3d11f02cd03ce04b8b09223e28b40bd8b4905a60c5407981ab172a336a0d5c09716122d241698315171e49b41ad40f3812e2c2488f8a2d150e062c712817b04ca06aa072d11f01ca025c0c581670d9e0cb402b877d190a269c796835f1e6e05ec16489b3163e41f4051827b020a36bc0f98e7b062200fc0798116934f03940c58097065a1df48df825f0146269a3bed1230efa1baa4d3cdaf016e050c19681c1134d46fe1968345242946ae134823ca2430cb402b511f839e0392148c3150521423e346845f093541f61a08b26863b07d418e870ea0ef03fc148505f863241f25cac33317290a360cf828ca083417c69246538666194c3764fada0b607627d0c3330621386631b847e9c1f11447cc4dc78a1a102a6dbc5790be108f618f823d038d16862d0861c9aa3006c00b80d4961f175411942b18aee102a147c3271b8d0a36057822e81cb0ac404b80e5145a2c2418f828f169235441998b0f223e383c59391d304d236dc50e8b710bde0a3484781d89c1f03940da8a2c9bf746ac1ab4b0f9aa22d2404b8b09161e06d459391d3058e36da587c333012e2c2418f81c7143a2e045878b709b6f025c584831f1e95354604b8b09171e2d240da8b27058e09a485d8b81063e07643cf909520c62e7c83b8a1d0c1e48bc04e80ff16e21e0631b874b8baa11fa147c0e5056228b404b8b09063e05ec0da878116e2287495e874a851b0c7c64e8189051a0a3c08286371bf62e023c0c257068e0cac6a881b5164e485404b8b09208209a418f85ef092a327431b8189051e4af43c04d518656095c5c7817b13be35440da92b5164d323619985ef1b6e1252587c5ef0e29118e2318634918f35ac6df80e31f311c2e7d48fa10c223eb236dc2770c621b1a316c62d0d8d0d4e16391be84fb1b4413a831083ef006c00880b281cb28b41a9818115920d4c4ef80c1012e2c2418f80e516e2029458740e585620d4c13e81f704ba025c584831f1592448419985ef092a18dc7078759211a0394593904104d20a3c0c4823103e6323438740e585620d4c13e8333012e2c2456491210bde097436d81c71702383c3ae877b0e72277c06088cb1192231c30280e48db72b244ef912124fd07de56489df2242025c58483330dea2e5402b927f1c31039618f824103e607dc11a809d0db6056c07380e5008e040c08084430e15465618c83589c330c7c70c4e0f9592448469289de84fb0d4c3e8835305622d245c78ac913be448493f825d012e2c24366832b159244844ef8d250eb209f47074cdf83e6465213ed063063e141483b827d051249221a9d27102f61c041a94a39826614440aa852508b2445c34c84ef07be303a1a9cac905620d4c1998b9524e205ec04b8a3916122d2488f8b71063e337a8a1c31922850d4e938817b1592025c51c8b09171a2d2488f8b8f06320d4a94bc65f09291e1613482c70f094a4684a81c6a503071c8568c14a4e305ec158809724e22b245848b4914724a449408b70a5230c6419985ef0e2a2e041ac9097038d4a0693c8b489c33071c70c527182f6025c5c78ac916122d24193839b24db1e7c84a906320ee071c30780ff19ee2e02837c19f010207c24d7c75b20dd09f61909095173e41dc04e827d135d497e34a86c8a4af1d6c3cf40578a1e015a922c6051591485637a836a847b041411e5213833e02bc11951db807202ca503c5450c1118ee13882c485df0b541ab42b1950e0ac451642b38a4a445a158c097161218ec15980a30646474c1ac879f212a056c07f87a30e72281c1778b27058e476c0a981190561476e034929aa3a70ce459342b385662d228e3c08502a5463e0408152a2970e8c2284a8f8a222a3a13dc0a304f544fe17b92c6a23f2d2416a8b8ca21f197c362463b836a18ea159ca2d056618ea860cb0920832c9c1658b8c856705ec05181b505662c9a7b6c6290d39109e2818426996317548e94c7d868e430231dc63b150d2c3e50e843d20992a3e2f4865d0dd1269e28886ef0dda178c2f4914a84f709ec547463b812e18ec584464381464a1a31dc9a71591150e31d86430a852b1e2c78558934f2b1c4d39121161d2b1e5638a8697e3197c3744b258072054a587c1f50146281c39b926c940f028c84a8a07099647a2583c00d01a92a3e051832323d2056c2658a8e958f025c584817b158d2b561a69270958f2b24051831d03ea28e456a91e90996281c5634ad594724254563c79f06b22d22547c28504fa44fc104427b863a09ea51cc33b169128ae8e3921317e1283631491f90d39281e19190950ee21c3c0ad827f84fe08223adc3270eb509ee3a5875102521dcc177827b04111c5e08081030e2d205e2bb881682cf28b40bd81669403)))) (q (q (ReplayFast.packedGroup 6 0x15d42b885b3008e2ccc18d86cd14362c5c45388a5138a0b4c19e851d06b63eec7ee8fd71e6e1e743cf85d9031e0a0482c8c170e1e05ac0b687ab011e048408e51e5a3ca2cca910cfbb1fae3cdc2ec85db006e48828f2c2a501fe314c8f283390636493a935d1cf208d2d7e84a87ef20912c5e58b869516bd47968f28695162d47962a486a504d6492c5348b5b0bb6241281fd26b1fb93f0635f85b11f81409684a909c9f8316344b58fba92e315d47a08f49077a3f546ad496b874e0ef46b78e751f85058e2838476808f058c7e086bf0d7a16c42b88047204a4c4c0bf8971087e40fa0b1cfc10d7e1af42d885750ae2058c0239025262625ac0bf897092d712cc256896312d6314c34a8929059224ea7e0c17f23c93a461d38fc11d2211b41458afaa3cb1afc2d885750ae2011c35e8163204a110c072903f262612cc2568b851716314c34a8b0d05922caa81fc4511f9940969898b649ebf0fc41038a449ebb09142368d8f1ebe07447ee4245848a35da798cd7717fa0e9c6be4ef589ca135c23b4c0b8a42468254ac4dd0a71241e812846d1fd9241698e903e85b7054423e41c9a5e23bd206dc1d11e49011e35f8571008e3ea435f85750ae2058c0238f5d1b162a5406d4047920e1afc2ba85710b1a1af42ad85b10b66058c06d890505c209641f383510d4e47947988c0b03923cdc6b78037008e305a0e4c1c9182e07448eb87b11b1e0aac3a6828705b507266ad8f5f182200ac023c7b50e5e072402380729e63036c35f86bd0ab616c42ba85710b66058c4828a9505c13afe22a8388920f1afc06d86bd0ab616c42ba85710b66058c48282e102fe09644838a951815241e35f85b10d7a156c2ba85710b66058c06d890505c20f9c353890723ca3cc4236846f1ebe3f7475f81d102a2363a798cf31098147960b185750d7e3d047dd81d1152a35da483c0e5094e039428b844516b6039427b85290fde425493b847c920b176c0bf8a690bb6241c1f384ad0966241498d8a7d08fa04448f292f1010d2416481924d1209241e0728906a637176c0388d771ab635bc6c7882f806e11b4143882e9817302c1de82459e8207447dd40db8aea16c42ad86bd0d7e091406d4c0b9aee0e9c9188d7c848b176c2ec817f08a60914351806b1fe640bc1b1803708da20be41783888d4710fc222894a86c701ac81782871f990916072895881b716c406d817f08a5036e35f858d0aea15c42d981630b623d746c5931b01b61b9402c81cb1b521a5415d803b00723ea47ea83470ae215d46378f4f048a0d8c03d8311030633e46288be51a46342c6178c0b075a161c351531b80b207227aecf5d03a23f5a974c69521e5128e23684a2952b15c42d88985080e05fc228416382fe058a170c32b1529058e35f86bd0b6215d42b885b326360b8498f84f723ca0274974850d08fa11dc07f84e508b247342108a290a2e14a419390ed02c54c7e07288f08ff31fe41c442e1943e17641a886a7207e3f5c7ae8ffd050e00dc1709026a63b11b47fe531b8d7a15c435f85b3262628c298ccf030a794c5e94787eea62b142489385389e933d241d38f40a6270cb437553118a0e419a153c32f033a0a9a8c0c26b230146e618d85db23724a8a987c661255d448637a9120a61b163c1cc51718bc645c2177c31505dd4c2e065875ea6130c7c0af53078f4e0d6a1a4c503069149ce08992729067013441947bf83aa1efa621c02918851df6199877ca1df1aec877446384ea118a904c30b004a175417c82348d470144351430189ee0c027a5c3191e9509f60ab827c9e23199c3289209225a3c4423e530586760ce454d5303864a1b5a980c32302c14bfe09d8822a5fb044c90352fb8a3626225bdc2f305892d665bd8b5d094e2d625bdc4ad09662dea97cd2f91142129c44f52f9895a12cc45c4f4b9e960582844c10921114bde28d851713b14bd628d88e2a473030491c52f38fde14a2978c015001a02c294dd29b0a514bbe2ce8558937b26f425389baa5db1b9424d52eba5d628542538a16a5d712cc2568a20a5d3286c2598a24a5cf139426b847aa5cb0c8c0af52af86621bc23a0c74106b5464e9579064a0270c1413590129ce702cc0d391930c99117622e8e7298eb055463a52e389f220c28a9c31902c14226230915291d70ef47d344418882422447552e18ae615d4150505ba0b64a8a96fcb3d014a25224ebd0e50dad27461a28347099d273e4e884af096a273a4e8c9d1094e275a442c32f11094b7696e84af096a2df296ecb89094e2e0a96dc33123fa1bc296cc51108054b5e18c9210a5ab234460d88d88e4b146c39252cf83460112739c26d1ce54b2e2bc8ffaa2a709b48a952bd867a0d6295ac479053a11da92cd2591f8d4ac684a8c1aa557016c01e8086a5371d5c0b5527f867a4172929c03d24a523b60b881528883110421988eca4e304d424e526da1a20c42924d07506b5254e4a9896109722532917c54f0a8a19c28dfc05d00aa054a4e9c9e1096a274a886c31b221a44ca849cba70636424a891c529223f1d5c0b650898876284a83bc017001a045a7d5c6551f553a2660d909725452fc62878bf09a9b02a42ee8d4d183528ae05485dd145503de0aa80f702f132c626d8cb101b52c3e193909520c62e7c917809d161d08f6322823c9cf718dc83b4e5da1120d6a712c18b15c1) (ReplayFast.packedGroup 6 0xe8c95541e18aea28120eec9e714d207740f0859d14ba15e464f8ca3158f1b4c3088607194d29a60ee8c9694c315e46514a5d8da61b441bb92ee93cf07740ef8ba503ba078464f81dd13ce324a52dc6d10b361a6a50dc6b11c5d284e3588ce694171be40bf86fa940b1b4c3688377158d279e0e7883292e30fc476249058da61b3c482496b8da61db2482c2212575105e20b87fe91df33b41d58bc8914f229c5d683b119a9229e1d383bd17611ab666886ad1a81229635586b7199922461d783bb19a9214e0a78c4c8acb165465343818aca11b41f583808abf15842af8ce6905f016401e81df010d207621c85d90601193e2ee85db12b907ae236856b0c9d06b62ba81eb044206b240dc6bd1bad090619d835905ca09023fcc4450182192a3c1c33d0a361e3a396c0cb16811c8619285db0601192e28d84f72245178628d83008a830cac5a3453f8662142c8e24491859e0762224ce87090e14fc260864f1f3e1f7220cc49103ce1afc2a08419089235f22a0c3a30f9514f63b19026848b091480683b51fd11246023858d11dd11261de8fe888330e9c1d88d76848b0e2c1d68448842b395c20c902a81b707ac21f40738d7e01cc7b8408f890e1302039c6bf1f761af47ee80db1ade30443da872f0056023c10a8fcd048a3bac025807301c231bc71c443f843e3d42122c21501b6011c12283638c4e0f42122c58d04890856023858d042a09160f285bc842b1afc7dd86bd1fba036c6b78c110f622094047903f0d4e0f1c2db8fc30982121c3728eea832b149c22740db811e1afc35e903f1f763f74023858d0d4e3dc406d8fcd02430f3440c40db81b613042b587dd0d0e0e0488e83eb07da00dc7eb8dc90f063cda06dc4831faa3f0c243814f1dd5023e35f8fbb0b1a0e8c4b540478d7e023c10a80471f860e9c7dd4047842a04841b180f701b6023c02385b30aea156c35e858d0d7e1a9c7a48265040a06541d380370fce091480c4195a0020a1c0ca87650e9a10fc16e44499fe60e9c806443f85564a4a090c12101ed0d8e04785710d7e08541b18ffd074e40521b1c21501b6023c2ba855b0d7a1afc3538f491efe0e9c01b8fc32032409c122c36308da1d9c2ec8ebe842b163407b85b11ce903de06d808f0b6615c42ba855b0d7a1afc35380f7042a09146c78d5b1ade0d8e01b846d050e4c6481342458d7e1af42ba85b3011e036c6bb821587620ef47a090011f761a9c0148491055643cc7f4418f9e06066207bc0f71b160ef47fe40f78d4e03dc1d883bd1f763fa48008f410052124415590f281ef176c2ec8d5b1b1e35dc23687e7006e1fe206dc08f0b6615d42d8858d0d7e036c12283bd074e3cc434a8d7d00ce072a06dc5b30b1a1afc06d8f7f18de3d3c9498e451ffe1a547ea84191fd1036e06d81210bb6176407b808f0b661af42c686bf031e1a54949418f874e156c7ea8971105e4062090c08f0b6615c42c686bf1ffa0e9c02c81cb202a1a547ea40f79f82023a06dc0db01ee011c5a640db8d7e1af42d8857501ee036c7ae903f05a60b34140808f25a22b5c34a84a91601036e35f86bd0aea023c06d855b0d4e048435f86bd0b62023c07b818f042a0a0601d8da8842b15d47a492d108fa2bec1698e911f75063e2d88d2c831b00dc0cd4121848a0ef46ad8d6f1b1e00dc169853d1e06066a06dc0470b6615d435f82050242063c132808f0b6615c42ba85b10ab61af435f86a7031a3de47b580db074e359c7c292e91fa906360c6818b0bba081c1b1821505020ed47bf42819f2a0a047ba4363a3c207446af8d6905030e2440e853c842b08546d9827b807236a210ac3a707121ec440d853d1f12214c6de418f84ca3cb2090c0470b661af435f811d1f5e11b47bf411d840a099207bc08f008e16cc2b885750b621af435f8bbf17e21df454786e90a1603dc08e818f096608541698120842b2bc41be85dd04ca3de20c7c18f15de17741328fa8831f0b4c448411d823a291c169827a823b04742598a6c823b047416984b3149104761be843508923ed207bc0f714ba12cc53040f781ee2b7459a818b1a9903de07b85dd15b62ce40c5843f089201aa07bc0f706fa12cc59c40f79e7e12cc712408f808e16cc2b885750b621afc04780f71662282c5df8bf10efa2a3c56c8b2f14b62cb4082818b0152177473c872d1b5903de04785b30ae216c435e86bf01ee28645f8877d151e28544f3811d142503de35f86bd0b6215d42b8808f01ee0b4c79b86a70d7e1af42ad85b10aea15c404780f7042a0b4c0c786bd0d7e1a9c7ee84a31f75085616985271fba3eec7eb8f37207e00dc0c583870f5e1ec4390881b0c9615042f083e70872114c1b1412183163cd42368f2e81ef03dc5758bf10efa2a3c5738a4315ca04762ee890481ef2efc5b2408f808e16cc2b885750b62156c35e858d0d7e4794599808f01ee27f491082cd15a103de04786bf0b6215d42b885b3008e2ccc07b8a05058e3eec7eb8f370bb2176c1b740f7811e1afc2c685b10b66011c59982d31ee23c148798fd923ad023e35f858d0d7a16c42ba85710b66011c8f28b330a96023c1a68aed14360b4c7b88fdd1fae334479b903f0bb2176c1458b5b16a629a474c8ef50a1a102c23b803f042a088c13184dd01ea455c07b408f8d7e163435e85b10aea15c402391e515da16c415586bf0d7a)) (q (ReplayFast.packedGroup 6 0x78466e81e114ba15ec68c80670b3a33044f38c1108da1ad43d88825230e1302149c08f0d0a0a4c66a896b19c90a4e34281750526157404784a319f9157636984490eda2ef2149c685011e0a4c67e808f09472ce464b429386ee1a140ba857f0da61b4426c84e7052625ac664859d0ab215ec23b81d713ce332401586b70da21b4c1bb859d0ab215ec69884a30a4e11b40ee86cf1a6e288c2ed86ff13d6096491842938d0a05d42bf82930afa2b1a149c59f00d238a42bf89e70e9a1a1c400855d158e1664149474d86ee1b4c3688ca70b2a30442ac857b19551a160ba86110afd11260ee84488c130544613457f811e15fc67c85a9920a325a2bfc1e1165e1b4c3b681dd0b5224146708d230afe11245dc802b0c1233844f381dd0d0a349c6fa8ad1185e1a9c3a44685a23a430c50d4609920a07742248b308b53298452e444987924aaa0bacad902ea1d346854175811e33c40f08d070d0a023c67886d30b2a18241258c9a811f023c56c8175089216a4683474d8bf2326a342c6111a1916a63698c9b0bf2342c30889cb1a1905d636985a9243616a43428c9f02ea104460346858b522ce40478ad9082e185c65145a9881e023c2d48ad90d0a345c6538575082e348c1f5856713ce07746638be90062157c3d787b5056e1cbc3a6922317791d360ee8575198e2fa427584e109b2139c600820518de303406f808b01551a16207808f15b2105c30b8d228bf31b4c3678579044217e22d4c08f19b20774207841119ca37ac5fd455f806225c220bc6d30d9e36da16ec5910ab1023e0ee808f0d0a160c16e8df515a21a9c20b87490abe30dc35d8c3a8abf0e2c27084e70cfa121424d8a28882f0b742bd86d103ba37d43428583011e0e2c4f386d309c2139c6118cb7082e12746248053090e0b7c43887bb0ab243f42cd87b3055e33a220bc2dd0af607746fa89e70892023c611814f07160f4c5d6804d1dd21c9c761886d1c7633a216ec6850b06023c224838b13ce077436884d90d9e139c23b855f082e284c67385a90ffe200c761874d05be31244298471184605341e98bad168238ec3c5827919d2120c65b886d05ba151479d485399ce139c26c847713ce077417d8309142a0f4c0a68c2310a632da20bc685011e20cc2c189e713fe11b42378ccb178230d435b814d1c5e105c62b49ff89ce136423b808f03ba2892342c08f08920e2c4f381dd09c213642738cdd0d0a11dc68c846d142a0f4c4ff814d093a31342438a2093ff330468c82fb061230ac429c2a3051227fa342c44919ba023c1c589e703ba37d45688e05185611bc50a8adb07a5023e22489e703ba1a144298cdd176a013456e808f1bea30ac2378153092e1b9468d408f95ba11244298cdd0d0a2ed44f381dd1a3211b460887ab0f623b0c4128e3b011e346c3728c4c95bb112442986a715a2346435a8cc095a315ec575485390a611243428e29120a2cc43088b391991214e2c1844907161a141e989e703ba13ac26c81d70d6e38a45d68add120a214c2bd8df5198e38145cc840b172611bc1f88b4e90a72eb41c583d309b2139c23b8bc108da3a1c5ab8b9d0dca1b1a342c44913ce0774429857b1bea2bac56d8ad10d0a30744828f4f185e18446194ad183ba279c22488531bea15ec5758adb15a2324c7a7861119c91a160ee88531bea15ec5758e0508de1a1458b86bb19a12c5e1c584e109ce126c666848516f91a164f381dd089200f44298df50af62bac8b3827915b61a9c2c187e90f563b0c16f846f035e13ac26c8685185a149c6208caf120a087c205844e95b71a9c66e8c2b08de053c62684871d0e14ec8194685890a1a1465048538892279c56d8cdd1a32214c66086b50ad6121c819815118552b6e56d8cab120a3d3c69386111a6100262428009092d2b6e27384d908ee314422486c7162e2b6c6574b1788921b1c270838b09ce126c35884d908ee24147a78b170c2234d46728485165931460ee84e707161384372849d13ce31046288ad108da3312628c6b10b061844743846d19ca3d3c6494c4183ba1b946288c410c223d3c62a4cc5890e2df2628cc41120a31425bcc04d1dd121b636986d110da166c2ac4b419432285432489fc96731b4c4e5c24b13952b7656e8bb8966333140eb8bb8965f34544828c9e96030da437f444981b215d4572844916022bac56dc4e709b211dc270838b0cfa126c6498adb19552cb62368b78960313841c584e70cfa126c2ba81dd0da61b4426c85ab0ab21c6c00e80130e6a3c446498485117211bc2368c1d1bea32aa224cae501b215d44f381dd0da61b4458085ab0ab2004c39a8c9304f21a9c65786bd0dca32ac620856b08da1122580c57515ca07748aa8cae95cb2b945804b1789ce136423b84e10716126c6938ce115b60492580c57503ba1a22575c1dd0da21b3c6fa8e050ce12b9621f890501b215d40ee86d30da213642d585590e36007400987351e22077436788b7119e22fc2ec8ce108de11b46178df51a4d2b764828ba495b711b4354848516f110fe0ee84eb09b2241421f840a95b3077427584d9080a0d9420149e795b2279c4534ad980b2077401e83a3010d2b5e1e083ad19e929a653483b5074e33c2534ccd5075a33624f3c3a303ba279c9558a6893cf0f140f089e719b92b466708905192529a65d689e7877607740f083bd176a) (q (ReplayFast.packedGroup 6 0x8fa1c7c879064e1b3444181f908921ee43cc88930672223a05fc56b0f2641b438b8601017e0e3c20f43f5908e0db431c906d0c0216821f9c2a707e61fbc84a9063173e0fc491943f38b2a14141ae401f803e0064009801d117222c2153c5950b520c9c282801f0032004c00e82a707e61ebc3f7835d116221541ed8a1d014a0fd21f9c2a70c1616542d483f311750a9e30585950b5214141bd82a70c1e21043a987c7213a03fc404835d11750a9e2c5860b099a16542d483270a0a154400c83790c6e194445d88510a32412463c83010fde21e484a8b9f013a175420584d909b60a9c3398fbb0eb634ac44542a78b2a16a430586370ca222ec193858b099a13ec28c83010baa141482487ef212a2e7c04e87f70f4e214463c88790e060a9c44546518a1a1942381c2790a96004c33981b104f2007c009870310a60a1c6338e7118ca1e2a429c01f00263a3c65b8cb50f17466c08b470385120a2c797467386ee16dc04283d2854f425484e80ff054e0cbc9078be310de0da4135889317a6223a305c5950b521414940888d0a3214a43f78557a12a418c84e84710c1d13ee2ca850509a6145427d85290fde4254831909d0c1e11c41bc85150b2a141426984fb0a521fbc83192330baa42545cf809d08161ebc1f9c3f3115913ee2ca85a906f6223494088bb10a61942266c5950b52141433984fb0b2a16a433984cd013a182c2ab83270a0a146429487ef20c648cc8c585d5080e1ebc45645578a0a22cc2ab84068c1716542d483f30ce5133626685950b5219cc28284fb973e425445044cd8b2a16a433983270a0a13ec42b85190a521fbc84a9063213a183c8c580ff0c6e11f442843f3864e141440e8c990bb213341f944fb813a16542d486730c16029405184fa8c17165428285578baa48cc42087c706b913ee27d85950b5219cc28286d50aaa15442a585570f1622bc28686710e0622f443e90490fde112472588870c1603143028e40917b14141ae83270a0a1fbc3f8909520c6429c84e918b0fd603fc43c888b08920a9c441886f0c0a427a457c5950b5219cc3c584d30a0a1b5428988b3115e1ebc3f748af86ee0dec29484af0a3622bc93888648f170de420588b30f1603fc8b9909d115a1d54421860f0c6e19423c5c37b096a11e445644fb8b2a16a433983270a0a0de46758ced09f6422c28a85290fde4254831878b173e48cc04e85d5081623148c58851143a22b227dc5950b5219cc28286d50a96155c27d88c50a1a19c445e900108e24124876909c918b215c009801d016622cc0528dce89f716542d486730a0a1b5427d87af11431fbc1ae44fb896a134c2a58557003a19c428988a110a240041ff920b0d6a053c27d81da8b53231429b85330b5123167f98cd919ae228a339c8c50a0a1b542a5855710aa223404b92810fd619cc45d884108fa1d4c93b4685888e1a122cac5950b15227e04285ba8d0b142434245958842227c42786850a12223494085951175213e212884e91730a3c42a488d90aa025c446484f8862213a451c52f0a6a422a44fc421113e218c2ca844522c5228645c84af1179227e210837707a2218c34284d3029e482a431c42f0846213a3d7d09520c633ec84e474d8a4a49c22c5c7af1146213421787af114614141bb858b0a521d3428a851b0a2e227c43188a1026a46822c5c58b0fdd23c6429847690e342b4919486da12a418c84e84730c1d058e1bd850702c6214e8e084788f5f0dec3d7889b0a121a1429b8853113e11dc8e0880890a7142434285f90b511ebe147884c82c70dec0b1478b86f61db684a9063213a421c307474d88ce13dc2c592f90fde14a428a851b241604d4431468586f2480420285d50cd702746ca45f988da11bc91545a999d633b4296908a8b2b0de41bd850d08ee473420286370baa27da2c5d063212a183c84e863701fe11c423e889e8aff0ddc1e183b11fc115f61e685c08acb171c2e582548abb15142a685f4831f15b401b818f03d51506025802916a91306336918089470c942ed84f70db1112612c8540887f159c2af44179f1e074c7b3440d8b8e281c2f84355806e0e1a15bc09711e10a4e348849a83c3334435b8d1e83bb0b7c6224175864e0d52047ccf9090a0492045c08f03c2022c034817508420f5c3e5408f82ea108456c808f03ba10fc67c41dd811e077467a86d3192e272c3088cfc83bb022c0478cd500d205d42108ad913ce1b4c368857503ba33e41f5861319fa162c2ac83d1113507760ba842115b2105a045c08f0116078464b8ae5011705d4210808f03ba0a4c5d88cf5007a0adc5ef840d011e112467c803d00aa022c5ff42b7894600f40ba842115b2077410f866b0819022e0ba808f19aa0fac0ee80311c2e037c04587af056e02ac2098205257e33f2251c08f192d112604785a8887f17e464b4293852610fc22484a30da61db469144a386ee05d42108ad90da61b442bc85f90aca1562224c61502e910fe597829386ee05d44f386d30da20a4c21f844919ba345c2ca85590af634641c087b10e46053c0a88c4d1856330414487468893185c0ba443f82ea185c5da42938c2605d60478175052610fc2518cf508922ed2251c1e117620f34417443f852605d404784a319ea16442bf81dd0da21b4c2ba8559011e335464b843f18de331c5ff8bdf07e2037442744a38526) (ReplayFast.packedGroup 6 0x156414081e519650e261c5808b1912008c5e486d109c20c0c18484e707120b143df86a710890e260458c8900462f2416186ad0f7d0a06668808b1912008c5e481d105f60c242b992e11a7a23bc14389fc8047008c659403b8da24ab2011c28119a2022c64482fb0d9e0c244c281e30f6e2fbc011803b19da30ec14f856f08ae0a143b38a0311ce029422a85f907110a06668808b19120c3427582fb09b20c2414092b718760a7c142898508ea2fbc697823708163d7c676470d8a8a1a6a140c08b1912334495b81d105022f221aec42f06b9155619e831909f215468e78160871f002411a823101221c321bdc009069609ac3dc923702b2482432681bf0041059e18282f7053d03de2e0858d01ee16f2058c0090af2171204fc00900da001a00fc2d906b5002642f8009003e21ac19e809f119602c42a8401f90ae0e3c0aa801f02ce0dec367850f21161494461437b86f623020b3c4af071e007c467816711991546004854b863213e41f9c42f0f1d0e3e0be837b1196230c25388be8013002444b43798e021ff21bbc7011729050e27c801d885a14a200cc6f5172900260bd817f119602c427c842d0a521fb482c800913b6006400e80d30e6622246fe886a824b1bd45df40b986d23c8c6b281d11ed102d61b481f0801305fc4658009084205ec42f84f9110221ac28d91ee814f075c0e98d5a802713e42944009828605fc465800910aa00242a8854b014e16f405c80b5014e004c0f78f90802702e405a8fed06ee401c0048d810756004a05ac5550a9617d2053c5550a9617d405c800906ee401c7f6901d0752004e44d88750026007405a80a7109902e6004838f10ea177444d400986ee0f3c2aa854b0bea218c1d1837707a2300403583790d4e02e41f98865200e3fb436086bf0ade241c00481248173218c1bc837707a2300403585550a9617d437a80b888ff081c7c840b98026007481480b908fe21646ee48658aaa152c2fa886490db02946da486587e640a210ac2152019218e0bf8863119521860458c6708da31fa42cc20710ed214e186885290af027c4654855884610a444d43f387e621fc2ee88b490a7022c11848518662470a427d1ed183521261918a2a908f022c18682fb04b208c240cc4f920910de61bb8818828715542a583790286101420385110be520661e885510a960ddc44f83ce8ff30cf48ca47df858e0c547d68cbe8f3313e43cc47afa1ba1b2a3c1c31509ea1e0a3ccc3190f051a8e21c86a287670ecc6b94793a5621fba3c5c33b06b11c3e19990f48e070b3c1ad4685818a4b8a339c759212a47d2328c08b1c2518e61a68c4a86f70ddc1bd874c87ef10941fb462585aa0d6a305d075242116a6330857f86620a8a298c70101c906ae13482cb0d0606aa23fcff307e2377221fc19d054909362228528817f0b4c1ad40b18a3621aa04fc85f013e09342bf83cd017e027c2bf84470a6e0064058843f0e761a0221fc6cf087d02c63678013204210fa04fc379017e142c23f8405003a004c04f85ef016111fe2a880bf0d9e09342a5837708fe1bcc2dc85bb07a207bc451801900264084003447f871e22a405f850b0a720ddc1e8806902fe213c29185150a610dbe12c90de817f0e3c05f88ce849b0ddc2bf83cf0a6614dc1e98447071e15542a58019003a476c2d486cf087e055417c8f55000e43d42fa88ab049a0814042884910c22f2c0aa80a508fe2fe41b78bf28b530ddc2bf83cf088e0f4c00e91db003e22d442c80a50a6e2fb45f7843e8aff0e3c4544531912e217c5e8886a88ff030c43243f38bb2176c43b43b98a4212721c7c3f3075a11fc1dc853107460e3c3058f7487e70e8c2d4847f06ee334c66a83f308fe0e3c1d185510a961f7c298447f874615442a58377074e0eec1da83b90afe11fa1dcc3b92295182e2a8854b103116a61c783a30032004c043838f06ee16a47f483bb03ce40422d4c3a7075e079c7fb453186ee14c47f183c11fc114c61d783ad1fd50fce1f98450871f0e8c298838e8b430ec41e283bd1fc516561d383af1ae9059e32f837b02cd14c62288377114e0e3c29883a707622eac21f458b877635ea298c38f06ee229c2988baf087d14c61c78377114e487421fc37906f610fa295c51b06824a6a04fc5092401007e00f83b9013d0fce1bc837b0a5614c427743b987e60ddc2ca858b077214dc1d38d028b2b0fcc1bb8a690a6e0e9c682458b86ee0de41bd88a3048a10fe299852d09dd0fce1bb837906f616a421082450a6a14bc53483b909dd027e1bb809f07e610fc00f857f076a0e3c1e08fe303de3dca2bfc38f06ee3f841dd900503de3e0221fc01f071e0eb41d383af1fd607bc7ba438f871e0ddc21f456b877e414a1f9c01f07460064009808707e511fe2de900487e7027c00f837707e610fe1fa8d71075a35ca1fac3b5074e35e21f9c09f003e0e3e1de857e86db21c484e42a7830a061c387416386861fe204fd14b003f027c00f80bf11764a0444640bf854e17e42c58685003e22b41478850803f058c05f809f0a1a007a05fc37b11e1027e2ca850506ba0fcc45b82a70b2a0db41bc87ed0fde1fc43fb87770e7e4254831886d214e42745cf860f246603fc04e843f0c6e15ac2ea87ab0f6a11fc205884709b2136c4288c790bae027c28c83f5017e18f4312888b071e13ee06284cd8c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xca470d803f246e0a0414543098bde1b1c356410d868e0ca41b583090d9e1b4418686d30116008c150829f08aa214c1178577021a19c436085f108022772086c3290612022c14f8347061a1154117864d0542214c2bb86d30da204343ba828a88ab05fc194830901160a7c15086d3061a1b44367834706d6115404782550eea199437c445586120ca404582a10c6e0a7c36986cf068e0dac37c91772592199422a882d0da61b44419c1b9033120b607f86cf105a0544714482da45627c240fc35504a9005600a800d016520460ef9292900b39942438e7e8407080c8b848018ae612323ffc75706b91efe28d92388f6f028c10791f48efb0c6c88d40b183f64294058822e8ed703fc8124229a12a418c84e90870dad086610c822906211d9e041807f00411d262698d6c8013024401f80088e533b948f446538666194c3be90f50c1317940cc45f986364af22f9d09d179a2e7a2efc3090d9e0bec045829f0cf1122e408848b227917162e4809507c900260048f5a8ac7002496d455f801243422acc00924d913ae0048faa827b002409e44d9801228e224bc0090ed511d60048c6886ab00248ab430380123dba16fc00922f10b760048c6c851700245db406d801201b2140c0090b8909ee0048c4e84b7002441641e1801247f20eec0091ef907560048c0e833300242ac402180120082068c6f901c9023e01f8fc88077096c37f4023811e00ec01187cb01a2158c0f08199196e33540e9858321e220043ff880521b23b0c8818e1505be310c6118c49029a2eb20ccc1e10d9e066465d81dd03aa323c5d48f4f1992185416e41dd8b06158c41990f10e922ea43ff8c21029a3b0c0ee41e18da2138427386a7108a22920ccc5630da2138427386b703a63e9c0f0827b106633fc14080370ac61b44367868721b20d5460b87e70332119c13c86790aee177467c427b8ac61b4427086cf09ce2ec45e08c3d21e209e4400868721b20d5460b87e708ce19e42fd85770d762ee424d8bc50bbe12145ae41e183a6078413d42819002255c68086bb108909ee8a7860883c3074c8a78fa70d6e158c61e90f104f22004343835508ce05440f089851839078636886cf186a2f3c33c855f0aee30ba068c08b09d6138426c84e718c6319c63580d100d609ec5d081e118bd09ee0eb883283c3022c7a7861518f5034604586cf0502317a047c03b0f96224201dc1e10046023c01d81ef0b821afc360808b06120bec15081ef061a13ac18184d90d9e139c2c88985252611d411b82c5029a11dc205828b01a233845f2827b08da349a13dca4701522bba068c0d10bb6176452240d195ea1774525403b83c2008c047808b05f61364367830909ce03445d48ba103ca170407b86c1178a0a845e0828708ea2ee423b8bad08da00ec57d40d183c2023c01181e50b8203dc360827b01a20f0c2e086a70f96139c270849b01160c2417d82a1092e07444fe8a17050e34e42428cfe892f139c270849b0be6333465d804d092d17ce045830905f60a8423385f3199611b465b45f38d9e07445a092eb1a7207ac67f40d181160c2417d82a10b821a9c27584e109b21b3c2738c7f19060f0c068849b18d60134242849715d219245ae40d18842022c27584d909ce034423b8c6710c2100c63b83eb169d09ee04586cf04f60a04035427b84f61b3c0e882dd850232f213dc5c10d82022c18482fb05421b3c2fc82811a1e23ac66c408f83c2023c36786d100460b742f984d909ce11dc655827b174a324c23683bd15cd17e627384d908ee1b3c66585f916811ab60bf86f88bf332dc1de8ba885bb002436986d105f60c2497082dc84f7022c6478c5f050e32aa047c1e1029e054413d808e8be71b048a2408f81160c2417d829f0da60c3426c86cf09ce08bc2f984550bf211e404785730516290c523837d19ce11c4611428b81160a2a047c6cf0da617cc047428b8516318c63f82891831023e36786d101160c2417d829f09ce136423c8679011e21841458a4314960df42ec8ce085173b74143828b1841023e00486d30da2138436784e714f6156450285d90b1a12740478a748be715c42f945f989b2139c275830d05f6022c1178309053e1b3c22a840b14e2291423c928114d511560458c5f17ae081c65143bf96ca2bb49408b5a871316440f3929283c3327c01183bf0012022c6398bb5005233040e886d30da21b3c22a8c4d07121504394868721b20a048138d071a3217e452e8efd03c117e60458c730aee337494a8d1487132ed41c483c31a0d11565da8455077a337222accc119ba022c63981d1229e052c61543bf811631cc660802305f60c241c48d0702a2053c14f8c2b050a1f2c62684e109ce2b5c67a849d090e2ba21c4c6cf050314dc58041eb809a0ec485e41e19a2e103c67a418f8c0a2aaa01dc6230ada1aa40f5881f0e32176c0c640238116322401d8d1f050207840118bc90f961efc682403b85020784668808b1912008c5e481d1007635041c48d3d050e188c0c78cec8713002436986d10ae60b7201dc00905021b4c368858d0076011c2ac41e199a21a9c0f0803b0d5e3502140c38903c2008c5e483891a3e0a046828ced077e2ff4181830902760b1434a8b6287130a046828a5d19a2022c64480231792074401485731a7a33b4813876708aa3042140c0090da61b441c48d1f0b22) (ReplayFast.packedGroup 6 0x10bc1b849fd885a23224abc6910d1a0662464c957119127de18c924285970cf47a5423d84d20b2c11e49e78bd61bc240ac65f17e2437436144d18bde42921bac6ff01c90dce0608b9a86e30dd41b88373102a030c28f82ed09a121a60bd8868909b418c84a909d109a183a4edc521222d272e12d8478938719b424a49718de62e5241cc5990551205606188388f371e6c40a496fa1360b54924495792ae05f443448dd84d649a2335c8dd0c6e41a477a85d50cd637fa4b5c2cf2125255e4b5895690730dc41b9851f107205b24b5c33d10ba147c1b88373018634943ae90eb0862106a4b3c5d90ef91126284844892af05fc44a495182da24de82c879d0ff1134683f84d0926b14948d0441d86523bfa172c0c5067610bc28c841d0f1e0d7417291c90fd9241e56a869a920b0d540bc48f1884625722bfc26b0afd23be876886e8f2b0dcc1ba879491d70c9c18048dd8a1a48ac30780ff1082388c84148db8bc60662467c0611b55233612980912431232e294851b13c612d44ea48c586761e3a461c4950dfd2306100809a917f13dc824475f867a1d7a2bec44523e104862c68121008e15f245ec58d0d7e16e22e4c5770b9206620ecc2cd03b122ee2428f8c91730cc433b48b786b21e943e38818916b146439048b38186147c18348b189ee0d72390c4450e4122be1a78882915b116488b92e90939010e021847c915728745ba48a9a1e64bb2453c5110de1157e0d3855e914b016401e857b0ca11d3e15f874e914703bc027870491431b743d6489f84e247521d5c3ab16f115060e884568a7b15040e8853c8adb15b40148c43050e07446f042738d1e09cc162489b89be13746ff8ee31011225e36284190d95224e2b985710dd122461de8e42911f03bc1578126882f105c035488d86960c14139830888ff11fc6da4635862a18d2342c42f0d09177e36885de8433022c10c4595876216522b5c3b70ad50e061da83809117022c95b4889811630c2443c08b1fb51056287841490a70cac178481b8a0e4642260c331098115f60f7857c831b15bc0c645c58ae6206a16fc2ff05bd0fee1fd85c48fa70bec42947858bce34223bfc08b18bd136636784d88c6b0ce43c244c9864a494216fc30d05bd131e1398634883b0cec26384c9083a1dfc3e982e5198522168c487ec91071b3c7d0448b8632122a440c5031e950a46163826905211e6618c833d0a361e641ac80df20b921fe18c926a90fb0c541f948799b8e03fc973487789f211148d24875a12a1fbc5fb48718fe20d72437c31f143921ae21e926f24c9219627b877c8ebf37f406590590f3a0d64172875e90c710b43cc476b8632140c0af41d986320ce40ec876b1c11213631b884c90c3141418c83590ed6443242fc4ff20a1216619e91b890af49243f9476b8c6e1e7c3b582a48fd703fc865460b86360b5430587ea90ab13dc899484d81fe4c42422c0a302b51ab627b910c8c9f1e943e3835c8c9b1e7495146239e5616163578f1a8ab34a7415044ed858e0d6a245c2c7161e438a22ac269217511262238538882b197c833437b8e0243d21afc6bf0b750c1e93f835a856f0b1c8d54295884a4672086c66d22b503a62c78b1480db193c48085d91215004e0099209021a0d1c91b81fb06520c1c326828b06d60a54151829f033a396c036805900ce0dec8778cad082a03a41838155065226245048a29197e1a0c3ac8a2f17c61bd451840e989c613a424d4013821a0d1c83c87b901d20d7c4428013092a10b40bd84f908aa1fbc15b844916551156294835d25e90ade3f687ef20b211244f292b312f1004e0fd810d0f72004c1a3907906be2eec82b8041056d0d7e1a3832906d60a54009822b054a07ec70d8577021a0c241af845502f60ab21afc09104560a942bb86dd03f6171c2c291bf0ab10c261408254856f419400a92a881d305fc04b8972802704343dc81fb06524244117848b21e603a4009416f8bde1be2074c1a71fb5004e1a3810d20f20ca40fd822f052e457c84880e90d8e0c240a784a1002503a61a385930b36404a009c347065207ec1179091034e043483c848b0f724aa40bf923706aa02f4133801301d20d7c15b896f126e05bc4b3435f89f20d7a0b7c2d102dd0d7e1af84af1272048c216872486bf146c49a90490682447a074c8df11b612bc46e401382fe025c2178347021a1ee40fd909109164aa405e830900d205fc04b851901d21ce43f88012861304341a3832903f608bc0d3923721221ee424592a906aa41e414b915f052a0dac78290f30a9a166c1af83d50d8e02f42bc83090be20fd437b8153023213b4351858989f2394c39289c289db025c4a8448b865207ec1a38e1b0162115602f8732852b07ec0868329068e0a548d1920906210a560868347246e07ec194836b007e0a2c22a90570352067414a829d062201b403384ed20f60e8c76686a70d7e052c6458c95195a32a461f85890c460abc24544ed868e07ec22a90570652043414a831100da019c02c836b09da0d7e29b835e89db07ec22a905706520d1c08682950622136c35684ed08051ab61a381fb08aa415c194810d052a0c440ac8e7288ab04342ea80250f7211542a285ed0d5a00540e543f58b420fd4416c5951ae11ab622a857102a2311a05cc0b90d5a074c96246ad9aae075c78d4455868e04342ea802503f6)) (q (ReplayFast.packedGroup 6 0xd3c6c285b9031e0f1481143bf8a4e10641df8701172a271c59b834f107202ea4e3c33309aa117c37689c721e920e609a852512fa20e424e43bf96460efa20cc42f0a4e114457f845915ca04d44be89350d2210641548c81031d2bfe5aa8b4f172a2bfc55548af83f622ba5a7cb550a4e114409a8aff155617bc461821125b12bfe09a852502aa07ec1a780bb11061f2c5a792ff1bf61272555caff15552d562938451026a2d542928b570942423c24e869115b22d7626a8cb896af149c37f813516ae41dc02d815296ab149c22886ff16aa0d3c05d80cf16ae09141df4b579322397c2a785450d2219e43614b558a4e1bfc217818f15ff12cc57f4b4f82e212825a2cf991c5603846b54b41928a12e449f4b3f8082419259ccb3d10de2b8a59bcb2315552cc65a18ae325022d32596cb2d12c92cbe05784068833106481183bb1fe52b9609a86ff06661c52320d09520c62b943208963038e24a2596c92b250225e215bc2b712792c8e25c84b317052c5e56a869c91871aec4614b0f866619744f34b0384c63e62580c65d03312ab655d828f15591156163845495572ccc555927916a52bfe5b58b4324f22af256dc3330b561b04517c6090de1247651780ad0041239e18a88c485df0cf4177464195b619048994797923a1e5c473491d85a60b3448e44398872250257dc51b22452bd66ed8d8301ba395213ac27523a92bbe0d0819895db09dc2a781ca95d71f2c97f4ae98ece054a573c6370dfe1b12572c943128e305448f4adf92ee12d44b24add89aa458256dc927182a25823c3c3050f0d2b662f685e7033128be51780208e371a6434b871a95af07ec12b822e95a3198424a4ac7818a2a8a55fc3930b5e0f3a0c7c60d031e40aa53dc6bb054515ae04592a68767478c2b583b31fc129d60ee809a94e316ac2d8819894d32b3455e8ba7159d24161a7890494c3117c24f4a5f901a1b1a514c395079e1afc2504715856628a438a4a5d967a0b9455a44eb88b213ac8d44a2f83ba413a514c5eb0bca255a50bc69503e51f0e09c87c2938f17ac33b48e984e2220a3fdc4f309ea271a3e1c12f00411e5e16388e88def25b4293801302c62e5451481930dee09646c44713863e410237bc24d0a4e004c4b68163172a28a42278796849b05ec0c9401382c6064c37b8b870026064c4b6817b25ee11148f88a808027058c0c986f712da0da4389817b170e004c37b832d04991efe0da8c8c849b4bdc27c87bf0bde429404e824d09f21fbc84a8161063e2c0a3dfc4f925ee28a429487bf16dd1c4e0c981630dee25b40bd8b8725ee276427c87130fda0932389d0590e251efe3f7909510de2c0a0b3c167234e0a923cbc96d145e035c72b47138f7e2b0a239cdd91b9a11cc6ce42dd97e2443c2f1827a83272d144b6819306320b722a8c1c10605064e0be819288d712d453a431d86321542173d09524c9064e0c98b8684ff1dc418a833b03ea09fc18e419382c625b4222819305ce47cc54042e7866611ac2888b950bde1c0438a930f160613e450382e688d713e450b8b6e85cf071c5be419382c625b48fd84f923e214a452f87ef066642540c98b37172a17bc24a87010e2a198459f81c715bd064e4b682e702c506460c881930e250b9e27c835d0fda1fbc84a87c30a3213e40528a1d10de0d2461487fb07b60b9c56f85d50f2e44a42358b3e801743f40054a4b869609ac16082c48c1317ac3044a47888a13e440742958a32031430282949473166c3524a25a16209da510c31f02c1058e0b18b8a942f4994503d09507371fbc1ae416382c605fc1cd4879802a0ab23f2c5d51a211e9685889a68737058c5a2831b12da05f416eca1706b21e7482c8a2482c70b741a8816285bb2e1c5a2922d073625b416e8c7915010b764b684f705ba1e941ae8a2117121fbc4b7919f16050b7627b896d0f4a0d7451087ef0fee0b743d38b030eb60d6a1cdc7e50a0a25b404b8aff02c62afc19d828f07364434940877d16da1e7c31b8b770baa42545cf909d013a21e23f2c16312da13dc18d8445140d1e964b6831b06b228e43d2416382c62d145c3896d148e05ec21784f725ee14a43f7909518e22a02389c7130fc9291e27b832b04b205ec97b8a43968e1fbc1264a2b94562fd251cc7c711611d5e1ae87572565202e27b852921ca202a518d09519e5058e0b18b448fff1ffc3df416382f6058c4b64a2f818648a2515c7ef212a4a7a407c51b101e1efa0b1cb8702c62762514c4452511289669289d894430ce45914a1b8da237b250bc33d13b1228e197907285db0bb445145f385da17ca2a1c2ed0a851c5e176871680170bb4005470585da1c123f2c2ed0fc92856176906c8e270bb4389470985da1c22509c3cf0b3234ca503cac30a322312172c60505c9280e3f787f70eb64c1a4ffc09d1b8d1e66190881c8aab1e642aa41639716058c5614559865e0674135855893fb2e541ce849491934a443f748bf885a1e3a44ac1a9054100b684a90630059192e1a1842d0196192a434c5db064a10b418048598a0a21623cac7f310821f1c45f402d85da0c9c282909d02c23264077802d22d51e4e3c98bf686e3096400942ed919214641b88895063213e43ca842d05da1e3a3cac8c909f214643ca437186e221a242ec51910391e563ca87ef13fa14a22bfc6610afd0dc646484f910ba) (ReplayFast.packedGroup 6 0x97483780230656311c0f8867b0456348400a821701660d84188801b10ba2bac438c4cf218e128242ec13b222a297a3bad0c9229a16dc945857b12ad005e1a3832b0e66005c85890af22821dd200bc34703f64aa439980171449201e1b481448af308d42bc822e8e4b114433d46c394362b622d4c1fb01a60ab4007822f046a06d48d8441b81861c921cbc95703e6495215ec4cf0d7e164415e84a0867f25144968943047a247a0d4c3c5077635ca0a2c41b028a0cfc3fe81a9072e251c411832710ba25021cbc33f11ba149c0c084450836051419f84590a4e149422792fd026a235c24f880723410cfe0d48921035225241cb81450a4e13e4222818110e20cfa1cbc527028a0e5c30687850302230c4e34397835225240a28c09083628a4149c66110a216a426a84d30d220a4c3618393072e397a514c1a914ba0a3c5a649dd8a4a04d4482441b8a4e1c040a286ff0cc21b3c20d8df10a4a0d3c91b8135244e2412438c73910e124865a184b51695221644290488ad7143c086441b835225242938701028a149c8448181026a1494916832f18121bfc568866113ba106c22786910d7e182449080bb232615aa4eec1450a4e1bfc56892fd1555252e19790848847108c4a54147828e050448e491186720cec488495387c620a2312c1ff033116a63048bbe8353149c0c081a9069e051405d81fb065e04d48448525120a069c2d480af049208ba0d4c6250a4e05142d48823035218343c28adf1187230c4ab8665008e1b2a0d4c527028a208c0c08135028a4224197852712fa128422f89c70c1a1e144a9839324b62b640cc81a9218a13ac68849c792fa117c09a84a115a21bfc36286c90cca163c0cc893f8c1a1e122d4c527030204d40a290890a4a16a422c8113222e12742cc893f069e241405d800f15d20aa249fc5a90a4e051497e86250e02113c216860d127d24be92384a0886724bc2198930929f108c4af48a38106054a2d4c5a90c4a2b7a2b5cb07065e4abc26a849d072a43140ee856b1145248617e89dd14f516a62938145030204d484485250b5207ec1a789050176043c4768249155d16a6293844f0c4a10b430689210b5224fe81587158c0a246a2d4c527028a06046048135211248b419786ff0d9e198491385a90176464c51481dd0622106c34886090e29106e56e841a9243259425989548b53149c37f896518120bf42d48151096625541eb8adb0d7e2b723a6c4590936019488b46258c4a1d3446ec1451047116408988088e9b149c3a68625104606040a28527085e235e1a7844f129e055422c813512fa02ec49a80cf0b321e2469548238a4e06043a6862508b205142938701085e113c09a897d126a201e5818789a41a02148b6474d8c4a4bf40a247158f0e228a312c5270c4a0602320c3391369189621784f906ba1fc439c8625067e0512312c625063213e41ae87f70f4e1e2c3f7909524ca418c2938701156a2e54534462589f20d743fb87a70632051446e930506b110a62c784a0867f0d3c844813501760d5405e810f067e054a20dcadb0d8d10562888562828b051427c841b123e107c4a190490fde4254831930901fe4b3420a89452136251c2879204882b250448f80ff1286146418f8415103a251a20fcb5f038d106e29381810852106c28788190fde425482380ff2409106e20f842908b2051427c90490fda1fbc3fb873f212a1e9c82384ed15fe03fc05e92cd0e9a0e2c20d862512b9106e28c83db0846106a312c18f12bd10a60a2841f162e206220fc14512550dde07f92cc828b107c1bb814509f20d743f79095261203fc9668b38883f051421784f90a3214a43f7909508310dde5718145828a13e41ae87ef0fee42543d39265208e03fc1bb92cd15ee18945b9437789f20d743f7909524ca0514293841f038e10a41bb8b6a885342540e390630852426c5c24429a12a071c5c1441f828a2c2c25a8afc828b10bc29381450301063e92691c125990516214818f09f2107c38a851906ba1fb43f787f70e7e42543d3814524ca454c0e384ed163202743204715866604d438a441f89f20d743f787f7212a1e9c932904709da03fc20f8459259a1e2458e441f89f20d743f790950fee1e9c27681c720c6149c59083bf0d2a2b9c89941458d2a0d3456a81450f12208c05e821115ba117c1c5839317d62c3c20f860903320c142fe85d28853149c0c084f906ba1fbc84a926522a602742148af70c8317bc5ca84950d7634444be442989f20d743f79095208e03fc932842908b2202457b442989f20d743f79095077e13e484a904720c644cc2388afc831f063c27c8641127e247c21485190a521fbc5a09095038e250c98480ff20c60c7c4e3894719ee1b5a320c42d0a4e201c0c78ae50c82235c25c88de8c8324840c78ae50a4e14943208333026a254c22c850f126a445c41c859915aa3db438086ec962f1fbc84a81c712c9190627c85190a521fbc3fb86410f4e1164276883915ff2b5449e4921831e2b9449384b912412b960c7892b09f2149c28c85290fde1fdc3d3818109da42540e38ae508b21e2449e4ae5926604d43e58822938f1164287865f08ed063e293818f030113ae057891c85670acc34884ea88332d0c0e38ae2877f2c340e38b84831f149c228842f083204d41df82b3126a11648b6859910722c5c05d87010a92))) (q (q (ReplayFast.packedGroup 6 0x202414c92550df207541c985af07a502d605780ad0f86133c250859b1eda16ca00dc15d028a005c293801b06c21be4227850f04ba0cac33d813b016a408430681bb02a6042c05981dd012a286c0de850f0c121bc42e981d4816b116401f8478803705740a280170a4e0654351836104ba0cac227867b20421be4367850f0c1a07fc0788015016a006c0fe819d04560c4440686f083ff143c22c847b0dba133c1ea85af03aa3db40ff87910ba506560a2825d0a4e114c10b867a82bb0654312815d0276020410d415d8c4a06540a2836104ba005c293815d0df218342f792130f0a051c11a86970d3206642da84c68c4b1894042815c877f232c3f79095173e0efa312c195028a09740ae862502a603fc36d85110bde18343c28725188e16bc2b14725a0ee21c236dc14502f6005c27c835d0fda1fbc82c909509f2057c84e82e31a4a274a351c00d033e02d2312c139025e02d40cf891c82bb0574178c52708a1073622f82f0832b06540ae40b5816a16bc0e64235846a0b12263c1a1016908d613881bb1239059e0ce8166842f005401181cd0a9e16441b0825d065641bc05a8c47204202cc10b801b134d086e03e84c682bb086c042821b028a097433d809d07a213e41ae87ef212a057407f81530276133a0a0c141113d086e0a2825d002e149c10d82350c4a00e403e814f02a2247484491d504e21f2c25086f9141a1252312c7cb010201f40a7891d08c21d2424e45b3892a1be211ac67b013a02bc05684f90f860d740a987ef01fe4a3a10dc14504ba005c19585270f96086c2d98235007240841b0825d0656476c0fe8095029e286c25086990df2183430490b90ba62bba11ac527029e128434b86990df218241198235034218922d9c21b00fa086c0a7887084fb394c351421b8f9610bc011814504ba0cac33d860d002a16cc09d827d0942175410d8025058116ce12e81cd0b2216cc05a46a393c603f44078ab8898f054444f891c85e31a5c263427d84ba0cac09d8153007e03c485c801b033a045a00bc1450656005c178827c8b270dbc59f823088c7030c06289ac84fb005c0a2832b04fa451c293846324ce0cac0bd80d70c1a451c8648775010a1e14227867b002a431a231c42f0a4e114413e80171f3109f60a2825d04f903f607e846d08de054475640fd9fe205442388e9c80bb1a4402385bc802f0514195801701fa07ec1b88259068e17c4184846304a62c7c31692c7055a42bc030805d036212842c982308c5b09640fd832b23660dba129c309068e07ec19585b70fea021405a808b04a606e402f87850e7606644ab862d0621118e184825906e207ec195846310f20dbc643822e88c70c242db8463010a022c05a4309868e09641b881fb06561ccc2cb841b216242bc303830901621b4c11880af015a06c43e181b7010a10360a9840d1239106e3998597068e09641b881fb0dea0cac15e8015216242bc30383090da634841188041110e19440da841a8cf3035c2f8c17b028916ce1158f9281fb03f413e4565939a11ce14789e4851710bc14540fd802e0514293817b01ae09742db808520de0f4c1ca84cf13a22fac138891d089e436a00bcaeb028a008c07e8473065609641a38565002e05ec1b881fb1bde017c576873b062115960fd8059010e00f494c401795d60d1c12c837103f64aa409c815320ee005c27188ac88e703f413e428b89f2262440789fa84fb209c93340fd8046051412e80fd068e09f40bd846308e602bc6f781fb119a0a2a239c32b0fea05ec1a381fb04ba0dbc5ea8ad70bce0c444ab8def01b30dc4575880d01b21b1a231c34706e207ec12e86f50656118c00a9065002241bc1c785b3036a17542f880250aa609dc8a04463868e07ec12e832b06de2f5456b85790be20c442a981b504ee3aec0ef812f02a509f61a381fb04ba008c19587330b2e06dc14f8463015e02b448e87c3081a09f40a98ad9105e3272231c1fb15ae02c4827819f04fa008214fc1fb036a0d1c1b8825d00461bd419582bd083616cc06c829f1939106e837902101660c4400d880d0db50af61a381fb06560dbc2bc829f8aca17c207ec14504ba0cac15e80fd00aa05ec70390e903be08ba07ec2bd02a20af4040829f00fa2474097846101fa09c443842bd828a304c14f814504ba149c15e86c10d7e16b4392809d015e02b43e1815315ba084422880ff0f86106c88b8515085e13e498b85288837100c56c8c0908c6045a15ec25d00460cac62381f120de068415e80ad042e1f0c0a98361081a247408b81bb00ce468425084e3072d10360ab8e32857b0974392429f828a097437a832b053e16cc15e81ed081a336c87f8232881b0a7c15e81ed0b5a1afc0a286a30a4e114c37a84f904ba0cac0bd808100fa42e42068991032e12844d6811908350af60a2817b01ae149c0a2845304ba19ec00a829f0d7e0af472f84a0857b04ec15e429f828a304c0a2852708a6217414f8151029e11cc35d847c88e7116456e8478853f05141b08527028a114c42e807d065605440a78473033a0a7c135887088e70514293845310ba0974195814f02a241bc03e86a300461bd4239902123b6006c0fe8311142e1b1c33c8577216511ce2398545034215e4550830517b911ce33c86bb12ae07fc11a9125032e2ab42598473014a2a9233cc6c7094219e42a7899090bb) (ReplayFast.packedGroup 6 0xf5c2c783d088c303bc2f94401865e1002229c44511b110e649880a3149d1076100802088370b8c50e441784020d82206c317062a293209ec26b069a055444181fd065e495409e4401833a2b5a1edcc1b11f904f6330924b10f609ec09e916e87670ecc4af43bf8dea21421d9d1f314e5083e2ee820e872f1d04824420f862e3a24175820e871f10ec405436186963bfa107cc1b0152083a184c6610d890bfe60d8a5885fb0294054890c85c314645fb42bd885e10e2065c46301950a7e1a089f680bb01742e04281865e1e1a13bc3450839094e2b890b6805300a429e41df83be229211ac33d0c8108be00b86f684371af44004217867a49020f9c34f103d05be19187b6828b0cec19e89ac81b30cec48d40b9885e253a058c5d910c9010619d92a2803717645464017828a0cac10d8259068e0dac0a2821b04b207ec2938371002e006c02087bf0df1010609d81c102f60d1c0df827315d62b6418482ad06dd006e10d8145002e070412c837102f60d1c0fd832b0a4e02e450d801b0df218241b78231258e06d40208a00803709641b8817b065606fc2d4841a802f086c00b81450a4e006c058837102f60d1c12c81fb06561be40b782350d9e32341b78def071e4b1c10b81392162138c0f940b186e205ec37a80b1163e2cb422c80d902b2138c39d82198f86018424e40d982f602c46f78b1f06e20d1c12c81fb0656085c2f6839704ee4b1c117862d0432094c06c4277a16220ec13b90d30935085e1a3825903f60cac1b788470f4a4b1a058c371068e09640fd832b0e660c2485790b10b2e11440118ad901622cbc11880ad036220443e181b70819006e0a2821b06e205ec12c81fb002e0cac293844f085a006c37c8281042e2c7c43c89770dba08bc6028e52850309641958733215e42c414080b11a420b8200dc37102f60d1c12c81fb06561bd414f82171bde21e49048579003608ba14fc6f5068e09640fd82bd0612005414f92a885c30d1c0fd832b06de211c0fb89a68173009405c92088197246c06588e2825f418c097428d8b1e126a0cac1951235086e0a2817b002e031627c891b085a238c06580c483430c9c40e40c591c603141a1891a832b37f4471412fa35a28c2062cafb11c502d62168e0e8037086c10c4017828a006c429801703420d8405a85f101ae020c03f891d025e054444f8d28816b005c0a281a106c20cac30687852462499c09d80b502a61284926912f057641dc44a871a802f0514217852708a2005c0d085c100360d845ca902302f6035c72b81950b4a169c0628aa88343006c1b08017028a0bf40bd80d7065609741b582ff051a02140bd8b950c422d1404e80ad080210843e182e102a606840ce83bf249a096c6eb925a85fb0514195825d00360d840bd80d706d60bf417f828d07660f6a1dfc4f9077d0f6e06b852708a22d121d9c14f02a201f48ea891c86c3051400d817b01ae149c227836081e303c42504361885e118c72b42f1845616ea14cc0a71b0d0a2e04d855f046d09f60a5814f008a1f0a0f9c1fb215209dc24f84e90621006e2938145002e006c0f9823502f6017c156816f06dd08d6399859706e209640fd832b0df242bc0b790b1092a32341b782310cee06d414681b7015a204412d87c302a507ce0a2801b068e09640fd80170656149c0a381f31436070411a82170c121be211ac1f3003605140df8733065609640a381fb068e286c05881b50382005c29386070df242bc2f28231008219420f9c145003608d410b80bd04b2051c1b8817b068e07ec00b832b0a4e1be444186dd10f2113c2178b1f1bde08bc316827703e6153c02f8c0503be09f41ea8e5307162dcc1ed87d684fb26441d984a10232162211ac01b028a1ccc12c814706e20d1c0fd80170656149c37c8883216209dc0fb80b08437435c13b421784b207ec1958592828f00945ea80b98baa348205ac4a122120f4a00dc147016a006c00b81450a4e085c0bd80d706d2113c05c8151029e01fc041821a8173113c0bd80d706d21be424a8235017237d45ed9266846b144424a85ef078e442492d87910942102c09784ea828f19e40a3422b87261634250415d89a6449a0a3c42f028e053c0a880b500fe020c0a283690036005c293815d0437247484491d5060a323437c415d828e053c0a280b50106085c1b083690036005c195852702ba476c81081fd0c1a1be410d8883094218c411584d509a61272115c3cf0b1a4424517415d829e020c1b0836906562f540ae860d0df2086c250849d09a60f3c2c6910913ce16ea10dc3930796105c7c991b1043209bc304415d80fe020c272846102b9085e00d814502f60a2a0aeca750ecd051e05a801b24620f42086c5490b8502d617881450036051c0bd8807002e0a2c05a85c1085e183420b8f93007a46c437086dd09f2043413e41478a4e11440a288070036005c0bd8147085e085c7b34147885e13e40ae84b9028d085e0ff8f8f0b2216fc2ba806b03a2358a0ffc1d71ac5065627c81470b4627d44c0864b143105764fa880f1301051e4fc880f130d006e0a28c13003503c622f869c8037057405a850f003611640a88478816b005c29386f8803705740a2836104ba005c293801b016a1be424a85ef2426051c11a8699127e075205ac15d0036051400b852708b20d8412e832b016a19ec5ea8451249a)) (q (ReplayFast.packedGroup 6 0x20d434f880a83c3149409a9089120a043c8c7817b04ca149c38081e1085a36220f0c5270e020cc428886ef0dda178c32d81e10b3a04d44974439814a10e22c5c8e323d2267a2a3c59b094110562a2854708290d862f18806854309ac1b0808b0541131e26385a10b2a162a22ec45d06a92076784848720190c0e32b829b06050bde18282f710f5204651c86c8901f441436243038e3e0c0a20ec41d2551203619184f902bd202e45d8fb0900f16bc2da819882e705540b94801a12a13e43ec47f58fde425427c91e9173e2a323f2c34f02aa45040f082a28fb32e7c980890a8faf288c3ca89ea81e303c424e47bf865231f23dbc201209d045622c81148f4b15242a286a48db716dc0f8412f80820e3c39986db025e13e43ff896c8f1b0c8c0fa83430d9a1fcc41b883f108204a43b9875304ce1324562815e825f0ca44b68163002608bc4cb8849025e498c4e4478992c612d44ba44b98972299236dc6db0082005c4cf8787a3e6238a3c2c7ef11951dee7b383691f991da648184b512111d7604880208e83266c25a899488a714a45fb84528e431d7482c877b0f3a090236dc38f07ff13e4442438f95260a4e1c780410e660a4c1ff89ad0a3613dc117891b088a14a43f686db20b232fc54d429387fe2b3c37a912105262af42538ac287ff1c844d686d50a360ffa390c9ad0a361c8428d844523e228fa390c91911f21a143c989128a97043c0a944a386320cf43b4438f8e661d0402084a313520ca448b854b15720e3c51d822f0a3613dc3908529084210ec3358ab0871f245c28d838f23e22ac43bac4210cd5152e2a584a7045d1c863f687ef20b22f8c65f826b152d128e25180410e821ccc3ba851b065213dc39084670f2a21cc47c8327088a14a43f687ef20b242545f1826b146a0d04295846102d91c8639084b5146d1c8625a872112291dd64698c790946262a3a5c7c705c11186027846102bd1d0602087410e962b2c28d84af096a2b0455d882315661e4c1178a3c8e972b3428d84af0e9615ac00987fc8e9712bc25a822f122a15f451b4741935226ac25784b5134a15ac4d14733808237c2392c13b0d32167425046db8db61fba1ffc91b147e1c84567404187fe01040bd8aa28d0b14441df454b8a96245a1ffc3ff00821c94342822f0a2e13e4222852909f71fb43bb84fa8d0b0ffc02086850e4b05ec48f468587fe01040bd86848e3702940518a448d0b1a1452042218ffa044c197822102cd13365cf9233013a1f921ffc041099a05ec1ff46e18d0624f21ffc9490a4e1c045a584a3088a09845318f99014631e409785dd1b7e2d342ea8b3d07fe43da266c17b008225243708a63002e47ec22284f90a521fb43bb8ac709991b8663c812f10922d342ea8b3d0662198445342218cda44a41108a7688bb05c422e46d9a0c642541938b9f213a1b6404e80ff0e951b6e194917a8d5b0b3c569464f865e192a105c5110bde0b720b7c1fd209d01063518a930d46246c3518041041605bc11784af02de08bc27c835d0fde42549328ab1092a19b42538ab88b6747b4932454ba3e628ea105c6a300822b3410584a3895e08ba105c6ad11621fbc3fb87a720c6215435a835a831f29e42598a66827b116409a89350f1225f2020c0411236082c11785170dc10106105822f0082063c5498517027a4c142a5418f831e08ba105c0410946246c49584f90cc20cc419d831910fe0d6407f879f054a42543b8818922a6243417e81f512be16cc10544a385ca05be8f98a3e825f07d40b740b18c9e1e2a020c0b1008208bc28b812f1252243c27b831b103a231449184a7084219ac492412f831e2a4a020c0b1025e23ec494890f094641d4020412f81620b945488c79146502c605886790db61c6c488831b06b21e7c197835110c241c4097471b863613dc117851706a2111418085290baa1fbc84a9063241e411c42a82630def03fc31b843e8db702c411785170db62464370c4f9063210b446246db8cf2145c0c78a990672152a0c7c517031d1ab68f98a3c8d470cec18c88b6831f111418c84f9118902c60588acf147e31e448d40b186320d4419d83590f3e425434e84f7237202c4356890d14e621fc22284710fb229f40c781928d3b2a348fa89788cf30cbc0aa834d04d618e4925925504f515a634785688c97199c07991810d961b141378d4a8c8b0cec21787d88c830d7449e463b9d0a0a141448f2503663e92318c50d139518b6096863a8c4b17543c642a7862a1b341ac879f054e1e7482c88570a3e05ac0b6802d818e013c016453da4ae0d62008c011001a05220d4c625035214f2312c3b507820f0c6ba46198d3e3db42cc8934821709c408591b48be709ac97086888b67175445344cba3ee01941e842d185a216ca1bdc47903a90b76198930f06f509fe54782dc82b74254980815b099609fa2f8d05b02d517b628f816a882b17a420a45c38b4a46bc2098618863b140c18e42f185e217022dfc59107a50a4608282908b6716945cb45438212043c01042918c8a0a420c3c5a5030e187430085ff0a8516a628291b88527302414945978c6e061a2c9c2cf053d061e24486b8830b06140c38128834f069c01045898a0e11ea114c327045115e628185dd0152306c3e283f68abf0ccc2f585730de114f67f583bd1afd13ae0fd834b11d1131e2d0882c88f3) (q (ReplayFast.packedGroup 6 0x442c93e865b02120da465887cc8213027c2a840b5807a1b3c293803b1c5a0424089812b09f210b446587ed20b202d2084c03d02a600ec084813d0ad6046409f84f9085a14ac504413f930612d44c3413d8a4e00ec716810e8213054c2938e2d037e130409d85f3027a07043e7403d8a4e00ec716813f007a044c0a5817325b900f601e85270df204fc01d8e2d02a6043c084847d0cde1164454868909a64ad405341098a4e00ec716815300860d1c37c836b027e092496e81390a4e43cc12581cb0b220f4c228842d042900f601e8113021100f601d92fb09f2042401e842d08fa0c9c294863713ad05ce87984a1254a491c2a49148829343cc2a381ca821f0044961826d021d029e05382991add029e0538d991e6d029e0e880a71eb104fe293803b1c5a010c37c85f3027e044c095888b021104fe1a585270df20dac135910b02a6022c09d81630dca1f3441a8d3f090a340a09ec3d325d504ae0df80bb0a85042621687d7096a0422087c0630291033606690f307a5042628c88f323e227ba067c2ff163903362938451085a07fc3bd40bb82b2105a05ac98914124acc47b40438a4e00ec0c0403d93e247cc47a403b807607840bd85270086054401e82a903c200ec13581b502f6010c01e92fd24d2266418986370326129c27c896506ba1fbc84a90630dae1a7201ec1b502a2070431c85270dfa02d4152803d1ff604fc12340b582a204cc0e086390a4e18a41d08907027e228c11c80b4808700ec09981bf02aa054c07f8109021e150c482820109c2292c189881909f2433201dc04303c203340bd85270076053c0428151010204fc05d82a902f60784066803b029e010c0428081027e02ec03e90bf0326149c22586370cce0e1412284a7039102ee0c9852708961bf434f80b90b4100ee02181cf019a149c01d91bb027e02ec09e86c5229a465c225842d201a40bc7f98d85009a224205dc17b008646ec09f8193019a078429386fd106500ee02180cd03c205ec29380bb0b2a199432b86670326144c01d81a3053a16dc5a885ad0332033c225814b0255033e29388ed02a6177c0b99183085a113c2e682148077199c332834f02aa00ec36081b903e2022c18140bb83c203340bd85270dfa0a6c09a854b027d010e02180cd017607640d780ce83b3033402180bb02f6064c2938657019e053c09e81d908964204122881116a207cc2d041d9832620445a883cd025710b42d040cf82f6078406680b7027a04aa05dc6a703c205ec1a78527090604d405d86ef027e033c08788ed114600f422582f708160af4220842f08660764478440b9fe601ac757856f206609141dd8e5f20450bde35d90f3094107ce2178422808707cc021813f0839010e08782a5007a010c0a9813525b904ae2fb812a83e703340f9813f03c205ec29386fd053507ce0f0817b0a4e1bf4066834f021e07cc14dc833032507ce29281350176228c41c8459245e20ea095c527085a113c1329029118e01b2066c0cd03c205ec293812b03e60a6c0a882a9854a300437f86ca853746ec37781930d4e05542938385229a225c36586c500e6465c882842d08a240ac8178d85201a161c2538e870ada3c24444806a83e7033409586ef03e606be0a882a5007a06ba0f9c1e1019a05ec09586ef0a4e0a6c0d79169054a042437f880f04ca07ca0d7c1af22a21e94363429b825605ec08782f7069e054c4768265257104ae06681e102f6149c31b86570cce04ac2ca8193095a129c0e480850b6e0a740d1c1a305350a760f8803b10210a6e1a7815501160a6c38f829d103d04ae0f080cd0cce13e431b817b0a4e04ac0c984a712ca0d743f790630c1e2e120e4cb59129a47fc532413d8a4e05ec0f086fe82570d3c09a80bb027e043c45181531072072426a84e5022b114420240cd819a078408a91bb027e146496e812b08ba13e409e81b7004104fe84489dc822b03340f08519022a13e409f845d055204f609e801c855304ac24b802100fa483209ec7b7013a04f209fc1e109f2044c28c8081259e027400e813d89f204f208ac1e1019a045496e413d8fde42543fa87d8822b0d3c29281350176422409e89dd254a48bc08780810346228c15484a509aa139422f86710aee4b44205813f03e103360668115083b324496e4115819a0d3c09a80bb2112277408781531146494c15240cd82f60334210841d0256044c08a85bf032612bc2568b628b7f202485084dd25e247dc0a78083120910760f0922f25ba0d3c2928135017642244ee810f107503360bd80cd022a044c095819304ca12bc2568b63069e202426e85bf120a0d54098841c8b7f1f9404190f30b7d0456095811513b920ee45182a901e1033606692dc8fcb00340e540cd82f6078429386fd069e04d405d9089019a033c4ee854304ca149c4518e0e83c31b3c19881e104d606fc63a82010382150c3f241e19076078433092fd02f61bbc0c98847894e259241dc42f03c2198497e817b0dde064c253851723e229f2377c525026a4224482810f14a60a922cac34f0a4a04d405d9089120a043c04088ec87b70f6c4a041ff83fe3e3a0f0c17b0a4e1c040f081930b2a1bbc419c69f0a4e10b42279031106a121480646ef86621444376865b082a1bbc416c5e31065207e1888201092e054a2d0cf09091240c22cac17b0a4e1c0413281e10326) (ReplayFast.packedGroup 6 0xb540a141a58a3211640d241d9921a10ec53941c989f200a44868a73149a23bc29441c3a3e213e4427895e8373044459290a0819f1dd4294401d803a10b428b81b909f214a43f79095019e21bc1d941b982f60074216851709f214a43f7909507b6454c0d7c2fd12bd007600e810f0a2e10b48f88115895e2a2a087c4af12ed007628b801d02f6043c08a84f9085a033c8f8852914c61fdc17287a7147e0d6c16981b513e504560bd811512921a8c48d41158a4e03cc28b801d02f6043c099810b022a241426e81a589f200a42168949081a243429487950fde25e484a865f02be03fc3f041158a1a003c00681110c62054c2728039010604520d1c5991629043e0878a58803b05ec28b80cf003a10bc27c91f10a521fdc3d384ed14c5007606784f90a2e00743fb87a709da25220c7c0850b6e133c1e941899daa121c7c041739e0e121c805414389f20e5a092ca07038d048e19c83f281e703cc09180f312c9048e8f98a7c81e713cc079841f005205ec48f91f3148103ce0798041038e42543f7810509e60d7406c887e81e703cc2798029007a033c84a879f0fde0d7405fc0bf021306d447b40f389e600a401e90950f3e1fbc06784ed0c81033e014892b23e6293201ec1c712562f64526403b84e606d41628deb03820bd410181990cba49ea014c279005204bc020803d00764bf4053c4a713a900f627c827900521ccc13c8029025e129c19480cf014e00ec149810918a603cc0c4826703ea0d0c01e86cd064a04a43b784c8807b00f44bc410986521e345c240cf84f200a414987ff1219029e13c80290e6609e401d8029025e120c1df84db0d0a1bd409286610d9e1b1436580470aba17d42a985cb04ee1a9201dc2790052010401d812f031e09e401d8029025e0104067403b89f209e4014812f095e029c149803b021209e4014812f095e029c14983430076044c233851719ee2a2419381230c1d04261a184670a2e00f4191897502461fca053d273007500f63398cee807709e4014812f090601044e781af0906149c257887712d100a601492fd0212029c01e803b0286058c0b9818f8a2e12bc2be88de82e7029c0a18163007a00ec067414389f2029c01e802900761ff4009851702861fbc84a858a819f12bc4cd40a7805215ac01e803b0a4e033c0534123906e210482c87530245010e3ce879f212a010a091c16b00874164366816d030a118201ec02925fa00f401d85270df2010c0c040cf8df2010a01ec0290076149c01e9121030100f628d8143007a00a43368a7717c209bc0d29129105a033a087c57d1279033e014856b0ffa004c3f69059197e1fbc84a84c1019d029e4c789bf116a235200dc01b14e500a6053803b0052267a053c029014e29f42538a80814f13e408780a70a3600a40918a63094606e45fb8a728247146c00e87f1214e243422281c2814f00a405381af08d6048a053c029031e043c19886cf2112029c0df812b017604ec4518020814f13e401481a30682029c3b4413f86320332014c03b027e13e408781d9005205cc97b81c9046a0c8c45f41738372083c4e6402983b200ec09f810f00521a140b989bc805304fc01d802923ce1e4c4dc4029821e0764330803b027e13e409286f5016e175418488970d9601cc0f080a323d2379c3a88773041a0624152814b02a236940148d4883c3236497a879282e71a140b989bb096626da0ecc13f007613e42c588e3212a11143c241c986621b3c095857e827f218c09f41c38cc2049437a87ae827f04fc28d857d12c905ce60486610662105445385e312ae29c4363413f821e04fc28d87930afa05ca0dccc090cc20cc420a88a70bc606644ab90aa82e7257c3428948827f146c2be84b512ed043e087890d021e1e544bc40438f7e010a09ec0692541043e08784f923e62a3428d84450a521fbc84a9063213a183c2388a7c821f00ec8f9899e819b08d41ac403d807a010c0668113225219b496582a4819b2b7c01e80430d9e0cc406681b9021d048e0d78a7e821f00f4034803b0e82028c8fa87510e7210b407540cd84d604f2021c043007613e40668113027e043c0b181230a3605cc966895d11e2213a0b9c0cd0226010c087816308fa18dc01d813f0246146c27c930310821f1c00e412391c2140441188d8821f04fc066804309f2042401d84af12ea237c4a28501021e256c49c866b02461084295413f819a044c02184f91216242419384af08fa058c31b88230dae24043a58840819b010c3b487950f11010e8f98173019a010c08784f9027e1d5c52b413f814e0d741a0813f0fdd03360b9803b09f22674066839a82e705cc021810f037347cc27c87570345063e0c784b5097106be25384af14f1068e52884b514a9043e194810f007905ce01d89d3116a1d0209fd063212a2e7c307813f0871033684a9063173e183c066813f8c6e1b6209ec12b23b1043e135899882130d4402140cd814a028c4c940b58632085a053c42f01862bea01ec5270076029c01e86cf1c5a04ac0a580b521e605240e184a101e2491c7b684d304de2ada05ac0a702264b72053c153016a00f4293803b1c5a06041a38109019a0dac658810f02721b3c0e585910f9a029c14b86ed0dd614442ae40cd8a4e00ec0c081530076149c716803d016a04241b4810f027225fc0664109868e1b3c13581bf237a))))) (q (q (q (ReplayFast.packedGroup 6 0x42545108a1d013a13445b940a7855212bc25380a7094e12bc28b80bf063e13e4020801d0442069c0b386330162143c32f847b01fe057c21691ec8163145c423814301622d0a110c4f916522d2c4bb80b1867221f2053c51709f20594117801d01624a5c0878555014d02c642380b1168502fe15482950a2e129c256822109f2010400e833303f6069c099842d0a521fbc3fb90950f4e2884984809d01fe054c05f8511018a17bc5878b5b046e020c04281b0817f04cc27c930901fe054c510809d008200740b781fb063e02fc50e8b6b16a6197c041876725ce0d5404d41a791c6275494b845321da069a110c4af09064b744bb801d044203140528b72852b059428d801d0552129c14a855512ca03140534295821e03145a1422f969615544bb420d969a13b459541f380820d2c4bc88ab034b07041584163857a2e4205fc2a90a2e043c05f80408287129c59040cfa59a39ec92640b1867a145c43e40a79292238c4a7878312bd010615480a702f6033c053851701620104551891b057a007456784f9209203143f782e71569033e05884a71579031629389fc8163029c0bd801d045e031405380410162050c19d8645003a08bc28b84f70daa09e459681f3019d050e05880a700821b54106412f8daa0b840b1851709ee28ac5b9410f825e2522058c0c5014e010400e822f0286069408780a7008213e418a80b0821f25e494b810e834b0cec117851709f221f44234143814e050c0bd81a4844313e45038a20834b007429389fd1699050e0a1801d053608ba062c0a7008209e427c801d045e145c062833b10fa08bc28b84f905c9050e0bd80a6818b00741178517014e0104062817b025f4b7c59e84f903922882062c17b1291029e1548517014e050c0628445025e06944d880291386279427c85290fde418c3078637192106960978517014e050c062844509f214a43f7909520c64c2451080ff013a06944f2860f0f0248ca0d2c12f0286029c00e9297095e278a053c2a9025e029a0a1c14305c24bdc062812f139a06945fb87f10fee429c3d38473003a11142608221225226d44c485d517a646bc4e0912113c506964d881a51399050e09780c50ff60b8497b84530fda1fbc84a82f502861cfc14a89cc85eb26c40d3c86f139904be0d38143148e0bd4089812f095e481c4bb42f592ca13cc4428142834f0aa417f81a705fa0c0455e82f7159e0e3c22284f70a3614a419087ef212a17842ea850d173e0bd411442f789f20bfc17e8301157a0bdc89084af15990c061c784450a3613cc464852885ff291c17ec3ff1235069e0d38a47071e146c0d28ab485ef0e3c28d81af10fa2a8a0d3c51b034e0bce4af87991255069e48d81a705c225b44bc897705e62524890884685e7257c28d84f505cb24ac4a788e6834f0b84257896c81770cbc05d812b221606fc0d3420d863e13e4106801d045e145c172850d085a0c0417b852885cb007411785170f320bcc17e8a9c841b007411782e5041a0bf627d88b085ef1fbc2ea90950452288417ac4e513fd0bce4a3879912810b96253894285c3005c00e42bd89ee10bc50185288567280c45842b183f60964195836f24121b0a154c22f00390a76959926116250a6e2538b4285331b844bb429784f61b22149c0c301ce40ec0b4428ba09a288213bce55090a391a136c2f516f5099e5a5868316250936096889c841b0e3c9408a9e83432d340d08b3c83e70c7c3f789af0fed07861a0833d1621023e047863083b316ac10641af867a07ca0b7c15709d5059e0aa88ae825f09e409740ad815a05ba0a1c27905250496182828a807b0cbc0b3401d803a06bc01e851b0249007601e801d035e00a44c68993063e0b843f79095143a4b5208ac66b084214a43f7909520c6099a01ec115007a06bc0a184f906ba14343f7909520c6099c5464143835e243208ac03d003a06bc0148115149a050c28d84f9121a10bc29487ef212a2a041bb9308828713e4014898d11a2265c18f835d03c24b3208ac1af007a050c8908114835f09340ec84f90a3610b48f885290fde42540d79300849b09b401e81d909f2093428d80290afa10b429487ef212a2004406809d01fe02e440b847c84db09b40ec851b0afa050c196803d09f210b4396904912361fbc3f89095214e203498080ff013a11f405c85d50dba46bc63e88f684db076428d857d049a25da133c4cd045109360ec803d0286448412691f312f1093628d8868848f11fc03541e18fd61fba0ecc01d0f0d00f601e81e114f9072621d91ec824b07640e4403d83c2049428d890d09e600a401e8245888a47b2092c1e1003a2344014898d09e604920f0d1f303c2259210ac605135907868f9802903c224aa106c6910d9107fe2ed8b7483eb0bcc89f41f386862a8a0f0c4f9083d070e80e8feb07e23752085c12d0215069643a886e828700746f8408f82b2023a09ac1bf069618b401040f38c763daa05ccd111011023e28684ef07c218c200ec01d0172050c8f98519039100760bd80f3003a069428680290326149409a8459093a445c0e18ad500c220249268631011e13646eb83e10561070e079801d0326149409a911708b2069430c91a8834b093428681550a4a04d422c849d222e0acc36983df1051050e4868143017214640e1414381e600744b6817b129200a449581a512ee) (ReplayFast.packedGroup 6 0x11411b80ab003204c4173817b008a05ac0e780c1244a0b240e44045868a05ec00c81cf05ce04c410f832b113201140fd81c9015a058c37a8c8d0286051c0b382d70b4a220c1458f69017a27b42f5888c815b05ec0b58045043e2264098832b168e1cdc1b386d5026201141a281a5056501160bd816b043e05ec44c8315250602ac17381c90032073c098821f05ae050c37a882702c6004c3ad9284803305d400c817b05ce04c40e4816b015601140b380a510de1d4439c8372808b0b9c0e4831f003202ac0bd816b04ba04c410f832b008a02fc11b81430dea08f40b14045803202ac0bd816b05ce072406b80ad1bfa1d6484a81c70442042c0dd802104b602040cf80af008900660da821f026205ec05f8325065a00640a1432d82f604c412e816b06560ca611b91d102c50c960a186f50567059c1478162847b141484c84310c0a4c2c04e8cdf1db1087e072813083571a9c09882bd02f602fe0b58237064a04c401481c9047a08840d5821f04d20c7c35380bf0566147c0b690410eb2059c84680ce864b030c0984281863244cc91986370baa10fc61280ff231a0a0214dc061216907e618f831903f1056e055815b025d0686052829b03410c5609880c10155056e18a80a302b50c8e7b284871d9d0c862a4870c861744dc79143099f36184c7ce429b814602a414d43039b1618446c6430182de0cec05542e195e60b1c58d422f88de0b82105c31924ca057c1058105045d0bfe2f488da85fb16ec23c85c085ef12142438f0c85eb142c2af41ff9f723f1c1f68dc480af1bcc02b41f3888e04020c2c51f042d027e0c2818b03e5006e00d85dd03fd001e003809f06160be401285d5046248fa10cc15709c613a40ac821900410bce1b480e485170294281843d05150b9e01481308473167411c42e58d6e0aa2170c3bb0fd2435414a4017802e491216ec01706e9034600b80d083d7005c0f542bd802e14c2072c01701c90ace00b907c8563005c8e942a9802e30b214dc01712b10a5600b84bc8507005c25f4259802e130a122c017097508fe00b84c4846f005c593422f802e2d9a110c0171701087e00b8b86841b005c524420b802e2bc20fcc01715c107ce00b8b048393005c58441a7802e2a120d0c01714d9061600b8a8282eb005c516416f802e2d220b5c01713bd059e00b8b7082c7005c5c74143802e2e32098c01712e504be00b8a868253005c5b0412586462112091c2d9022b424c28f804280ab01547a6410f8d8e1bea081c41b1a49040628586f30a71032636886d30331031605180a513d101062858040817f005c86040ab802e2b22046c50506361b3496b8f4b219e05d43ce879f0c7a191c2eb85d90eee061484a909d0202040c1418129011a02ac398870503f228540648603047d00b6016816a81730e648cb858f0d91010e19e850506324b5c021821681630b643cf92d6812f473436e84768117022c41e8fcf0d5e40d2045c6370d5220f435a8fd080f3038470e407789fa46e2020c6f30ca500a600b8096803b0e8c03b4017803a0aa428b802900820dc429380790daa13dc37f808b063602fc09180790a4e0074014804106e21b5437f808b017e13dc0fd8017016202e41548517065e111429487ef0fee2d1c3d3825706b6282416c8b290c96050a05fc01d0052005c15484a7095e25943278976811701e427b86d5003a00a402081fb01620d3c154851706e20cbc4a481a1088a23ac29485d50fde252c84a8b9f013a08dc045923706aa02b424b890509be129c6e38b4280f30aa428b84f900f20c640628339017e01e40628339063213e4154851707e60074014804106e2149c1058079018a0ce418c84f90552145c4a7878e818b01e427c801d005201040fd8017016202e4154851706e2149c595893d041611142d98b1c817f0fcc4bc407989f20074014804103f6005c058834f01720aa428b8371065e149c5a689490d9e059c1058445246e2cf496f85290fde1fc484a8739069203fc05f8661244e10fc152835501d601a40a981312572087c03c812509ae0b7205fc01d005201041b880170a4e0de496e40b9865e19e463a8a5b0c7102c600e802900820dc46f840a78d9e05bc05d401d8552145c00e84f70162029c4958a2b088a23ac57b85290baa1fbc84a9063213a2e7c30780ff013a386200ec0a7003a02c458682a9014e44842578b0a803b0aa428b801d09f202c4053892b048a24ac5868ae324ca031457b40b1814e2bf425382a8814f13e41548517003a010405880a702c602c405f80b90a1a13e41548517022902e605380b10552129c28b82bd1685029e05880bf09f20aa428b80a7165a143408a40b1817e0c7c27c82a9095a129c28b8041003a07ec05880a7170a2d944bc84450a521fbc3fb90950f4e2884984809d01fe11f440480b91c0a198c32a84e90bce29c4087834706560c440f98632821f149c37f8297041902fe18f84f90552145c00e80a7008202fc09782b3021e058e12c832b148504be05382a90a2e13e418f82f3017f2dd44bc81c9115502c605f80a70082007412c832b055212bc27c8517003a005c02092dd01622e443358b4708424bca05fc2a9095e145c0538b4b02c625da058c977025e2e42053c0a7065a01041a3801d04b2485415484af0a2e029c020801d04b20cb4020897709f20c7c22285290fde)) (q (ReplayFast.packedGroup 6 0x3c7c0b88259078e1f6c3f18f1d00d601bc397802b111e049c91a8e6f01da038c07080671b4e383401f875c82e300c46ab807b1e5607ac3e58f1e80f700c46ab83bd0062355c03d81cf1e3a0f041f7407b8062355c1de80311aae0024760804b1e3a00ac1e0801d1e521cac41283da801300c46ab814d0062355c78e80bf00f63c8c1e3806b00ca00ac0048da701c605c40f8923482e31dfc14d81cf0062355c0248e0d00f63c8c2c78f0518ba019490b824f0e9e0c4c78e80bf078e01ac0048da701c60fb40b88065026208b457c861a845b04c446c813b02fe25b4513894080130a6c0e780311aae3c7405f807b1e460f1c035802b074a0e0c11f87dd0d0e1cf460883871e52159c79282bf0b1e01940188d57005602fc3bf8c5d246a00140248e0d04a2002478292171cde0ae4127874302620c4413c817f0dce08b419a43a58062355c78e80bf0e5620941c1823e853700c46ab8f1d00ca02fc03d8f23078e01ac14d8da723ee120c12c87e30e5e487c15fc0e1077d0a6e05f80e3243e07c6395882504b2120c8fb414d874a3c7a03dc0311aae0d7c2cf83d30062167c0f882bf21e500c6206803100f60f2c205407b80623c7c206814d079e01ec2c38f2703ce3c6c35a8f291cb63cb203dc40d029a3c7c78e807b00d6053c7608c1f0f76209414d438388de0f5214dc3ff08de0a52018cf1d00f610340188da705363c7c1c183c5082e1eea1e2c14d00d6307c7608411077f45fc7064383881a053478e829b079e3c7c03581e7077e1044706429b881a0f2c79181511cde0b9478d40319e3a103403d8031029a01ac1f6829b08de0ffa14dc29b04890c2e11f829ba1aa0e0a03dc14d090601ec035840d22763c7c1e5829b0615053620683cd07923c8c78f8f1d1e360b947378415081a0f347918f1b0d6e3c741e48f1f0b060b94737814d1d82096402983c4882f209412c4415890e0534760440d881a3c7c1b58f1c881b39d42c78f2307363c72205c3fd1e450fce31183f309063c6c35a8b511e510fce79186ab07e63caa1fec6b71e350fce1f983fc87ff054473743fd9d820fd62438f1f090620d21f9c14f1aae0e9478f83f310410e961d2837487e70e943138f1e87df442479443db84b2120c5a843d5829639ba1d2c3a51e390f168838390878718a41e143a5874a3cac2c281ea874b0e2c03483d3074a1a9c35e8f29078311b460890d5047d0e961c5806907a616341d2802b009a1dfc62e83c1039e16d4448801d1e521c9c39586291d8620940cc83c507220a542c384671e4e086c33b85c70b9e142c1988343058243ba1e2c483090e1a841618ec087830e2c03483d322123ca42368c110f6220941e243a5871601a41e9802b009a0e943d587b10f6a3b0c412872f1c76007491a8f2b039e16341e08df31e5211b41e2c23f0d6a3c6a1e0c6bf01c90e961c5806907a6304479483a50d4e1af40f58f2a874b0e2c03483d318223ca41d281cf07810f0e1738676878315cc2dd91091e56121471d87bb104a0a5423382e723f10e966088f29071601a41e8802b009a00743938ec31c763cac2278f2d07ce0e941c1856708ce1ea479243bf8b0e37ac79343bd817e3c720e1c28b03850eee81c90310c2a410a1dbc17f026102ee1a580ba839b073417f43b5a00e0dac7f6437b85fa187a04bc6cf012e023c23b83df00fe0dea0abc15902ae1d9a1d9c4d515ba45b41dc43b187620dc41b58ff087633f9c1a39008875f3d141b58f3c875b0d1c7fa43a99eee0dac7c143a786e63dca1d1d01b06d6400a03ac3a300e90a561d1829484b30e8c12c438787460e1a1c1c3a307050e961d18ec4848b0e8c122423f874608fa1c8c3a3072102fe1de80be8743169c05f439b877602fa038c071017d0e6621b80be872f10ac05f438f896e02fa1c6c443017d0e161db80be86ff0dfc05f437d878602fa1bcc4b1017d0dde25480be86eb0ec405f4373875e02fa1b8c3ad017d0dbe1d480be86d70e9c05f4367874a02fa1afc3c5017d0d761e080be85fb168c05f42938a3e0a4a17bc2f705f908f611e8ab68567143c1594355847a158a1a7c53f05cd00ee1a5803a81e709e4079419183060642006c00d23ed0d2606489b2868f0ed405f4345a306054a1a1d0f511721ba219dc4590e9a023a196c68d14c10ca624384851dbd0c962c6835e862b111c09843099da612247c542fd9df6122480742d79f260b5c18442bf8b3a019c1fe425184a20afc26742d79f26185430b8fa280f33d9c03c8d5c841b350c1068d1d1b2d0b2611591ea8567196422d429985fa06a60d483d7017d0a2e21a80be850f0fbc92c423d8a160b9a016c02d0bf10456305833d059e045211bc38d017d08a614c896c841b038406f8d44834f0f541fa80be834b07fc6e083eb1b8505560aa84ef013205e20cfc4c7017d062e1be80be813f00a404f8019041a05860b08174813f05d413c818b05ae0a141438019013e1bd491581a682c3062c0e4410b8a1a1414193909520c608a40b0923309ca189205fc0bf02162cca094c0a5084d042e0bf8128805b0cf42d4879d0f3e416401640bf817e271482f8954805b147c19e802d19c502fe0be8128817748dc05d40af89aa2a52056c71b2479011605280a314d5006610f817b113201140d5817b0032073c1738131043e0cac05681fb064a05ac6468328815b) (q (ReplayFast.packedGroup 6 0xe40f88087036a032a022c1a7008a31840f18232808b034404f8a6f008a070c4af4133822a023c0bf8aeb0df5034605b838f14de027e0a6812706e23742047c03b030204cc173813d08b204c408a802315d604ec00c845101a20e343bd83bf0dba06e40d9806b013e06ec0ae808e827b04cc08a8aeb0bf61acc8fc86dd08a2461430382d6826704541b4803b0301045610f813b0a4204540998aeb027604f43e5819e827b04f40aa8253094105562b9858f0b7104f629087cb0ae6128424e8697043613541a1413395d604ec1d987cb0942302c34b8133027a224c1298342827b04cc09d85210f96127427284a10d321a5c09e82ff21c2261415c413d827614841d9844d0a7104ce09d87cb18162bac2fd813b0f96128434b83110e4a148429c8aeb089a04cc17f90f8826704ec290849d0942302c24685771a2226141e1412382a220bc152411f97b620bc885411b8a4204ec08ac7cb234103562bc890c819f0cf42f840c79e02122480d408d9fd20e6c80885c100963f0c85b86af0745010e18c8043011a14f4495408d863204c40be88e3011a2434197917b07510236098817d10b2238a021c31b02620d5c86780430f3e1924495917b02fa0cbc47188591219010e098896506360d5c3cf884d12da031c102817d11c614740468042818f215c48640b18262031c4bc80d5127a02c406740d5867a0c6c098849112d61e7c426896481631414305892b065e09ac2ac8be3016223da067c979026224340be88e3019e24f428288e30c160cf43269059032a06d409188f6819f141408a40c782fa238a05ec13102fa243449e80c70e061e7c84a8317211a0b3c19c8be712be0354067892b0ad6259427f92e501fe3d2c04e908911c61e7482c81950a3e0e5c0ff8307023202f43db8ae8819f0b3c06740d5927a0b3c19c8be712be1c0c3cf908d062e035449580cf852209a4067896481ab04c449e82cf06722f9c4af87030f46429c3cf90950ad6259427f8f4b25ca027407f80d50baa14dc20340d5a35e187c47b859f05fa0c5404291c70e0e12640d340c7921a04c449e82cf067214845f380d502fa257c098850b0a72108438187a10e3a1e8c85382cf0672112417e861d0c3e238c30085ff0baa147c88090f903fe0c1c31b892b0236047c06386b90c6a19fc0c840d5867216a44bc405f80be0d1c1cd8f8e80bf3dd41ae8f76807705ec01d82bd026100ee0bd803b0ad204c410f82dd073a143c09980d502de055402f835b0f3e1e8c84a8739025e028c0928431027a03aa02fc2e700be07220aac03b0ad204c416e821f073a143c06a816f05ce07e418083590f3e056c0e440d5961e0ccc37885e50c1209ec855403b826205ec15e834d026609cc10f86ff00762b540bc801309a6137c06a860d02aa0b141368305106a05d40de8263061105d60ba86f10ba62c020bac13105fe1824227843104c206220aac17b026203543068017069a04cc01d817909a6087c56a8013057a09cc37f86930d7e1aec0aa86f10666098441a8f87090e3b6a0aac13105fe18242278261034202dc33a40d582f60b9c0b782210392071c84a879f06b6017e16981b502e900ee10f817b02621bfc15e8133069a02f402f85250d2a0cd406a816f007621ac0b340d597d609c45758695160e209c4bd91c680bf04c40bd82e7057a0d340998273043e1bfc0fc83291aa211940bb83010d9e0b9c098805f01aa0554278851102de0d6484b820a8653087c00980bd026205ec15e86ff026605bc194883504920c22194c86b0d7608840b384ff08621254418812e86130ca4184416182c204ba1d5c5410ec60eaa1edc50908110ed61da834706e23f921dfc131003202dc0d08db486cf0fc41038a7280970d9c2da83bf03ca079c02543d59eea0dac7c043bf8b6a0efc0f383c58f96093a1e1cf8d06d63dfa127c24f06ea02fc7f443bf8b6a3d1a1dec3bd1ae60dd47f043bd817e0dac6bc40758c2601d21b3c5b5072d01d67bd83671f0d0126024807487531e7c95e41c385fa070a1d3c53703510e963358b3c870710941fb879b0c3d0df619e81fe850f1bcc5f841ff863248ec06641a583fe0a1c0d243358d2a04ec56e433186623fcc1be8d7686630d1c05f8d8486273b5c1ae8ed48623135409d84d30f961272160c69515b90afe36e8b5c85730ea41cd83a6855f3b842438f8c85371f14094417382e612242428ef884a3391c2438e02849f35dc1b58d7c845b361c1cd8d7683e307c472883711c9107c61ae83731c8d05c60b886af0d5238d20b8ce630d6a38da0a6c3730736372a093cdcd07363752076c4710d6a2682033cd7d090a3642026c04b06fa0d1c6af404b9ac602fc7ba40318062358c1ba8f8080630dc41be8d60803b00c46ab83bd0013007478d80311aae013478f859d00963b0400486a70d6a1abc79483dd1e55007600486230062355c0a680ed00ce3c8c2c6800907e61a9c0188d570efe317478e802b11220074794872b0ae618a44128199052a119c10d83c30cee142c1988b511eda20a42e882c081db073c00483f30062355c78e80ed1e52304423687b1104a0a52076c06722123c8a033c3fd001300c46ab8f1b00ce3c8c0eb835f00123b0402580ed003a1cac41283f504b103b60188d5700563c7203dc62b04b1019e78d80311aae0024760804b00f63cac6c981eb055e) (ReplayFast.packedGroup 6 0x6b42a1833f017a25da09fc125011604a410f85e90bc617bc36781770262057400381c102ce05ac0b882f10456201c8e3808701e2117c14e8395035a1d6482c8543212a1e7409f841882e3001c28f80c3011604a410f81850382059c0b58119027204ec0f081f102e20df45a541f1829e0d8c09241e18d9e04c40bb8af9163e0864277845f0b220bfa092c08b0382086c8c1814f019f0e5c1de409f8a3e033c4a4408b8252087c2f78185000e07040b38213013e022c138812509ca1ad40e192f1055a25dc06181f08117084c0c28129035200e400381c102d639d48b682170116070c04e81e1250e25da109c1a90252087c367817702a2053c041823b05fe117c13a821284770e4c2a3421f825205ac0bb813102ba070437d421782ee13943c888670b1e06a2109c1ad038205dc3e18021093a0e54139820d84da06a20d6c13102b2428a0c2c177025204c40ae81c102d64462094c02f02d62cf40b5802f1292001c081c5d5018304a43e087c920b21d5408140b1884a10c44af402f805e417c003402f838225dc01781c112be083c486831902ee04cc0ae86dd000e02c40c280c1035a086c8e380ff0ed642543cf82ef125506b608c813b0a3e085c167893c8183030411d4185884a394a060c11902761e5c0c240b18bd617940bb813302ba1b8c36e81c101620a640a8814f05460bc41378e5303320b2414540b18bd605dc099815d0dba17940e08c25033a09bc152819902a2052c55f821e805f07040588976800f059c471800702ce05ac2ea89c1139a0a6c932400782ce05ac4e0816711c60a1c0988213038205dc134828d07a203041c98395222600bc24f81ad09de204c00341ad8296059c1f083fb15f21f0c13e867b259e06b2017c1c104d2084c143828d07a20e54060813102ce17540bb862702a600bc27783e107f62be42a1820d13620b544f1402f805e3a2a146c177029e120424e426982ee04c40ae81c102ce05ac1344287842607041368271035209ce0bb916d10cd09c60e6814f034d09a637d86dd04d109b60bb80ab008a0a32109c1c102ce05ac2ea84e508b22754109826d007209c42f7827284e32754138838f13c109c66ca809d0385084e0b3845913aa07042ea81770426238c4e6826909fe02942cf838284db09b41c9816b015e070422f827084db02bc0e0816702d609b409d82870bde1bea143c45913aa09ce47189c1133e08d442f426d84da02bc22f81c102d608b4138c2ff0df509b622c80af0382059c0a78085094208ec3d4826991c6278c2188e52842722843d6813302b907060b38177020207044f281c104d205dc080816b20be2d320e0c1c104d205ac2ea836d246603fc41b883f20b21ce414e82130276439a0e0c26902ee04040b3816b0baa27041478505023e27343be8337046a051409d827303822b62134c1770202059c0b585d512f20c9c91988430f4e252495e88e284a711640e4409f813e0d741d6423b8ae20bc2116c22b25a5088606a895e843f06a410dc0ab008a10a2105c0b70126415a092c20b06e20492105cfb506d63ef2048c3d506e20d1c7b940178122005a068c0d1002d08261d3801683ff0f6c00b41f985ea005a0f9c287002d07ae6058016839b0ee400b41c99e72005a0e1c61b002d06f676380168377162400b41b9a2ba005a0d9c449002d02be057801680af015c00b41aba36e005a0d0c971002d06460f980168203040400b40418082005a0c0c84d002d05fe40d801682fb4c5400b417ba1f6005a0bcc2e9002d05de290801682eb141c00b416f8a46005a0b5c17f002d059e0be801682c7111c00b41618de6005a0aec539002d056e29b801682ab14d400b414d8a66005a0a1c52f002d04f629680168267142c00b41318a12005a097cb3b071e2cd2092c3471f65048e00b8537011d047e4cf8c7913c9015602a82ac81cf0e34145895e81cb0f4c0cf40c18ae2281200bc017026102ae2e0804b0b7100ee35781ea8053011c2b986c48033074400e401781ca00ec0b58017023e0394014831f003209e421880c3025e028c07392870e6e0bac3b88209036a058200bc0ab0246039401d823b0182035c00b412385e6047a072c123023e039437a81ab0285048e08f80190245005e30680171c4d048e0b18c79025d047e08f816e805300a40e4411f81ca0d4437f82e706a207e43e8803b01ca1c04158835922861e7c84a81670392071c110839d252e04bc6528124823706a42b882988123026404882e8822b1b4c186830f05f611d415040ed97662e7a068c33322ba43d4304862914c1027e80f839b1fe1021e79081cc8073021c22880390a6e021a01cc039010e046c228403980722bac09d83c5024605443e584a1008a027c07686b106e63f0c0688ea681db3f4c0768eb6813f40641b99036811f08b41af80bf1fed021e575813b0f9612840438045034d021e09d87cb094200e457580871816048c0a88045072e394c047809f1f7a3a8c068c4711341027e1b583731fd5023e8048373203d021e09887cb0276128401c8aeb008a0e347298142808b170402590b6807304ec08a808f0a4214dc01c89db23421a648b69185035100e609d925d022a023c29b8699230a00e48b681a88073045404781330d32461434b86df0dba14dc0bf817d15d604ec1dc81a709ca054408f92d90cee15ec022801510f2)))) (q (q (ReplayFast.packedGroup 6 0xd41b58fb6806b0e2c1b7806c801705dc3e18493035900267df839b1f65001602980ef0f66060c019800a80070804460917504a900060228005000200e48794001800a01140a7815109060f2c04183c9000e000400180091d2e3a5430b8e928007000400283c9000e0f2c7da8fb70c2e3ee2000c48302a2053c00283cb0792001c0018035008a055c0008eef01de0e4c02d8149055605043b38089006e38fc47f804f0e8a01ec35a8ff503be3cf40c180330e1100de1e582391eed00061c9805b09061adc12c87dd0fb61cf486c806f1c2a00dc79f8ef101de05240ef82ab1ff21ecc14484710002041a01bc4830d6e09643ed806f0c22016c2418149055600dc47f8ef31e663b4201bc0371c3e37ac7bd403784723d3c72040359d3a3a7c30b8ea0800700141e4800702ae020c1e5839300b605441298045029e059c2418009006a1adc2b082590fba1a1c86c80370076000c1c3911101fa077c035400389061adc00080030c2e399c03d82ab029100ee24182590fba1a1c2b08eab1cf239ac70b814903be36841558eb900aa11b46fb8387009e000c03d40378ac2074c5bf80371cd20f9c10285dd016e3aac70b8da0806b120c0a780450796020c1e480070012055c0a8816b18563aa475883eb0ace00ec75980351cee2dfc01b87b10f6a209438c82590d4e1abc7418eb71d6a0554314882900a217ec33b86df021a3804131405184f242240cd8767040e02546cf403582a2120c0a780450796020c1e4800700123aa4758803b1d66055c02d857b006900ee1c086b500e900d61c98650801311bc1178035052a1f74343873d070e156c2b785671e1602b47ab4005808a053c0a8816b090601740418009079e056c01d808d00a211bc1178035052a1f74343873d070e156c2b780051df63d14056c0ad0e8d001601a846f052a1f7434383870ade156c29d87db1d861cf41178391000a014c3a18ecb015b09e40d840519d6e120c35b82590fb63b0c7538583072201440298e651bd20924131408d80ba00241e7815b1fee00ec02e8009079e056c24186b704b21f6c7618fe9029e120c2c1839100a63bda01dc05d00120f3c0ad815109063f4c74c822f1f7500260a7805d0106073427284d5094201140a8816b02ee0f34003815d08061afc01d82f122121cd437d81f904ca02dc004912b011a0ad40798f6306ce36c2046c0b7015a36e46da86131b7501760a784a1008a0174040815b00f302341ae8078811b02341b883471fc502360788fea8103017c1b5839b202101160a78151010a01140ad8081011902a6054836b07363a92054ce9f06e63a6a046c08d0d4e079c049c05f06d63a9c1549010811b086c02f836b1d4e404404682a8810302143e54045800e0114042814f02ee2d74139849c80fb2754061892480db0dcc7d9405f9fd20dcc7fb4045808a0214226404582a202141298039029e05ac003806d00fa02bc0498081008a04bc02f838f16320b3c08b8fb480bf04bc0348b6909fe02a40f4805e815302a4075904b22a502a604e882b14dd0206129812f01023ed410d8116810302041704093810a0e3403e408185aa1ab203ec06d010a257c073815104a6021401c816b01263ed474e807d12c20414493804503c6017a03ec38f12660b3c4a1406d82ee04040a8808504a6039c0368b75010a02040a8825301ce01b4003803900fa01a44af816702d62c745b589cd167a115442c8af714e603b4844819d065e077493a406d8152024c0368fb481530214003828b0bb2024c7f6406d82ee04040b580af010a0f9c01c807d0102001c4a3893b058e24a484480e71fda251c163892907ce01b40ce832f03ba078c1184093815e021401c81cf0906062c499809303de07a408b806b0152081412e87e712861d941678825050502a61f380b7120602a40934093815e02140c583e7000e024c05b8903048e02a460081268127021401c8933000e0494119809323b504960f6819d124a045c16383b71285045e1cd8fc48127024c003820b0462249419583331286122c4b140af810a0f9c04081cf000e0e6405781ef03da051c03581831eea0dfc0c58125040a1f4c11987e703ee476c66d8093012a082c3b08765011208c408b8825066604a47188e93029e0bb4773412989060a0c35386af0d6a17ec817902d076205544144125810a0f9c1cc80af03de02dc43640af810a01f40578399024a356403c4125810a0e64057807d1fd60dac6ac9004815f001c0428399015e1f2c03c80f186d64012057cfef1fda18447f5407986e60e6c7f04075a1aa0962022c03b007b163c055403b81e24b44092803b008a04a4835403ba272001c0bb849b015e1bec22f84a10272053c08c879102ce03c4092803d0d1245f403a85af100e0b7c2e98df90076243404f88e2807701e401d8d611f020384710403b8862358c01d8f96807b00f414c40759c9a0ed403a83bc825302141e840f1824a05dc0a584a10b1a03c2092c039024a05441e841258e4a04ec96891c70b75044e0bb825302fe052c08985c5222d022e0a881a8810f11641298151041a094c0a581eb02ee445c0898151072a096c0d481590b3205d40bf85c50d9e254c0ea4007825206149268177025204c40ae8007038205ac10f86cf0bde178c2f4808b024a04fc486809f02320bc41158807238e021c078845f072a) (ReplayFast.packedGroup 6 0x164c49e80bb12560bbc16a879f016a425406f40f782ee064c26984dd252e44b44bc892b00861f7c49e409f82ee064c27184e112ca13fc04f87b9127a12ac65f829f059a25dc3ac80f391ee0d3c84a9063050225e204fc965165a12ac0d0897680b303a418c816f09be134c486809f2546083c08c879f12be425405980ab02c601645d1809d080903a618c8515199d039e243901681bf0464063c0ab0167050c01d40ab82c6226a054caa3027a065a04cc045103902560bb80b88127012424380c68103045405d407b969a0e945a1407582b6053c01d40698246017e055803a80b7058c070405993aa090c4b240538e5e310a022c001007602140298045006e00ec1e483cb00f601d2029c03700760f2402d83cb00a600ec50980b10b41014e0798028808b012401b84890076011435b83cb0792284c7ef404587960f24509903880770f1401d8045010100ee1e2848100760f14000803700a6079c06f405387461214063403b878a012401d807900b6000401b8ec9073e12241dd403b878a12041e28001006e2074073813100761d240ae4051890e393a024c0511e1201240b180591e1e014c78084811aaa02fc77b405380a23c24024816300a60dd46aa40538716016478780511e1205ac02981211dc101660288f090092058c02f4049809239b402c8f0f1dee0b947754049809205446aa404980b23c3c0288f0900d20124072405f87363bda02cc0511e1201641e6844c80b335540288f09089a3b840288f091dee0f1c0b581e500a6442478b83c10d6a3baa029cf011e321284242819280a33bdc1a38053016201640288421019e05f4074868b1c16104c78a40538162014421083cb02fa3c04345840f1e29014605880510842014c04981c280a33c3c77086151e2a185c789842100a6089c05b805925e242d47088f010822382a024cd5506be053477b8835090601246d28051045e39b2024c83518b631640548f191052120c6aa8ef70056058c02f809901ee382c06e80490e56209407e825880a3041c41a8d5506be058c0548f19007e316462d80b3012a0142083c59f035103f635b8eea81530f241e38f0f1aaa02a407bc1d71dd502a61e38f0f0d563bdc2c08561251a200c412883509060962037c8290fa9017e38891df1e2a1844789405982ee06ca004c0e50012054402f80a9057205ac0c9805906d6121c777814f01c901660728fe300b20ebc14280f70eca1c8c3a3814f00dd03de1428457031a073c08e405f80f20e6c0ad805e81c300a42a481cf053102b66c184851af1024e26f81b280ab2bd402a8d9b01c2351a02cc82f01c900a60e780930b2201642e085bd1ea600a40ad804680b302b4049838902ce073c02c859102a205ac0b1808301e203dc1328ad9123a2d7412640f7806602b2078c01720c102b607880cf012605ac07881cf02c603dc0568193007204e44bf40ad82c6120c05640f7839e058c07b84a102c602b2049c09301e2058c1e7409381e203f40b580010326053c03c815b07420bdc00081510b361a6c353809281fb069c0b1819e81e316743e580f1039e03f40b181a9000234ca07ec58f02f205ec1ef8a71222503c6088810d01fa05ac07881cf04ca041a088c16b0f96163c07e8163026204440cc9045000e20d2088c1630b6215cc2b8817d039e48c413286fb114e44ac0b381f481fb1f2c0b1813101fa163c56c904514e206640fc8163141605f2086c1cf0f9603f40b181310b1e15d40cc83df208a0d940e140fd8f96058c07e4107820e00740e881d31ac9041e00e83e91ab9033e1e880ce804b17548cc85c9004a13ba082d0f3106a082492f40f38a9e1f3a077c163035101d60b3816b141e23cc03a89868097056c6df403381de012c019800106e20d745fe8f8281df00cc025842101e5012e025803302a203bc1e4816b029e00040c98323029e0544025803301de0f240b580010326201408682e51f06121c76b404b806605ac0008193009642040828f83090e053c76b4105800242041b9815b1f19012e0b58001032600cc7c783731f023b240a78f9709120c4a019c16b020e00cc2418fd5029e0c2402588bd055d00ce2418fd5079a00cc0a781888067053c08283cd010a120c7ea8309006616c41904033821a0624184858d064a16ec35380b108de0f9c098817d0366137c2028365003a00cc185410d9ee6121c76841078002064a082c1511cfa05ac1a383cb02a200040c9814f100903f60d480f3879e03c6000883481df3dd47c78f6705ca3a02005c253022205dc00540ed82d62d2a075c8f72286287a071d23121e604d48b287bc81bf0f342c6804b0b7903160fe820104bd002e005833a815f287c05288f6815b056c047930d049d02ae8c1824e808f06f40be80130b1e4c348c180468123298c2bc8b3c811b091486a838680f7284c36440758632344a037cefb07363bb2036c0651b5501ae00a90be80bb0314472405595ea037c0718d4e80a73c241c28f0e808f05dc19683df0422011c0cc4051829a20a2025c545008e02aa01ac13321e9002601a8008808b0004840403b819e053c009817d007616347a981ef012100ee0b5803b03de2a9a01dc13102ba05dc18481928027033c00080cf002600ec0f785c1029e1afc1cb81728077033c009803b0b82053c35f83088077012c45e814f061100de0b58192806b)) (q (ReplayFast.packedGroup 6 0x401d8139049e41540474059805205842418059007602e40a7824e80b30104021c191012100a60d0809f02c2022c2ea80c1005900364e08b4d005a0a3c04f8c79001a00a4076400b810e002c0ad807a805300b45318029166202cc0c080390eb20a72014c02d181200a45088559053a1d6484a9063213a1bdc307400d805a0a3c04f8c7900860034016829d0eb2042c2ab8b42801b0104016828f013e04c463c804302ba064c006883501da298c21880c302e6094435f868f0d26069c56c9061258207fa006c02d00820a3c04f813118f2010c0ae8193029e052c09b812d00b21f3c81e87d50a9e15142c7800d0166119405f80210bbe06b202cc14f0232069c0768041005a0a3c04f813102ba147463c86bf14c610c4061827702d2035c3ac8081212a042c20c40438326056c0b1807b207a053c0168a63018608dc6be8e4f00e2035c50882571f1900d62b2802c805f450c016c0d9006a2594016802f035601d2017c02f12ed00d601789770082010c016816102020d3c2268059006a06e42bb863700ea028c2f285ab052e0adc49540758086088202cc02d0086257c19980d4805b059c021835112be140c01688e10bb201643be404f8b9a181a017c16700ee0d4402c804312be083c48680a9005e0b3c16a893d014e24aa017c3510086257c47187f90f3e42543b5807500b2083c48680a900ee013c49580a7080224f447b829f032615ac0178964809f0d44021895f11c61fe43cf90950ed603fc3d0871d0f46429c3ce905900b20c74050807710b6071c4b280b10a3e17b4183804f0e2e094c4b68593127a06d40c388f68153010c4af850312ce25e203bc319018d01d6021809d12be0c741a8816700b100be00f87a10e3a1e8c85385a505b20ccc353804312be2e5c114802f006a056c0d2402f8086175401784210c3d015e03a819e8027004c03c404382ce03641a880bb1256238c28f805900ee010c02b897705aa0c1c05a811900f603644bb82ef0f46429c03b80a9012e056c4bb808706f225b204bc0410262058c5ae8096815301dc2ea85e90bc6170c47b80a902c6021423c82b3033102a61cb837a80f701040d9803a80af0104098805703e6197c03d816102020be42f186cb07f202a42c68348808725e415382c7008624f205dc8e301b200b406c88e306a201dc3af891b0a3e01641a789c3225225dc48685d525461e743d19059214e05b42e188f7036a24f42c9856b032501de0b38965017603641a8805901d2243403b8979000203cc4bb80bd01be00e402d810881e7010406c834f032224ac01c81c7127a42541a940e991c603641a8805912ca02ec27f80e90d9e06845ca85ef066625dc000875f123624dc2f6811902b6101c04e82cb059e0b540a9893d025624aa074c8e301b200b64bc885b005902ee02080e902c603641a8816700b225b447189650ebe246c49b8cbf0bda24f408c80bb165a12ac08089768177216c06c826b22ca06d447b8029005a1b443148979017608f2074c96506ee25b206cc16b1291010e0218978818f036406340df921a0c5c1a8816700b2031e1ac879d20b2065205fc16b021d02ce0b1866a800b121c002400d82c60032057c1d1075502ae1e080be815305848874079879e01e2051c1330ca5027e0b58b3c811704cc387407b82c22a3a02cc8e3067a2522020c16b008205bc471807b02de010402c89e30116273493c914324ca26b411a9095036a1e7c00f8988811701640b7804113c605dc0c984df09ba0de4255816313aa4734335880913ca0544159811b06c2022a03dc16f0082270202cc04102de238c020816f13820164020816f09c201ec4d8834f13ca047c19780bb22f608544d684630ef21e7c120407b82de010402c831900f61e7c1ad878b05a626b404ac1b5131101ee02c8319008205bc26984dd212a28740e389cd13aa1db44f2816104fd016618c804102ee064c0b784d309ba08d406691430f3e1e8c84a90a7136a273421880591362071c16389d50eda02ac4f280b3046e058440a86271f850166020816f063203343cf8bc3069e27542ab89e4808305bc02081af0a2a032c0b6805912921c54390891a80b3010402c816f035e1454065895080b305bc30680d70151010602082e3067a2524061843100b2298c04880a31062071414984ff0e6e04645a19095018d0166020833d129210c406183411626138c27087b915c601645a58143027a02545a6828f250201ea04ac94909a606843878103167901660a1813d129205dc0c98e5700b240c42d086af029e45fc6f1405982ee064c0d181b50dca2072020c17703261384020894908620164076864314c6025405d82670d3e050c09e9030812b05dc4a48d250eb242540c98ae308320c7c3898b3d01560de202cc041129210c402c8177129234943ac90950326134c26e8ae308320c7c389876d167a2d340558161046e025409e900c80b32524692875917860d3c5a18557169901060bb819301d2016404f895f0a0602bc4bb8041127a32fc3ef829f059a1d64079892a808305dc0c984d3008625e40b08b0f035601044b2854d052e16ac1bb40af81d2027c4af805902ee064c28a84e109ba164c49e80bb125612ac17782d512ca1e7c3d080b51102425438e81b50ed602bc07f85a50b2e06ea04fc05901d20c640bb81930a2a138404f80f712ee) (q (ReplayFast.packedGroup 6 0x19c03181c71746267c4e689b1013a038420089888033000c004816b0d5e1aac72e89c08023000c012801100310096001800902ce00861c789d480330de401b401782c601d440482bf08f9004e1ad89cd001b1e7c84a80628013010c009800d002e00dc0008008802f0de4001400d8006003c0b580130df6003404f801d006a058c00b8e3d1806006401b84ab1686025c00a911905b5006600780350a3e00040038087019e06f45a1838b07b213fc234401782c605946f78b1f002e03c40108061019d004e0068013013d0036014806f00ba1cdc171800c802701d409880130035005603a8163012e11e415982fe8027056c01d814f00d1004600780868013003c0ad80090025003e3538002801b4254028400382ce0034021800313c5002601e81a8800b01cc4c440038006001400486bf001e00440e08015027604e40258046802b07045ae804e80230034001800500121afc00e83510326004441a8172802300341a88003000a002435f801d029e132c0c9806d015a00b401881e50021003e0068003000a002400780150d7e00640128065004e04ec8fb40278012003c8ac8025801a000c00280090d7e003c00c80ce802b1afc1a880b1002a05cc2508192802b00641a88015004e496c03080250325009e1a880190b6e01048fb81c100ee044c1088a71004e2c7c02c8265226218fa013c0e302a5005600c85ab0b6e00543e78153007e010408980e280330d44000814f0796064c0588172801f001400486bf000600341a88397001e00040a78fd502e6064a007c005072e002435f8003001a0d44067800f029600640c9806b119e009602a84891aa6380c0128da28033000c00480cf009a00e40f290f2801f0d1406740098006003c0d4800121020022007c003001e0f5a008c989006a0c64513400f8006000441a8078800b000c002803b001e0f5c0228078801f00341a88003000a00ec00d84d70b3e16dc0078f991fe609940088193058201dc0158a70802302642d08d850d7a02ac817400f826202c2002c003029e0cc41e880650296006c09880b123ee36147578ff309060704013846f2052159c046400382b6000c0b1807b029e017c0ad805710421b22001c44d001a0d440018011006601f4072808504c6003c1248004801f0d441258262800b056c001800d06a200440c9807d01ca053c024808f02a200cc073808b109600341a8815b089a000c0078011003200cc03e80e502a2064c0a7804901ce023c0458225010a098c0fd8157000a1394273809b0ece03ec3e64005801a0d440ad8003002200cc226800f00fa03940a88193029e0124073808504c61b2c7a18157010601fc040802101120014460408f890e4042002c0e50b3628e40ef85c90556022c8088eb7000a3d62045c6111d7a0aa47fe4081913a28e203ec011106900ce019883501c90106020810080ef01041964075808206ca038c041067500b6038802c80e722cc016405580aa00b2037c1c50059019e394802c80c74994016405da50e00b202cc67b0059014e5ec802c80a32874016404f8082127a01ac0c3005900a6052802c804b0374016401d886200b200dc04102b9006601680b7003200cc31081a301c900661328261010a03940db87d4802300b4001800f089a056c0a6800124be076434680e50c4e0e5400c914d238e007405b9203031e1b6c124824b0d02004400d86cf00de17241818daf0c22398406e8de4803700b405b85f70606006c6d7401d805a01048a68395091e189c0ec80d1003a051c659802500de013c385401da4be095c0c740198006000408280e4802300b46c38e5901ba377a007c15b0d91000e226815b001a0d441e3800f00061284049819280070104007844d0b5616c406483cd078e16dc2cf815b029a108400683510d7a01cc0088153003a13bc1a4800325fe00ac05b8265005244d46b5801900b900ae18c80cd0f46429c30e861f0bfa175431f40038c5e054c07a85b70b6216ac35e8073003a03241a8819323961a94157826306960aec0df8c6f04c6096c8988002803b01040a9804906a2139477a849d03260abc1318265014600ac13d808107c641dc00e80d300a100ae11a80eb059a00bc58e401d806a0b4c243807d1fd211b480c400f889a16ac2db800f027604e40e54011978e33ac0558d3a801f00341a8814b089a16ac2d880c9079a0f1c2db815b029a064c02c800f08ce4bf423e81c90d7a13a44058263049200b400683510326202c13280670022393c7f480dd047e00ac6e987dd044e1a1c00e9014802300341a88193002208fc24287e300a63d82008c00d06a2099413181fb0e6a08743a78010803b159c1c3400f805a11341e38351032601641e68063001e051c5e38c3919d61cec68180af0d02036c642400f86a211342d585b1078e16dc00e800f00221b94020819301921b1440580f904c609941f280810146477202cc0731f8612147ef401d805a018c1a88193089a16ac2d880c9079a0f1c2db8059025a008403a801d04c609940628081014600d43a782c318de089411180671b5e076c1698b0d0bb22bda01ac0eb067a00d200ecf711ad63a3400e8f8d015e3dfa03ad1510e6a0cbc04091bd04c61af44054059889a012e2d585b70395010e82f802c80530d44132804b1b6900360b580ed008200344e080290202058402c81930086) (ReplayFast.packedGroup 4 0x2ce0014000816302d600244e089cd001a006a000c16b00060014226800106f2064a000c0030012008c000867d00e20082002c0010cfa00740084001801205ac4e08009002608540b5800f0012004c2fe800505c608d400c879f212a01444e6801513b2000409d803900f6058c37d8087000e08b410189d506aa005a002c0090006006c3cf87a1005e0c6484a871d139a007c4da82cf002a276400589b1004a275427f8ba300a6057c04e899f08020b440024025801206042b589e4801700240078003003600544ec879f212a25bc0e389e513aa1b3c005401f801e002401789cd002a2764000803900b60252009c0130037465400cc0030012007c11a80950289004e004879f212a0064171805100250066004802f0027273400989d9002b003c0b5800900060de403a86fb002a12ac4ea4013803a004a00bc1c71361004e00180010f46429c30e859f01de0bf2008c0030e0e05ac007800900060064255816713aa00440ba801b0df6005400b800302d6002435780131381005e007800302d6002425589d50df63f2c7cb86b5205a19a489c4015802a054400b401982ce006401280d701963952012cfcb02d6000c00489c1059e0b6404a89b48033000c0b5800f001200dc3578019138208541ad808700021e7c4ea909509fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35049 : (runProg 6 (evenMask 217) (s35049,get4 s35049 0) p35049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h63 h64 h72 h76 h80 h83 h92 h98 h103 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s35049 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R (R Z7767 u64 64) u98 98),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),Z5347,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,Z6138,Z1966,Z1966⟩,⟨(R u56 (R u39 Z2793 39) 56),Z7059,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4368 u63 63) u127 127),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1316,(R (R Z5498 u63 63) u127 127),Z1316,Z1316⟩,⟨(R (R Z2188 u98 98) u108 108),Z6394,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3008,(R Z7230 u24 24),Z3008,Z3008⟩⟩,⟨⟨(R u14 Z465 14),(R Z4804 u72 72),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1491 93),Z5641,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z6596,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7369 u64 64),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5198,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1733,(R (R Z5846 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u49 Z2577 49),Z6858,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3563,(R Z7652 u24 24),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3850,Z7806,(R (R u65 Z34 65) u81 81)⟩,⟨Z1134,Z5397,Z1134,Z1134⟩,⟨Z2030,(R Z6192 u92 92),Z2030,Z2030⟩,⟨Z2893,(R Z7109 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R u14 Z256 14),Z4568,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1355 u92 92),Z5537,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2239 u108 108),(R Z6474 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3049,(R Z7252 u98 98),Z3049,Z3049⟩⟩,⟨⟨Z530,(R Z4828 u72 72),Z530,Z530⟩,⟨(R u29 Z1507 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),Z6674,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,(R Z7504 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z922,Z5224,Z922,Z922⟩,⟨(R Z1817 u103 103),Z5976,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2633 56),Z6912,(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3616,(R (R Z7677 u24 24) u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R Z7848 u64 64),(R u65 Z67 65)⟩,⟨(R Z1172 u24 24),Z5432,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2048,(R Z6248 u24 24),Z2048,Z2048⟩,⟨Z2959,(R Z7133 u98 98),Z2959,Z2959⟩⟩,⟨⟨Z308,Z4688,Z308,Z308⟩,⟨(R u83 Z1404 83),Z5575,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6512 u92 92),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3089,(R Z7308 u24 24),Z3089,Z3089⟩⟩,⟨⟨Z554,(R Z4850 u72 72),Z554,Z554⟩,⟨(R u29 Z1565 29),Z5733,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2499 49),(R Z6712 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3418,(R (R Z7530 u64 64) u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u83 Z980 83),(R (R Z5267 u63 63) u127 127),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R u44 Z1835 44),Z6020,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2679 u120 120),(R (R Z6982 u92 92) u98 98),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3671,(R Z7702 u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4192,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5459,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2122 109),(R Z6358 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2985,(R Z7169 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z360,(R Z4782 u72 72),Z360,Z360⟩,⟨(R Z1439 u12 12),Z5603,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2320 109),(R Z6552 u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3198,(R (R Z7342 u24 24) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4886 u72 72),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u80 Z1642 80),(R (R Z5782 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2525 49),(R Z6820 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,(R Z7566 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u83 Z1019 83),Z5310,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u109 Z1906 109),Z6078,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2759,Z7029,Z2759,Z2759⟩,⟨Z3730,(R Z7733 u98 98),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3813,Z7773,(R u1 Z11 1)⟩,⟨(R Z1116 u24 24),(R (R Z5362 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1974,Z6150,Z1974,Z1974⟩,⟨(R (R Z2835 u120 120) u127 127),Z7065,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z194,(R (R Z4420 u63 63) u127 127),Z194,Z194⟩,⟨Z1323,Z5506,Z1323,Z1323⟩,⟨(R u44 Z2199 44),(R Z6400 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3022 u63 63),(R Z7235 u24 24),(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4810 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1495 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6610,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,(R Z7376 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z883,(R (R Z5207 u63 63) u127 127),Z883,Z883⟩,⟨Z1737,(R (R Z5861 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z6876,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3575,(R Z7657 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3856,(R Z7811 u64 64),(R u1 Z38 1)⟩,⟨Z1139,(R (R Z5407 u63 63) u127 127),Z1139,Z1139⟩,⟨(R u39 Z2035 39),Z6210,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2921 113),(R Z7116 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4588 u63 63) u127 127),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1359 u92 92),Z5548,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2244 44),(R Z6482 u24 24),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u44 Z3055 44),Z7266,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4836 u72 72),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1527 93),(R (R Z5706 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6682,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3352,(R Z7509 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z927,Z5232,Z927,Z927⟩,⟨Z1821,(R Z5988 u92 92),Z1821,Z1821⟩,⟨Z2652,Z6950,Z2652,Z2652⟩,⟨Z3620,(R (R Z7681 u24 24) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3988 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u83 Z1180 83),Z5438,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6256 u98 98),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2965,Z7139,Z2965,Z2965⟩⟩,⟨⟨Z317,(R (R Z4707 u63 63) u127 127),Z317,Z317⟩,⟨Z1415,(R (R Z5580 u63 63) u127 127),Z1415,Z1415⟩,⟨(R u45 Z2299 45),(R Z6520 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3103 u92 92) u108 108),Z7312,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z564,(R (R (R Z4858 u63 63) u72 72) u127 127),Z564,Z564⟩,⟨(R u93 Z1582 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),(R Z6730 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3430,(R Z7538 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),Z5279,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1851,(R Z6028 u64 64),Z1851,Z1851⟩,⟨(R u113 Z2713 113),(R (R Z6991 u64 64) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3679,(R Z7709 u92 92),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4251 u63 63) u127 127),Z141,Z141⟩,⟨(R u29 Z1255 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2138 44),Z6366,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2989,Z7182,Z2989,Z2989⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4787 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),Z5611,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),(R Z6564 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3205,(R Z7347 u92 92),Z3205,Z3205⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4891 u72 72),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u80 Z1652 80),Z5799,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2529 49),(R Z6826 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,(R (R Z7637 u24 24) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z1027,Z5318,Z1027,Z1027⟩,⟨Z1931,Z6088,Z1931,Z1931⟩,⟨Z2777,Z7037,Z2777,Z2777⟩,⟨Z3738,(R (R Z7740 u64 64) u98 98),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R Z7786 u64 64),(R u65 Z21 65)⟩,⟨(R Z1121 u24 24),(R (R Z5372 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1984 39),Z6162,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2841 56),(R Z7085 u98 98),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4496,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,Z5519,Z1330,Z1330⟩,⟨Z2230,(R (R Z6454 u24 24) u98 98),Z2230,Z2230⟩,⟨Z3033,(R Z7239 u92 92),Z3033,Z3033⟩⟩,⟨⟨(R u76 Z500 76),(R Z4814 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1499 93),Z5660,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),(R Z6628 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3324,Z7390,Z3324,Z3324⟩⟩,⟨⟨Z900,Z5212,Z900,Z900⟩,⟨Z1789,(R (R Z5872 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z6883 u64 64),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3586,(R Z7662 u24 24),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7817 u64 64),(R u1 Z42 1)⟩,⟨Z1143,(R (R Z5417 u63 63) u127 127),Z1143,Z1143⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6218,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u113 Z2934 113),(R Z7120 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4604,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1381 u19 19),Z5556,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u44 Z2250 44),(R (R Z6490 u24 24) u64 64),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 Z3066 44),Z7278,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4840 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1533 93),Z5715,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2475,Z6692,Z2475,Z2475⟩,⟨Z3372,(R Z7513 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5246 u63 63) u127 127),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u44 Z1827 44),Z5996,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2668,(R (R Z6971 u24 24) u92 92),Z2668,Z2668⟩,⟨Z3637,(R (R Z7687 u24 24) u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4024 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u83 Z1191 83),Z5447,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6276,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2972,Z7146,Z2972,Z2972⟩⟩,⟨⟨(R Z347 u72 72),(R Z4769 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1422,Z5588,Z1422,Z1422⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6532 u64 64) u92 92),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7333 u24 24) u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4863 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1606,Z5755,Z1606,Z1606⟩,⟨(R u113 Z2513 113),(R Z6747 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3455,Z7543,Z3455,Z3455⟩⟩,⟨⟨Z1003,Z5295,Z1003,Z1003⟩,⟨(R (R Z1866 u98 98) u108 108),Z6038,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u113 Z2726 113),Z7003,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3684,(R Z7721 u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z160,Z4292,Z160,Z160⟩,⟨(R u93 Z1292 93),Z5479,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2152 44),Z6378,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2993,(R Z7205 u98 98),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z434 65),(R Z4794 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5620,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2329,Z6572,Z2329,Z2329⟩,⟨Z3209,(R Z7357 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z755 80),(R Z4896 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5810 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6839 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3528,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R Z1041 u92 92),Z5325,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1943,Z6102,Z1943,Z1943⟩,⟨(R Z2781 u120 120),Z7044,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3761,(R Z7745 u98 98),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3843,(R Z7795 u64 64),(R u65 Z27 65)⟩,⟨Z1128,Z5380,Z1128,Z1128⟩,⟨(R u39 Z1996 39),Z6180,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7091,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4553,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,Z5530,Z1343,Z1343⟩,⟨Z2235,(R Z6462 u24 24),Z2235,Z2235⟩,⟨Z3045,(R (R Z7247 u64 64) u92 92),Z3045,Z3045⟩⟩,⟨⟨Z512,(R Z4824 u72 72),Z512,Z512⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5673,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6664,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3328,(R Z7397 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z907,Z5217,Z907,Z907⟩,⟨(R Z1812 u103 103),Z5964,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),Z6895,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3596,(R (R Z7666 u24 24) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R Z7842 u64 64),(R u65 Z62 65)⟩,⟨Z1147,Z5426,Z1147,Z1147⟩,⟨(R u56 Z2044 56),(R Z6230 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2947,(R (R Z7127 u64 64) u92 92),Z2947,Z2947⟩⟩,⟨⟨(R Z298 u78 78),Z4652,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u83 Z1400 83),Z5569,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u44 Z2259 44),(R Z6498 u92 92),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3074 u64 64),Z7284,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4846 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1554 29),Z5720,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2482 u108 108),Z6704,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3395,(R Z7522 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u83 Z969 83),Z5259,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1831,Z6012,Z1831,Z1831⟩,⟨(R Z2675 u120 120),(R Z6977 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3644,(R (R Z7692 u92 92) u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R Z4044 u72 72),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1229,(R (R Z5453 u63 63) u127 127),Z1229,Z1229⟩,⟨(R u109 Z2110 109),(R Z6290 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,(R Z7162 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4775 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1431,Z5598,Z1431,Z1431⟩,⟨(R u109 Z2316 109),(R Z6540 u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3182 u64 64),(R Z7338 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4871 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5772,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6798,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3462,(R Z7556 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R (R Z1010 u19 19) u24 24),(R (R Z5302 u63 63) u127 127),(R (R Z1010 u19 19) u24 24),(R (R Z1010 u19 19) u24 24)⟩,⟨Z1871,(R Z6058 u92 92),Z1871,Z1871⟩,⟨(R u56 Z2748 56),Z7013,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3722,(R (R Z7729 u64 64) u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4344,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1307,Z5491,Z1307,Z1307⟩,⟨(R (R Z2184 u98 98) u108 108),Z6386,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z2997,Z7210,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z447 65),(R Z4799 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),Z5635,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6584,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3311 u120 120) u127 127),Z7362,(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩⟩,⟨⟨Z776,(R (R (R Z4903 u63 63) u72 72) u127 127),Z776,Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5840,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6848,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3538,(R (R Z7647 u24 24) u98 98),Z3538,Z3538⟩⟩,⟨⟨Z1065,Z5337,Z1065,Z1065⟩,⟨Z1953,(R Z6130 u98 98),Z1953,Z1953⟩,⟨Z2785,Z7054,Z2785,Z2785⟩,⟨Z3765,(R Z7760 u98 98),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R (R Z7768 u64 64) u98 98),(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),Z5350,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1971 u98 98),Z6139,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u56 Z2794 56),Z7060,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u76 Z182 76),Z4396,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1317,Z5500,Z1317,Z1317⟩,⟨Z2189,Z6396,Z2189,Z2189⟩,⟨Z3009,(R Z7232 u24 24),Z3009,Z3009⟩⟩,⟨⟨(R u14 Z476 14),(R Z4806 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1492 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6598 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3316 u120 120),Z7371,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5201,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1734,(R (R Z5851 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u49 Z2578 49),Z6861,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3564,(R Z7654 u24 24),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3852,(R Z7807 u64 64),Z35⟩,⟨Z1135,Z5401,Z1135,Z1135⟩,⟨(R u39 Z2032 39),(R Z6196 u98 98),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2895 49),(R Z7110 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4572,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1356 u92 92),(R (R Z5541 u63 63) u127 127),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2240 u108 108),(R Z6476 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3050 u127 127),Z7257,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z531,(R Z4829 u72 72),Z531,Z531⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5697 u63 63) u127 127),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2412 109),Z6676,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3339,(R Z7506 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z923,Z5228,Z923,Z923⟩,⟨Z1818,(R Z5982 u24 24),Z1818,Z1818⟩,⟨(R u56 Z2645 56),Z6924,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3617,(R Z7678 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R Z7851 u64 64),(R u65 Z69 65)⟩,⟨(R (R Z1173 u19 19) u24 24),Z5433,(R (R Z1173 u19 19) u24 24),(R (R Z1173 u19 19) u24 24)⟩,⟨(R u56 Z2049 56),(R Z6250 u92 92),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2961,(R Z7135 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4692 u63 63) u127 127),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u83 Z1406 83),(R (R Z5576 u63 63) u127 127),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6514 u92 92),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R Z3099 u108 108),(R Z7309 u92 92),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z555,(R Z4852 u72 72),Z555,Z555⟩,⟨(R u29 Z1567 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),(R Z6719 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3422,Z7531,Z3422,Z3422⟩⟩,⟨⟨(R u83 Z981 83),Z5274,(R u83 Z981 83),(R u83 Z981 83)⟩,⟨(R u44 Z1836 44),Z6022,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2680 u120 120),(R Z6984 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3672,(R (R Z7704 u64 64) u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4216,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5463 u63 63) u127 127),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u109 Z2128 109),(R Z6360 u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2986,Z7170,Z2986,Z2986⟩⟩,⟨⟨Z366,(R (R (R Z4783 u63 63) u72 72) u127 127),Z366,Z366⟩,⟨(R u29 Z1468 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),(R Z6554 u98 98),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3199,(R (R Z7343 u92 92) u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4887 u72 72),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u80 Z1646 80),(R (R Z5787 u63 63) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2526 49),(R Z6821 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,(R (R (R Z7633 u24 24) u92 92) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u83 Z1021 83),(R (R Z5311 u63 63) u127 127),(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u109 Z1917 109),Z6082,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,(R Z7030 u64 64),Z2768,Z2768⟩,⟨Z3732,(R Z7735 u98 98),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7774,(R u1 Z18 1)⟩,⟨(R Z1117 u24 24),Z5363,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1975 u98 98),Z6152,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7067 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4444,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z5507 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2209,(R (R Z6450 u24 24) u92 92),Z2209,Z2209⟩,⟨Z3023,(R Z7236 u24 24),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z489 76),(R Z4811 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1496 93),(R (R Z5651 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6612,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,Z7383,Z3320,Z3320⟩⟩,⟨⟨Z894,Z5208,Z894,Z894⟩,⟨Z1765,(R (R Z5862 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R Z6877 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3578,(R Z7658 u24 24),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3857,(R Z7814 u64 64),(R u1 Z39 1)⟩,⟨Z1140,Z5410,Z1140,Z1140⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6212,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2927 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z270,Z4593,Z270,Z270⟩,⟨Z1360,(R (R Z5550 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u44 Z2245 44),(R Z6484 u24 24),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3060 44),Z7267,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u76 Z539 76),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1528 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,Z6683,Z2469,Z2469⟩,⟨Z3355,(R Z7510 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R Z930 u81 81),Z5233,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1822,(R Z5990 u98 98),Z1822,Z1822⟩,⟨Z2662,Z6951,Z2662,Z2662⟩,⟨Z3632,(R Z7683 u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4009 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u83 Z1181 83),Z5441,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6270,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2967,Z7141,Z2967,Z2967⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4708 u63 63) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1417,Z5584,Z1417,Z1417⟩,⟨(R u45 Z2300 45),(R Z6524 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3104 u92 92) u108 108),Z7314,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4859 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5751 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),(R Z6736 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,Z7540,Z3451,Z3451⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z5280,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1854,Z6030,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R Z6992 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3680,(R Z7710 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4252 u63 63) u127 127),Z147,Z147⟩,⟨(R u93 Z1281 93),Z5474,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2145,Z6368,Z2145,Z2145⟩,⟨Z2990,Z7183,Z2990,Z2990⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4789 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),Z5615,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),(R (R Z6566 u64 64) u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,(R (R Z7352 u64 64) u92 92),Z3206,Z3206⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4892 u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1654 u92 92),(R (R Z5801 u63 63) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2530 49),(R (R Z6828 u24 24) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3512,(R (R Z7638 u24 24) u92 92),Z3512,Z3512⟩⟩,⟨⟨Z1028,Z5320,Z1028,Z1028⟩,⟨Z1936,Z6094,Z1936,Z1936⟩,⟨Z2778,Z7039,Z2778,Z2778⟩,⟨Z3756,(R Z7742 u98 98),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7789,(R u65 Z23 65)⟩,⟨Z1122,Z5373,Z1122,Z1122⟩,⟨(R u39 Z1987 39),(R Z6166 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2843 56),Z7086,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4528,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1332,(R (R Z5520 u63 63) u127 127),Z1332,Z1332⟩,⟨Z2231,(R (R Z6456 u24 24) u98 98),Z2231,Z2231⟩,⟨Z3034,(R Z7240 u92 92),Z3034,Z3034⟩⟩,⟨⟨(R u76 Z501 76),(R Z4817 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1500,(R (R Z5662 u63 63) u127 127),Z1500,Z1500⟩,⟨(R Z2381 u78 78),Z6654,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3325,(R Z7391 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z901,Z5213,Z901,Z901⟩,⟨Z1799,Z5956,Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z6887,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3589,(R Z7663 u24 24),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7835,(R u1 Z43 1)⟩,⟨Z1144,Z5418,Z1144,Z1144⟩,⟨Z2041,Z6220,Z2041,Z2041⟩,⟨(R u113 Z2939 113),(R Z7122 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4612,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1382 u19 19),Z5557,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨(R u44 Z2253 44),(R (R Z6492 u24 24) u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3067,Z7280,Z3067,Z3067⟩⟩,⟨⟨(R u76 Z544 76),(R Z4842 u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1535 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2476 80),Z6694,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3375,(R Z7514 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z934 u81 81),Z5253,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1828,Z6006,Z1828,Z1828⟩,⟨Z2669,(R (R Z6972 u24 24) u98 98),Z2669,Z2669⟩,⟨Z3639,(R (R Z7688 u92 92) u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4028 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u83 Z1193 83),Z5449,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6278,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2973,Z7148,Z2973,Z2973⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4770 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1424,Z5589,Z1424,Z1424⟩,⟨(R u109 Z2313 109),(R Z6534 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7334 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4865 u72 72),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5760 u63 63) u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2515 113),Z6771,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,Z7544,Z3456,Z3456⟩⟩,⟨⟨Z1004,Z5296,Z1004,Z1004⟩,⟨(R (R Z1868 u98 98) u108 108),Z6046,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2731,(R Z7008 u64 64),Z2731,Z2731⟩,⟨Z3688,(R (R Z7722 u64 64) u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4313,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1293 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z6380,Z2156,Z2156⟩,⟨Z2994,Z7206,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z440 65),(R Z4796 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),Z5622,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6578,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3302,(R Z7358 u98 98),Z3302,Z3302⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5815 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6840 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3531,(R (R Z7643 u24 24) u98 98),Z3531,Z3531⟩⟩,⟨⟨Z1042,(R (R Z5326 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1945,Z6114,Z1945,Z1945⟩,⟨(R Z2782 u120 120),Z7045,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3762,(R (R Z7747 u64 64) u98 98),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R Z7796 u64 64),(R u65 Z28 65)⟩,⟨Z1131,(R (R Z5381 u63 63) u127 127),Z1131,Z1131⟩,⟨(R u39 Z1999 39),(R Z6186 u24 24),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7093,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z244,Z4556,Z244,Z244⟩,⟨Z1351,(R (R Z5531 u63 63) u127 127),Z1351,Z1351⟩,⟨(R Z2236 u108 108),(R Z6464 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3046 u127 127),(R Z7248 u98 98),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z524,(R (R (R Z4825 u63 63) u72 72) u127 127),Z524,Z524⟩,⟨(R u29 Z1504 29),Z5677,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z6668,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3331,(R (R Z7501 u24 24) u92 92),Z3331,Z3331⟩⟩,⟨⟨Z908,Z5219,Z908,Z908⟩,⟨(R Z1813 u103 103),Z5966,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6899,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3613,(R Z7673 u24 24),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7844,(R u65 Z63 65)⟩,⟨Z1148,Z5428,Z1148,Z1148⟩,⟨Z2045,(R Z6232 u64 64),Z2045,Z2045⟩,⟨Z2950,(R Z7128 u98 98),Z2950,Z2950⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4656,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u83 Z1401 83),Z5570,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u44 Z2263 44),(R Z6500 u92 92),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3079,Z7285,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z548 76),(R Z4847 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1555 29),Z5722,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),(R Z6706 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3399,(R Z7523 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u83 Z970 83),Z5261,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨(R u44 Z1832 44),Z6014,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2676 u120 120),(R Z6978 u24 24),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3647,(R (R (R Z7696 u64 64) u92 92) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4045 u63 63) u72 72) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1232,Z5454,Z1232,Z1232⟩,⟨(R u109 Z2115 109),(R Z6292 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,Z7165,Z2979,Z2979⟩⟩,⟨⟨(R Z352 u103 103),(R Z4778 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1436 u12 12),Z5599,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u109 Z2317 109),(R Z6546 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3183,(R Z7339 u24 24),Z3183,Z3183⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4873 u72 72),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5773 u63 63) u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2522,(R Z6805 u64 64),Z2522,Z2522⟩,⟨Z3463,Z7559,Z3463,Z3463⟩⟩,⟨⟨(R Z1015 u24 24),Z5304,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6062 u98 98),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2749 56),Z7014,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3725,(R Z7730 u92 92),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4352,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1309,Z5492,Z1309,Z1309⟩,⟨(R Z2185 u108 108),Z6388,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2998,(R Z7214 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z452 65),(R Z4800 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1488 93),Z5636,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6586,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3312 u120 120) u127 127),Z7364,(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5193,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5841,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6850,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,(R (R Z7648 u24 24) u98 98),Z3540,Z3540⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5339 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,(R Z6132 u98 98),Z1960,Z1960⟩,⟨(R Z2786 u120 120),(R Z7056 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3773,(R Z7761 u98 98),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,Z7770,(R u1 Z9 1)⟩,⟨Z1095,Z5353,Z1095,Z1095⟩,⟨(R Z1972 u98 98),Z6146,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7062,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u76 Z187 76),Z4404,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1321,Z5501,Z1321,Z1321⟩,⟨(R u44 Z2197 44),(R Z6398 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3015,(R Z7233 u24 24),Z3015,Z3015⟩⟩,⟨⟨(R u14 Z478 14),(R Z4807 u72 72),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1493 93),Z5644,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6600 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3317,Z7373,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5203,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,(R (R Z5852 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R Z6862 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3566,(R Z7655 u24 24),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7809,(R u1 Z36 1)⟩,⟨Z1136,(R (R Z5402 u63 63) u127 127),Z1136,Z1136⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6198,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u49 Z2902 49),(R Z7112 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4585 u63 63) u127 127),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1357 u92 92),Z5542,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2241,(R Z6478 u24 24),Z2241,Z2241⟩,⟨(R Z3051 u127 127),Z7259,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4831 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1509 29),Z5700,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6678,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3341,(R Z7507 u24 24),Z3341,Z3341⟩⟩,⟨⟨Z924,Z5229,Z924,Z924⟩,⟨Z1819,(R Z5984 u24 24),Z1819,Z1819⟩,⟨(R u56 Z2646 56),(R Z6931 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3618,(R Z7679 u24 24),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3881,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u83 Z1175 83),Z5434,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u56 Z2050 56),(R Z6252 u92 92),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2962,(R (R Z7136 u64 64) u98 98),Z2962,Z2962⟩⟩,⟨⟨(R u39 Z310 39),Z4700,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1409 u92 92),Z5578,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z6516 u92 92),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7310 u98 98),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z557,(R Z4856 u72 72),Z557,Z557⟩,⟨(R u93 Z1580 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),(R Z6720 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3424,Z7533,Z3424,Z3424⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R (R Z5276 u63 63) u127 127),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨(R u44 Z1838 44),Z6024,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2681,(R Z6987 u92 92),Z2681,Z2681⟩,⟨Z3675,(R Z7706 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4220,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5466,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2133,(R Z6362 u98 98),Z2133,Z2133⟩,⟨Z2987,(R Z7176 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4784 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),Z5608,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R Z6556 u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3200,(R Z7344 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z724,(R (R (R Z4888 u63 63) u72 72) u127 127),Z724,Z724⟩,⟨Z1647,(R (R Z5788 u63 63) u127 127),Z1647,Z1647⟩,⟨(R u49 Z2527 49),(R Z6823 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3493,(R (R Z7634 u24 24) u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u83 Z1022 83),(R (R Z5312 u63 63) u127 127),(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R Z1920 u103 103),Z6084,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,(R Z7033 u64 64),Z2769,Z2769⟩,⟨Z3733,(R Z7736 u98 98),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R Z7775 u64 64),(R u65 Z19 65)⟩,⟨(R Z1118 u24 24),Z5368,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1976 u98 98),Z6154,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7083 u24 24),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4452,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1328,(R (R Z5508 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2215,(R (R Z6451 u24 24) u92 92),Z2215,Z2215⟩,⟨Z3028,(R (R Z7237 u24 24) u64 64),Z3028,Z3028⟩⟩,⟨⟨Z495,(R (R (R Z4812 u63 63) u72 72) u127 127),Z495,Z495⟩,⟨(R u93 Z1497 93),(R (R Z5652 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6616,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3322,Z7386,Z3322,Z3322⟩⟩,⟨⟨Z895,Z5209,Z895,Z895⟩,⟨(R u39 Z1770 39),(R (R Z5867 u63 63) u127 127),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2603 113),(R Z6880 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3582,(R (R Z7659 u24 24) u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,Z7815,(R u1 Z40 1)⟩,⟨Z1141,(R (R Z5411 u63 63) u127 127),Z1141,Z1141⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6214,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2928 113),(R (R Z7118 u92 92) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z283,Z4596,Z283,Z283⟩,⟨Z1367,Z5552,Z1367,Z1367⟩,⟨(R u44 Z2247 44),(R Z6486 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3061,Z7269,Z3061,Z3061⟩⟩,⟨⟨(R u76 Z541 76),(R Z4838 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1530 93),Z5708,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2470 80),Z6684,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3357,(R (R Z7511 u24 24) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z5234 u63 63) u127 127),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u44 Z1823 44),(R Z5992 u98 98),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2663,Z6954,Z2663,Z2663⟩,⟨Z3633,(R (R Z7684 u24 24) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4012 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1184,(R (R Z5442 u63 63) u127 127),Z1184,Z1184⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6272,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2969,Z7143,Z2969,Z2969⟩⟩,⟨⟨Z340,(R (R Z4728 u63 63) u127 127),Z340,Z340⟩,⟨Z1418,(R (R Z5585 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u45 Z2303 45),(R Z6528 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7316,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4861 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1591 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),(R Z6737 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3452,Z7541,Z3452,Z3452⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R (R Z5284 u63 63) u127 127),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1863,Z6034,Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R Z6993 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3682,(R (R Z7711 u64 64) u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z148,Z4276,Z148,Z148⟩,⟨(R u93 Z1286 93),Z5476,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2150 44),Z6370,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2991,(R Z7187 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z406,(R Z4790 u72 72),Z406,Z406⟩,⟨(R u29 Z1476 29),(R (R Z5616 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),(R (R Z6568 u64 64) u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,(R Z7353 u98 98),Z3207,Z3207⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R (R Z4893 u63 63) u72 72) u127 127),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1659,Z5802,Z1659,Z1659⟩,⟨(R u49 Z2531 49),(R Z6831 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3517,(R (R Z7639 u24 24) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z1031,Z5322,Z1031,Z1031⟩,⟨Z1937,(R Z6098 u64 64),Z1937,Z1937⟩,⟨Z2779,(R Z7041 u24 24),Z2779,Z2779⟩,⟨Z3758,(R Z7743 u98 98),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R Z7790 u64 64),(R u65 Z24 65)⟩,⟨Z1124,Z5375,Z1124,Z1124⟩,⟨(R u39 Z1989 39),Z6170,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2846 56),Z7087,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4551 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,Z5527,Z1341,Z1341⟩,⟨Z2232,(R Z6458 u24 24),Z2232,Z2232⟩,⟨Z3035,(R Z7242 u92 92),Z3035,Z3035⟩⟩,⟨⟨Z505,(R Z4819 u72 72),Z505,Z505⟩,⟨(R u29 Z1501 29),Z5666,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6656,Z2382,Z2382⟩,⟨Z3326,(R Z7394 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z905,Z5215,Z905,Z905⟩,⟨Z1800,Z5958,Z1800,Z1800⟩,⟨(R u113 Z2613 113),(R Z6889 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3591,(R Z7664 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,Z7840,(R u1 Z44 1)⟩,⟨Z1145,Z5419,Z1145,Z1145⟩,⟨(R u56 Z2042 56),Z6224,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2942,(R Z7125 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z296 u72 72),Z4616,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1383,(R (R Z5558 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u44 Z2254 44),(R (R Z6494 u92 92) u98 98),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 Z3068 44),Z7281,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4843 u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1552 u78 78),Z5718,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u80 Z2477 80),Z6696,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3392,(R Z7519 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u83 Z967 83),(R (R Z5257 u63 63) u127 127),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u44 Z1829 44),Z6008,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2670,(R Z6974 u24 24),Z2670,Z2670⟩,⟨Z3641,(R (R Z7689 u92 92) u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4032 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1198,Z5451,Z1198,Z1198⟩,⟨Z2083,Z6280,Z2083,Z2083⟩,⟨Z2975,Z7150,Z2975,Z2975⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4773 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1426,Z5593,Z1426,Z1426⟩,⟨(R u109 Z2314 109),(R Z6536 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R Z7335 u24 24),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5768,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6778 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3458,(R Z7545 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z1005,(R (R Z5297 u63 63) u127 127),Z1005,Z1005⟩,⟨(R Z1869 u108 108),(R Z6054 u24 24),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2734,Z7010,Z2734,Z2734⟩,⟨Z3716,(R Z7725 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z164,Z4332,Z164,Z164⟩,⟨(R u93 Z1299 93),Z5488,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2181,Z6382,Z2181,Z2181⟩,⟨Z2995,Z7207,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z441 65),(R Z4797 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),Z5623,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6580,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3303,(R Z7359 u98 98),Z3303,Z3303⟩⟩,⟨⟨(R u80 Z758 80),(R Z4901 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5816 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6842 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3533,(R (R Z7644 u24 24) u98 98),Z3533,Z3533⟩⟩,⟨⟨(R u29 Z1044 29),Z5330,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1946,(R Z6122 u24 24),Z1946,Z1946⟩,⟨(R Z2783 u120 120),Z7047,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3763,(R Z7756 u98 98),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3848,Z7803,(R u65 Z30 65)⟩,⟨Z1132,Z5383,Z1132,Z1132⟩,⟨(R u39 Z2001 39),(R Z6188 u24 24),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7107 u24 24) u92 92),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z247,Z4561,Z247,Z247⟩,⟨Z1353,Z5533,Z1353,Z1353⟩,⟨(R Z2237 u108 108),(R Z6470 u24 24),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3047 u127 127),(R Z7249 u98 98),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z525,(R Z4826 u72 72),Z525,Z525⟩,⟨(R u29 Z1505 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R Z6670 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3333,(R (R Z7502 u24 24) u98 98),Z3333,Z3333⟩⟩,⟨⟨Z920,Z5220,Z920,Z920⟩,⟨(R Z1814 u103 103),Z5968,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6909,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3614,(R Z7674 u24 24),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,Z7846,(R u65 Z64 65)⟩,⟨(R (R Z1169 u19 19) u24 24),Z5429,(R (R Z1169 u19 19) u24 24),(R (R Z1169 u19 19) u24 24)⟩,⟨(R u56 Z2046 56),Z6238,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2953,(R Z7129 u98 98),Z2953,Z2953⟩⟩,⟨⟨Z300,Z4664,Z300,Z300⟩,⟨Z1402,(R (R Z5571 u63 63) u127 127),Z1402,Z1402⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z6504 u92 92),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3080,(R Z7286 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z550,(R (R (R Z4848 u63 63) u72 72) u127 127),Z550,Z550⟩,⟨(R u29 Z1556 29),(R (R Z5724 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2492 49),(R Z6708 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3413,(R Z7525 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u83 Z971 83),Z5262,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R u44 Z1833 44),Z6016,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2677 u120 120),(R Z6979 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3649,(R Z7697 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4047 u63 63) u72 72) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1238,Z5457,Z1238,Z1238⟩,⟨(R u109 Z2116 109),(R Z6354 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2983,(R Z7166 u64 64),Z2983,Z2983⟩⟩,⟨⟨Z354,(R Z4779 u72 72),Z354,Z354⟩,⟨(R Z1437 u12 12),Z5601,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2318 109),(R Z6548 u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3195,(R Z7340 u24 24),Z3195,Z3195⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4874 u72 72),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5777,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z6818 u24 24) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3464,(R Z7560 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u83 Z1016 83),Z5305,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6066,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2750 56),(R Z7015 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3726,(R (R Z7731 u64 64) u92 92),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4360,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1310,(R (R Z5493 u63 63) u127 127),Z1310,Z1310⟩,⟨(R (R Z2186 u98 98) u108 108),Z6390,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z2999,(R (R Z7228 u24 24) u98 98),Z2999,Z2999⟩⟩,⟨⟨Z455,(R Z4802 u72 72),Z455,Z455⟩,⟨(R u93 Z1489 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6588,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3313 u127 127),Z7366,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5194,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1723,(R (R Z5842 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2575,(R Z6855 u64 64),Z2575,Z2575⟩,⟨Z3542,(R (R Z7650 u24 24) u98 98),Z3542,Z3542⟩⟩,⟨⟨(R u93 Z1076 93),Z5342,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1964,Z6134,Z1964,Z1964⟩,⟨Z2787,(R Z7057 u92 92),Z2787,Z2787⟩,⟨Z3774,(R (R Z7762 u64 64) u98 98),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3800,Z7771,(R u1 Z10 1)⟩,⟨Z1114,Z5358,Z1114,Z1114⟩,⟨(R Z1973 u98 98),Z6148,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7064,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z190 u72 72),Z4412,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1322,(R (R Z5502 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u44 Z2198 44),(R Z6399 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3019,(R Z7234 u24 24),Z3019,Z3019⟩⟩,⟨⟨(R Z483 u12 12),(R Z4808 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1494 93),Z5645,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6608,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,Z7375,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5205,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R (R Z5856 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R Z6873 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3572,(R Z7656 u24 24),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3855,Z7810,(R u1 Z37 1)⟩,⟨Z1137,Z5403,Z1137,Z1137⟩,⟨(R u39 Z2034 39),Z6200,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2916,(R Z7114 u24 24),Z2916,Z2916⟩⟩,⟨⟨Z263,(R (R Z4587 u63 63) u127 127),Z263,Z263⟩,⟨Z1358,Z5545,Z1358,Z1358⟩,⟨(R u44 Z2243 44),(R Z6480 u24 24),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3052,(R Z7264 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R Z536 u12 12),(R Z4835 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5701 u63 63) u127 127),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2435,Z6680,Z2435,Z2435⟩,⟨Z3351,(R Z7508 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z926,Z5230,Z926,Z926⟩,⟨(R u44 Z1820 44),(R Z5986 u92 92),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2647 56),(R Z6947 u24 24),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3619,(R Z7680 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3946,Z88,Z88⟩,⟨(R u83 Z1179 83),Z5436,(R u83 Z1179 83),(R u83 Z1179 83)⟩,⟨Z2067,(R Z6254 u98 98),Z2067,Z2067⟩,⟨Z2964,Z7137,Z2964,Z2964⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4705 u63 63) u127 127),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1414,Z5579,Z1414,Z1414⟩,⟨(R u45 Z2297 45),(R Z6518 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7311,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z558,(R Z4857 u72 72),Z558,Z558⟩,⟨(R u93 Z1581 93),Z5745,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z6729,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3427,Z7535,Z3427,Z3427⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5278,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1850,(R Z6026 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R Z6989 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3677,(R Z7707 u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4232,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1254,Z5470,Z1254,Z1254⟩,⟨Z2136,(R Z6364 u98 98),Z2136,Z2136⟩,⟨Z2988,Z7180,Z2988,Z2988⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4786 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1472 29),Z5610,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2323 109),(R Z6560 u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3202,(R Z7345 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4889 u72 72),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u80 Z1648 80),Z5797,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2528 49),(R Z6824 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,(R (R Z7635 u24 24) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u83 Z1025 83),Z5317,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1924,Z6086,Z1924,Z1924⟩,⟨Z2770,(R Z7035 u64 64),Z2770,Z2770⟩,⟨Z3735,(R Z7738 u98 98),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,Z7785,(R u65 Z20 65)⟩,⟨(R Z1119 u24 24),Z5370,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1983 39),Z6156,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7084 u92 92),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4488,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1329,Z5516,Z1329,Z1329⟩,⟨Z2229,(R (R Z6452 u24 24) u92 92),Z2229,Z2229⟩,⟨Z3029,(R (R Z7238 u92 92) u98 98),Z3029,Z3029⟩⟩,⟨⟨(R u76 Z499 76),(R Z4813 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1498 93),Z5658,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z6620,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3323,(R Z7387 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z897,Z5211,Z897,Z897⟩,⟨(R u39 Z1784 39),(R (R Z5868 u63 63) u127 127),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2604 113),(R Z6882 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3585,(R Z7661 u24 24),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7816 u64 64),(R u1 Z41 1)⟩,⟨Z1142,(R (R Z5416 u63 63) u127 127),Z1142,Z1142⟩,⟨(R u39 Z2039 39),Z6216,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2933 113),(R Z7119 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z292,Z4600,Z292,Z292⟩,⟨Z1370,Z5554,Z1370,Z1370⟩,⟨(R u44 Z2248 44),(R Z6488 u24 24),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3062 44),(R Z7271 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4839 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1531 93),Z5710,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2471 80),(R Z6688 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3359,(R (R Z7512 u92 92) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R Z932 u81 81),Z5242,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u44 Z1826 44),Z5994,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2664,(R Z6958 u64 64),Z2664,Z2664⟩,⟨Z3635,(R (R Z7686 u24 24) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4016 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u83 Z1186 83),Z5445,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6274,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2970,(R Z7144 u64 64),Z2970,Z2970⟩⟩,⟨⟨Z343,(R (R Z4732 u63 63) u127 127),Z343,Z343⟩,⟨Z1420,(R (R Z5586 u63 63) u127 127),Z1420,Z1420⟩,⟨(R u45 Z2306 45),(R (R Z6530 u64 64) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7332 u24 24) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4862 u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1593 93),Z5754,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z6746,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3454,Z7542,Z3454,Z3454⟩⟩,⟨⟨Z989,Z5292,Z989,Z989⟩,⟨(R (R Z1865 u98 98) u108 108),Z6036,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z7000 u64 64) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3683,(R Z7720 u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z153,Z4288,Z153,Z153⟩,⟨(R u93 Z1287 93),Z5478,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2151 44),Z6372,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2992,(R Z7203 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z408 1),(R Z4792 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),Z5618,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z6570,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3208,(R Z7356 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R Z750 u13 13),(R Z4895 u72 72),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5806 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3527,(R (R Z7641 u24 24) u92 92),Z3527,Z3527⟩⟩,⟨⟨Z1034,Z5324,Z1034,Z1034⟩,⟨Z1940,(R Z6100 u64 64),Z1940,Z1940⟩,⟨Z2780,(R Z7043 u98 98),Z2780,Z2780⟩,⟨Z3759,(R Z7744 u98 98),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R Z7793 u64 64),(R u65 Z25 65)⟩,⟨Z1127,Z5376,Z1127,Z1127⟩,⟨(R u39 Z1994 39),Z6178,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u56 Z2852 56),Z7089,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4552 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,Z5529,Z1342,Z1342⟩,⟨Z2233,(R Z6460 u24 24),Z2233,Z2233⟩,⟨Z3041,(R Z7243 u92 92),Z3041,Z3041⟩⟩,⟨⟨(R Z510 u78 78),(R Z4823 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1502 29),(R (R Z5671 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6660,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3327,(R Z7396 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z906,Z5216,Z906,Z906⟩,⟨Z1811,Z5962,Z1811,Z1811⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z6890 u92 92),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3594,(R Z7665 u24 24),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R Z7841 u64 64),(R u1 Z45 1)⟩,⟨Z1146,Z5424,Z1146,Z1146⟩,⟨Z2043,Z6228,Z2043,Z2043⟩,⟨Z2946,(R Z7126 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4620 u63 63) u127 127),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1384 u19 19),Z5567,(R Z1384 u19 19),(R Z1384 u19 19)⟩,⟨(R u44 Z2256 44),(R (R Z6496 u92 92) u98 98),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u44 Z3072 44),(R Z7282 u64 64),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4844 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1553,Z5719,Z1553,Z1553⟩,⟨(R u80 Z2481 80),(R Z6700 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3393,(R (R Z7521 u64 64) u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u83 Z968 83),Z5258,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1830,Z6010,Z1830,Z1830⟩,⟨Z2674,(R Z6976 u24 24),Z2674,Z2674⟩,⟨Z3642,(R (R Z7691 u92 92) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4040 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1228,Z5452,Z1228,Z1228⟩,⟨(R u45 Z2084 45),Z6284,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2976,(R Z7151 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4774 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1428,Z5596,Z1428,Z1428⟩,⟨(R u109 Z2315 109),(R Z6538 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3181 u64 64),(R Z7337 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4869 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5771,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6794 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,Z7552,Z3460,Z3460⟩⟩,⟨⟨Z1009,Z5300,Z1009,Z1009⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6056 u24 24),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u56 Z2736 56),Z7011,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3719,(R (R Z7726 u64 64) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4336,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1304 u81 81),Z5489,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6384,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z2996,Z7209,Z2996,Z2996⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4798 u63 63) u72 72) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6582,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3306,(R (R Z7361 u64 64) u98 98),Z3306,Z3306⟩⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4902 u63 63) u72 72) u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5838,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z6847 u64 64) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,(R (R Z7646 u24 24) u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u29 Z1056 29),Z5335,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1948,(R Z6126 u92 92),Z1948,Z1948⟩,⟨(R Z2784 u120 120),Z7048,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3764,(R (R Z7758 u64 64) u98 98),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3849,Z7805,(R u65 Z32 65)⟩,⟨Z1133,(R (R Z5389 u63 63) u127 127),Z1133,Z1133⟩,⟨(R u39 Z2002 39),(R Z6190 u92 92),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7108 u24 24) u98 98),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u14 Z249 14),Z4564,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1354 u92 92),Z5535,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2238 u108 108),(R Z6472 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3048 u127 127),(R Z7251 u98 98),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z529,(R Z4827 u72 72),Z529,Z529⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5688,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6672 u64 64),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3335,(R Z7503 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z921,(R (R Z5221 u63 63) u127 127),Z921,Z921⟩,⟨Z1815,Z5974,Z1815,Z1815⟩,⟨Z2628,Z6911,Z2628,Z2628⟩,⟨Z3615,(R Z7676 u24 24),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R Z7847 u64 64),(R u65 Z66 65)⟩,⟨(R (R Z1171 u19 19) u24 24),(R (R Z5430 u63 63) u127 127),(R (R Z1171 u19 19) u24 24),(R (R Z1171 u19 19) u24 24)⟩,⟨(R u56 Z2047 56),(R Z6246 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2958,(R Z7131 u98 98),Z2958,Z2958⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z4672 u63 63) u127 127),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u83 Z1403 83),Z5572,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6510 u92 92),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3083,(R Z7291 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z551,(R Z4849 u72 72),Z551,Z551⟩,⟨(R u29 Z1564 29),Z5732,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),(R Z6710 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3417,(R Z7526 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u83 Z979 83),Z5266,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1834,Z6018,Z1834,Z1834⟩,⟨Z2678,(R (R Z6981 u24 24) u64 64),Z2678,Z2678⟩,⟨Z3651,(R Z7699 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R (R Z4048 u63 63) u72 72) u127 127),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5458,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u109 Z2121 109),(R Z6356 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2984,Z7168,Z2984,Z2984⟩⟩,⟨⟨Z357,(R Z4781 u72 72),Z357,Z357⟩,⟨(R Z1438 u12 12),Z5602,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2319 109),(R Z6550 u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3197,(R Z7341 u24 24),Z3197,Z3197⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R Z4875 u63 63) u72 72) u127 127),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u80 Z1640 80),(R (R Z5778 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2524 49),(R (R Z6819 u24 24) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z7565 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u83 Z1018 83),(R (R Z5306 u63 63) u127 127),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u109 Z1905 109),Z6068,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R Z7026 u64 64),Z2754,Z2754⟩,⟨Z3729,(R (R Z7732 u64 64) u92 92),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4364,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1315,Z5496,Z1315,Z1315⟩,⟨(R Z2187 u98 98),Z6392,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3003,(R Z7229 u24 24),Z3003,Z3003⟩⟩,⟨⟨Z459,(R Z4803 u72 72),Z459,Z459⟩,⟨(R u93 Z1490 93),Z5638,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6592,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3314 u120 120) u127 127),Z7368,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5197,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1725,Z5845,Z1725,Z1725⟩,⟨(R u49 Z2576 49),Z6857,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3543,(R (R (R Z7651 u24 24) u64 64) u98 98),Z3543,Z3543⟩⟩,⟨⟨(R u93 Z1077 93),Z5345,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1965,Z6136,Z1965,Z1965⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7058 u98 98),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,⟨Z3793,(R (R Z7765 u64 64) u98 98),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35049 ok35049)
