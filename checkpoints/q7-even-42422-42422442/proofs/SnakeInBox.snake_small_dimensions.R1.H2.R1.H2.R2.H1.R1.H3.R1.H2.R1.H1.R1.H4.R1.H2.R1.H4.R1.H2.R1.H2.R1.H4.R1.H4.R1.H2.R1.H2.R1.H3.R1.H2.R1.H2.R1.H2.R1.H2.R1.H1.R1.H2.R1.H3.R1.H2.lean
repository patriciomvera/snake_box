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
private def s29559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11677319184) (lf 57349) (lf 57349)) (node (lf 130303739125901) (lf 9298276011418640646208) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223433) (lf 792716007318929422) (lf 6510223433) (lf 6510223433)) (lf 9298276040563618513108)) (node (node (lf 5033271307) (lf 94568603549726) (lf 5033271307) (lf 5033271307)) (node (lf 134702859460773) (lf 1130537656284774412) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810643) (lf 7674584207470803320854) (lf 1810643) (lf 1810643)) (lf 141304157634784)) (node (node (lf 14295670933) (lf 9298113868637915480104) (lf 14295670933) (lf 14295670933)) (node (lf 1024061) (lf 138004279984232) (lf 1024061) (lf 1024061)) (node (lf 7047258149) (lf 130853695766584) (lf 7047258149) (lf 7047258149)) (lf 3522863)) (node (node (lf 99517413531813) (lf 9150503890549486485550) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 9076437670186895654920) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900154029) (lf 1153055658985029712) (lf 130307900154029) (lf 130307900154029)) (lf 3195253))) (node (node (node (lf 1409392645) (lf 1135007169977434128) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 136353133035596) (lf 1433647) (lf 1433647)) (node (lf 1089988771796639890) (lf 1062946278613024782) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 135805995245751)) (node (node (lf 112711552835723) (lf 7527136360068471586846) (lf 112711552835723) (lf 112711552835723)) (node (lf 16577454263) (lf 140747891392526) (lf 16577454263) (lf 16577454263)) (node (lf 6510321741) (lf 1098960780235571222) (lf 6510321741) (lf 6510321741)) (lf 3416479)) (node (node (lf 12282159239) (lf 7084360466799689891884) (lf 12282159239) (lf 12282159239)) (node (lf 12953575599) (lf 130852286480440) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 140751448440912) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 15503646889) (lf 100067638165556) (lf 15503646889) (lf 15503646889)) (node (lf 15638012041) (lf 140746615619592) (lf 15638012041) (lf 15638012041)) (lf 131407344877742) (lf 3473789))) (node (node (node (lf 1543626759) (lf 1008918473160097808) (lf 1543626759) (lf 1543626759)) (node (lf 97318524526761) (lf 698140414741495816) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804116164807) (lf 8781587005880947834894) (lf 135804116164807) (lf 135804116164807)) (lf 8121032761)) (node (node (lf 96217938911367) (lf 117658348077086) (lf 96217938911367) (lf 96217938911367)) (node (lf 516157) (lf 1130533258909286422) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 1153052356557783062) (lf 6510338135) (lf 6510338135)) (lf 3195157)) (node (node (lf 1269907) (lf 9150485875051465343020) (lf 1269907) (lf 1269907)) (node (lf 17248559281) (lf 1044949473161969744) (lf 17248559281) (lf 17248559281)) (node (lf 8121032745) (lf 1071971067906097208) (lf 8121032745) (lf 8121032745)) (lf 3359055)) (node (node (lf 11879653541) (lf 117659824472116) (lf 11879653541) (lf 11879653541)) (node (lf 13758980237) (lf 639588116658765836) (lf 13758980237) (lf 13758980237)) (lf 16443662515) (lf 783713199668314128))) (node (node (node (lf 40134926016521) (lf 6641584558137745408030) (lf 40134926016521) (lf 40134926016521)) (node (lf 1089971177462849682) (lf 1130534357481406472) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8120967255) (lf 891794094777892884) (lf 8120967255) (lf 8120967255)) (lf 14020088513050675216444)) (node (node (lf 12013707411) (lf 7379508369780556333096) (lf 12013707411) (lf 12013707411)) (node (lf 1466523) (lf 1062939682415673380) (lf 1466523) (lf 1466523)) (node (lf 17248821457) (lf 7674737337554715590692) (lf 17248821457) (lf 17248821457)) (lf 3522847)) (node (node (lf 14966579343) (lf 8264952088618760306734) (lf 14966579343) (lf 14966579343)) (node (lf 125358554316932) (lf 1130537662727225452) (lf 125358554316932) (lf 125358554316932)) (node (lf 7449976939) (lf 1153035867104346182) (lf 7449976939) (lf 7449976939)) (lf 3514795)) (node (node (lf 11611234443) (lf 117659958689846) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879407054862) (lf 140746884055052) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 139104933028083) (lf 11274616848)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918833285130780688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 116561655005256) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556937) (lf 792723703900438542) (lf 123709085556937) (lf 123709085556937)) (lf 9298262528114529304756)) (node (node (lf 11476787339) (lf 9150368773764572102686) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319574676) (lf 738668412469018638) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827027) (lf 96767090032662) (lf 1827027) (lf 1827027)) (lf 141303889002688)) (node (node (lf 30238650327047) (lf 9298167911833444024360) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685058221) (lf 138004682637422) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 936857585956028486) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 125906229469349) (lf 9150539919346505515054) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 792723703497785352) (lf 7047094345) (lf 7047094345)) (node (lf 139104127393965) (lf 1153055660595642472) (lf 139104127393965) (lf 139104127393965)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 954868679756480528) (lf 11074084997) (lf 11074084997)) (node (lf 1360147564766552078) (lf 9298167936022699835476) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 16443416787) (lf 891790796243009550) (lf 16443416787) (lf 16443416787)) (lf 1117028513516011702)) (node (node (lf 918828891447050372) (lf 105563719991326) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772813353) (lf 1130512368053829652) (lf 31339772813353) (lf 31339772813353)) (node (lf 761941) (lf 8560181045397803286550) (lf 761941) (lf 761941)) (lf 3547567)) (node (node (lf 118208171532435) (lf 98967589650476) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226783) (lf 17181139000) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 140753059053672) (lf 16040927463) (lf 16040927463)) (lf 3522881)) (node (node (lf 100067236446342) (lf 9150449850652492824628) (lf 100067236446342) (lf 100067236446342)) (node (lf 15772262603) (lf 1153030365385375752) (lf 15772262603) (lf 15772262603)) (lf 7449976937) (lf 109955994902544))) (node (node (node (lf 10134560903) (lf 1117009263874179088) (lf 10134560903) (lf 10134560903)) (node (lf 97318457409704) (lf 138000521560072) (lf 97318457409704) (lf 97318457409704)) (node (lf 122609976533143) (lf 1153051256509267982) (lf 122609976533143) (lf 122609976533143)) (lf 141303956300009)) (node (node (lf 95668115988618) (lf 9298275992726942973982) (lf 95668115988618) (lf 95668115988618)) (node (lf 417835) (lf 140747891458070) (lf 417835) (lf 417835)) (node (lf 778271) (lf 891809494249029668) (lf 778271) (lf 778271)) (lf 3326231)) (node (node (lf 156136825651220) (lf 112161729380396) (lf 156136825651220) (lf 156136825651220)) (node (lf 680003) (lf 1130534362313244752) (lf 680003) (lf 680003)) (node (lf 136904835915945) (lf 1062977062656868408) (lf 136904835915945) (lf 136904835915945)) (lf 3211609)) (node (node (lf 15637815465) (lf 136351522422836) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301325) (lf 1153003977374351372) (lf 121510062301325) (lf 121510062301325)) (lf 9224480056519836713138) (lf 918821190502694928))) (node (node (node (lf 9740205152082650513412) (lf 8264898036627138740254) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 29140480991253) (lf 1130538755527983112) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120868937) (lf 140747420925972) (lf 8120868937) (lf 8120868937)) (lf 141304224719069)) (node (node (lf 7748434236364146507923) (lf 7379517376979811090472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056347) (lf 1130538757407031332) (lf 2056347) (lf 2056347)) (node (lf 942183) (lf 1153030367264423972) (lf 942183) (lf 942183)) (lf 3326245)) (node (node (lf 1843393) (lf 9150404811357684154414) (lf 1843393) (lf 1843393)) (node (lf 98531217821732469624815622) (lf 140754334679156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 1153049061244076102) (lf 15906726059) (lf 15906726059)) (lf 3309923)) (node (node (lf 15771984011) (lf 138550679928886) (lf 15771984011) (lf 15771984011)) (node (lf 663629) (lf 9002947933666353479692) (lf 663629) (lf 663629)) (lf 139104664576181) (lf 900814488306286608)))) (node (node (node (node (lf 1138823) (lf 1135006070465789968) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 136352864600136) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034097864) (lf 8560027918612425900046) (lf 15034097864) (lf 15034097864)) (lf 66528440148023)) (node (node (lf 1155085) (lf 7822230222052832739358) (lf 1155085) (lf 1155085)) (node (lf 34638441930775) (lf 85221681070094) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728715) (lf 1062946279149895702) (lf 1728715) (lf 1728715)) (lf 3219847)) (node (node (lf 10256777044238822162438) (lf 138549740404776) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564735) (lf 17181311131) (lf 1564735) (lf 1564735)) (node (lf 1941733) (lf 1098987172541661254) (lf 1941733) (lf 1941733)) (lf 3277113)) (node (node (lf 1026919682631073957) (lf 117659421818926) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14027399367) (lf 891809492369981448) (lf 14027399367) (lf 14027399367)) (lf 1135037413930401964) (lf 3424633))) (node (node (node (lf 1155205) (lf 12885426192) (lf 1155205) (lf 1155205)) (node (lf 16040468655) (lf 123159664394326) (lf 16040468655) (lf 16040468655)) (node (lf 16443416725) (lf 140747018272782) (lf 16443416725) (lf 16443416725)) (lf 2039929)) (node (node (lf 1140973575) (lf 8265060166213724373022) (lf 1140973575) (lf 1140973575)) (node (lf 66524279136297) (lf 1130538756333289492) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305045) (lf 1153030366324899862) (lf 15101305045) (lf 15101305045)) (lf 3260681)) (node (node (lf 118209782145159) (lf 9297978762848117375020) (lf 118209782145159) (lf 118209782145159)) (node (lf 1441187619047702584) (lf 1062958374113345606) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 140753998577782) (lf 16577847527) (lf 16577847527)) (lf 3260743)) (node (node (lf 126456052433030) (lf 9150485879449511854132) (lf 126456052433030) (lf 126456052433030)) (node (lf 1679437) (lf 9002947931467330224136) (lf 1679437) (lf 1679437)) (lf 202317522370664) (lf 10603749406))) (node (node (node (lf 1171591) (lf 1117010363385823248) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 1130512367248523272) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 9002686729286012026900) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905708437736)) (node (node (lf 44531361898509) (lf 8264916056523206393896) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548459) (lf 90170355810340) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 1071953479344177188) (lf 1843297) (lf 1843297)) (lf 3473693)) (node (node (lf 1288063580368977934) (lf 116559775957036) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 15369674953) (lf 1130534363923857512) (lf 15369674953) (lf 15369674953)) (node (lf 128108474212521) (lf 140753326932024) (lf 128108474212521) (lf 128108474212521)) (lf 3391835)) (node (node (lf 128104447385737) (lf 9150449851752004452406) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480269) (lf 96766418944012) (lf 15906480269) (lf 15906480269)) (lf 68727597867093) (lf 1134993975837704208))) (node (node (node (lf 13490004103) (lf 6641602572536254922782) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864341) (lf 698140415009931276) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248956272712) (lf 1153030366190682132) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 9445872513900345131228)) (node (node (lf 3556941829) (lf 8265006128515753967656) (lf 3556941829) (lf 3556941829)) (node (lf 4362575917) (lf 11812429880) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 9002947946860493013028) (lf 1990885) (lf 1990885)) (lf 3375405)) (node (node (lf 417827) (lf 7822284274044454305838) (lf 417827) (lf 417827)) (node (lf 126458200129735) (lf 630578718380752904) (lf 126458200129735) (lf 126458200129735)) (node (lf 1941613) (lf 8707908152260916215888) (lf 1941613) (lf 1941613)) (lf 3260777)) (node (node (lf 11068532865973856059428) (lf 7896161332227578953792) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5436416017) (lf 1153051256375050252) (lf 5436416017) (lf 5436416017)) (lf 139104933028021) (lf 1135001672419213328)))) (node (node (node (node (lf 1089541) (lf 954863182198259728) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 8265105227498765598796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 96766553161742) (lf 14295916691) (lf 14295916691)) (lf 136905775538359)) (node (node (lf 3020038157) (lf 98966650126366) (lf 3020038157) (lf 3020038157)) (node (lf 93696104730989123407855638) (lf 936833944174329870) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 891795194289520662) (lf 1663131) (lf 1663131)) (lf 3293443)) (node (node (lf 14429642899) (lf 8264925065921484406828) (lf 14429642899) (lf 14429642899)) (node (lf 4228309039) (lf 127553751547960) (lf 4228309039) (lf 4228309039)) (node (lf 1876133) (lf 1062963873080770640) (lf 1876133) (lf 1876133)) (lf 3391803)) (node (node (lf 12282355881) (lf 9298276001523035996206) (lf 12282355881) (lf 12282355881)) (node (lf 114912455614601) (lf 1071953477465128968) (lf 114912455614601) (lf 114912455614601)) (lf 909415) (lf 3375485))) (node (node (node (lf 1105927) (lf 1117002666804314128) (lf 1105927) (lf 1105927)) (node (lf 12819226767) (lf 138553498501216) (lf 12819226767) (lf 12819226767)) (node (lf 7986667591) (lf 8781541969884674048014) (lf 7986667591) (lf 7986667591)) (lf 8121147449)) (node (node (lf 2080497675) (lf 9150539910550412492830) (lf 2080497675) (lf 2080497675)) (node (lf 66524816023593) (lf 137998776074262) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353237) (lf 1153035863883120662) (lf 16980353237) (lf 16980353237)) (lf 3195149)) (node (node (lf 1237129) (lf 9150449846254446313516) (lf 1237129) (lf 1237129)) (node (lf 12953575601) (lf 1130537660177088582) (lf 12953575601) (lf 12953575601)) (node (lf 2023655) (lf 1107994367903711288) (lf 2023655) (lf 2023655)) (lf 3391821)) (node (node (lf 57727112224777) (lf 112162266251316) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 1153051256106614792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1990771) (lf 963880277192015907))) (node (node (node (lf 1630343) (lf 1135043453861691408) (lf 1630343) (lf 1630343)) (node (lf 16308936883) (lf 1130531058946473992) (lf 16308936883) (lf 16308936883)) (node (lf 6510272597) (lf 8560027921910960783380) (lf 6510272597) (lf 6510272597)) (lf 2072827)) (node (node (lf 1225023080250851340) (lf 7379481348182792060968) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1564843) (lf 936838892849070116) (lf 1564843) (lf 1564843)) (node (lf 15101321425) (lf 891802890870915108) (lf 15101321425) (lf 15101321425)) (lf 3408159)) (node (node (lf 10551960982613777367054) (lf 9298167914032467279916) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125358554317000) (lf 140754334580840) (lf 125358554317000) (lf 125358554317000)) (node (lf 1049465172316979368) (lf 8707800060372300988486) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375457)) (node (node (lf 3154485291) (lf 7822338321638029361206) (lf 3154485291) (lf 3154485291)) (node (lf 7449747471) (lf 1071953477733564428) (lf 7449747471) (lf 7449747471)) (lf 68727329300533) (lf 900812289282998288))) (node (node (node (lf 900812293645844612) (lf 7895981169550786134046) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93091568025198314593337364) (lf 85221546852364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1007709) (lf 9003056024455457079316) (lf 1007709) (lf 1007709)) (lf 9335178535360133824700)) (node (node (lf 14295408787) (lf 9298059825442386935848) (lf 14295408787) (lf 14295408787)) (node (lf 499765) (lf 138001998282822) (lf 499765) (lf 499765)) (node (lf 133056612319460) (lf 1153049058962374692) (lf 133056612319460) (lf 133056612319460)) (lf 3359023)) (node (node (lf 55528894341157) (lf 9150485876150976970798) (lf 55528894341157) (lf 55528894341157)) (node (lf 126458200121478) (lf 1152998479547695112) (lf 126458200121478) (lf 126458200121478)) (node (lf 7315497005) (lf 1153049061915164752) (lf 7315497005) (lf 7315497005)) (lf 3408241)) (node (node (lf 97318390292645) (lf 116561118134336) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448841) (lf 792714907807285262) (lf 5436448841) (lf 5436448841)) (lf 139104664461525) (lf 918829986595848208))))) (node (node (node (node (node (lf 155653) (lf 819754091852234768) (lf 155653) (lf 155653)) (node (lf 103915728511141) (lf 136352327729216) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750363153) (lf 7305586271203111387150) (lf 53331750363153) (lf 53331750363153)) (lf 9298276040563618513076)) (node (node (lf 9597722763) (lf 7822203200455068467230) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 140747891376140) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 8560027923010472411158) (lf 1810635) (lf 1810635)) (lf 141304157634752)) (node (node (lf 954862087049461892) (lf 116559507521576) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559221) (lf 129754184507500) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 134152230699064) (lf 7315693605) (lf 7315693605)) (lf 3375413)) (node (node (lf 95119098552453) (lf 9298077843139431333934) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047028807) (lf 1152999579059339272) (lf 7047028807) (lf 7047028807)) (node (lf 139104127590605) (lf 1153056758496673872) (lf 139104127590605) (lf 139104127590605)) (lf 3277173))) (node (node (node (lf 2483134469) (lf 12214255632) (lf 2483134469) (lf 2483134469)) (node (lf 1360121175480811534) (lf 138552156323916) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 1744981) (lf 1071953477867782158) (lf 1744981) (lf 1744981)) (lf 135805189939383)) (node (node (lf 112711552835717) (lf 7822284265248361283614) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577388695) (lf 1130493676355878932) (lf 16577388695) (lf 16577388695)) (node (lf 8389402717) (lf 1107967979624529942) (lf 8389402717) (lf 8389402717)) (lf 3449251)) (node (node (lf 14429642887) (lf 7379508371979579588652) (lf 14429642887) (lf 14429642887)) (node (lf 12953575583) (lf 138004682096696) (lf 12953575583) (lf 12953575583)) (node (lf 7986864231) (lf 1062977067220303976) (lf 7986864231) (lf 7986864231)) (lf 3440961)) (node (node (lf 12282355847) (lf 7822284277342989189172) (lf 12282355847) (lf 12282355847)) (node (lf 128107132035209) (lf 7674737322161552801800) (lf 128107132035209) (lf 128107132035209)) (lf 16040935598) (lf 3506557))) (node (node (node (lf 4764852231) (lf 1117004865827602448) (lf 4764852231) (lf 4764852231)) (node (lf 106114751783085) (lf 738675560167014408) (lf 106114751783085) (lf 106114751783085)) (node (lf 118211661586583) (lf 9076734911060837531662) (lf 118211661586583) (lf 118211661586583)) (lf 13872496543863466164280)) (node (node (lf 783713206178758790) (lf 9150593953745941037086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 499755) (lf 1071941933532561430) (lf 499755) (lf 499755)) (node (lf 794719) (lf 1153055655092715542) (lf 794719) (lf 794719)) (lf 3277077)) (node (node (lf 1269899) (lf 109962706092076) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151792) (lf 1130531063778312272) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047028777) (lf 1098992666072973368) (lf 7047028777) (lf 7047028777)) (lf 3457359)) (node (node (lf 11342749833) (lf 9150593965840568942644) (lf 11342749833) (lf 11342749833)) (node (lf 14832771277) (lf 8559928838321111941132) (lf 14832771277) (lf 14832771277)) (lf 16577880275) (lf 810734797835190288))) (node (node (node (lf 9740061023700435124228) (lf 7379454321087469649950) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1482805) (lf 1098963530357309448) (lf 1482805) (lf 1482805)) (node (lf 8120885321) (lf 936830091722686484) (lf 8120885321) (lf 8120885321)) (lf 14020088513050138345532)) (node (node (lf 14161191059) (lf 8264952085320225423400) (lf 14161191059) (lf 14161191059)) (node (lf 2056371) (lf 1071946881670430756) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942032) (lf 8560181053094384680996) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195173)) (node (node (lf 8191210140077751713934) (lf 9297969756748374245422) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 140754334613612) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 8781695123058330501190) (lf 7315742763) (lf 7315742763)) (lf 3539297)) (node (node (lf 15772000427) (lf 9298167919530025418806) (lf 15772000427) (lf 15772000427)) (node (lf 12322920488879407022094) (lf 7674737324360576057356) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 136905641320661) (lf 783720896249823248)))) (node (node (node (node (lf 1106053) (lf 954862082686615568) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 9150548940839411433544) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329734856) (lf 738668407972724750) (lf 123159329734856) (lf 123159329734856)) (lf 9298276040562678857908)) (node (node (lf 13624270987) (lf 9297942726354516951070) (lf 13624270987) (lf 13624270987)) (node (lf 1098977826827436180) (lf 1130493675953225742) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827019) (lf 891809493309505558) (lf 1827019) (lf 1827019)) (lf 3162371)) (node (node (lf 47832447049751) (lf 123156577386536) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 134152231018612) (lf 16980091061) (lf 16980091061)) (node (lf 1908965) (lf 1044943977013116998) (lf 1908965) (lf 1908965)) (lf 3424567)) (node (node (lf 99517413499013) (lf 9298113871936450363438) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416009) (lf 7674584199774221926408) (lf 5436416009) (lf 5436416009)) (node (lf 1135037413930598604) (lf 1153056760107286632) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3277175))) (node (node (node (lf 1122437) (lf 1008911876090232848) (lf 1122437) (lf 1122437)) (node (lf 11879702699) (lf 123159530176596) (lf 11879702699) (lf 11879702699)) (node (lf 14295916693) (lf 936826793187803150) (lf 14295916693) (lf 14295916693)) (lf 9150697582724241866934)) (node (node (lf 112161729912970) (lf 109961766567966) (lf 112161729912970) (lf 112161729912970)) (node (lf 66524279136309) (lf 1130531059751780372) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369933) (lf 8707754997987748134934) (lf 8389369933) (lf 8389369933)) (lf 3383707)) (node (node (lf 118209782145171) (lf 7822239236948668891180) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 17181925432) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 1071986465498316908) (lf 16577798375) (lf 16577798375)) (lf 3547567)) (node (node (lf 126456052433064) (lf 9298023803242437673012) (lf 126456052433064) (lf 126456052433064)) (node (lf 13758980235) (lf 8560226073697495678984) (lf 13758980235) (lf 13758980235)) (lf 7449976913) (lf 109955995164688))) (node (node (node (lf 1122439) (lf 1135023662652096528) (lf 1122439) (lf 1122439)) (node (lf 105564995961004) (lf 85221278416904) (lf 105564995961004) (lf 105564995961004)) (node (lf 135804653068439) (lf 1153052356020912142) (lf 135804653068439) (lf 135804653068439)) (lf 141303956283625)) (node (node (lf 95668115988614) (lf 136350046027806) (lf 95668115988614) (lf 95668115988614)) (node (lf 11585104751533025017898) (lf 140754333909014) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101321431) (lf 936845490522816548) (lf 15101321431) (lf 15101321431)) (lf 3375389)) (node (node (lf 156136825651212) (lf 7896161321232462676012) (lf 156136825651212) (lf 156136825651212)) (node (lf 14295867593) (lf 140754334384208) (lf 14295867593) (lf 14295867593)) (node (lf 128108608430249) (lf 1071984262045827128) (lf 128108608430249) (lf 128108608430249)) (lf 3277145)) (node (node (lf 15637749897) (lf 138550545711156) (lf 15637749897) (lf 15637749897)) (node (lf 130306155323533) (lf 792723703766220812) (lf 130306155323533) (lf 130306155323533)) (lf 2007157) (lf 963857187447488528))) (node (node (node (lf 9740205152083120300038) (lf 9150341752166807830558) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 64324987412501) (lf 140747891343368) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120967241) (lf 7674737328758622568468) (lf 8120967241) (lf 8120967241)) (lf 141304224719037)) (node (node (lf 1220629) (lf 8264961092519480180776) (lf 1220629) (lf 1220629)) (node (lf 9224227824150015983770) (lf 140748495478820) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 8560226089090658467876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457321)) (node (node (lf 15033958558) (lf 9297978763947629002798) (lf 15033958558) (lf 15033958558)) (node (lf 127008023060679) (lf 140753998405750) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 1153051260267364422) (lf 16040943819) (lf 16040943819)) (lf 3342691)) (node (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 9076734909961325903884) (lf 5436448785) (lf 5436448785)) (lf 134706483601589) (lf 918828887084204048)))) (node (node (node (node (lf 1204359) (lf 12080021520) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 138551887888456) (lf 130304812884109) (lf 130304812884109)) (node (lf 123159329734856) (lf 8781388847497343172622) (lf 123159329734856) (lf 123159329734856)) (lf 13798705064518622036022)) (node (node (lf 1140957195) (lf 8264952079822667284510) (lf 1140957195) (lf 1140957195)) (node (lf 65424767508503) (lf 137998239203342) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056403) (lf 1071953478404653078) (lf 2056403) (lf 2056403)) (lf 3227907)) (node (node (lf 10256777044239291965446) (lf 6641611587432091074604) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592311) (lf 17181925552) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 1107994371796418630) (lf 15906676901) (lf 15906676901)) (lf 3309881)) (node (node (lf 1026915284316102788) (lf 9150593962542034059310) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15638012103) (lf 936845488643768328) (lf 15638012103) (lf 15638012103)) (lf 1135037413527748780) (lf 3449251))) (node (node (node (lf 11074183301) (lf 918844280247222288) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221903) (lf 136353804124246) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269653364884) (lf 7674737325460087685134) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121147509)) (node (node (lf 25840603766799) (lf 9298077834343338311710) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737953542185) (lf 1130493676490096662) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305037) (lf 8560226081394077073430) (lf 15101305037) (lf 15101305037)) (lf 3293449)) (node (node (lf 7896026205551422750854) (lf 100067101294636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926223028284) (lf 1130533262130511942) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911047) (lf 936857579513495608) (lf 16040911047) (lf 16040911047)) (lf 3293511)) (node (node (lf 1384489) (lf 9298059832039456702516) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 9076734907762302648328) (lf 59928820162573) (lf 59928820162573)) (lf 202317522370640) (lf 783720896249823267))) (node (node (node (lf 13355835527) (lf 14362001424) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 936833943771676680) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 792723704303091732) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140754200477928)) (node (node (lf 44531361898505) (lf 9150359772062875484200) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548443) (lf 137999715598372) (lf 1548443) (lf 1548443)) (node (lf 6510338129) (lf 1098975077108449316) (lf 6510338129) (lf 6510338129)) (lf 3490077)) (node (node (lf 1288081172555022350) (lf 9150548925446248644652) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 14295834757) (lf 1130537662458789992) (lf 14295834757) (lf 14295834757)) (node (lf 136904835670185) (lf 140753461166136) (lf 136904835670185) (lf 136904835670185)) (lf 3473755)) (node (node (lf 128104984289417) (lf 105565330604086) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854109071898132620) (lf 936845488912203788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727597867061) (lf 10603446288))) (node (node (node (lf 11342520453) (lf 7084324430306089467934) (lf 11342520453) (lf 11342520453)) (node (lf 64324987297813) (lf 738675560435449868) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248956256328) (lf 8560226080294565445652) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 9445872513900345131196)) (node (node (lf 5704687637) (lf 9150449844055423057960) (lf 5704687637) (lf 5704687637)) (node (lf 532541) (lf 11812167736) (lf 532541) (lf 532541)) (node (lf 1925351) (lf 9076734923155465437220) (lf 1925351) (lf 1925351)) (lf 3391789)) (node (node (lf 1351717) (lf 8265006131814288850990) (lf 1351717) (lf 1351717)) (node (lf 117661167575174) (lf 7305541231908302716936) (lf 117661167575174) (lf 117661167575174)) (node (lf 8389501035) (lf 8781695128555888640080) (lf 8389501035) (lf 8389501035)) (lf 3309929)) (node (node (lf 11068532857727317475340) (lf 8265096213702441074752) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 794705) (lf 1153052355886694412) (lf 794705) (lf 794705)) (lf 136905641205973) (lf 11543085072)))) (node (node (node (node (lf 872488965) (lf 963870381587218448) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486540) (lf 9150548943038434689100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16309215443) (lf 891809492772634638) (lf 16309215443) (lf 16309215443)) (lf 136905775440087)) (node (node (lf 5167521805) (lf 8264961087021922041886) (lf 5167521805) (lf 5167521805)) (node (lf 12282388631) (lf 1062934733740933134) (lf 12282388631) (lf 12282388631)) (node (lf 9224371956932425629850) (lf 936831191234314262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3318163)) (node (node (lf 10671546503) (lf 9150368781461153497132) (lf 10671546503) (lf 10671546503)) (node (lf 4228309023) (lf 138004279394360) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 1071971072335528016) (lf 1892455) (lf 1892455)) (lf 3473723)) (node (node (lf 11745435783) (lf 136351119769646) (lf 11745435783) (lf 11745435783)) (node (lf 128106595147913) (lf 140749300629512) (lf 128106595147913) (lf 128106595147913)) (lf 7449927727) (lf 3391869))) (node (node (node (lf 1006706695) (lf 1135017065582231568) (lf 1006706695) (lf 1006706695)) (node (lf 16040583343) (lf 698134917183275016) (lf 16040583343) (lf 16040583343)) (node (lf 5839052823) (lf 9076689875064563744782) (lf 5839052823) (lf 5839052823)) (lf 8121131113)) (node (node (lf 25840603750407) (lf 9298113863140357341214) (lf 25840603750407) (lf 25840603750407)) (node (lf 11511308765289750364200) (lf 1130512368188047382) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980353229) (lf 9003056025554968707094) (lf 16980353229) (lf 16980353229)) (lf 3375377)) (node (node (lf 1220745) (lf 105564659515436) (lf 1220745) (lf 1220745)) (node (lf 17248559295) (lf 1130538759688732742) (lf 17248559295) (lf 17248559295)) (node (lf 1892551) (lf 140750776483896) (lf 1892551) (lf 1892551)) (lf 3457357)) (node (node (lf 57728185999369) (lf 9150539922645040398388) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027432139) (lf 1153056753664835592) (lf 14027432139) (lf 14027432139)) (lf 7986913395) (lf 15033172003))) (node (node (node (lf 1122313) (lf 16643981328) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 1062934733338279944) (lf 12282388627) (lf 12282388627)) (node (lf 5839167561) (lf 1153011674492731412) (lf 5839167561) (lf 5839167561)) (lf 2056435)) (node (node (lf 1225023080250851336) (lf 8264925063722461151272) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1564827) (lf 1130517866685792292) (lf 1564827) (lf 1564827)) (node (lf 17248821471) (lf 936838887815708708) (lf 17248821471) (lf 17248821471)) (lf 3440927)) (node (node (lf 10671546511) (lf 123156845821996) (lf 10671546511) (lf 10671546511)) (node (lf 116561924391044) (lf 1071986464089030764) (lf 116561924391044) (lf 116561924391044)) (node (lf 9150634525732254580904) (lf 8781587036667273412678) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408225)) (node (node (lf 3154468875) (lf 112162400469046) (lf 3154468875) (lf 3154468875)) (node (lf 7449665551) (lf 1098975075497836556) (lf 7449665551) (lf 7449665551)) (lf 68727329169461) (lf 1008898681950502928))) (node (node (node (lf 1138699) (lf 8264916051025648255006) (lf 1138699) (lf 1138699)) (node (lf 99517816152213) (lf 936833944040112140) (lf 99517816152213) (lf 99517816152213)) (node (lf 778315) (lf 1153049057888632852) (lf 778315) (lf 778315)) (lf 141304224751841)) (node (node (lf 117110136283283) (lf 9150503887250951602216) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107765) (lf 114361021718608) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 108863462883384) (lf 1876069) (lf 1876069)) (lf 3408175)) (node (node (lf 88255274414894044227608610) (lf 9298059828740921819182) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1646665) (lf 792711608869699592) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 1153051260938453072) (lf 68726792233005) (lf 68726792233005)) (lf 3457393)) (node (node (lf 97318390292621) (lf 117660629778496) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223437) (lf 7305577264003856629774) (lf 6510223437) (lf 6510223437)) (lf 139104664461493) (lf 954858784151683088))))) (node (node (node (node (node (lf 155655) (lf 864790088797028368) (lf 155655) (lf 155655)) (node (lf 97318390243469) (lf 138551351017536) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 7674521152677973508110) (lf 5436416017) (lf 5436416017)) (lf 9298276040563618382004)) (node (node (lf 11476770955) (lf 7895990176750040891422) (lf 11476770955) (lf 11476770955)) (node (lf 846776247694688404) (lf 140754333827084) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056413) (lf 8707601875600417259542) (lf 2056413) (lf 2056413)) (lf 1157563659344150720)) (node (node (lf 1237015) (lf 8265105207707556298792) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 138004548419692) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 135251742343224) (lf 7852564517) (lf 7852564517)) (lf 3391797)) (node (node (lf 125905692598437) (lf 112161863598126) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528713) (lf 792716006916276232) (lf 4899528713) (lf 4899528713)) (node (lf 139104127590573) (lf 1153051262549065832) (lf 139104127590573) (lf 139104127590573)) (lf 3309941))) (node (node (node (lf 2483200005) (lf 900825483422728208) (lf 2483200005) (lf 2483200005)) (node (lf 1360147563759878158) (lf 8265105231896812109908) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 5704933397) (lf 1107982274886811662) (lf 5704933397) (lf 5704933397)) (lf 1117028513516142806)) (node (node (lf 94567463469188) (lf 7896071241543333707806) (lf 94567463469188) (lf 94567463469188)) (node (lf 1107989974220161174) (lf 96767426330644) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794717) (lf 140747555143702) (lf 794717) (lf 794717)) (lf 3482023)) (node (node (lf 14429905047) (lf 8264952087519248678956) (lf 14429905047) (lf 14429905047)) (node (lf 12819292335) (lf 138005084799032) (lf 12819292335) (lf 12819292335)) (node (lf 7449927751) (lf 1071984266475061352) (lf 7449927751) (lf 7449927751)) (lf 3473729)) (node (node (lf 15503646895) (lf 7896071253637961613364) (lf 15503646895) (lf 15503646895)) (node (lf 1044949476249747592) (lf 8560181037701221892104) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040902830) (lf 3539325))) (node (node (node (lf 4764917767) (lf 1135019264605519888) (lf 4764917767) (lf 4764917767)) (node (lf 106114751783081) (lf 1130493675550572552) (lf 106114751783081) (lf 106114751783081)) (node (lf 135804116164759) (lf 1153035863346249742) (lf 135804116164759) (lf 135804116164759)) (lf 141303956300021)) (node (node (lf 86871016292486) (lf 9298167906335885885470) (lf 86871016292486) (lf 86871016292486)) (node (lf 516139) (lf 1130537656955863062) (lf 516139) (lf 516139)) (node (lf 6510338079) (lf 1153056754604359702) (lf 6510338079) (lf 6510338079)) (lf 3162391)) (node (node (lf 156134677839884) (lf 8265060173910305767468) (lf 156134677839884) (lf 156134677839884)) (node (lf 581699) (lf 1062963871671484496) (lf 581699) (lf 581699)) (node (lf 108807751456828358694338600) (lf 1107999865461932088) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539279)) (node (node (lf 15637749925) (lf 9298167918430513791028) (lf 15637749925) (lf 15637749925)) (node (lf 15906513101) (lf 9076437672385918910476) (lf 15906513101) (lf 15906513101)) (lf 16577880243) (lf 864777994168942608))) (node (node (node (lf 9740205138888510980100) (lf 7527028273677414498334) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339638579237) (lf 1130537656016338952) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510256201) (lf 1044916484390191124) (lf 6510256201) (lf 6510256201)) (lf 114852565098911132447113276)) (node (node (lf 14161207443) (lf 9150395800859894513704) (lf 14161207443) (lf 14161207443)) (node (lf 1400987) (lf 1130534359360454692) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 8781541981979301953572) (lf 843877) (lf 843877)) (lf 3260709)) (node (node (lf 1581215) (lf 98967723868206) (lf 1581215) (lf 1581215)) (node (lf 5839069255) (lf 1108016360619688046) (lf 5839069255) (lf 5839069255)) (node (lf 16040960235) (lf 9003056051943247773766) (lf 16040960235) (lf 16040960235)) (lf 3162467)) (node (node (lf 11745452171) (lf 123157516910646) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 8560226075896518934540) (lf 1712209) (lf 1712209)) (lf 136905641320629) (lf 810742494416699408)))) (node (node (node (node (lf 1138821) (lf 1008905279020367888) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 117661166649416) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027423944) (lf 7305649321597894688782) (lf 14027423944) (lf 14027423944)) (lf 2023543)) (node (node (lf 13624500363) (lf 95668115193886) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675319459988) (lf 96767426281486) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056415) (lf 936845489583292438) (lf 2056415) (lf 2056415)) (lf 3187075)) (node (node (lf 10256632915856606773254) (lf 9298275998224501112872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980091053) (lf 135251742646390) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 1062958375522631750) (lf 15638241445) (lf 15638241445)) (lf 3178809)) (node (node (lf 125906229502117) (lf 116559910174766) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 1153011673687425032) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598572) (lf 1153055660998295662) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309943))) (node (node (node (lf 10000375941) (lf 1116998268757737488) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 136353669906516) (lf 12819243183) (lf 12819243183)) (node (lf 16443482325) (lf 1098956382189060110) (lf 16443482325) (lf 16443482325)) (lf 1117028512710705334)) (node (node (lf 112161729912964) (lf 7822338308443889827870) (lf 112161729912964) (lf 112161729912964)) (node (lf 35737953558569) (lf 1062934734143586324) (lf 35737953558569) (lf 35737953558569)) (node (lf 761933) (lf 8781541974282720559126) (lf 761933) (lf 761933)) (lf 3178761)) (node (node (lf 100615985488007) (lf 8264961094718503436332) (lf 100615985488007) (lf 100615985488007)) (node (lf 1441187619047702584) (lf 1130517868967493702) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 140753327489132) (lf 15638257863) (lf 15638257863)) (lf 3162439)) (node (node (lf 126455515512966) (lf 105565196386356) (lf 126455515512966) (lf 126455515512966)) (node (lf 15772246155) (lf 8707800026287440527368) (lf 15772246155) (lf 15772246155)) (lf 7449944145) (lf 286736))) (node (node (node (lf 13355786375) (lf 14227767312) (lf 13355786375) (lf 13355786375)) (node (lf 105564995961000) (lf 137997836550152) (lf 105564995961000) (lf 105564995961000)) (node (lf 135804116066455) (lf 9076897040647423164430) (lf 135804116066455) (lf 135804116066455)) (lf 1153058410315284712)) (node (node (lf 783713206178758790) (lf 138549069316126) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564861) (lf 96768030367780) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 1044931881579905060) (lf 15101321375) (lf 15101321375)) (lf 3391773)) (node (node (lf 1279072875734794252) (lf 8265096202707324796972) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 15369609417) (lf 1062977065811017832) (lf 15369609417) (lf 15369609417)) (node (lf 136904835899593) (lf 140753058463800) (lf 136904835899593) (lf 136904835899593)) (lf 3293529)) (node (node (lf 97318121808009) (lf 7822284278442500816950) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906611405) (lf 7674584201973245181964) (lf 15906611405) (lf 15906611405)) (lf 66528306159669) (lf 1008893184392282128))) (node (node (node (lf 9740205152083120300036) (lf 92369580261406) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339638464533) (lf 140754333794312) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054145634376) (lf 8560181044298291658772) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 141304224653501)) (node (node (lf 3556941843) (lf 9150404808059149271080) (lf 3556941843) (lf 3556941843)) (node (lf 1548349) (lf 140748495216676) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 8707800041680603316260) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 303139) (lf 100067235512366) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 140754334695542) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 1153055658313941062) (lf 16040943787) (lf 16040943787)) (lf 3178857)) (node (node (lf 59926403915789) (lf 7896125303430559924288) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223433) (lf 1153035863212032012) (lf 6510223433) (lf 6510223433)) (lf 139104933028069) (lf 954857684640038928)))) (node (node (node (node (lf 1204363) (lf 864791188308672528) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 8265096220299510841420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430150867) (lf 9002749776382260445198) (lf 14430150867) (lf 14430150867)) (lf 113038991888536552793096246)) (node (node (lf 5167489035) (lf 9150395795362336374814) (lf 5167489035) (lf 5167489035)) (node (lf 11437260579666835947542) (lf 891797947900542990) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1728667) (lf 1107982275423682582) (lf 1728667) (lf 1728667)) (lf 3260675)) (node (node (lf 10671546515) (lf 6715398563727063498796) (lf 10671546515) (lf 10671546515)) (node (lf 4362592303) (lf 108862053597240) (lf 4362592303) (lf 4362592303)) (node (lf 2007269) (lf 140750777352262) (lf 2007269) (lf 2007269)) (lf 3326265)) (node (node (lf 1026919682362613892) (lf 9298167915131978907694) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13490512009) (lf 1044931879700856840) (lf 13490512009) (lf 13490512009)) (lf 1957999) (lf 3187075))) (node (node (node (lf 1220741) (lf 954873077803057168) (lf 1220741) (lf 1220741)) (node (lf 11745452175) (lf 138552827412566) (lf 11745452175) (lf 11745452175)) (node (lf 1761367) (lf 8560181040999756775438) (lf 1761367) (lf 1761367)) (lf 8121147497)) (node (node (lf 2080514063) (lf 112160789856286) (lf 2080514063) (lf 2080514063)) (node (lf 66524816023605) (lf 96767426347030) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980386013) (lf 8781587010278994346006) (lf 16980386013) (lf 16980386013)) (lf 3326217)) (node (node (lf 1237141) (lf 7896071249239915102252) (lf 1237141) (lf 1237141)) (node (lf 175926223028280) (lf 1071965573368102982) (lf 175926223028280) (lf 175926223028280)) (node (lf 1958119) (lf 1044943972181000248) (lf 1958119) (lf 1958119)) (lf 3342663)) (node (node (lf 31338833158153) (lf 109963242962996) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124504285802504266) (lf 1153035862943596552) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 202317522337872) (lf 1116991671687995444))) (node (node (node (lf 1237127) (lf 1117015860944044048) (lf 1237127) (lf 1237127)) (node (lf 12282405043) (lf 1130517864806744072) (lf 12282405043) (lf 12282405043)) (node (lf 1108003719927611542) (lf 7305649324896429572116) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140754200461544)) (node (node (lf 44531361882121) (lf 9297933724652820332584) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056381) (lf 891802896575283236) (lf 2056381) (lf 2056381)) (node (lf 6510321745) (lf 1107982276363206692) (lf 6510321745) (lf 6510321745)) (lf 3522845)) (node (node (lf 1288081174635470870) (lf 117659287601196) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 15369674957) (lf 1130538761970434152) (lf 15369674957) (lf 15369674957)) (node (lf 1117020816129425608) (lf 140753863868472) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539291)) (node (node (lf 1044931881915941000) (lf 7896107283534492270646) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449747527) (lf 1044931879969292300) (lf 7449747527) (lf 7449747527)) (lf 66528306044981) (lf 810740295393411088))) (node (node (node (lf 13490004101) (lf 7527046288075924013086) (lf 13490004101) (lf 13490004101)) (node (lf 93089501971846011145191444) (lf 96767426265100) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778333) (lf 9002947938064399990804) (lf 778333) (lf 778333)) (lf 9445872513900345000124)) (node (node (lf 10182981059645083369476) (lf 105564391079976) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389140541) (lf 16845766712) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 1153035864822644772) (lf 1990887) (lf 1990887)) (lf 3457325)) (node (node (lf 29140078370853) (lf 105564793733166) (lf 29140078370853) (lf 29140078370853)) (node (lf 126457260597382) (lf 7674476113383164837896) (lf 126457260597382) (lf 126457260597382)) (node (lf 8389501005) (lf 9003056057440805912656) (lf 8389501005) (lf 8389501005)) (lf 3342697)) (node (node (lf 11068532865973856059404) (lf 9150539929242110165056) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510223377) (lf 1153055654421626892) (lf 6510223377) (lf 6510223377)) (lf 136905641205941) (lf 810743593928343568)))) (node (node (node (node (lf 1409359877) (lf 1008906378532012048) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 117661435084876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 936845489046421518) (lf 14430134419) (lf 14430134419)) (lf 136905775440055)) (node (node (lf 5167751181) (lf 100066161770526) (lf 5167751181) (lf 5167751181)) (node (lf 16577388723) (lf 1071941932995690510) (lf 16577388723) (lf 16577388723)) (node (lf 1810525) (lf 1044917583901818902) (lf 1810525) (lf 1810525)) (lf 3326211)) (node (node (lf 12282224791) (lf 9297942734051098345516) (lf 12282224791) (lf 12282224791)) (node (lf 4228243487) (lf 129752774836280) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 1098992670099800144) (lf 7449944167) (lf 7449944167)) (lf 3350935)) (node (node (lf 15503581353) (lf 138550143057966) (lf 15503581353) (lf 15503581353)) (node (lf 15638077641) (lf 936823494652919816) (lf 15638077641) (lf 15638077641)) (lf 909359) (lf 3416479))) (node (node (node (lf 1543577607) (lf 13422362640) (lf 1543577607) (lf 1543577607)) (node (lf 16040452239) (lf 698136016694919176) (lf 16040452239) (lf 16040452239)) (node (lf 7986667543) (lf 1153030365788028942) (lf 7986667543) (lf 7986667543)) (lf 66528306077753)) (node (node (lf 3154370575) (lf 116558836432926) (lf 3154370575) (lf 3154370575)) (node (lf 11511308769138242404392) (lf 1130531059885998102) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1135030266232471756) (lf 9076843001849941131286) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3408145)) (node (node (lf 10067542152) (lf 7527172396562072010796) (lf 10067542152) (lf 10067542152)) (node (lf 12953559217) (lf 140750777180230) (lf 12953559217) (lf 12953559217)) (node (lf 1908841) (lf 1044949469739221048) (lf 1908841) (lf 1908841)) (lf 3490125)) (node (node (lf 1333096278779002888) (lf 116560312827956) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 130306155323595) (lf 6051171644292049518604) (lf 130306155323595) (lf 130306155323595)) (lf 16577896691) (lf 15033172035))) (node (node (node (lf 22541129293831) (lf 16912449552) (lf 22541129293831) (lf 22541129293831)) (node (lf 16308953267) (lf 1130533257969762312) (lf 16308953267) (lf 16308953267)) (node (lf 8120885333) (lf 891809493175287828) (lf 8120885333) (lf 8120885333)) (lf 2056427)) (node (node (lf 1225023080250834952) (lf 9150368779262130241576) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 2056383) (lf 1044925283906158628) (lf 2056383) (lf 2056383)) (node (lf 15101305041) (lf 1044925280483213348) (lf 15101305041) (lf 15101305041)) (lf 3473695)) (node (node (lf 14966579351) (lf 136350985551916) (lf 14966579351) (lf 14966579351)) (node (lf 125358017413252) (lf 1130534364192292972) (lf 125358017413252) (lf 125358017413252)) (node (lf 1117020816129196200) (lf 9002947965552190685254) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3473761)) (node (node (lf 90068884478223274941366282) (lf 8265096208204882935862) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322848423588385046542) (lf 140749300662284) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 112434676557187077582389300) (lf 1116985074618007568))) (node (node (node (lf 1006739467) (lf 9150359766565317345310) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 1062934733606715404) (lf 134702322573477) (lf 134702322573477)) (node (lf 12765696389844770111562) (lf 792723704437309462) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 141304224751809)) (node (node (lf 12147925125) (lf 112161460944936) (lf 12147925125) (lf 12147925125)) (node (lf 499757) (lf 138002669371472) (lf 499757) (lf 499757)) (node (lf 7315726437) (lf 114361021104184) (lf 7315726437) (lf 7315726437)) (lf 3457327)) (node (node (lf 88255274378863047984037892) (lf 109962840309806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 639585917635510280) (lf 5436416071) (lf 5436416071)) (node (lf 139104127639757) (lf 1153052360450097232) (lf 139104127639757) (lf 139104127639757)) (lf 3482023)) (node (node (lf 95119232770189) (lf 9298167925027583557696) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 7674512145478718750734) (lf 53331750395921) (lf 53331750395921)) (lf 139104664330421) (lf 1116988373152940048))))) (node (node (node (node (node (lf 286727) (lf 900818886352863248) (lf 286727) (lf 286727)) (node (lf 130304007577765) (lf 112163608428616) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223377) (lf 1153003977508569102) (lf 6510223377) (lf 6510223377)) (lf 9150688575524852891828)) (node (node (lf 13624254603) (lf 8264925058224903012382) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319574692) (lf 738675560569667598) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810587) (lf 1153011674626949142) (lf 1810587) (lf 1810587)) (lf 141304157438144)) (node (node (lf 30238650327059) (lf 117659019165736) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980123837) (lf 130853696135278) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 17181311032) (lf 15906709733) (lf 15906709733)) (lf 3424565)) (node (node (lf 99517145063557) (lf 8265096203806836424750) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 1153003977105915912) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307497500845) (lf 1153052362060709992) (lf 130307497500845) (lf 130307497500845)) (lf 3162487))) (node (node (node (lf 9463472261) (lf 918839882200645648) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 117661971955796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852433429) (lf 140749300678670) (lf 7852433429) (lf 7852433429)) (lf 1117028513516142774)) (node (node (lf 112159649513604) (lf 9298023791147809767454) (lf 112159649513604) (lf 112159649513604)) (node (lf 35737953558581) (lf 137998641856532) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 7674737329858134196246) (lf 8389369941) (lf 8389369941)) (lf 3514795)) (node (node (lf 100615985488019) (lf 9297969755648862617644) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 138005219033144) (lf 12819292319) (lf 12819292319)) (node (lf 7986798663) (lf 1108013063494090856) (lf 7986798663) (lf 7986798663)) (lf 3506497)) (node (node (lf 15503581319) (lf 8265006135112823734324) (lf 15503581319) (lf 15503581319)) (node (lf 630859) (lf 8707754990291166740488) (lf 630859) (lf 630859)) (lf 131407344877742) (lf 3383707))) (node (node (node (lf 9597689991) (lf 13690830864) (lf 9597689991) (lf 9597689991)) (node (lf 106114751766697) (lf 96767426232328) (lf 106114751766697) (lf 106114751766697)) (node (lf 135804653068487) (lf 1153049057485979662) (lf 135804653068487) (lf 135804653068487)) (lf 136905775554793)) (node (node (lf 95667109314694) (lf 123155906297886) (lf 95667109314694) (lf 95667109314694)) (node (lf 1007679) (lf 1130538756467507222) (lf 1007679) (lf 1007679)) (node (lf 6376054815) (lf 96768029556772) (lf 6376054815) (lf 6376054815)) (lf 3277079)) (node (node (lf 156136825323532) (lf 9150503889449974857772) (lf 156136825323532) (lf 156136825323532)) (node (lf 614467) (lf 1130533262801600592) (lf 614467) (lf 614467)) (node (lf 136904835915977) (lf 140751447654456) (lf 136904835915977) (lf 136904835915977)) (lf 3178841)) (node (node (lf 11879653513) (lf 123157382692916) (lf 11879653513) (lf 11879653513)) (node (lf 14027432077) (lf 1152999579327774732) (lf 14027432077) (lf 14027432077)) (lf 16309182643) (lf 900806791724777488))) (node (node (node (lf 79791760605864921497911300) (lf 7822176178857304195102) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638579221) (lf 1107970729612066824) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120967253) (lf 1098959680723943444) (lf 8120967253) (lf 8120967253)) (lf 141304224719085)) (node (node (lf 14161436819) (lf 98967321215016) (lf 14161436819) (lf 14161436819)) (node (lf 2056363) (lf 1130537657895387172) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 9002902910864219226148) (lf 942181) (lf 942181)) (lf 3309861)) (node (node (lf 1843359) (lf 8264961095818015064110) (lf 1843359) (lf 1843359)) (node (lf 6912811079) (lf 140754334629998) (lf 6912811079) (lf 6912811079)) (node (lf 15906726091) (lf 9076843028238220197958) (lf 15906726091) (lf 15906726091)) (lf 3228003)) (node (node (lf 15772016811) (lf 136351656640566) (lf 15772016811) (lf 15772016811)) (node (lf 6510223437) (lf 8707800028486463782924) (lf 6510223437) (lf 6510223437)) (lf 139104664576213) (lf 864785690750451728)))) (node (node (node (node (lf 1204357) (lf 1116991671687872528) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 123158724870216) (lf 130304812884133) (lf 130304812884133)) (node (lf 15034097868) (lf 7674584203072756809742) (lf 15034097868) (lf 15034097868)) (lf 66528440377399)) (node (node (lf 7453250302387237781643) (lf 7527082316872943042590) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 138000521609230) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 1044931880640380950) (lf 1826971) (lf 1826971)) (lf 3195139)) (node (node (lf 10256777031044682629126) (lf 136350717116456) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1135012671898681516) (lf 138005219508342) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16443613413) (lf 1071965574777389126) (lf 16443613413) (lf 16443613413)) (lf 3211577)) (node (node (lf 810742502202318980) (lf 8265105211006091182126) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7047028745) (lf 96766150508552) (lf 7047028745) (lf 7047028745)) (lf 1067481769849749676) (lf 3342711))) (node (node (node (lf 11074117765) (lf 1135012667535654928) (lf 11074117765) (lf 11074117765)) (node (lf 11879702671) (lf 138552693194836) (lf 11879702671) (lf 11879702671)) (node (lf 14832803989) (lf 1107963581578018830) (lf 14832803989) (lf 14832803989)) (lf 1112522164304265398)) (node (node (lf 1171471) (lf 7896125284738862252062) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 1130537656821645332) (lf 66524816023607) (lf 66524816023607)) (node (lf 1024093) (lf 9076689879462610255894) (lf 1024093) (lf 1024093)) (lf 3211529)) (node (node (lf 118209782210711) (lf 9150404810258172526636) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702584) (lf 1130531063107223622) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908967) (lf 140753461706862) (lf 1908967) (lf 1908967)) (lf 3211591)) (node (node (lf 126456052383878) (lf 7896107282434980642868) (lf 126456052383878) (lf 126456052383878)) (node (lf 128656552321162) (lf 8781587002582412951560) (lf 128656552321162) (lf 128656552321162)) (lf 7315726417) (lf 548880))) (node (node (node (lf 10134610055) (lf 1008923970718318608) (lf 10134610055) (lf 10134610055)) (node (lf 105564995944616) (lf 891797947497889800) (lf 105564995944616) (lf 105564995944616)) (node (lf 1108007568553951430) (lf 6051207677487115059220) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140754200477940)) (node (node (lf 9346855575561) (lf 7822194198753371848744) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548467) (lf 138000521789476) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 1062946280089419812) (lf 14967038111) (lf 14967038111)) (lf 3440925)) (node (node (lf 1302559) (lf 9150539918246993887276) (lf 1302559) (lf 1302559)) (node (lf 13758963845) (lf 1130533264412213352) (lf 13758963845) (lf 13758963845)) (node (lf 136904835899561) (lf 1071986461069115448) (lf 136904835899561) (lf 136904835899561)) (lf 3342681)) (node (node (lf 128104984289445) (lf 8265006136212335362102) (lf 128104984289445) (lf 128104984289445)) (node (lf 14832738445) (lf 1153011673955860492) (lf 14832738445) (lf 14832738445)) (lf 68727329415221) (lf 1116979577059786768))) (node (node (node (lf 11342520455) (lf 6420241643651337650206) (lf 11342520455) (lf 11342520455)) (node (lf 64325255864357) (lf 698136016963354636) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549304248285167688) (lf 9002902902068126203924) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 141304224522429)) (node (node (lf 5704425491) (lf 100066832859176) (lf 5704425491) (lf 5704425491)) (node (lf 4362575925) (lf 140754334023716) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 8781587017975575740452) (lf 1925349) (lf 1925349)) (lf 3244331)) (node (node (lf 352291) (lf 7527136368864564609070) (lf 352291) (lf 352291)) (node (lf 127008023044231) (lf 792710509358055432) (lf 127008023044231) (lf 127008023044231)) (node (lf 9224444023324234301610) (lf 1153056757825585222) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625)) (node (node (lf 11068316684945203691532) (lf 112163071557696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 663625) (lf 1153049057351761932) (lf 663625) (lf 663625)) (lf 139104933028053) (lf 1116987273641295888)))) (node (node (node (node (lf 80273610948740) (lf 900819985864507408) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707709976289488486564) (lf 116561923440716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16309199059) (lf 9076536752677232869390) (lf 16309199059) (lf 16309199059)) (lf 136905775538391)) (node (node (lf 1140957189) (lf 9297969747952281223198) (lf 1140957189) (lf 1140957189)) (node (lf 11437512784544570728498) (lf 1130512367651176462) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 2056395) (lf 140749300744214) (lf 2056395) (lf 2056395)) (lf 3285391)) (node (node (lf 12282159251) (lf 7822203208151649861676) (lf 12282159251) (lf 12282159251)) (node (lf 4362592287) (lf 138001997414456) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 1044949474571255888) (lf 16443547813) (lf 16443547813)) (lf 3359035)) (node (node (lf 1026919682631049348) (lf 123156980039726) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107132035271) (lf 1062946278210371592) (lf 128107132035271) (lf 128107132035271)) (lf 909419) (lf 3219847))) (node (node (node (lf 1351813) (lf 963880277192015888) (lf 1351813) (lf 1351813)) (node (lf 16040452267) (lf 136354475212896) (lf 16040452267) (lf 16040452267)) (node (lf 6376054807) (lf 8707754993589701623822) (lf 6376054807) (lf 6376054807)) (lf 66528440295481)) (node (node (lf 3154255887) (lf 7896161313535881281566) (lf 3154255887) (lf 3154255887)) (node (lf 66524279119913) (lf 138000521674774) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832804045) (lf 9076734915458884042774) (lf 14832804045) (lf 14832804045)) (lf 3178765)) (node (node (lf 10134659209) (lf 8265006130714777223212) (lf 10134659209) (lf 10134659209)) (node (lf 175926223011896) (lf 1130534361642156102) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577781959) (lf 1098987168514752568) (lf 16577781959) (lf 16577781959)) (lf 3375437)) (node (node (lf 57728185999397) (lf 8265060178308352278580) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249052440094493458444) (lf 1153049057083326472) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 202317388120144) (lf 12885450816))) (node (node (node (lf 13355901063) (lf 15033171984) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 1044920334828765192) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553853078) (lf 7674584206371291693076) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1024123)) (node (node (lf 1224988445433233416) (lf 94569274638376) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564851) (lf 1130512369127571492) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 140749300858916) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359007)) (node (node (lf 1288081174635470862) (lf 9150593961442522431532) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 14295867525) (lf 140753058881640) (lf 14295867525) (lf 14295867525)) (node (lf 1117020816129425576) (lf 8560226107782356140102) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3318163)) (node (node (lf 1400875) (lf 9150485880549023481910) (lf 1400875) (lf 1400875)) (node (lf 5436399631) (lf 1062946278478807052) (lf 5436399631) (lf 5436399631)) (lf 66528305913909) (lf 819747494782369808))) (node (node (node (lf 13490266249) (lf 7822194193255813709854) (lf 13490266249) (lf 13490266249)) (node (lf 93091568025198314593337380) (lf 138000521592844) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 761931) (lf 1153035863748902932) (lf 761931) (lf 761931)) (lf 9445872513899808129212)) (node (node (lf 12147925139) (lf 9150485872852442087464) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 108863463579718) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 9003056033251550101540) (lf 1990891) (lf 1990891)) (lf 3506477)) (node (node (lf 29140078338053) (lf 7896107279136445759534) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035945575462789254) (lf 9076428662987640897544) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8389500973) (lf 9076843033735778336848) (lf 8389500973) (lf 8389500973)) (lf 3285391)) (node (node (lf 11068532865973856010252) (lf 9298113881832055013440) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 663569) (lf 6051198666989325418510) (lf 663569) (lf 663569)) (lf 136905641074869) (lf 819750793317302288)))) (node (node (node (node (lf 2483101701) (lf 1116992771199516688) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 123158993305676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16309182611) (lf 1044931880103510030) (lf 16309182611) (lf 16309182611)) (lf 136905775308983)) (node (node (lf 81000834017446539126980612) (lf 7379562407478526738462) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819292311) (lf 1130534357884059662) (lf 12819292311) (lf 12819292311)) (node (lf 6510321749) (lf 1062931982679736342) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 14429708439) (lf 95669054717996) (lf 14429708439) (lf 14429708439)) (node (lf 12953575607) (lf 138004547862584) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 1107999869354557520) (lf 7986815079) (lf 7986815079)) (lf 3375425)) (node (node (lf 12282306695) (lf 8264961099116549947444) (lf 12282306695) (lf 12282306695)) (node (lf 14027399305) (lf 1107960283043135496) (lf 14027399305) (lf 14027399305)) (lf 16040935654) (lf 3441021))) (node (node (node (lf 4764803079) (lf 954875276826345488) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715651726) (lf 1130484879457419272) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426780905495) (lf 8560226076996030562318) (lf 65426780905495) (lf 65426780905495)) (lf 8121131065)) (node (node (lf 96217938911371) (lf 9150548917749667250206) (lf 96217938911371) (lf 96217938911371)) (node (lf 11511308769138242388008) (lf 1062934734277804054) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1826911) (lf 1153049058022850582) (lf 1826911) (lf 1826911)) (lf 3457297)) (node (node (lf 1302683) (lf 7822320301741961707564) (lf 1302683) (lf 1302683)) (node (lf 17248559293) (lf 140754334302278) (lf 17248559293) (lf 17248559293)) (node (lf 8121032777) (lf 1062963868517138488) (lf 8121032777) (lf 8121032777)) (lf 3539277)) (node (node (lf 10920940896786378424328) (lf 8265105214304626065460) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15906480331) (lf 792711609138135052) (lf 15906480331) (lf 15906480331)) (lf 16443662547) (lf 774706000279355408))) (node (node (node (lf 40133315338247) (lf 6420223629252828135454) (lf 40133315338247) (lf 40133315338247)) (node (lf 16308920467) (lf 1071941932593037320) (lf 16308920467) (lf 16308920467)) (node (lf 6510272585) (lf 936845489449074708) (lf 6510272585) (lf 6510272585)) (lf 2072701)) (node (node (lf 1543675923) (lf 95668786282536) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 1130531060825522212) (lf 1466539) (lf 1466539)) (node (lf 17248821469) (lf 140748494667812) (lf 17248821469) (lf 17248821469)) (lf 3490079)) (node (node (lf 12819095695) (lf 138550008840236) (lf 12819095695) (lf 12819095695)) (node (lf 125358554284164) (lf 1099008061853302892) (lf 125358554284164) (lf 125358554284164)) (node (lf 1117020815994978472) (lf 9076734941847163109446) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3490145)) (node (node (lf 11745468587) (lf 116560447045686) (lf 11745468587) (lf 11745468587)) (node (lf 12322920481182422974478) (lf 936825693676175372) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 112434528969722038816768052) (lf 1134999473395925008))) (node (node (node (lf 2885787659) (lf 9297933719155262193694) (lf 2885787659) (lf 2885787659)) (node (lf 103915996881045) (lf 1071941932861472780) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827037) (lf 7305649325995941199894) (lf 1827037) (lf 1827037)) (lf 141304224555201)) (node (node (lf 14295408773) (lf 8265096200508301541416) (lf 14295408773) (lf 14295408773)) (node (lf 8389107757) (lf 127555161251944) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 127555160834104) (lf 7852597349) (lf 7852597349)) (lf 3506479)) (node (node (lf 88255274414891845003001860) (lf 8265060175009817395246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 7674485120582419595272) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127639725) (lf 9076897076931306881104) (lf 139104127639725) (lf 139104127639725)) (lf 3506545)) (node (node (lf 130303739125925) (lf 123158187999296) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448785) (lf 6051207674188580175886) (lf 5436448785) (lf 5436448785)) (lf 134705544077493) (lf 1135002771930857488))))))
set_option maxRecDepth 524288 in
private def p29559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146422588ed035e064c0ca85391b6a09f4328444b8a32343c685851d19f62be457b8435033a393472484d90896344c723870d0e221a3434b87870ee2139e30a84e70a89393620d841509f239341b04e63802a0312730c25d05d5397e25b83d29cbb17dc3284e418d56054a71fc2f5066519a6334853b1cb935de101819297fb2ff469e86351a892ff632086391aed1c3e719870e8cd319a471b853b01aa017402f803b007238140d7822f046207240e08c2b188230fc60781351c762ff2334c53b1cba19a2710c30b061a065a334ce3701aa00ec60e853b0f0a017402f805b007238140d7823d046a08e472081d502b60de471384350892113422186688d371a5c3a5846e8cd32bf457d849b1a42137c67e8d170c8238fc167869b0d121a1c33486508d3700dc28c832b02d20d0c15e8e210e260d8434d84230e9a11ba71fcd171a362bec57e82eb1c7e16a468c4e5d8072393a72dc53b1c9f04941bc4e47857a32be195816a99571ddc3884785851e035402e805f007a00fc01d8039000e00043c28e47194e300c645822f036206a427684f30a3614e429781c1195e32a463f8c990a0218dc2a2876f0d221b8c0be81eb03da393c6554e47851e00f401d80391c6e32347118e048f0b0a3c06a805d00be00fc01d80390f0a391c6198d09045e06c40d485350a5e070409a8d5b1aae33846998e3b18d5396601b80169c8b0e742858e4506be395e20a849a9cab09f414082ea9c8f1e14147805d00be00fc01d8039000e000472381b1035213b4279851b0a7214bc7188c1b187630d40e08c0d1852140431b85450ede1a44371817d03d607b461b8e4f878a163a723c785007e00ec7238c1b007600fc1188e4f1871394e02e805f007e00ec01b8035181a38ec5fd4e4f851e017402f803f007600e409a8bfb185239440d784ed09e614bc61a85a9186e0f142c782071c9d394602e805f007e00ec0e481c1186a393e6068e3b84da38ea723c22f047a08d47234e4d878a15ba71dc0070002147432085011c75391e01f878519f604d462e8d0f15f2056c147805f012200e40628e27001a00540998e47073a142c2978e4506ba0d7c0d783c5082a10cc0e28d0d0ade332410c84f904da07b42f589229c8f00fc57c8af71a16391c72484d90b523434725c3c5081d392626e849a9c8f10542d48d0d0a220f141b044dd89ba0f0c2074785851e00e43c28e049c8b13741e1840a9c870e4c7164e3d8a220f341b04785851e00e429d81af01aa017402f803b00b6001c00081351c6e1e1460e8bfd185608c40e481c1188230fc60786410a3a38f23c2c0390a7608bc62f87851a2e39061c983749bdb00140008dec8d831e5c3604785845e08f468d8cfd02b60a3c01c853b035e14f40ea8519006e1e1271fc0370a320f341078361032e12c454fc30302d51e163208afb15fa00e41bc8e27086a112422684431a3e126c2d48d19079a0d84211842d08de34743a6827109fe16ec2ef869b0f092a7654f8a9d093538f6280826d1c7715140bf8e330edd38e628c803706b938de01c853b07220dd271ac05b027937b607a8ded08dd38ce3cb86e29c63056c0644e2f872e38b629683748dd30384175469f8d3e1ba2047c143011d08ae116822b05d538ae3bb874a9c5317041304e2781160312712c2711375388e1178c049c430bac24d84bb096e1a043288e1f84fa145c2e086089c3b060c00b4e1b8a66167a708c01502651b5e70886d69c330f7435286dc8d571aac36b4e178aca167a70ac53b06e9384e29c81ae9c231e9c3ac4e0f81f203fc00b4741898612941ee86ab0e81383629b83789c1737d426b4e098b8e039c1304e078a760de2702c53b0361380e0b288689c031e9c3a046c38eee1b0a6ffc5bd0c0137b66f686c09bfb12d46fdc30b1bf3196433b4df78a7606ba3a1cdc90eb51a9635287428de71e7437946ab8d561d6426b4df58f361d6a6f9c245068537c61828dd69bdf15c42db4ded8f2e1d22366c7070f261b3a350c75b0d421b340a44deb8aa6194a6f4c13f028603126f3c5d305f619823cfc7070f261e7a6f2c52b0aa9378e0ef8587030a085a2afc4ed0c4d15762ae84ed0abd378627a84f70b3d377e27684ef0b3d377635387a29bb702442b88dd69bb314c4313477b8d4a1dea6ddc2fd1b75373e17c8dce9baf077c10d4dd58756126a6e9c659061a162433c47298cae1ca26e8c04700f200340624dcf8cae12bc2e986609b570c4c6d54dcd8d4a1afc06c4dcb8e4237263ce86cc9b8f36c419746ed8d1a1bb40ee4dc583020c2410a4dc38e421c163ce87049b83028c0c5821c8ef31de42db4dbf81d6172c2194dbd8aee07d26ddc4af0aee198a6dcc2551b6936de05a84c91b4936d60ef830905d536ce25781489b631e6c3904daf843636b60c0824c9b57094c14c4729895e19822d2c51506bd168e2d184f30b490326064801101951aa635487288e031aa438047658d1a1d9427546fd8efa1bf237cc7a70df136a620a84328b6716cc33187798ef21e6e3ce879a9b4f011c0624da5862e0ccc6d1c1571b431c7c6cfc7a70dad1b7e3b086de9b3b0c2410b4d9b862a1b4e179833301321c9c0a586a78d4e1b4a6ccc0990296365e06c8d958d9a1e7435e4d939b26251c04d87ee9b27026404e88429b230fcc19bc4c309ad0cd619b82c10669363e25282f30291) (ReplayFast.packedGroup 6 0x155a76dc3d106b93b661e783c109353b0e2858ec29daf110424d4ed5805a029a769c03f1d693b4633386829d9f0a7415082ea9d8b149c7624ecd8eae1e32765c5070366155a764c1af0c3e0de2762c03f068a10ec76283689d8f020c06341fb805a02140fd80a49d8b1cb439887950eee1ab4363806500060442711c4231c4501b62b2858e80d701ac000806c9d870e4c2aa4ea19d42162a760c5bd0cce1802711c4271c46315a75fcdc90db13af60f382ea8c2733d43258cf10b76184a75dceb3045e3ae667783db181d3ade29781c90aad3ad61a2852708720da2759c2310e193ac601a813c9d5f192467a4eab9d56012c5c54eab9d563ab60dd8cda9d570e3c02c8eab19c214841a2803900d21ad438e873506d2015421d8c809d57338400e8c570a420d1401c8cdb0c8239fc3b687950e5a0da421d813519013aa610481fb05d5169e29885a71bb113f6005801109fa33b4054c20b07a202a2753c4fd0a89169e27b85a69d4b0f6c6774ea38b1a3a8627b86009d3f07246654457872a38ea22ac4550912115a70ac0591c293a7620a84529d3716f428a84f89d233a3c74881109d3300f4088800300d13a5e0168e669d2b007c00d8bcc9d270d141b4810f1d233a0c3984e8f8a4e10fc1b44e8d9cfe00fc3b980691d171d5c3594e898a6e3a1e02683769a0b05b46824e858c0209642c94e838eee1b1a146c05306e90a2e14682cf051537de02c8df69d03047c267845297b30e74493c50b0aa9217e42f89ab05fe248242fc2f505de0bc4493418f805e063a305c0b5016e217a302cbd517a616b45ec45938c1613c430245918b2613bc2c846f58efa1bd24fbc5d30bae27da73fc5210a8939f63228cf49cf714640cb4e798856126a73bc083014935062de85150c0534f673b8d411a7931061fb8c409a7b39dc69e4d418c7e35d269fcd3d1a8216a469f4c41816e1674620417d82da008c0f6817c9cef190431d8d429ceb16f46ec4e738106030a316c48d05d518a631484f50c59346e68c8d1b0b52345a738c53903612a5e1908a969cdf031c0f08083043939b625884b306c11c2e3c9870a9cd7085c10f81e1014d39a6313862505461142733c083014d39960a180a69cc7105c2e4469781060312065c0cb0d2d394e0f080169ca31b943c1c7770f05393612a82ea9c9314d427c4e4785a6126a65ac0471969391672288110ba2202a722c5d30bae212a371c6e30f2e1aba71fc72d0f2a1ab21c6c0131cc50dfe1c6837f14a12abe592826d155d16ce32b85b29c7700ac1af4e3789f2196c2e1849a9c4700d41af47918a52155a351c6a30f2135de3ca872c9a4f14a42aa4d118cb616fc24d4d0584da1404012817e996b077c04480c2995b17f433a43b7874e12841db40ad823e133c0b140ab815600340564c7f863a02f40ab4c5d862a38fa2f3c5f90bce13e261dc2ff0af6198a61cc2f50946130461bc4d718070ccc5fdc75f0ec21c9a54bc1df048608fa54ac659097217bc33c4677897619da476c03506b51e1600a8013099e0312348c6af0d1f0024348868e8e23015c2268e0c8d2f33fc31c8d268197190431a8d0480bf142c1ac405d8a1a07142ac4007807a00fc01d80cb0d2e300c645822f000e168c6564007819600f434b803f0072322c01d8c03045e1c3465480070c823262003c0cb007a1a5c01f8039191600ec601822f0e1a32a428e800719620d041264007819600f434b803f0072322c01d8c03045e1c34654878500ba017c0038001038231fc3888c988d2f032c3c280d500ba017c01e803b007238dc6468e230a761c340d68cb30382320464d86410d2e168c65a4697996614742808c9b000e000434b4787847a168a334c2a508a6095420a8102845b00cc28b82830329032e06a803f007600e4334822d186634240ad80ca885b10a4216849a889713440b5422d8cd200fc01d80390896306c1168c39046214d438681b1035a30d41518c291876147c31b878691d314bc0d7422d845a19a401f803b089623a41518c290c7230ea474c22d0cd200fc01d844b183600fc01d8039026a2fec61486391ca2384c61d422d8cd200fc01d844b183600e4116870d186a14743c381ad035213b414f829b185200fc01d8a97152a017402f813517f623b471d82eb181a394c0fc81928f0f00fc01d803918361c3461a878500ba017c00380010382303461487118a021a5e2a2876f0ee21a4434b86e30e2205f415e81eb0656092a116c03f0cd200ec2258a97152a306c11688e905360664614822b067a00fc01d8a97152a017402f813517f623b461a824f1b72080c606826d0f0d23b602e805f007e00ec71d8c0d1ca614646bb48e98cd200fc01d844b18361e1402e805f007e00ec01c813517f630a472888e911da06bc1ce8539186a194c2708e4b0b5230da225c03902b6032c225470d8a5e07240d6444b807e19a4225870c91c3108c1af470d95f22bdc01c815b0d1a38c40628239002a04cc14d82eb0e1a05ac2708d148f0f0e74470470d867e3452225c03902b6032c22586310cd200fc67d86410c7e342c688852f0a120e742aa444b8072056c22580cb845e032a346c089046a030a225c6690f0a017402f8135024a38c411c8235047a00fc57c8af702b600e40628e27001a112c1ce8e4509b21042225c03f1a1e33ec62e8af915ee00e46858e3b1992)) (q (ReplayFast.packedGroup 6 0x19542de865299df14441ae4ced9bbe349a60ac35f0a2a3052670c3d707aa304a656c231187714d40d647a78d8600223cec38906fa338a3cbc52d06ed1e5629c8e688f270e1c746478f85fa36623c5c2ff1b791e2602888e08efb0e0c76247778a523a7a3b5c3451d1d1da632b8c3a8ecf196465643b787ce0eda332c6570cc905ee0b6817a82ff05b40bf4761854e36aa1b4c34506d11d7e1208de28eaf195c6dd47558cae379a330c6570cc1198e32b86628e5719143c746e18e561b8236ac72b0da91cf63b0875e8e3b1d8439e469d8e3a1a7238ac71d0e291ad638e86b48d331d5c34c474d8eae1d3239dc77d0e751bae3be86ea8d7f1df435f47078f261c1a377c79d0ddd1a563ce86948e731e7439c47098f4e1c223a9c7770f1507763c481dc8d731e5c35c468b8f2a1a2a275c76b09d51d463b484ea8e371d9c275447d8eaa11f238cc75308f91bbe3a8847c85971c6c16546958e320b2a0eec6ef03b9002634a80088d271a4c004468b8d16002234cc69900111a7634e800899b7199c2878ea299970e1476945038cb6398a0bec50302f902b609f80ac8cef196433b4c7f899231fa640c1b71a090176297805c8d1b014434640e9828203a22e4c65b0b9115be32e856e8ceb196433a46738cb219ca338c6590ce1058e09f81628cf3196433c472986021ca227ec05509f9315e29b8e22981f014476f4bcd80b238125c5c4bb1ba52b6e1e3835c89cf1054227411389ce04e40894ad9822a005a470c1c700f11e0634485ef0d0d044e6408113008a33842738041181e14ec665821f8096071c11781ac84330864168821e8e970e541ba411389ce044c026853b06ea044c1ca84e68e6701341ba472d809a14cc1ba46c98aca162a363c5111db51b161268db5049d1ace1928db88227139c09d81128cdf0eac1e9451d801a031a274c5310c49044e670811319b619041c18c570a420d14273804b0a3a320406f843b09d20da4679872d0e6214e43ca87770e8e1b1c2378ee30846109c1478cf1035e1454015807706bd147609c84e689fb0a8c70944e9868a1e02273c11317163ab427341119de60442273cb8b02260e3c27e843519962e2c0898cdb0c821ccc2748039007a00ec6408c0f0a7611341178cf303620a3c09784e70e3a1ad403580071ce62f32274c4e9026a336c399805909fa044c66d86410e662e2c64086c919e614dc220844709d2332c56d8ad90d66238428e8cef046206c430f85a10ada15ac767849b19ea0cf433786828d671ccc0898b8b19021b2467985370c8213f421a8ccb0eda1dc43b987950eee1d5c362874b0d6611c40348e9909a2000c1478df70362043c1228775829e05aa274ccdb0e662e2c089864109fa10d46658c571d861ad438e874f0eea13a42388cf109a204f4226805719e6147c2738ea7051e33b46fb853b0362091467a86670d0d1cce5c581130c8213f421a853d19c20e941a28521007e0da4399872d0eae1e543b986ad0a8a3a9c03484fb19da3b6c74a4eeb9b960cb275cc3451dd53aae688849b1cfb039421046c9887a1b2273cc015020513f675784fc81c7038c24d4977885e39e2470c0350226151475384fb09fe33b467885bd08623a6c1b0857d1cfa180227ecb8b19b6044c29e8ce1074a13f464088e112ee33ca470c03f022614843208eb508721ccc39687570f2a1dcc35687470a8a01a423784fb003223824bbcce119963aac75c44fd99c2044c29e83a5199610ec27e8eab12ed1b2631b82930d92139e28f84e69d27015c1bc44fd8442044c2908345171600fc1b4872d0f2a1ab4035806900063a5474984fd029e02cc7764edd86160baa76bc2311d713b0606780669d7301541518e709d5708bc1188eb889fb332c08984fd1d551e3e2878ec089cf1dd43c784e68d931c7435a86c91d313b1627f863b1cfd3b0e00e80689d77014c1bc4eaf80b2381a752c4471dad388e02b844d06ed33ae25b8432822733ac711852d02260dec02c83749d2310bc09e4e2399c2388c7488b8b008e303c6758eaf0a523a92757ce911716044c1bd8ceb1996142c74fc1d30ab13a4667083850225388e670811306f633ac1c28b8b0056332c4eac1d300f11e360e585588e2f1e9c38b82ca82273aec02c81128c2714b476141139d76044c67544e9884e11ba0fdc5bd0c49044e02580551716336c670800b0026004456d8ad91902044c74f84e9027a10ec285805109ca303c31880cf19962f340fd80a5014e0824105834b0782040c4ea8cf31da60a4c39987570f1a184a4eac52f0c8e3b3c14381ab0b8a08c42b784f88f0310fc1498e9089d3338474f8c811716336c2748cf31d5e13962978edc82272e2c66d8ce11d3e13946708c81087600e40288c0f0aba3abc67984551da60a4c39889d50eee068c36389770166044a272cc81007214bc285855b0c621394678864719e613a61498ec489cb10ec1a28e2308de1d243a587470f2e1ddc3ca87810e621ac4362836900d6019427284e90006177c15481109def00ac03c4ef58a5a0e6c1ba4ef38d921c743a74ef18c3e1152777c4910916113a776ce73181d3bae21d83689dd313c43124ee78f2a1b1275dcebb19d5384670880c29db700c476d4ecd8e663b3430a4ee58a5e155a75dcebb1c863382771c0df02213b860ad80c49dbf08bc3864ebb99963aec3864edd8a16) (ReplayFast.packedGroup 6 0x2bdc1ea806d160d2c460158a47006a00dc5668487092a2c441e28bd900be16442f784329623006457d80d5071601ac3578e3316223c6c5858f1715e13cce7e88b0314ea00ac5238f3306f60e141c78fda9e6700ac5238037159a00647ee8f3302f93f760da8af09fb72bfc7168af69fb300f40314fd786f601aa7eac52f03593f4e18b83309fa305040a180168ecf12e418587668d3710e434d8eb49f9f14ec02c8f289f9b066c0ce83789f9702740a54fc9820204f27e3c46508ce20e27e2c4cf0c3e04bc229429586260a54198870b8e161c8a7e1c65d0ad6126a7e0c2831f513efe0f2823e9f7b17a42fd84f89f7713044fd4fb989ea13b43034fb7894a3eba7dac3f509863ece2528faf1f631d0c26b41f78922122c22941f383ee0b0c0f94faf85fa02640a54fad898a22a27d5c567075d3a1674282849f53145c0cb4fa78df2088a7d2c17303dd3e8e29c81aa9f4310740744f9f860e37e27cec48108a53e6e02881a88e0f1c1c13b4f998a26064a380c2270e020f827b0c0eb1ec13e5e25586628dff170c21046df8dbe089a0c8c51303211b7e36f86fe9f2b1be41134f9383b207d23b4c4ab0ed10a662ed829887730e9c1dc4f918cf63e3e2f886749f1b172c3944f8b85f6176c3304f898a5e15527c3c25505113dee2f78f7a9f0b122c1e94f838a8233fa7c0c51106bd0cbe1978f7f9b62198a7bec49107a53dee186867b0f3f12d433a46db820210ca14cc2fb0f3e19820acc31b098e042c308815905321c2c36d4f798a2a0d727bbc41901d13dd610a8f738a2606527b8c5410b6d3dbe18084af1edb15c43314f6b83023d9c7b4c667042d3d9e0c082869ecb1dec2da4f63882a11427b0c5cb05113d7e1d383e09ebb014400b4a898a622a227adc53706e13d662b8821a8f3f1e7c13c4f5785be085a7aac2d9042d0536048814c9ea7129c2e886609ea311ec1dc4f4f864208fa380c7010e891cee39d86d09e9b14dc3994f4b8a2e06427a4c21503c6162a7a3c03519dd3d1627b858a9e871a941ee4f418a1a064279fc05706e53cf635f86dc9e77143479cc029032534161cd8d049e6f3c5c137870e9e6314247984edd8c0e180412a8edc9e6b03841304c1180a23042708c15b009e3842799c6e71d16001e003806885971bf41654f318a52192c2ab4e55801a022472a8194981b01446064f2f805e064a790c5191e413cb6371817e9e5707140ca4f298a3200dc7694f2788920de2792c519006e0d82791c4f709de181a760c01b00763b02003c00700d53c8601b835e9e3f1ab46bb8e948d871b0c0bf4e0780a6381a56dc39115b53b860278ee09e3b142c1ce8ada9b5700d46d54adb80622b6a76dc1c51db53c162858f049c8701647214f1784de3c5a78dc5090c96155278cc0571c593c262968f089e2f14140bf4f158a1614bc789c39d0ab13c4608082889e1f0ea42b74f0d84aa0a92387c70f05751b0e36180f49e17056c02786969e130e5c1464f0780aa3b6a782c39306b93c0e29d81ac9c7f38fc0324f018d161adc04f4eff8a2e065277ec255064a0a9277dc47f08a53be61848dd69deb04046d44ef3823203a2776c50d03253b7e21d837d06d13b6e297850d1da706bc0d681950d66064a762c51903293ae6015839f00f13ab628c81929d4708140c94e99809a3bd2670ce9508761a6e34d8730987701341cd80788d871b0c3724c1780560e8403c4c1390a2215422c8848982308f429a81b0981b08f461d4c0b864e0a925ffc41f0b8a03a2040c04b19c202047038c0c97ef0d040b5408199c202041bd80771822304c292813917fe011421d8e950e623a0c025813b17ee302c771828f052606bc29c8c16982301dc025837b0a6a06bc147813b02722fdc5ff804508763b8c74187311d2a14841d08c109d2b011475c4e8f8bc213e2746c31f068539a637a82ca9cc710ec711c13918f9384e2d68cd099cb09541424ce199c23392702c539035933966728dbb1991379e0f384f89bc7143c32a4ce58096044c0e38cad1c0e33926e9c43106c136f6279858a9b77012c7034db98a52141c2ab4ce187ae044a60ac5090a56191c2ab4bbd9c561cc23ceceb508721e72544cde10c5d1ee625a86708f3b1cc471584708eef14cc1bc44e98b7a1914274454581f603a227fc4ff0c7a1512397c43d19a91b8601584258a160d72040c081004e11f44eb879d0272044c2128bff18223034290843b008a0da43988e2b0dc2101c41b46e188e2190460544258096275c0408027022601e40e3842489ab1cc47418ee289a7021c053447d8396012c03c442587ae3322148c52b0c8e07ea087c1c7009632b2040c1391b722ef43ce8113010230442858d05181a33843bb8c0881032ffc544802b13ae30341a28045087614843dc83690e5e1cc47418e2b182a134c26a813b17ee302c06f80211dc61904087868f052211bc0408157084a1b8423e4c1588e211b431d8423182936e64eb802b02260f5c0258079038e33226d5c4310b49275e026837293ab282c08589d68f3b044c3ce89d51a0a0df46064d05809a1e5a4eac9d5009a01bc3ce850b1a0a366629485589a0b339408949d593aa1e743cb811306fa3322672c3d707b233924eac79d005627523cec1131a0a01343ce4d278756023a56acad515ae126a682c11306e61e7267ac5070ab133ce283855499e3))) (q (q (ReplayFast.packedGroup 6 0x52a543c3ff01b129fe256809b01b21aec35e8d9f0e723d440ab4a798b1219da539c09b0295238602588e0839b00a40e6868e94e300bc108819694cf0efc1e6849a8f27007c280879294c700d46e94a5f809614e4794406b8282050c0354a5b8aca386a527c50f1d41292e139817e947b002c1ba483789a21a1a3d5c5ef0ce9019e1e2858a8047019c5238a3d00461eac03683d11cc91eae0388023091e1254525806d14ea013402484510f562bfc57b8ab51fce10ec41b47ab949601b40118a41009a1eaa525c6c70045290e09c8452947b002c013806c8f572bdc58380471621019e3d58afb004628f457b806707aa2c1c520c5291c2d1eae01187ab00ce0e747f24a3da0021eae005803100d91d4e2c580a30b1901ae017801680cf019c018806700d60f44011406b9cca019e03680510ea62bdc036803914ea010c57f838700aa01ac00d80670d5a35dc546806d00aa008c1ed87ab1586159429a859e8f57148474a406b8a420e1c5388f1f00d629e23d4c3911fc91d4e02c806c8153382c33140438046010c05486150f52291a30acaff03762bc2054c6150a56385c58381b301520334036805915ee014458846158c2a06cc05480cd00aa01b230ac52f0366141c05480cd00da002c0ca82e505b60b8424a82a51d9601440d5823f0aca13e42f285c8819b00bc3d540a98f52291c7ee8acc8087008c52181b30fb2010c1c980a8808706cc52086150a0e14bc2ab80430c8e1d4c347820700163d02054c6150366290459a87d9015212640668487091e125454e837b008629f45398a3c948314bc656823100aa3fec0d54a3d807629fc5b280cf1c7d18560d98a7d0a0e06cc2978557019a010c30a8a3d00b23b2251ec499091e121c24a8a408c2b06cc3ec80cd0932123c24384950c2a2a1c1c98a3c8c2b123c0d9852f092a185402c8df706f204942294615808606d40668614815300c40544a418c2a06d45438a3d87b62b523a9cae3036a2c8230acb1507b62a42021c507036614bc2ab87d906f61ea4066848f092a292c520805509fa06bc533828f00860e4c2274043947a14bc1bc8a4f08723acc52f85230c62293c0218eb50e621d4c53586150c9616ec5314a4b836614bc3d480cd147a292c6fb81ab149e08c41ed8a5e94971ea40d981050a0e14bc2ab82db05c23fbc1524a439486008a105c20b079602aa521c7a91536205e521881714b5290e5258a4314ad2a6e0d98a7d806e1a3a054c1430151296e58c81b915a1205e0dd8816948706dc0dd8a42902f295c0da8adc8fb314bc67a47ab8a2608440c947a980963fa2347c2071f31030e31c869a8047030c5a2868f01862d14011839f14b60e745a68b5b01862d14011839f14b61ea457081430282396400d8391166200fc1ce8b4d0a420dec03486ad1aee3a5402a8abe8f53030c5a28023073e296c00d80c3168a008c1cf8a5b073a2d340dc850107222cc43c9864116391b0e28282730d851a3e8018a7c80471a3c01180c3168a01640258b3114b60e1c5a6850b0a5e3c4c0e48b028d1f008c02c8b31068a015455f805115362ab452d87ab0072030c5a2813f200629f400d80cf1d8201f43e387a90fb21abc0cf868f020e205a556c04b00451eae01187ab16b62ab45a64b5b83762c72556c1b301863c545a247ab8096296a077c50d039e1562011c1410286005c8028a7d0286050472c8ae116b62d34015803514b62ab40dc8ff306ae37a454d838f0076033c03e802302da3b043d588350d5e03bc3474ff38056296c172900505a6050c0a08e59043a29f45ad8b4d1bd22a6c067838f1fe540160618b45200700c41e38e649e670b941698143014e02ac017821696b7030c5a28f1d16b607247994b5b81862d147178b31028604fc2858f130a522d6c1ed80c515352d7e013807881872d7c53e8031018640060a0814300b2005a061cb3101860f5c54d40c3828604fc581900100a6030a800cb03027e4004119c2330191400659883d516b53c0e0a18031014901ae0dd806a96bf02445af8f0315353ffe02983a49e07050c09f80511e66030e11780c2819b08bc0664b5f96be296c048804b1e66043c7814b5f81222d7c03680591ffd2d7e7818b1d003605041c59001036607040e48ec115c22d3435785011c6605fc78b8c8104c62d7c55680350862040a800c23114f63ffe1eb8b309e070f645ad40cd828604fc02880cc953312bc180866294f701647814a6f895e198a197c4af065d28ee5378a3b019e03445294a3b9476034c53d4a6f947a29bc06a8a989ffb04fc0b547a78f4e03d27fdc56505b60b842838db91c9218641524a7580da29d40288a8d019e012c5234ff9816e22127f1c51100560e7c7f14ff7824a187c1524ff58056005a7f9c833013a1fa27f8c12502793d0616982e11e823f44019828894e7007c00d8a729f8300cc7e04fef8c9229aa7f6c5311c2d001e00d80069fd700fc1b44aa58aca3922036ca7500da2bfc5788fe9148e006c0dd838f000e1abc719814102862a9400b4fe980563f427f3c02b06f60e2457d8fe58a223f8a552c037006a2b346408aa49fc70f141ae406d8282050c03680169fc300fc7efc1b500d13f6e1bd85589c7f38fc6654b1187b62a3234fc69f09d501b67998a7505ca0b4c01b802b042a2b345238fdd00da14bc588406d8a0e0d3c1ce839315f6) (ReplayFast.packedGroup 6 0xc54849d04114e53afe75f8a7291b7131c6d2486990d2236a847d093211d426675f8fdca11f06fc847868914721d9c4f2895b14560c4c1799098a1370fdc3c75099865a372c5715097830e0a2a84ac5830cf1253607581010292051425480991299424e4f282af146d42460df8a38a10b12ec25c90849d9319e414585711d91423e0df83091472279451b868914f20abc1798f61943e3d8419a508d8136365a845c3f701b1422632c8a38a10f265c4ad8a2b0952366a588c2f316214216179900514e62b8c4a2508385e629ca840c4a9029541fe18b8fdca0fb3ca443d507b85ea36da0dfcf29037e256a83cce1508a941de091836d08a941d638f8d9f1fb941a619480ac9edb040412b81149e8305cc14546c5862641021f8c3f101b506fe7a0865f04c61b1450784050d0e077c18482f5095e3db44f2831306661c8483482411216150c03081be9edb3ff43598411169506fe17a8add055a1c8439281bf0f363db2836c0910cc6377454650698f3637242578a8d0cc602442b88ef89f0b11fc7c250679ffa1aca7a0d067206631743908dc91e82419e4cb8c5d0e421e6c6e4830905ea419c2578b031b662a3433182df01d602442b8906920d941ce32e81e305d541c6184818d0bea0a1a833c315061209548334ad982362b62836cc5d0e4a1bac390879b0cbe098c362906d0e5205cc2e5828aa0df011c03c506d93ca283c48582ad037b01840de506b8aee07640f8506785ea419c199506983020872833cb030e4137366e686dca0cb15c433250639e762462830cf3b1259045608a8f76a0bf042c263905d865a24166d0815490d321a47cb8904a0b7024472f5059863a055a81bc255206d415e0a082571b6941562578301209a0522815c0c12055414e0c580fd051541467cd8c188af702d4264857a9f2f02cc18e8f96a09f0144063504d9bba1ca2825c6f50da141266e483091f31411e58186d8a08b01540d650438c020a22808c89b0992226c8088156a083372c199503f8e420cd281ecb4d051540ee05a878ea0730c2416f827b042940de1848b02a06b367c63f50339e5224627cccf9905be2c0a7cccf99043540c612a8b029b5f36bc145502f87ee036a816c2df05a20a1a815c0bf002d40a607b8016a04f154c32a502584b21722811c25920430a1c14480330325407e1898332a03b198c80dcf570f4940666d88adca02f095c00b4f659eca1c9236fcc7f063a1b7a2bdcf3b06361b2c6cf815689570bfc255857b0cc61e8c3538b14a02b403411f4499890e126478183d2a027379c1755011816a226a807c02f1ced402618a9008a01b01440d7500b9b960cd2804c31312cd401e12c82eaa00b29cc50a4fff932602cc4614ffb91b631fc4344ff3816e02d44434fef9cde3ffc0238e6e9fcf00c41b04fe5881e34827f0c04b035106fe35f86eb01ba06fc048817304393f7605a84c902ad3f661f583b89f97078c7874f9981222a327cbc4c702ad3e2e18b81569ecf0cc47b0c7211b9229ca7aec0b51b491b1636289c69eaf1aa41994f1f864e0baa3bcc1e30add1b1651c89ff0d8a1a1451b87791e3e1c847ab4f1f8ae227fc17a8f1e9d4700bc7514f57866a317415c82af132e242c0cc89e49ea3042c6c2c4c702a91de64ff8a3705ea3d5c2e88a2b1b0a14f43bc8f509b0b0d2c6c28575143d3d5e4ff82f5095e3ca4394895b0f461e941848f568ef315d41ff87791ea53d5e35386a902960cd462e80910572265c48582411bad36166a886411b093d4e2ba8f969ea30d2c50f4f4192b63cee2578fae9e2b095408e82a49d6b077c6ce46c5947227fc34386c51d6a3c54795c95b1e531d5c2578ddd1f5d3c564ff857105ea195432785070aa6242c0218f1513ca2b743908f1f8f3629ba78ac30904aa3b04581865d0e421acc62e89969d6b0bd42fb85f50bca3ad451587a30f4a1a9c3548c5d0666265c18b8313118e279409f8f130cba1acc571895a9e27069427c4f0785be087276fc27b04391b1678389ff0caa154c2a6890b1dbe3c4c16782cd05a60b5418486c49dbf27fc1888315062e0c4c76f89969e27193c30682f506661c7c39087091606094412a89e5055a0a5a783c9ff05ea17d475a87a50d523174199899706220c5c1898edf918e279409f811d04aa06641528ec10cba1acc362c6c512b615dc6964ecb843208740ef824c9d6b172c2fb8eb50cc13b260b981f29d83186430e84f8981709546054eb5894e28aa759c18103a939560a18e54964312ec5904a5f8386297a756c3851fc13a860e28f06949714145254e7b803a3f62723c3091ecd38fe2858f129c2f011476f46ed82de1bb20eec16f03b9382e17e8b14957f0c2c55f4a8d86022a323ecc1c90fb1374e2538f8a96cb14cc7934b5b8a1a3caa3b5c0450ed529c62898a7094c714545314b4d806e3ab25a2c1d11e751b861d086e0966b01641b94b31806e39ea590c659078a0eec7238df8963b128458cc3fb09ad2c562568fca962312b41988dcb1f952c1e71c86c704292c0e18084af1b921e6c0a48f610e512bee18581010bfa0a22571c4a91f5d29ce2568a7286ef14dc220837695c317dc2194add855a0cd2568c1571e7a036a3d3c07d00421e9a561c47f09121b6e2fb86da957f17c43394aad85be0b3c0c08216953b08fc0418f5c95370c247ab828695230bd47a94a8d895e)) (q (ReplayFast.packedGroup 6 0x32c123818112ce0c840ef83431ed6371410b82590b0a1624333828b1d2e291e552823e92cf0c240fc80cb048e259c1a18a4704aa391c7b585e90bf6078c0d084f8948f07e40658309048e259c1a18181148e1624333902d051640bc6e24a4783020c24556821715360a140f185e90bf604ec0ea89938a5e13e24b3c181048e0c2416b82d9063e0a147b58dc514f240ba461cf550685032e48581f90196090c19086591186068c85748c383f2032c121830906420d0c33e89670486230c7c18a3692cf077c2978967202925fe184818b2165259e18487911b72063410b48c3946e0ac44f248b18a6a1682065c165019506b66cf8ffa8197032c1a0890b0196291c19c81f9061229e432c81ad12ce230c44d88b10136150412a8bc292cf07e41848a79148e032c19c8967063a02cc4f28a1f04aa0ffc04d8a7f01b215c435d86731f3e367c24381511f2e41cc0828a311f7a188c152496783f20c2453c865912ce25fc0d682550136264c2a08bc3978614bc7ff4bc397de2d5c7544a47918e032c1a0890b051e032c0d58f9b035214bc008800b03f20c2453c81ad014e265c50f8a37013602cc2a08bc2835b0c242f88abf0b0a15fc103828704b2195427c852b0c9d032e463890b20da07e418490890cfa0cec4f28255132e28dc0598541217a032c0d690b500a20a1c8588a46819714e429780caa16b17ec1848fbd0aae2bfc839508986860c7c4f2506d92160a3c0d58f9b1fc214bc85a43238136051a0fcc1f906460c84194816aa08f0c045394f8d850a411c36a87a51f190c8e1918e54a08f03ac7d1c3011b650c8e0fc831f05b20b5c1848fa3064606046e28217050a06041e8902e864707e418f8323121606ac7cd8fe10a5e0cec866502f9daa00440d8813b0a5e0752812c41b0c2e1794812501f8c961a027d1c33903f1395684489fe83f342240fc89fe980302d481741f983f228e46008243208d30060fc824306120d0c34081f9048630040d181a51caa19748574e5584aa41c418490b7054a04d414485e509f130060fc8309048605940ef8df71caa08fc29a81af00aa012c7d18de10b3e2a9432e8217203e115446389e5146202d40858c00a03f18bc09e827b2026125424784509cab37dc0fc8309048605940ef8051201a13b429c852f0d2e08540628e55203e04f414186509cab005409986511caa124c246844ea03f03143188dd102720dec3288e5515f22c3c55b80450f393e8e00580110612063410b82150b0e029a5dfd04d15192dee3d286648c17407c5cd41f9a11227fc0fc8a39208e07e451c81650c1521a65bd8bbf01aa3072305c309068642f430582551f460a944858539035a0144434906d1fff155c1848ffea0db3fcc523cb7b20da3062434c255061242dc30f864920e621a430ac615148d3e8e12a90bd0612015409a8125022e06b414288690a5e062c7298fd105d630965248af503762c02305c1ab1f4606a47cd852f00aa42d4475860b180241441498c24a16b3fcc85a50bd9fc2012c12a90bca1772dec5b780d1172542d65bd905120db06ec60f504783020c2418090471c8e0a142e580eb0e5237746d95047895e0c0416f8aad1b8a15c48364869a08e21a2550cff3213d1c360b280c883f342d485d90c504aa242c86083410e1a0a9429c81ad00a2012c12a830903f22a842ab8fff831a14241434aa183f2095418490b70c8e41cc1438205102f434c55041f984aa0c2440b9073216e434486582eb1ffe07e42a08bb71a9a06d467c50b784aa42da40bc817040a432c869ca6b019e2a0a386d0bb068242d4862890b04aa0154386813921a543565958b59036e2bba869c309026a0a140c581f91fa20bac868cb2b16b2433e0dd8a6ca18b42d40d58fe11f3614bc860890b218a43367f990cb9706311c0dd8c308d8b1b145f050c981d60a12863c52b0c4d43161a090baa187108424d50c182ca42ea85fc27b05d542f60d6853902720a9285dd0b5049942e6075813ca16f41c476050b5a112091c4ff4def8a7a37ba859c027042942c60c68556a15f1acc82b8143004629d400b857101463cca856c04b1c0942ae02581aea1533f845d050a79b92051a848c1d5009639c2844c32b037d421e30f812f054940267d18bcd0352015422a43f1816e0fc2728c25520e21acc32d900895a302d42648ad08bbf39442ef50858e423172833c2f50cc1407e5ee80cf184d4026359865d1e253c1e2fb903c9d9317dc6cdc101051525361848f0705091b160678ba0837f421c84881bf12b60bc418585f101321b143908d9b13ca09541448287129a05cc36886f503de0b141994d9b8be2256c362872105e2407a362c09905e20c2c6e486f3210a253476441bfa10e366c84881bf21121b1483389e48d8b17c45c58a1f05e61b145394d9ba10e06fc6cd8255147217c41858afb051203ac4cb8a2b05e60c5425490410291366e8049087212217c41858997214e256c0ec809905e60ccc6cd8721093a1bcc33c857103e9429e17985f11716424c50f50a387ee428a852c3ff1431428e7ee80b51b99427e0648c18a11f02cc7d35087837e42248478255210e0c9451c830b15f61a24833895b14560bcc04c8ae31ffa1b4417586f503ae07d42b885790cee287a843d08f04aa424457d909f210d428636c8f96a13f4244344830b14f2265c50f909d85e6) (ReplayFast.packedGroup 6 0x6ae17c84a901e605220d4c1ab0d0e06a214cc4af01e60a62789c52f0ca12f6e18084af1b921e6c5ed41ab835628e22bdc9c512b23e0c0ba8bd1031e331a0d5c9e503520d040d581650af643746ed4effa08e37747a94ec586363d426edc301095e1b2c3cc8bdb951a376c33141ab83560934366c0cb059643a20d5c1650352426c36689e48353242c51c80cb03560b2c0d480cb138e35542ed8e97208e2f6a74bcdc90e420cd44ff4bdb9456287c1fb8d4712c30d2c20841ab83560c841a1824312c23e0c0b28fff13c52efe295862e92c306ac1908343048605942bd80cb133e24b4830857702ea3a5a49bc0cb126e25820d5c0cb035609345df4bd5837235324fec0371d8924de48c81751ea906ae0d589e48e0f37243cd8db304e21ca20d5c1650d9a42a402d81ab1f362f52366c2a9185506a62e581a9219606a42e586cd125a41344f146cd819606a47a585cb0e0e0b2c36689c512b227f4129817505ee0c4c367c32d1b8609da366c0cb0596172c36782fb04a61b3449b90190e511c1e2e586cf05522f6c383895897b705942bd470782ea337a366c1750d9a3cea367c0cb138a413449246cd8e0e1b3a0d4c5cb019606a43668eff11c623c448488eb05f60a9c1898bda9dff032c1658d071bee08bc1188d3b18620f6c6a946cd835209343664e5585ea2f6e85a832c8d9b06a406586cd01962efe1658d068d9b238c47888eb054e341a165c2cb133e0acc4e742cb85520ab44d341a98352088e1908243068506a60b281a8835b1b3413c41a98352075c51c89e5132e3fec4638657016630ac11182fb04a60b2a0d4c5cb019606a45df821d0ae22f6c471890905f612bc33281ad0f3130ae06589c697b73e6c5ed4bdf8be613e25dfc0910b962efc51c4bdb9fc206ac5eac52f219906a60658eff001606a25cec21b042e00bc77f4b6f8be212ec37b4a83805e00b4142497397be2e740678c2a83e30bc40f840cb8196395237bc30b1e8219e22fdc28900660a1a096d02f118d032e4b980cb03324082065c0cb12e604b432c830b0642408479782550dee3d042f485fb0cce2a0c2be8f12950742ec2c78a831d791bde0658973025a1964185832120423cbc12a86f7217612ec33b8679068217a42fd8a75034a3af427c46f7819625cc096865906160c848108f2f04aa238437b8bdb097619dc33c83410bf62f445b78bd512153cbe12a8f2f01fa04d405282a5028607947674bdb819602ac5ed8bd106822f825edc0cb015604b4185902104aa238457d86f712e60c8432c90f5068229d45b782eb03ae2f6c17e90890da2242c37a81b503dd2f6e4b9812d0616095453a8ebd0196255c0d28fbd17b543d61858255064219641a18f9f090e08aa810c0cb02ca40825eac1bb1dca2f52879c30b0bfa43c625c8678a043231c4f28f6b205d238609d8fa490f7009c47046f7819604b433e830b0be219d425d90bb2042095424e8abf0ae21d9c0b2887b0dee05cc14580fd1c791bde0f986f70d4e3eba43dc0cb10f640bc49650b787ee03727d2d0e100520a12514c4f50aad04b687890b702ca43c485b90f1118a43c409683030196256412a8f8305fa02d41fb878f01b212a435d86bd1452367c37981011fba0a141628fa4a1e3032c7955021a0420a1c2868654a1df0f5c61850ed86d60e920dfc313065904b609681bea1d71434284828a9fff40bc462457b9ffe15ec4ad50e98d0e341a873c50f0b19439611f80510d2d438e0dc8b8ea1c30a148198192a1bf011c34b50dd9b3e279486988c6a1b7144c2c641bf837e032c49b8f2913f942062fa85e51e253af632e8ebc825b05940658fff025a278c7c1902f816a0fdc6e690d2825b032c81790810af63ffa093c12d024e005a86cc0552191435e6cf90d386363f72803c65b200d4346016802f0515432e468904d1211432611f8535035d395e25b8e56a177026404d894490d342ec43480cf01a62f4a862c5bd0abe1802860c41d093542f61788332a16f06fc4fe5087864e421a797d0331e5e0a1284dcff301920d0460c5033850a145c144415d82ba3aaa78fc2551e3d3d0614385132041261e02d80da92e7261c1858973132e420417e809903b23d04819825104aa0c6438b84791f5e1b4437a8f930ae215e433c84bb143d2f6e5e8863f17b507d682581f4a12f03f484b4f4185fa1b2c37881451e8207ba819c2fd050e0a240b980eb206541b604c81d903dd418e29781b0a067418c0a24f4181d63d025bdc0311ced27ce2678162930f032c8369033132925ce4c38b7b216e06fc4b985fd13e612a405b909aa16f032c0df8936a16b36c439450b1899e04bc0b150af8a6e189a4c3c165130d0c6618c89e4930f261c5bd46df8b3a1b7a847c5710ced261e84089870bfa3fec46381d9211e1b2c5718a2aa1130bf45719004930f42042fe898701322b8c36886bf1fe6422a840c0cb12b541f629c862696f7032c2e5906d16f51a463488068a0db032c51c878b92b6076404c8f3b0da21bd43c5504da09a3cea831d04b03dd40be794892c96f7265448c9063095e0c042bb86d516f53ffe83e88c49ff70c744634f83813225627b5c09912b53d564ca891920c63a5e04c86d10dea07ca5bec0d516f936e60ef8241042d36566ca80dc97870bcc8404a7f884e190a4b3c173219107e616f827d042d032e72a81f90612)))) (q (q (q (ReplayFast.packedGroup 6 0x16245c58db90b9605cc13b90dd0e0530ae1828241147205944638ddb0332435c4f24b9d861a16245ce8b8a95e7162454a4aa1883e172214ac253052924265cd8bdd01aa3482348cd2d1a5216a46974295854e0a52187c2610b8a1942133c5c10ca1076e153903e839f196c12f82ea81af005400780a68073242c0e7816b132e073c46380b30196271c17c8039143e026c6154039825a073c13380d7048e032c4e382f9132e3fec18685891716172c48486d90e0a00e44f28e9704a609dc0b9821703ae2bcc34a4039825a073c133830d0196271c4cb8ffb0b12091c0ed81ab1456242436e86fd0d7e231c05987bd0f76167401c41db932e231c7fd909881af265c4638ffb0196271c186867d14f21eac84c8aa080730be411381d703b6086c048830f028a036406b803901e203b420286909e830bcc1994aa185f24012484c9971ff63f744634267839e32bc0e7812d13fe28e44cb88c71ff6426412380cb138e195c18289971ff6231c7ee86d904ce2a821f8c1d71eb1099e3cd82f9095e36cc133827120c9073e48581cf02ca1a244cb812d07e20c3453c81cf02ca032c48489c713fe3d5450f82f91ecd2346179909287e3073c0b28997019624244e38a3713fe3d5451c82f31e81073e0e78996865b17bc5c543199b661ca407588d0839f0fc418c8165025a032c4f289c713fe0bcc153832d0e4237245398a1f209a28e434382f306320cb43908dc91b661e6c80887290b9609cc32a81cf19bd1b3e12982a70d9d41866e481aaa09706ac6ee8dd287e3059409680cb07e2265c4e389ff121241348258a1ea09b0bcc1868589152a28ac1998dcb0355412e84e89fea00b06ac80243f182ca032c51c8997138e27fc180811d18ba1c843928dc90d7e411c6d981ab143e03ac515834b141e04f402d83f0a0234044874457b830601cc0ea426785f637245468db30122099c2bd50218c3e194a80cc7070e41404638390848f5712e43d54fff8b3a265a7f9c67d068506b607981ac9fb3060c05182189f4f009c05345a189da1682471c25b0549175615a8330825b256c096890a8593133c74e412d8196271c2ea812d01320bf47cd83330e4237240a280eb0e4a1afc47182c913ca0a9c7d3813d020a0a527d3c05b216d3e6e18989e4825b04b44ff4f9380ee04f27c1c07302792c5625d8b1484cb02641324f5593fe0ad451b4f518bde193a2eac1990ba904b6485812d0ba93cae4e38e9793ca0aac51b412d82ca02640cc812d13c93a3e2de86269cd312b47ec4e038ae23e7a6f9c3211be517562ea895a985729cc1ff8d96962b160c2f68670923312ec33b86750afa160c747426584ca24622eac0cb0baa271a49bc0992145175649b899689d717342ea84ea938b14b427c4937926e3fcc7fd89c4926f24dc4ad49cf8bde19c24e2c1d90132238c35e908a91c702646e488e308f23eba4cfc00b018d246604c82fd1f5e051423c8918926f032c4e38165126d265619390b0926f265c04c82f703b224244ca8faf08f2238c49b49959212372449bc721066627fa48cc26d04ce39a40f7426585ee0992484c31513fd23c67c9904b162923ae2de8fb90c4d0c6618c899691c70bf46e486f30d2a0514134c26903dd23462e58da88e0f0c0438342658d961b4438b86f5059209940f7469d81da03c434e4151921605940a848c59bbe06520a8c1511471224e0ef8dd7042e00bc35dc50d03290cfe12e85e30a050c3e05180a1002e383c12d81171eed05460a88f2a859702440d4c0b5211505460a881a906820cfc0ef80cb138e0b2c3d186a7208e2a340d58a1f012228ac6eb82150b0e0d5c0ca429b85360baa165c9c7060212bc0ef86631ba63d4c2b88a2b143e375c10b80a306aa06520d4c15101960b2c4e288c505f206a412189591f0605d405a83f701b21aec35e8d9f0de63f7416281ee8353032c4e281a9063e0d0c18289591f0605d40c7cbdd031e335a165c1510596090c79542cb83520c7c1a183051e5508a60dc8cfe8407080c4e3415182ca054451c422584520b141124151861e0d040a88997118e02cc0648c3082a306a4615899702a20b2a3c5c61f024a29ec22a430f82ca032c449878b138a26544ac88c505f20c3c0ec80b3063a3e9c378478b8f1624642bb8936912728e40d4831f060a0d0c61589970d020544550457b8436075c34a41519ff6231c18080b3112636cc0d582710e521e646cf8f9702ae15ec0a8489381661b2c36a8d9f0f4a3e5c0ab81511ba615ee51884bf020a28ac30f8e9c867b143410c430f82ea41b2165cc2b04070adc51b41a9819606a410188e3121223ac16588f1054e224c10182cb11d623c406588e3054e43a2165c203121206a418288d11e761b2c6cf88eb21a6380a101ca390352032c19e830f05960bb474b899f139e15ec10183350e4237243cd8db30e5209cc3438cde9d2f06a419e80cb059615ec61588938d0e224a496c4110225224e065830f04060bb466f8e971b6609cc39487a50d5206fc4ff46cd805204f22bdc6cd067b06a40658305067a15ec0d4830505da224c7a8892d20c205d404c86cb0da2367c37a81ef058a05948084f5183520c1419f833d11260aa468348938196249479d86cb1b3e032c4cf816521a6224a7a0c32d1b62373a4f1c2730e5115ee4e289e3055215ea797cbdb0db2434a0d4c1a91215) (ReplayFast.packedGroup 6 0x30c21d8c05b17c21b1406a8f091a8d01f6324805b227232941c98eb11e0a0ec401e850b0a562ca46a38adb0f523c245f08d511862006c03e80650d5e1ae404f81ed01df337c0778d069653192429586470a1644e41c9805b1d623c141f2913d06be2ca459591410782450c4bb51418a160e4c324864700b644e4758835f0a563c1489e842b096e2ca4595914114ce450e2238370a283142c29583d31eb60ea489fc61709f144f602d8eb106be12dc6d48370a277108c213835f006a31a289cc64909fa07246835137840a2d3289ac4d1081d3a7e1d18e9ea267044c6a18c6384e6318a898d0411b1d44be6e4912d8eb63642895cdc91f4544a62658f62a24f12242714b5fa1ee2d7a419c401080e20ca892cb352247187c6fb48c3860a230a890d0a70eb5447e2588da8a23b09547884f7f85ea15dc7bf90bca23717c48664c298cfa30a288cc52d06e1445e2be8f0e8bab0bbc2ea5115817a1b7a889c2f9029144463548334864712b4191479383721e4a756c01f1d59064618681909ceb191473a4a4b804a292a550c25f15412d9602b8b64a21f0b94011857105a6086a886c01f022502a625180a89dd70bcc77541cf8282073a885c315062625b2884cdab0509441e17f8660a20b0bf40a55103824a3bc2783c1011e0d4406262886ca1ff0b341524eeb9dd6052a779c0f71de542d628590b4a1fb131426088c0a1f714541b050f9898a1f4a82cc0b320b143de008800b01493dae7b584d6a1eb14ec27c48a5914a116445150f180620d727e6c3d11f9943a627e844ea1bb07a42b750d78922120c21950d185fa0522866c30b0cf1432e16b82cd050d2fee5fd8334a1874344733501585be095480a45458832151285dc4190265140e12c85029e3f04fc78f50b7894a1e3a85ac03106bd42c6184818b20a607e414250a985e6052a84dc57100453bce20e8ef2a13338e41ac88ed0a2a0a2a849c5090a1a0a1a845c50b06bd36866d090bca11327bc04d8830a10b37d433048bf863e0c845e648b7917e118423388b6917f22e422c88be83f30c240fc5075a0ea11842338a26a0eb28cc22c8a2ca0db0c2c7de8678a0cb095c1718259218541361798fd2a0871efc70587c89c83131472049d588be11844ea454584ae151281fc5131e713bce12b8ef2a0530c5c19945038bd6140a80dc3090511404614582890612064a802c02d20513fee6e48e0a9fcf14441ac4fcd8a223f9a7e3c04d005201e27b5c6d702a93d9e18b8da29ec300a48374f5982b604f27aac5150c013d2e0c6850915353bfe08f84509d7f405c1754e979b620cd273ccfc7109211ac41a4e0389ea13b43004ddb809e011c09e4dc79192119c45d4dc385ea406c8334db395220bd46e34d9589ae34be36b815698b740cc8214bdf8026002c0814bcf8bc62f7a579ce0b1b9642f24e7c4b9139d23c604e857911e1010e2438e03008506b62eb81ac95db3d9419a4aeb883a05424eecd4717c203545d0468d8d1a3b3a4cfc055036124661778da4913716bc69046c58d8a30c2375c0271ccd0ce6006899e84cb144c0ca8203801a002c06241bd84c20baa0c8c5850bda19ca0c7c099062e428a0a8c5c504c104562fb8f108073032c57989c71216063c463803913fe0bbc18b82b3022900e60c788c70196271c17c815100721c2c50f83ff14e6026c36886bf016a036201cc151060e2bcc48580cb138e256c0c8817515da337c01c820282a32bcc0a8418f8196271c579890b02ca27fc15982ef031e06f43858f60837b032c4e389ff05660bbc51c83352096025c39087251456287c6e4879b0dd617041a581bd141d063e06589c715e6242c4ad81751ed60594127818e8493026c6ca8a7283af00b473c8ed480732bcc01c80cb02ea054432c83070f560644575824919ae0ce466f81650552226c4ee89e3013209940798bcf03ae316c175802d01c2040a124c03902ea032c18381911a5e092404c891883233d2c0c8867292332f3c0558307034a2462697c307063e3fca615c253035930a618387aa95e706cc01c427985de09e253cc6170836113a537c5371c6d278e18d89e485ef076417b86948ccb0bec33247bb85e636da385c30d14f10a5e1298313037e1c2c14b40938306024a38dcebf1fb91c0e18685e10ce91b2e6d081be8d270c3417545c193c636ca2b1c4111a410d9e25b896107a50a6628a860684ef144c2c541ad85f206b20eec5151db906b60d681aa825b005400980c681631704301409786023bfa049c0a3042900e609680cb0072242c4e382f90d9627fc049830d01623d540ee89e51f36094c04b8a73143e162413b8dc3037d077601c81991215045683a83308163024c4ff80cb138e02c40cc89e51f360a9c04b40b1861a032c4e382f9035629cc5158af3143d025e06589c705f23baa049c16b0196271c51c89ff033227941538253053228ac7cd865705f21ef43dd822103d61c0c16781bf0e3e1c8438b8dc90f362a346d98a730e5229bc049809701d603b450f85cb0bb2173c2b181dd022a33ac1a583570e361a4c8158415141e0d9c0588fcd18511c0e06589c713fe0a9c51c824105f206fc5ed87208d9700e4096890b0196271c17c816503321c0c50f8a7321ba1b2a13bc2f91b7205cc13a827701e6172c8788a2a8e0709041908305185606644f28ff30196271c74b825305f2)) (q (ReplayFast.packedGroup 6 0x14cc28d80cd0186019c4fe8007045a31a45a6851900661974173865b05aa123432c82e309261aec7928c5b078e086c428873503760afa39ac8f70e691f6e06587da91ef241c22c890a90a3186c227473591fe24042528b0322591aee13184230bee243c0dd8a3f14a237b429c8a688d3714cc28d80cd0186001c03389fd00663c842fb88f707d6433a299c39f17c1146e061806713fa001c1168c69169a0b9c32d82d50cb20b8c28d8f211e4a316c1ce83c7078a086c29c83870ca5146e03389fd000e17dc0618c6907d614bc5ac40cd98d2146c066852f1635146e0338c690a3600dc019839f1f8e01e47908b170092108c6708ab8819b14640668ab7162d03360338007045a2a9c526801d0a3200cc32e865b007e03345938ccb0d361cd421186b51e4a01a41e286bb1c9238fa066c53918d1030e03389fd000e08b463480331862108c2fb88511c720e7c1ce839104ee29240618b1f1636293458b803f0d3614cc59340c38846098c061890d147e294452e8ded019a29a2486c6590376243447d857509c22d8a061ca59165e00fc061853916a92926033803313fa001c1168c310bee214471c8277073a31a450d84e109fd286e58f8b1b0a663542428c40909c227145088713965613fe3208b5887d71964340400798d20fac7908c31073a001c32c85390ca21a045ac400780ce2d341f58f25078e0b9c16a83c504363c841cf85190cba196c00382bf9c923552066c5310b522982003c03318d20fac6188f21073a3c941e2806710a206ec320851b13fa098c32c890f0caa1a1c19582bf0e2632ac7458771000e13fc75380cc90a3196458f85330ca21a0459545338a6238fa1f5c06713fa0b541718f10838b31a429c85331492019c4fe81c50a7a39746348033091a124c6a8853b089e282c1a58a1b07d62142197c301065d14ce21a8a811b7614ca540c533150210ec21c8139158d2a0659d843d02722aea524c51907ca3c94708865d0cb6392458485190a66115c1f28f251c2244e20e2c533038a019c52483a1169e29f45804a4987ca019c4fe8f2121ea040416a82e3051217dc2ae8b00938b27142ae45339502292429990af15f114ce5408a4915f231a42998b0e950329240e2851900ce29f455b8b32949307141f28c6900ce0d8c52490f514fa2a041ea8b5c950314a41d24a4998d2146432e865b0a5e392458783d516a107160e28b371492071489d8af900ce2d342b882e705aa071410d8a8100ce27f401b82e3092643ba89dc067072a3f1a877c04701061a5c72c8ad9200a03a20e2cb3707ca31a487a90ef074207142948a5107aa2982877c3e51c223c9403389fd05aa1234242865905c643bc2718341022a1a0a877c06713fa0f947088f250cb243bc2fb83870ca943be32c868121dd44de2288628966f31a42d78b37226d44e61ea8af8a26f16ac580852916112cde02d83e518d243d429783a50a662cda877c5af16b12cde2d785ab16a122c632e8af911622c962d48b36951f18ec5924a8187ae2a3a066c06716c2033454042778cba196413b4ded887237b40614a558cba22c611888b08d772c7c0dd8a5c870f0d04343403386f63c8452a838700ce00cc08086ba94ab0e1c1bd80670aba019c4fe89c5890a124c5704387870e43bc4e28a59070a2cba1c3d0ef138a0e3c1c18a5086ff0dfc52a8387165943d67088e38a1df012c033802906f601e286dc38906fa2cba857c1c5160138460338497090a29f489b83d2938b146455b41c58a1a2712033c0671c2207040e2853b156e144c5808b050cba16a42cf8b089c23070457c4ab78cba196c87a40678382070c52481c1038a2c040e081b30cba196c29083870a3239248578ab70c823a9c587865d0cb22c140338afc961f16b45844ab798d214e40d0819d0cba196c28c8e49070e14840e0876d1aee3fac21a8b0f16121dac1ed8ab71c222a3a857c1c115e93f6e32d8f918a720a8c3174f1d8cb614e43124f098cb642ba4e2c65d0cb627126aacd5514c139ee58f8e3f8b522c8a6aac65d0cb216a452e820721b518de595863716d9354631a8641164d31a632e865b0a3213e2618cf2108123c925f0c04b0052070c03c4b298a2a447a56dc3fb0aea02a2525c5790aee2112113c31506660b0c113478d880e02cc36246e7862e131461b46e385fe15dc05446c5898a128c6ca46b9898a02a2237c30517b5111e18584b51f2106fe15781be87631b8c78b40ef9c8603ba0e5c4471eb503be32480ef039607245cd83851a2905f60be8385071635820becbb506fa2ea2077c50b0a563f6a03ec3a907a5019662283db1af9018e285852b0c920194031807d17423a6469d837d1a8e3a7c683407d8a560e2c237406380ca0dec32386491aaa142c0d98063006a00dc018802b18d2337c5d08a4b070a1b9c69d8e8b18ae0ec473d8ca480c706cc1bd852b00fa2e841c583851a8e34ec56d87a91e122f841d88d511862006c01d80630d5e38cc0be80ee80fb074c68340658c9201945d0850b074214ac3c640658c9214ac89c8ca5007a1ae45f0801b00fa019400380d5036611be71f8d4680fb192489c8ca500fa34ec21d86471aaa142c31886ad0d6235dc7158e9508de149489d8d53073a154c6a38c0d21dd1ae6324807d1a763c746a390ef0c92303c683407d8c9214ac1c9807d07623c746a380d3051a) (ReplayFast.packedGroup 6 0xac1ad417b848a1a1a09bc1c70cba04dc6a887b500ce1e5209bc1370366071c29e865d0cb605ec1bf86510a72449427c83db0a22377c1388e7a86ff197432d8515156e39241bf83db800e2c5c0db8ad686ff001c1388ad3164606e457a8a4d0a3a0f6c5494271800e06dc0dd8ae5159e291428e83db151505ee3ec8a10826f38543ec81c7000e197424b865b091a1214249879502f62b54290837f0a02180c29c84f91d3613ec1388e7f0eda35dc74a8feb156604dc52246038926125c003848d090a2b541bf844f141914060bd8493092e001c246848515aa0dfc0e387950fb214f416a82e30a0218342278a0b135e4424328450182f6001c3ec865d05aa0b8c57485391d360a1c4da437f800e10d421c843b15d23f6c559417b8fb2001c16a82e302f636ac14289b50fb2196c32e817b0a2a13e46d58493091a14e4227837f0a0210e45064501962e09b4554437f86fe2c9a0bdc1c70f2a1f6429e865d0cb605ec28884f90a721944508417b800e0b8c16a8287038e14043ca87d90a7a05ec58f8b3316c2148473f826f0ede1db44d88e331aee19440bf8e9500022b041b484351fb505ee0e385010f2a1f640bd860304e2148473f876d0ee635dc7458e9510f604d455c487b84de3ab4562813714c905ee00382e305aa0a1c0e385010f2a1f6443d817b124638cc6d2876f14aa39fc592487b8fb219642bb89b28f2b196c24684930c621e546a847d9838e0e3c1c183891c2a29445968fe311622cca3dac641151d1e2624684931e1244da357c6451a811a7e12080788c072ce41378b168ac3142c2acc52f0ab1071e0e3850b0cb619744c9452382d21a02138c0070a462b4c57382711545148e557826f04e62a9a0f6c007159e29dc0f68b04870f284c4da904b14110dfe0038ae904da2ac20e3cb01038e21ec0038adf14b2007c58d81b50cba196c32c837f157a148c27f86af1c660e1c78b8b4316a6145455b8e490f11148e52c87d907162d0a1bfc00715be296400f8b1b036a05b416a82e306fe315c55b8b5509f618e428a851114aa0a1c5a98651169e2d441378f170b761ed429185610d3d0dfe0038adf14b2007c58d81b5165e00fc1bf80690d5e38cc78b8b53000e2b7c58d865d0cb60b5432c82e31b5614541428aab09f2180c304826d0a7218c42118ded16a90dfe32c838706fd21ee0038adf1636071c16a82e30fb22d0c09d8139050a2aac1368e15157a123424990db165e114421d89ae8fb319641c3c4e1070d1e7601f83850f391e265a883d5165d14760258789045e14721bfc37f168629641c08b2e8e2716744be42dd8a5618920e3c00715de1f645ac82dd0e26071c5368e150f262cfa3ecc2dd0e262cac0038aef038e29b416a82e310f624f45b482870c9e09bc4d883850fb124f632e865b0a12264a43dc65d0cb614ac31b4713965618c438981d30c722db216ec1c714da21ec5ac82dd167e2adc0038aef1656007c0da828f038a14545b4487b85ba1f6659f850b156d0b7632e865b05ba2d6429786378a1613e216ec363000e2bbc0e38a6d0cb6123416e82e3092618dc15287930c621e5231bc00715de071c53682a30c6e1e4a0e3c1c71625074e32d90c6838f074c02581c71d710ece0d9804b1d71074e0e98b591696043c2d68b6683a7074c43d87d90765074e5a5893d03a600ac1be8c3b167d24f61c48b5887672d8c5a5800715de0b9c24b82d5090a0f4c542821d076607b449e433787ea0cda877c31705e61294820d0410295387610d821701063872867c32504aa1acc82b8143221e2a0c0d18016a16f0b7c1688284a15f14ac7fdc50b0ab13f7e7e682990cf13f4e2898aa480db01ac0364fc785720cd27c7c2f3094a3de61fa8c369ed71a243b34f158d121c2a788c4a51dff0fcc26b4ed38cfa1c2a71fc67d157d38461a08ccd172a06d467f4df1868207525c6c1bb036e2e326e6c4a509ad01960328d609b4b0b9c00382169aab0c2c7c74ccb9f62382a478c2fd11e132ae00382e705aa090c10b4c69894a364262dcdcd02ad2d7618b8f408d970a9c17786cb1d892d1e2528b46969337bc32a46e785de12843734b4785e61b9a419c3fb10652cee7fd875a966f0c541994b0f861a37e2584c2af06692bf605b90b695f31b646e48fb6958f001c7694abb864e3c521dcc3e907712a0615a833494d336c47e94a6186160a2252ec689007129260c0828a947f101c26b4a1b85660cd24e2c0bd189524360e8819491ff0bcc6d248f7848637c23c6c4cb089d1e0e26584508dcb132c27145dd803e3c5c282826f0dca1e0c2ee4735898a0c6c7b545a18b423e8a34ac16f02e21a5235dc31d0f191a6e05b86638b3a089231ecdc90f363e8c21387288c03133c77f45a19bba2a62299c5650ad208fa28dc4ed09e6163a27fc03d003e3f7a237c5fd22390fae17f85770946198a15fc24308dd09de7bc8432838b18f479b40cd9a2e06dc67e40c38aca16842c540678a6e3a6a019c037000e40047e74007800e071463480330a5e2d0a019c007038a31a40198535169100ce0e2800715fa0714003806714fa16a45a3400780ce27f428c865b0cb2001c11680c3006618c430080cd07d6271438940cd8cb21464003865b006618c43008c69073a0d2c0668277143503361ce80330c62030c1f584fe80671a6c0668391006503361e282768067))) (q (q (ReplayFast.packedGroup 6 0xf147f34b3389ae1314465846711792cbe18a8c36965b10f421c8c98965727f42fb8f20964f2e2c3434b2584aa406a591c4a31b211b7e18b86de963f101c7d94b1b993210e465145df8a56142c74f417f8bbe05fa58bc52b0c921552586c50f0ace13e2585c4391a291b0e21380250d852c16265837896030c2c3034afd89421cd24e2c59d13892bde19987270e7a31a257ac4c30dc52bc605a84c9047d2bbe25183368dc7101c3714ae986521a4a573c4151d3a448c2284ae594e6288a56fcdf721d12b5e25d867895ab19ec3dc429f8316405a14dc29f05352b4e1318a70959f199c5274ac584b63e8227fc059155d0ec627f81b507612b06282801f1d5a09bc0da8f2c8d87037c361425d8c3209741524abd8c9e03bc32a45098a12141c3384ab993fa0862066c0cd02252ade19282df04ba291a14bc2ef052d1b3e17786ce956b0fd457e451d8cb614720ffc00703fd0dfe003837e9567001c86a4a5f800e297a558c0071d412abe0038eda8dcb12c437245238972148a094c4cf02512ab6182822288df0c2c23742718a1a09c2396c5811f950e661cc872c9557001c56749d5886a275214bc2a7052d1b3e18986ce8b830be42e04aa981fa42c23a2c2e120c90a5617782948e030bfc83545c98a0e3d2a23bc25d0b910f8618a847508ee0f84380874505863d5a553d0350eb11a4e32c8692954712b47754279854e094c13c4a9385e60c5c2628b47066603446d14a8f85e644c2545c2ef1ef12a161b380eb21ad2a0e2528407207529de6e4875b163929b63ae833694d30be45394a6587fe42348414a59862e234252ac4a30fb11b7e63f80bd1b3e1c7c19982c30dbd29461f98b46949b0bcc2568148921f172c4874a4b9f3a138a3d4c4af05e60ccc3d48dc28da712a43694a45862e3dfa505ce970ead1ea62e587210f520a2a3aac2f5056a29a43aa49118946419a487c0eb223d241e04c8144909f128c6e1481d8e4e1cf419b481b8e3e42f23edc639198d1f3617f8577080202a23e5cf8d050d1e4605a8c4a8ea70a9c19a470f8aa6194230ac4b109c5149e20484e28a4717bc6d4443f84da1c3c64042bf8d1237e213dc6490aad08fe7b3833483f30a9c61541ed87d23d7a0acc5fd1de903ee52587eb0aea1fc2035c159221e03ec190905703be0c0c1708a83153a0d0c11f8289050a0604798806b009601648678e75161a18540f682e1027e0c0c43688ef120e3b1430886d9121e2c0c33e891083db123c24a844e82b303ec1908db50d6607b413d81f902b22e2c1f98165094a148c3ad843f057e27a2291c4d7066e43e221fc7590eb6367c15f88cd21a621720acc1df01f61acc0ac83211b6a09ec5568d9d005e10fa13dc32106060d0c11f815904220a2c0ef90070a1e03ec523852304f6059434b452381060844145850f0cce077c2b287531bb63afa21fce67136643220f6c1690196215a0acc0fb0d66077c1818dc5042a10fc6fb81ed02b10a4e2c4868083db062c76d4159864203ec6da830303be085413e8ef91b8a0a4c32881ed027211540ac429386423fb429c901482b30c8418181df042a37140c580fb1b6a10fc35990c902d2415c81580af04a20a4c29185270fb6215440e8159109d149e252852682b30ac40ac45278a4e118440f810b07e63902293c4c51036364418d8d2e8a471f3c3e584610f990a4e0b480cb07ea0c8407d86b303be371421f90c9015e07b402d81690196130c06d86bf0eba37320f6c0fb06420c0c0ef82151b8a1acc21f90c91b6a09f477c8343201a37dc29c8293074a062c28981ed06b910fe18181df0642401c3da827a85271384725427b80a22a5a11fc1df01f60c0c190823f2072443c175423f81f60c8482b81df06060d0c0168a9d047e36740c6818104f60a0c175806b00b2148c6cc837b0f2218c4324813515e22bdc5868b0b156a149c2dd8293087d148e19081df047e367418180fb04f60bac03580592006077c11f8d9d06060c8407d827b05d601ac025818d005a0e94080835e847f03ec2b880230d6608fc27685870a4626cc0d74523847e141c09d8eb2848b384412281b721c509165c481bb198d08fe19080fb0ae2008c0ef8303200e00b482b8aa5153907b62c486510a4503ee18182e7000e07b46d282151f9a0c0c1718007050a0c8417381ed042a2a0c1438da50a1e197432d80fb1c922a720f6c16906060b8c0038285050e1974173865b0cb20c841a181ed048a08fc72485f50d0107b61718303000e0a1c2e582850cba196419083430d02407c87385f503da282c32e865b141b067427c4a0b81d61964505813b1849282e82a88d4936b40ac11f49b38022002c05349b19c723b224d7c1c32155264e080911e927b079c88b49238a1237fa486c6d7066d04a620e812908a522c6262905890f702640fa8fb68fb30bd480e47b583be375c7e98214863337243cd83188f5303ac89547a7896a132c27189cf0bde447c7b180350f511e566e4879b1f4636fc33041ff83fe083c175476f80ea01c400b4703a0163eba0c8c30d0e0606446fc876d8afe13e23b5cd11085a18223a5c2f52051180e7d187a715191476171865905aa001c142860889cf132c273443f8ed610fc766450180623f341b085150cf113ee1ba84f3075d125e340803887b701343a5437f83823f3a138c029121909160168e76838f) (ReplayFast.packedGroup 6 0x28400b4d959e423e0410e4beb85de2cba2eac3170ba91f5e7568e4520cd1f565f587d70fa92fae15982ad100528763048650940313146ca49f797d62ecc0678c4293eb2eac5d785a91759097e12f8fa09173287445c49ab826204ac00b49a9830a13e24d1c9a3135228042ed89f4934727dc4d585d113453be613084f5035d3bd670a91029dbf1dbc09e4edb8b961a1c3274dd3905220bc6e988049d9b216c233884c9d7f120477d4ead901e374c4244ea190b2176c4074e9f8ade13e274bc2df1dbd3a562c3858109f1375e6eb80169d17188c742c62109f13a0e0ef8241042939fe2f88b8a9cfb02dc4ba4e7b86c23c9428585111fdd1c4e2d187131af939de00390be9ceb023c0fb83ad0f793986729808e9ca3151c2a684f89523266c4c68a9113392d4e1948b529c97106c2294c5b8592316c54a4e1189f6126a6fac9ef058626125f6cbb5188a033c5f64def9f861cb26f6c3550f79375e7298d2698b716142bf87bc947f049477e48438246210a518c5850c0d289e12d8692915b127c25088ac944b105425b86da943b176c2e888949087046400b43fb87f6210a3ebc2a70fad27b602980169163214c268806b0d761c2c6f781791162090c7f249c185f21c6a458c67f09a201ac42986bb0e1637bc20789ec8cff05940bc406b8d7605e433f8a3100d605e4429816521fa101c7d9895480d71aec0bc867f10a60d044588165146201ac33f8307138127ee0cc8b9c938343f425289fb0b12375c0488a3f094a1d6c6e4814b05f227024fdc4a521fa37bc26b89fb143922c60bc86bb0cfe214c0b28a3121fa230425288b10eb228fa458cd9f116127ee3ad8dc914d227024f8d0b71ed20a2a4f6c8531c22032462248b1916226424d2c0b518b51c9e4e78f510afa3b020bcc9fb10a605e4179872692970694809417982ce05e249ac46712951a661799040876f1cb427c42f79b92420a0bcc179146109a637982ef062a076413482f682f31aec429840702f20edc7da8954876f0c3434c84bb0e1616243448a95223627042528a19076d1a662528a2514390ede0d58a2682f31aec4298fbb094a3ecc26b89350eb60c346e4817913da1c2c2c48b8b0d122a542f889f1035626920bcc3b710a505de0bb81790d310ede25283370eb61ce404d83b680133a0c0044db5864a095476782a49b5f170c73e476d8b0a1db262ec407094a1aaa0f6c4c3016e16740f64a858a7218ba51acde104c128ce17c814a8d771aec51a4a25a10628666e487518eb60cda35dc6bb02d21d424f0c5151d0926fe4d98696931f37840de47518d7627ec17a885302ce1c9e6d783330e3e367c6f646bb8e4e0cac35d4727946227ec7fe875110a61c9c79489548e4f214c251898f0e4e0cdc4f08a330eb630ac81b89c0931f128c4298727066e27843ad87631ca21aa44e0870706691d463a884af10a6032c4df86bb131e0c5404b8c5d1b86412c3ec8a190e42172c51285711b922a347d1809115091d4635d885309460bd42038db48e4f214c17a83331bea1c9a35dc6bb13f628c44298e4b02ca0fd425190fd09ae1d6c6e48f3b12a91a6634c87509c97128c182824302ca43f46ffcbdb0eb628fa58ccdff163137d639e8aee8daf0cdc36b90d28ed3128c26b8df50ed138ce6e48f989c33100c7d946bb8d7627ea486c90d11611aee0b286bb10a5384605a8ff89bff1d6c6e490468d57131435588b08d7728c435d88c09bdf101c8524ded9fba23024f0c31313c1373632d8e609b5f0c5c4604b23861236ba301cb2306bd0b1e163860289d70b1c275469d858e1a72004c2c700111a2e163868a8ea30b1c3a84765858e1d9234cc2c70d3136fe2448cea8ccb129c2ed86649b6b26442618b2e858716741614da98eb61d8c38391109b4b02441b34b3b85f62b6a549ca9321dd1aee51a86bb13212c8e00784208f970c240c082550f952986385878117152916830875a8f6f0fcc61b418d831a0a1a010cdc90f360082362c31d07e602f436247b1895e2912377c7570f461cf45914021858e0c042578fa302963d4c06f80211e011a9659d8b1c868b090c03542c78d4a130c1a287b705e6129437783f3058e30da377c6a5094a130c3774345868a1ec2377c6ef0eb6369426b47af8be229821a2c6a5094a1ebc1fa83449b4b0fcc35247bd8c3644fa352c6a50f79368e179905e9b3b0c5c77541ad84a60aac0d64b6d8b0a19e2543c5ef139e37bc32647198b12375a1a4c68700710d1e0598a86868b0d241a2834716da02d426482c70e3136661d484f88f6305943d8490f8f3637247d1890f0e5135462658e9c9a830d5c00b4d2f8bfa2e2a651c0310b49326609b849a990319ec385437386e20dcc276800b06b930ee29b828c96db02d45b6477f86b23f9c28a86708e3b1c743bf4c2b9b9e0ad474b46a58d4a059c3d84c2584aa421a5b3c2af1b651a963528b6696db0d141a384c91c32055a352c3170f5e13241a28347016a3f7436e86a507ee0f725b4c5750fb1149e259852696cf05a43db4b6382ae2d866cf871f16b91c667a1871896b3133c7b14b55860639321f0c53707b50b0e05b831507ea130c1f08c37066e0b0c7ca87588c4b26543124b53a056058a5a8c3e71089298612a8a60969f1d0c53446ef868e0d243774b4b860202a25a3c57d09f12d0e25a8678967f08f4041904e9673)) (q (ReplayFast.packedGroup 6 0x38b2553c6011bea025c5024a95899e047c5a943b589a21a2407786870be219641da844b099e0ca482b811f20a62d4a536c6bf14d9261e4fc8467140525f65538d90904b12e40ac43b58c0220c4268868901de1344779816b023e133c7fe902507c21a1c73f85f112fa0ed430d876d104a02b4861898692fb03bc26886871cfe05ac1f0897c82630c246e0412b826204ac6eb47f786260c543fb480f83c613e23bac76d157d1806268816b0c020ca407780ad03be0c2408f8ef3099e2d4c0c58775014608bc10a46018c0213440778775101e2a542d1872d1d9a2bae59387bd0bea142c32a4a9589a203bc407816b023e03bc2688e8108aa106c54885a30e5a39e41b5834d09f12a46740841b023e115473f86870c9e194c2fa852d09f225fe2d1872c8eeb25fc268877502d52a0683e845487cf0f9c4234a798a6e14ac1d24a2d80ea04f24bfc97f0c023b324c3c33906124334240845106da39bc7298e7716452096322882492ff1344077816b023e3bcc267898703be0ca45a980ad01fa3d64117897e930f1344207860107e6168c51689871afa28c62ce8800930f1344077816b06121a1c2f89053130e39ec05643b59d7e0ed2516c84d08ca20f24c3c4d10d0e17c4412cf252195206620a844f00ae3a72407c4b7082a05ac09f84cf1bde1054080811f1d0233ac0338b588faf3f2403b8f4c8c0313440b586010eeb03bc1f0c4150202047c7408b5907c204f2300c4d10c0205aa39cc313113918061fa84a5066e1d7435f860107ba03ba300c60105e6129419b87630d522cdc3ad8dc921061e6c2688689130a1c2c5484601894a0cdc3b186a905e603bc612910b06651706296845487bb0ca4779811f015a40ac05780fd130e04f21dacefb0ca104be25d906c81df03bc09784a507ba201422b88291b221d6c6e487390f36444c1a58827074e0f9c300882d1b9e20bc18684b9076a15c42e08df88c03209c40280eb1052130c17c852315b620ba22bd12f03550f76268816b08ae1dd420a812f094a03bc6c887590ec63804354875314f202bc30083630fae130c1d383e707b91f5e1a588468eeb04bc22b8a9518d1115e409812f81de115c09784a5066e1d6c6e4834b1ecd1706268868888af04bc1fa84a50986135c3ad8dc90e2504be09780ef094a0cdc3ad87631b921aa48418457069626e45408a2088af129419b875b1b92420c09784d108ae06ac2e08f15142d17066e481ab0f3617046e78a2e8b8337240d58a2c88af04bc4e48467137904be1fa84d102d6170407784a50eea1f5c26183370eb21d6c3b18e011b921aa409790831b1e06ac3a989d901d6115a3ebc30d023e316a3bac4a5066e1d6c3b18dc90d52420c3a98775082a0d2c7e289da8eeb129419b875b1b921d8c354875303561e6c26889df0aaa187c76d9066825f187c1938995025e3f1477880af03ee3afc20d836306d63fdc79683e30eda13e416f85950add1706268816b094a0cdc3ad8dc92106363c07585c11372115e08f852309761c2c5c58f2d0c8a115422b813c8b83129419b875b1b92420c07785c1069626e22e0c4a5066e1d6c6e48555094a37246c7879b20ce109c4de40ef89a203bc2528775104a20141f684c309ae1d6c7c68dc9035620a43cd82f9146220bc2e08319096e102c71c81128eeb0fcc268877501de20643eb87c708d61f3a3ebc80f01de206426884cf0fae0c3408f8e79082a12e45ac8e9d070e14dc4ca8e8f0d1219d254ac75b1b9206ac42647d7894a130c26b875b0ec61f5c35484150ea60e1c53cc9951045203e0778819101e11ac403481981de204c25284d10986135c3ad87630d5205ac3a98dc90356206420a8fc51045206640c811f1c2a3bc2518c30d0bde148c54a8b8b1e8d03be26880ef02d50b266f682c88e2727e40d589ac8aab272c0d58a2e82fb2f7c09e40ef89a210441fa80ef023e05f41648b59082a3d3429b83871e8602b434484f106522ed42aa8713071e35e20bec4d101de05f4344870b146239141948387015928c61868481083619d45188df8870f047c2678e81187611420becf4b070d03be1fa84d1082205f420a8dd3023e3a045ac861b01de0a34834871282fb05f4575870b14f225f2574c1df15d12bae0be84d10822047c53c897d1716162425d8b2703ee0f4c05185a494f3047c267813f03be0ca405686931c2a3e548818aeb08a125f6780897c82fb0fd426884110d0e047c0be84cf1f32115453c84510c363a542408491083a0f4c0518b530b4a2af43894f9989a21a1c08f8f9d17be013409e417d89a210442678687023e3e6419480ad01823e74228841d16a60e1c015817c9f3b0dd471684f509da186c304864c9f33134434383f50e263c062328f009f2b056c22a4c279a42309c0698b9a9f1b20b423588249ed300bc7334f6793de29a44d64e459e9625f2424ce4510913d7e1fe86aa9eaf27e44d6904b14093d4e7a9884c9573028c7ec8ab89d4300ac67740ef81de35e41c783e11769374e08f8687061a316a424cea110911f5e6e4879b1ba61f5c42581ab10213d4e409904b10b907e60fc88229e9711ac2328a2c9e8726543134f3b82824302593c645164d3cc620d8e949e5b0c342f68b6c9e2f17b427c4f099daa04f24bec9eb12fa42745034f01942e27e484e898c9df70c342a3864b1d5b1db433c4dd79bae) (ReplayFast.packedGroup 6 0x11c26880e10d02168c2c48fd90e5a04ac2bd86210c4613e42a8818491d723ac03b80e08aab2ccc3ad8dc9151a1552475c5a701de091c07088eb027a03ac4d484bb0b12168c39689f11d66152c83649f197be2a9a4d4c0ef02ca011c25283370eb21d6c6cf8dc9094a05247d182c11fba371a0c1c00b030606c2475c123023206c40c18dd681c30384407c4d108211abe16f81e31d0a0a9223bc41b08ed169e89a80e0836337c42a581b08af715ec1524185830a37c22bdc25b033e375a111c18113e108064d98137036213d4297833b048e0c142bd8df11d66399405381fd002a06f20a3c06f0d5d0386077833b048e011c18284d10402051c11185a7033e169c03b80a10146210c09e8dd7200a038415286810c4212ec7ef45a780ee02840518843027a2a9c83b8bdf14f2169c0c08fcd0e5a3a6c54d4223840203bc123807710d1051e1008077040203bc12388690122088c25283370eb637240a380eb027a04945e64223874a00c42a88360840303bc123804709a20804111880f004e01bc09c813b1bae3bcc7d0825b1c2a115434088eb1715203e182807300de04e409d8dd71f420b7c6ca46eb97161a02111c8690122028c05084a510860cdc09e875b01d6429a100c0ef048e011c18284d11c2a080411186eb004e399419d8247060a3e9c0f080870272373422a86230d02168c3b68e6b0ade26a2375c4d10272115431086230d021db410c821b030a203a111c20100de080409c8aa6840338541fa813701de091c18288690b4626cc3758125044611542b8820100463b3a375c247036214bc3758df08d5f04ec5628dd688ef188423b4223848e0c14092813d005a3b5473580150302040a0e7c6af0865011e0778305008e088c0e7475f91ee3da410b4517816a02dc44641cf808e03bc18281cf1d1a13443af9009060a059406485a31d1a37ac28b80770e5a103c43489b31ce11d7e1fa84d10822073c0238d208c37195413283a4839f03bc12381ce8c03186c7fd4265805643ea027cf19089d011e0778305008e18040ef834504860c844198a3504ca099c101830f21ca1a5c6ef8053009e065422a8fed042d0c3e12181df060a3dd447b4267946a0c840ef83050aa61d7c03b8df1000e08f40ce80510e5a37a427c87bd04ce0baa132ca3504860d140ef8305061e26fc47b826504290c3e51a8553061e01dc0038df0946b0c84121834503be0c1454b853503a237846ef859f148e1ed432e8217014602840ca8843033601dc4cfc13d0be6375a0e8ca970a6a0c84121834503be19f418280e9136637846ef859f148e19747998217005e2abc563819903a1237e064883382ca03ba375c2111a35180630081ce8dd3025c466453387ea14ca300c04701de1344123855300ee07540c28eb30af619f418285a30c022f3445f861f024a1c3c12e813d08621822300c3a5081e0f1c39683c50f7a086c22a90770232394a2a7c4ed1b79011e77a80ef026e011c2a7830504860c84374860102ca0d140ef838d00a23be46f482ea8dd3077c0258079005242ca300cef50642090c1a281df2192048c09e8bdf146a123c573454f808e073a299c4a510da1aac46f41cf8f164022023c13701de091c0238321039e0594187853301460e340ef8b3f153914ce182875f02ca0c840ef824711ee29d4741858105d61ef41c6805d868a3bd4714805d0ca10c3e190834503be091c33e8305061e26cc733800f0af638742a781990ae2162c01184f704c23af2187c32103be091c18288f714ea3a0c289858b05d613dc0cc82611e6a070c08c813c839f0c840ef8247026e0c1454b85350336030c18780a30142375c42185f3039e04f474a8be11b710c3e0ef8e830f6a349c0c181cf002d030e0ef819906420d1412381370cfa0c1407481d10a9e01740618db883a315ec73280a705d60054714830e81d30c840ef830511ee144c061c5330b15011e0778247060a0744061804702ca32d473981c30429030e0e8813b03a201cc061806f1bae046420e80e904b62a9a0e8c0ef0e1a030c077824709a20744324854f133e024405180a1108604f4075884306be3a7425f83f5094a448426b41d1848e04dc1828eb303aa15ec0c281d1014207f4421813d067617cc6eb8103033e01647b18455091e05422f9c1410dd10746123899e818703bc123867d060a17cc2a78abf03a2030c3758f490431030e2f98abf03a2152432480ef10661344209867d094a091c182816500e601bc73580c306ea310422a888d020a180255fc0ef02ca032426880ef0826091c43489b30be6192455f8e2d08a92afe09283dc8be703bc123857b157e17cc30f8e39212117ce32885f306b92afe07782470af60d6a553cbcd1ce2115228bcdeb204e154c84885170f7928d61908305152e28d46f08ddf1d7a392251ac32103be432454b801314692a463de865294db0d0407745138436144c10a499f882221a24c3cdcd1d291dd60e78e948c9b077c0628697001a085410d81991ee5180605a8e4082a31ef40a8907287c329ec29790451de10f765e686490a5e267c22a43b5905a205441481ad100903be268816b01de0f8430089870c0220c41da80ef09a21294203816b14da0f721dac4d101de0ed42d1872d02d62bac54843b58c0220c40779025076a2a9c1b7c5f11aaa1dd4240847f0c362144326836b06de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70e18a8317111906f618a880082b30fd41f340ef9c1624ea074c57514a9030e18a90bc812715d44af405d875a4372023c2f910bd00be077830505ae090c190834301de0b5c12181df09a20d14023802f00ba27ec340405d824a06940b283210346097477a8e95146a1a5c47b402f85ae03bc02381a504860d140b2832103be0c1426881591b9a0174340876d11ee085c8728199005e231202ec243068a059418281a30c9a0742023c2d7008e03bc268809300ba0d140b283210486077c182868105260cec32c8b9d11ee0e3470e90e501d2048c6f0848f038501761a281650cfa030c1018f53082a01740a1848f1bd20546421805308a101760b280c3071a080c1a283210486077c18280e90b0e05440de90e5042a0c3c0ff826700b906f66f08a5b04c218b422740e98642090c0ef830511ee32ac4c790e481870d14190824303be0c1454b8a351bbe378429a81371d2a1ed455c8217014206544d788430336267a049c0ef05ae0d140b2824303be011c18284d1081e0fcc0498681018608b410189bf10b6199c10a8b5b1a79030e1218305152e377c6f08aa50f6a3ccc0de4093868a0594190824303be0c1433e80c3045a0e344df910f0a26024c10a40c38cfa0c8412181df01d228d44d980c3219106f619081df060a23dc65580d7037905660118159221d02f640080bd0fa506163cd81848a1b14b4227418d831a20021e5c0bd0ff90b5e0778165008e0336252880107e61f4c05e80cc853b0c0456d40cd8fa6033418e880084e300ac1b0418d98fe1f4a0c2cf6f1c65033650087d281630fcc2b1409384e207fa023c0ef01622ab402380930a1a033441980c900ea01c46eb811902762b147f040cd808e03bc049850d060a168c3968a7b20120494066813d08aa0d2c702829d17be0634745404781de0fd42688411008e024c2ae80b10a1a1c2c6bc8165019231140c285410a8602dc4bc40938162143402380ef01260594064824700ee0594385860b184e02441e583e5118606041a58554812703bc1828247016214340b280c906860b5c16c80930a66156a2aac4a50aa9156e06484d10822309a299c139027601bc7d08dd68a1b03bc058816501921344207850c81c3038422a450d87ea145c62244e5816e02d444444138256155a1d3cb8d176d0a7e047829f04390cf61378c628387077c6ec826108a6125417540b189a203bc02380b103860cec0b280510d2e0a4c47b433b952e14d41a2824303be0c143408ddf052637845c58b9d11ee085c30381990126066c05089af1c1e210c09e41c381de02c4190824303be011c18284d10402070c6e681a5067608b43b686808677070c05880ef03462a5c18282430402077c1908dcd0f6a06640d2804709a2167c3408ddf0afe085c0178ac6838703bc058833b045a02bc121834502ca077c023830509a21a0433389bf081e0fd41018215061e2d6c0e1833d074a34f41b18a21074e1d0219ec1df160d0cee05880ef152e090c10083450642077c023830509a21a043498de104c2035c3da42719e8a0982116c24303be0c143af4201804629d40acc5711e65051e2eb88ba819b115429c8e9a816303340a380b1008e03bc268820102ca03241a0840f045a04ec09c807100ea0562116c40f06821a045c5839d048a08b47f89008819b237c06641b18a0e0cf2095c36b0a561152066c3f5025604e409d814700e201d407783410162011c26880cd02b3375c7798fa105be2e7434040cd825604e4077814700ea080419d83410162011c18284d102b23e9c73281e10b461a04138869308aa1714066848108fe1142066c0cd0a5630547564159827201d419d8341060a29d40d885a30d0209c422a845108fe03342958c1516da155a066c0cd13fa0564792427186d60e6c0668d1b1ee607fc12c876c836301c403a8491083a06c2100c0b101de059429941b19cc21dba095c0ef068202c4023812b07ea33f40d884e51a2d04ae077834110d2051c058804707ea33f40b284a50256190468b8fd51dca0d344d941e38836299a0c1c4f10abd051e40780ef0162060c0b28a6d008e14cc0a3855d07ea168c0668d1b00521624677418389a210440778a6d0162011c0b2818307ea078c67e418387ea12940c1846b0255078e0d88d170a5e156c2868113036a2e4a0d8c1bb17250616252812b0a7e236443186c511f1060e46c86ab10c504ae46e86ab10d502c6077870d0161038620d8626816304ac03b81830256038420a80ef048e011c18284d100e601bc09c813b1bae33ac7798fa106aa0b7c058841107ea16242d1821704e2346a0c1c0e1028e12e40958415005601dc09d84330bf20d720a3c04709a21a02095c0e101de0cec123804709a2051c0c18681171616247ec812b0af6188c4bf85e6830703840a380ef008e1344123818312c221a20c1c0a30142210c5e684550a723a3c375414781c203bc02384d1028e0cec340840f048e0c144348125006239942d1819f027a03e40538e53010e37340d084b90eda19e42b785e6828f0384077804709a2051c0c1833b048e0c1420788691cca1a0432c84b90b46061476a89b3036200540f0818104220bac7148678830b12e420a84330cce2f341d2854b0bce3a3c0f18eef0add051e077824709a2104c100886881c3169c47580e1024a01cc0a340e191d6169c077833b048e) (ReplayFast.packedGroup 6 0x195c3ab87990f421e8c38b86f50d4e094438089670291061618188530d7601ac18c887911e2061484788ae8ff7212c23388588fdb11ac49f46018c02030c01787ec8ff31f4c79488808fdb22043f1cfb50fa51f063ad8b328f6733f41a08d468f531fb423387ee8ebf21f423388768dfb135c58e875e8dc71b746cf86fd0e3e089a300c36f079312944be436f92ca088e1e480c3103a0dbc111888d098a128c18c8801080e135c3ac87a91b3e3b144b6436f8446267433e8c2906de263422c899084471804446865f098a088a300c88d098a180426284071f66247a300c7ff0fc6198c35287f8880703f409e43eb85e60c5c60143c9903a213c06183eb11120c0c3fe83c91312100c48d8319098a128c371845f09ae25e41fe834b1301100e3fe84c50c023ecc4c08403069625e21e4c3c908b20c62371c7590eb6367c5818ec504aa25a21f5c3eb0186213c40e87c1098a0c0c25186e308461bbc3d987e30602101c26b87590eb6367c6e48b0304aa245418d8735058e055a371c6e308ce245a371c4670dc61fea3e0c7c11e520fac43743ed87da135a42fc73d07c10b1e02082c70291213e061884f10be2664262846108d6119c4bd898b0696260c35283191239217e4cd84c508c2217c412806b0ecd217e230846706321fec58f8916909f2224445846108ce22144128882903b030c2254807824a188c29d84548f53201c3ad42239002247c371899c8187088c061816512e9198e25d864c87931ea43fe42238792030c331822306321304252840709ae1a6e3ac86f90d35088e1e480c30446198e0b2880484470f240618165156a2482103c76702020c2410382228793030c3318165079120463088822879320c4268868914060fac203824b1276348404c8f29030a15e45ee8a050ae227bc1e48dfa8cc705940618831102224ec0178fbb080e129426b87590df239f433148119e5206144788a050ae227bc18585f115ad202e53c862e840f17f487982071b3515160ad8544901337247d180eb2079201e18190308fef0c244d747f58976162415f41ff811e2b620f8c1e11a4d030e4b0896512c220044b080c303e207fc18c846103fe0c6425283370eb637248418981171617f422c89888fcb3ec484147a99f6a246a0f8c9610186266c0f883eb88c20c620f8c9f115de1d6c3b186a90f36244431f8334824f253c23289408187030c40081f1063213044fd40c383e20c6406183eb12ca1304093910b1f1d0fae427831883e3030c1f58801102612942f8830b062a0bcc547833301d61c841458dc90de605cc85487f30abe0764423885f03e10fae16181ff9f6a247a0c2c1d903fd03a640e8b36818703a406183190982061440882f515b6202422f8459100e0d2c4054185909e2592061c0e9030a1f9440887f507d636c4061418581d20b0c4b18f29122503a607489b512d628d43fb82f506661c84184832b0f5236b40c24a3585ea128c18c84c10656101c05484d70ae21d6c6e4879b2092363c488824d144f03ac2e58a4892d703a418c84c112d61ffc4fdc4a505e60fcc597496b936a1304427896b06263e3a427c4c1109d27c67da891c92c30c541798af6909f101c17984a5165d03a6195824b01d2267448f8f29100103a617984d106561a1c18a83330e4237244df84a31efe03a442787f312922a3c20384271a4225844a849bf92be3edc42e49b5861204fc1938255157641c48398ec0867f186419f49af8bee045488e86550c9e09645df49a9869620f24cfc31507ea30e24c7c3371045238e08b88e292ff15c482d469585de195c19987210d2a1c7c6cf8a0b099205540ab8021817201040104923a0320cca47cce5f06aa3662007c00f001604ca475cbab07062e8a46fc03506b923763148e8f0a6e2d6246cc56b1c91231612d80f91eed230e12a90931dc9217e2b88ad685630ac442f42bf8616446c15f472787a611e61ab83ab002d09a658a8726828b3724882814508f209a245dcda102a922c62648154825f160c097487b833e07842eb486385be096452345b18a823dc41ec85b08d3312b434c44138826157213cc0f304f1217e2a08a7e8baf03dc07e801684f3175c13c41718a8205c42da85990b2e13aa419c4af1efd0dbe812836e901f172c0b847e7855e156a0b8c43d0c8505be0b781710e2d062e0c580168f6b12c4219479586021e523d3c4ad0af20274705873b07711dae0ef8325144d0b1e06f82c68ed3174c15a8e548d8b0c24362475f880e1f223a0c2c114e51ce670587ec8e1b07942ee46eb85e20bbc494412784aa0c9c09f869303c20c2483981268d8b060474146ab9c161f9a093c5f120e217ec76081271e191a5e18b88b48c5b18b4423464d8cfa3552316cfb5129107d62bc81f48c4f2fec6c841f585e22bcc16281f48c030ff43b445dd864a39322e2c09d0f7d169e79d801683eb382c04e81f48b0f15d42bc887e8af717c432745639c1624ca2afc09b013a1fca1f0c4c3163902f628b80bc87bb0f841ee43fb880e0fea2adc31b1b451556300855c8a6709fc73b451386123a5a27fc31f16a90ec600f83b0845b1904116443f8cf61e9a19dc3170e710c6601788b0861f191c49142d7a00213fa149c5150ed5099e1808318848b0d041224261862e4172116c1b7087d085619489b483ff0bf443d41c5836e07120e8c1b50bb9)) (q (ReplayFast.packedGroup 6 0x40407e84a507e62ccc3ac8d9f016103de032813d005203dc0ae8825020a066c25283f30e6a23ba0cdc86708ce21aa0aec4d100522a7c02a40f789a22a7c5a68ce480cb13440148a9f02ba01940808135033641d2032c06509a21a0407b903d0bfe3b945a6817a81ef13440148a9f03390196032810101ed0196014910100c906765a689e105150196252806507e640f418084d70b9642120cdcdf708aa431483e84f12045061e6fb85dd035d015600790e104ae01520bdc17b074e2e820bdc17b17aa337a0bdc1b5171a33e20aec4d100522a7c05686811186057408080fd156603da0aec32509a21a041a1825519ca04f400381250d7613f41158eaf16d610e459e40fd834603042eb40f787e621dc23380f680ab015409940fb969a091207bc4c30fba3ecc46940ef8ac6276a060c1430e1902c643688ef21a61f82056c4d1005205aa032c8d51f6a1f7a014c0650182059426880ad027600a441a80c100ca09540cc8165015a00a4783908711c20bb42e5817908b2129442683370eb637243cd8661137d00a60cc813b034a2aec268868501620a2c0148f390e723ba2058c13b023a069455d84d10b7a07ec3128739145a087c05840ad80ca04740d1813f027a03ac07b80fd0bae2d4c0f2848d1b6a0bb463484a50d41019605680c1033605942688065027201dc09d80730e7203bc41a81650182066c0328139015a01dc039873901de17d42fb827081df05e4268840b0d0a18a40ac891c80cb02b40cd806501de0a2481389b1213103be0b280ad212e1ce40bc819b01821344342896480cb02b40cd80c102ca1344077891b0bea17942fb8179097a03ec0c386770aa60a442a484f900ca102c09a828080cb13447ac813d0a3a057478c83f3081e15ac03240fb8bee17d4194813f02f6192c0ce81d5000e222a077c0c103360594268868501de047c2018738815b02b40ff828d0bf603ea146c19b015a3c1c13280fa85030fcc48e40fb82ca03040cd80ab051203ea056c0ad05021ce4146428181fa40f207dc59101f502b60cd80ad0e7203040b284d10d0a03ba056c0c102ca1344342819b065203f405680ef92ca05e2056c4cf023e02b45168387082a380c07740fb89a20fcc207824f1af6242407d419b833603040b284d10a8a0a04366813b106b0a2c5a286870ca91b3684b86cd02f218c409f84d1106e409c55e86550c9e018c7ad8a8907e610446be8d81176a3584292845919c22b0465c8ab102250a060cd85450d9a0a042fdc13b051600a42fd42818182066c0b285450d9a134414085fb205a0a2c07b8687115e093c10a45fb83263bb44258650850315140b280fd0bf60ca409e8f59049e43620c3c187050119de0ea817b119d0a06194813f000e0a0470f8283127d1516060819b0bee12942e5816503fe05e422c884d066e1d6c3cd8729145d0a26268816501821a1a0ffc11f0e7203f4015813c83370a2406081ff212e1ce426190751eda151425286770336005a39ccef3152919de77f884f012212943ad8dc9110621e2144c1ff05120a3683a810120790a260ff8329023e02b47798a9501fa04f45168f61051507fe0b281ff0182380c83a8329099e047c0568ef3152a03f407741ff83fe05e4230845f069628420ffcf6d06ae2a52077ca2d051a0382060c6590616030412a81a31e3e07940d285d70511030633b85f10182425c1858739015607fc39c8677018203bc2f8909702ca1b340bc883f08be116441a483f8aa61944425836081df0fd439c80ab0cee17c4060909702ca1b340bc830b08b203bc0ffcf6d1586040408a854516a6435c16f81fe81df130425284d70eb637240779083142d1ce639c86770be2030484b830b15ae20fc0b286cd02f2218e22c884c8e730fd433b85f10182425c1858ad70e7220fe7b68ac30a8a2d4c1e8884f15b11ce60b286cd02f211642608fb312a1030633b81650be21b34060886307e63c1c25281790982135c3ad8dc908b21ce441f486387ea030433b8f0702ca17c4366817908b2130425284d70eb61d8c6e486a9122e240c56e80ee8183059433b85f106160ca40978b6f15ae093c12b8863017e030481585d7051600a47ac46cd899e047c7798b5301fa1b34145491b8652133c08f80ad1de62d4c07e80731eb103be07789ee922f276484189cc8d571aac413467782ca1344344891702f2246c33b89658c5213441f9840f1b063abc21c8d608cef0c2c25d86750bd204bc33b89638afa283249fc2eb03ca2b6409e491d997210f46c1491b82ca1344344824f122e05e475786291111245e267811f1de62d4c07e8f8302ca093c2688689122e0fcc7f2491789a21a2418584bb0cee19d42be85e91f7a14ec08f8a808fff20843ff8fb3126124563e98faf1101244e1d48e508803101c200883a922337dc85585dd8a721152097c4ed09de04ba143c2550bba001c14345458a8a40aa480ccb908763582445c5e50502222a478c4811ef917ee16f82d10bf5233e5428652915f2a24327488b9c3e404a444cb0b1a6122162a5855109f1057609f815c91071d6c6e484a51f5e2a344af4289865204fc75e8fbd051121e654691050fe121de48086ef119d0386070845090df0c0c6f9484f83ca349a425c4f109da18ba3ffc407104118062a981d4830b030c1b7881d0c020614252890d10a51ff617e81d9063a) (ReplayFast.packedGroup 6 0x118442d4127898207fc0b2812704a212941f980ef1f66135c49d876305861aa448f83350566066446b425182ca09444188961100109460bd84c103fe0594093811d118a0d5c5a98489048b129401483f310621bac3f984d70dde1d6c42e8dc90bde05240758cea843f14dc75d4127824e24ca0ffc165098203bc0ff83f5094a3ecc26b87630d521d4c49d41ff81de12942608eff0ec61aa43a9883083f7323421d8d0883e732dc21d8d5e83b31294313419d943206aa0cdc3131ef105ee0bd819b02f621320cdcfb512a105ee24f817b08ae00a40b288051f6a24820bdc17b018606ac6e4875b01e6127c19b81bd151d05ee0bd849f0052024c0778dc90e421d6c19b81899436061e0cc87e082f7127c01480931b921c843ad80ef0ea6263a077c02910263ed449440938356204c571892880c709740cc82a5181a0694167893d09f217b484a40438a3633ca014c263005206140618063012603bc22f804309a21a1c07b85f71e0e409c45540f788b222f2049c2630052018c06180930ff22332031c4a504c600a440e82630052061422c830301ee03bc021822302f63b2408a817304a2076418e80630cae0bfc38b86f10e01018e031885c82f70c0c3fe8a2e81ef098c0148223121a1fca077c26300522074049c263008600a40c284350c9a121c331867d1c7e17c432c864f0caa142c28d858f09ee15a427f862e8087098c01480c3008606141228263008600a40c280c302f5010e25282630052061423080930446010c07b82630052061422f8461044603bc02140f7863a108c260806305fa21640c3875681df1fbc4a08f5f0696251a049c263008611bc2fe802904460c7408081850982118422f903d033a055436c8d9f1b921d64252804304c600a40c284c10312135c1fd8fb7069620e2031caf91f2d010e1318029030a10d406188b7033610d426884611506304a014c4d10052018c04980ef1e0e07cc35d84c1094a010c0fd409381ee024c021802903fe1aec10f82458982118458f87ce843f024c0ff86bb008600a40bd41ff894a024c021806300521d9c03584c103f73c443ad8dc9122905ee230887c8127018c4128043005213440bd8092830f1e643d18d9f0d4e061a056c71f0e423724056418782aa02b66cf865702ae05bc1634043898a3c4403180ad1e0e066402184d100c602b478381f30d761d646cf8ec50eb613140c3893283e7040451289b10aa601dc72e813d089a103c1d2419d820a3e4c4ea418989ae118420387ee830f1e6c3ab87fe815b010c01484d10d0202b40b5417b8d0202b2021c0630052134402180ef985205aa021c4c51e22010c03185fd1b362bec12c818921e6258c0774127963e208a077c063104a1d9c03587591b3e3b143ad8dc908de03ba049c873114e2bd43e2406581262522031c0650052018c440406580c601944a8845912a90196252819d00ca1314031812712760fac10f8b1d1291049e2628eff0eba1dec3f9840703fd01960318065033624d40bd406580c6049c0ce830b0cb23bcc03281a301fa03040928a2d002d01962528063030e0c6c03287a8825f0bcc0ae4063805207ec252819d04fa018c09790fd048a0cec17e87b6825f087c0fa88b480c709f401481fb033a018c331812f1149018e0fd802900c63eb435288a080c7067413e85f1005207ec2528e3f0cfa02ac2b8857b157a1954031828101323ebc5fa86d10dea07cc0b9828b026a04ec5e483b116f10a063e490f90d4904be331812f1146119444f427d83f600a425289150fa6372420387c0848b0c2c32c80fd0f5d07ee52881fa83ff17c471f867d169107ee0fd84c5163e2132097d0250be20c2c0978ad70afa1ef4728865083f706740fd84c50d4a2c7c0ff421fa04a17c4185812f15ae15f427c87bd1e2507fe4238663106107ee2628b1f08ce216a0cec19d0fe60674377885c815b21bc05641a780b642e20cec19d094a3ed44af84c5080e135c3ad8dc90f363e8c394842712a106760148fb51101057619d833281f7187c51f4043808602b407d810121e617f481f828a81f73b3402180ad0cb20c2c07d819d02b905ee0cd895282bb010c02d80290ebe02647db86d10d7e0fcc06e40fb84aa0572056c0ad0052129407d817b034e13140fd885908d620ec1a5884516a2332a0fdc0fb020202b481e85cb005205ec0d384c5094a441c3d1873d1dfd069e3e887cf095611ac3e4834b0f8d05ee07d8101015a12943f887ef060211ac81e87e90b960d2c33087eb10be1e8a07dc0ad0f521bbc3fd40ad9f6a069c05680fb094a05ec36b8930834f00a4252887f02f705ec3a8419d9f6a129436b8186824f049c23387ec83371164230894e830f24ac233892e81f70c0c07d804282f71e6c39485cb1011057607e8fa481f7095447040f7865602b2058c09b013221d2036c2f304c101961fa80b5140101566fb81af0a5e0e92021c4d10052010c0328659153e03f409a80551bee061c0d3845501c241f4747847f04b21bda02ac043020241d2021c13d016201942688029153e05ac190806d01ee0d0c0218055024619640d7852f045605ec13e86750ce612ec28d40f789a200a40b5813d0052134454f8065016201b402a812311d203ea036c3210cb209540d18f8719ca40cc2f4806d0682010c115406d80da252a058c0650cb213440148a9f01ee))) (q (q (ReplayFast.packedGroup 6 0x115c0c2819584860c146ff418b880613041fa41278186100c26084a505f20c74066ca2310ba0a0457240c381860c1c05483210126090c7f9840308c2130406180a90126090c18380a910b6129417c840709ae1d6c6e48a3314e6024438c8a208187100c23084590186116423084c1024e0be425280a9012606540c582891c12033425c85ef086603ac0a483f31f610336260886301ee03344fc4195894a279c501885b019b0c4c54540c3898212940a781a30126033419681851526030a066c863019a27e2093c40303da130422c845f03fe12940548093061a077c0c5811d07e6135c3ad87631b921aa45199113012203ac09e8127097603a42c48f2d1412087403a80770329049e08e84a5222603ac09e8a33012202a4049828d03be0be40938a73142e281c2f780750ede435c815808e83171f4c45e832d0dfa1d0c0c541ff88c210d483a885b0126081c074809b144107b60a784c50126100c22c81ed1526213407480c283db061407489f88347280c549885a831306942054127880613040c28189015103de22c89de819b0c5c2608a8a818720c43e983e70dce211a054c403019a059407b80cd098202a4061897510021194049899d094a3644074875b05ee261207bc0a908b22632074c4d114c102a6066816501260c6407b80cd018603a4054899f01260c6432f8263024e3d4a054c0e9019a030c32f80a8830b061441840e981ee033406180930632068c0f681ff019a030c25282ef01d107fe42e832d03fd07b618a8319098212945458862834703340d1816503d9081e2528a19146507b604984d114c228120d1c1ed01260fec18c40f7819a030c13184a501260c6426080f7062a2a2c18c84c1094a068a0f6c165019903de04983190982033406180f702ca061684489ef094a0a0451940f782ca20c2066c40301ee03340c2834b08be22aa07bc403030a03da066c1ed08ce43f40668185116a088c58e875d0ec61dec35486e90126101c237820721e62274436857115ba3dc44548c291195088e44c8291116907b60c280cd115a119c87e86fd0eb21d6c6e4829d044638040f688b4853b22640c5ca69116906160c5822318ba0bec0c284c506de2174093829d108d0dbe014846f1a5e208c42383e702162bf217dc84d093e25f4111418b880611e40c583c909422634235899d06de101c25184c509ae0bec3ad8dc90d7215c425b84d1151a12ac3ca446b894a11e41e484a1131a11ac6148461133512861b78407098a127c52284d688f331741e4c3c91001062e0c58c5d06de1314148898488d70dbc262829f151625d20c5c4c503160c764238b3b1025062e400818b08ce214c42e885b063a20c46148862863b211c26284a10347204c1f38bea8317119c230885281830c2406080fd19ca068c0c540a985f2129418e809306321304268846b096e0fcc05484bd09ad11ae049831909822cec23c84c312dd0c76049831908d60c74261c69b15dd12f63ad85711b921e5451984ab8922369223cc82f1676209a235c4591051119e017809288cb128c1fac3f51b52135a22bcda915dd102e0ef8243060a23dc887898688070c640494401a1a641fc4e943fda1b205f21fdc45913f10fb6408885a87d73b0432943e1816a0ec606c8f3d02a50e9e6cb8a32870f310c21c8c3286870f4469342cf859e43fa19bca030c22274a18ec36f209625c216cca05053a27ba164c31b062e27420acc1591a810b1e25b8726853f0c5c164428d82821daa144c13f15d10616131818483e302840f8422384c6088a133c2df053d067638887d682ff0b6435740ef8a0a05fa049c0ef0512024c262819c81df024c0778289005221c443a82f907c21d6c6e48a732085024e133809305120d2c4a142678512099c235895c84cf024c1468c29094a12dc144845f0d76130c1f6875b04ce257a144c2c70512129426283f31f66135c3ad8dc904a24412163c2c70696024a163c2c71f6a20f2163c2c7051213143e642c7858e0a2423584c51c32216a163c093051a30a414484a5098a100426b875b1b9226fa144c0ef0fc5024e04982c712a10a061fe8fb0833b0a241404093858e067426287f3093e00a40498303880e3ec20cec2c701de1efc0148871093e0672163cfb5058e213217fc59d11190b1e7da8029058e204a176c05100a90b362bb8a2285930c744ba42c7894a115a161c11711890a4653b8a68851b03bc22541598286056213ec4b90865038e081814101c509160d1832511c6005a0ecc4b7086610640bdc35716a5056625b84790935047e20a84cf023e114474e8537027e196472b83a90bce0d2c1c38a6713e60b3456b40ef81de05640ec8fb509860a02077c16502f603bc0bc8415048a26541a58386848b05ec0778179099e047c74e841508a2091425b81d9027e23743c4834b19d63a941c38f4d01fe03e476c83bb10d22d4c12542458cfe12dc09f84cf023e10542288e9d059219741d48ea483b31fcc0ec8159098609f20ecc17b01de214c0b288310052204c122885b056a0762122c4c3082a0912144c7f307fa2522140c4a500521fcc4a48929169e135a13ecfb3094a332c423412788be26a2077c12707e6130413e84a509ae1d6c6e480ef14d218b213ec165024e0fcc26084a509ae1d6c6e486ab215209462af8846824f049c0ff84c107e63ecc230895c83ff) (ReplayFast.packedGroup 6 0xd720c4c32102ca2fdc0c481ad02ca091c0d9836f03da0c8418282a903be11b410e8b9d08dd0aa60c482f7013e091c0f6836f02ca062410e81b301664144154828083130c7c0b2824703660dbc0f68321060a2fdc17781df05020624102867d173a07fc1008207056e1504349837119fe02bc4498585156d06260b2821d05de0c845fb81ed060a2f6c35e82cb0cbe07b4177831f031211aa177c165043a0c840b28bf705de427c04f836f0502091c0d981ed06420adc0ff867d0f16081403587072141091e11280bb88e205941b781ed0502087404f80bb040e026c53486d10d7e0d1a05dc36f05020be4238809f02ca087412381ed06420c1423980bb05ee07fc33e83f1040911ce238809f02ca08741b78281019207c463f86d91b9206ac15f82c3033e3502238c199064207b40b280bb08da11c476981fe88e305940f68247043a0c14237c2f71e5e0812236c1ff0cfa11ae103809704090fc6257902f07ee167488a809107e216ca190c03903d906b631881ed0646059405dc21d05ee11ac0f68093050206b415f82f90c6202ec19084c902ae1c6c6cf82070e3e0d2c584819b0446101420887b288d702d40f6414d85e6419c54c85cb0ae2292472380eb029a144a18cc1ab1bba1992146c0530eed099e17c82f30519051604f8145034502de05a80b70631027604d809d04cd0bbe0f680b3013d051617780990289119e67d843b191111960f28fbf011e377c6f088d888c33e240ea43159c263332183cd230b56349204ec099013a0c1a128c1eb0132094216cc35d006a447a148c223062a027a079c2f32106052414880f305b1117e7d38f0888b3160c5a3445780563ac2225cd3f0896353c2d78d4a889734fc22585ad1a91112e2d58d3e887f15ac1e9440b88160e2c1c4837d1749102e475838f070a355a203cb2d1a71100e21c843b19790fee2ce898487eb16744ba43f39f020d6c2d28ad687cf10fc09a8522879319ec3d543a79a5a226c69442e588120552144c4c904c1090e121817505110b3607e8ce484930ffc12441278c820bea066c1270199019603285790599085e2c388750aee22ca011c2e505a6008c2b882171e0505460a0848f092a050c0a8801685c70d0401c428585c6001c1424371813612b41ff83a681d30dbc19180e886df024c0f643678a9e33d21a4c3a11c7500a60148ffe868b00a41a4432f8052125a194c0290f390c8e0148a5c807300a401c43218052278a18ec0291f350c660148886860f00a44204303805211b217ec02908e10bee014847285ef00a44f242d98052285215fc02914550a760148924852300a44db428d8052269a144c02913850a0601489c684d700a44ac426780522512121c02912ad0896014890a844700a44ff421d8052231a103c029143d08160148a3883ff00a451b41ed8052215a0d1c02912b5066e0148a0e832b0bf4483418b857206166d984c9015905ee328868282df1d047ee4155896a19ec27140f18cb6197427c40a9896a02a2076c1810612371443d8ce4817700a4795409f8052265a03fc4af05ea195c8268eeb1caa0cbc38f87210b9e17642b985750df205bc6e48fa301da03c4135871700fe027c35b868b0dda1d9405d859b044900860108154828f0dc47ad852d0ca502b618b84af05e64134056826082630ae4390904c824f049c44885d1112d049e2e9814682372e3c67e80d517a103de0698c1881d300a4406882b056a2152066c8b91191032e2538f7e815319ec0c840938052032a017c37b00d100a60498403098200a4054834509a2046c32f84a30d0e049c17a81310336046c2688093005202a41a2865f0d0e049c09884a303be00bc06680e908061304184840709ae1d6c3b18bdb0d52090419a88ef0572279c4d780f68263024c014802f08061164230884d0fee216a093c11b0946197c04980290152077c0668329080613041a2830909a220c416c84071696135c2b8875b026237245468091043a001c82b902b03e22b645a9848b08b20d9c4fc411b88061304252811b05e605ec1898127023605ec18982f3094a100c2608f79012600a4054834509a21fd408d817b06260bcc252840309820f9c61b417b8236129404980290152077c01780cd01d2100c260834509a227a441187f5080e1f944ed41279ef2217208dc4a5012600a405481df005e033419480e9080613041a2830909a22814418865905121fd4203905713de422426b875b0eba372435f832301d6049c2f8905314920a2c81580dd00b604f408d90d9040a1a3c1338483057d049e049802901520d1401784d11ed641d2074c309136a3c7c78e8aba819b024c01480a9068a112a061c659051a0302049c40309820334054809304860c1407484a3018637fc40940cd8806130407484a3019a030c05484d1102626b458c840716962a4c7c789b909ae15c444c83130eb626846e482c3023a2a340488367091605ea074c0c301d203344e58403018630a423089c881d3100c2608093094a033406188130606204c4e589ad210603a44dc40cd818626f422c84028187129420184c1012602a409380c3032a030c09380cd094a100c22f81850696062c4f541858186049c2018459098211944fc40c3819a100c22f80c313523d4a093c0cd0806117c22c80c3145e0d2c50940cd85f2129420184c10126030c05480cd024e)) (q (ReplayFast.packedGroup 6 0x200a05fc433027a199c5e78105017e204c094883081d300140f6846f0a3200dc7368007200201a404580bb06c2016400b84191f56126a05dc53b00b20f441df83cd109e07b405d80168117001c28c803705ae40041bf8e1500d2022c29d83db01ea046c736846f02b604f40748f2501c60ea42cf40e98a760f6c09e823b00b2383c21580e882b7001c28c803705ae40041bf8e1500d2022c11d811b00b21ddc221884301d303a42324129862e0a544108769103d046e00281ec81eb001c28c8037200214ec1ed80331c2a001416b837f00d20664045823b046e3acc299813d047601640f680f50eee119442140f582ce016405280e9002a110c09940e9a00239b42378ed909a6126a05fc7c50f9e1f0c3e8833b0ed1022e1c8808880d300dc8008e1507220dfc16b808b047a01a4044cd1b08e60c1a034c53b1d7601a479283cd011608d411c8005000e00dc80085190a760f6c04280bf091202240748197041e1dd2074c2570a663e8205fc3cd077e001c24d841b1d2a2cc4299813c81770de42378f3a811701a47928005000e00dc800853b0a322f3404580bb017e0efc7038ea50192133c605849b1e62065a05fc5191c2a00140348f25011602ec1c8853b1d762f3429d80591d8e23c47c283d308a60ea474240bb896607b2045cbcd0a7601647274085888611245334069810a10ac0348007006e001407c8089a002016400b808b03da11bc24d40858a760f6c09e8007006e400429d806900b2056c05f808880d3001425881ec800b001c01b90011c2a0e4401985190a760f6c1bf8059000a21a40348361010a02ec5e682c3002e022c08d80e91d2203d208dc03700d214641b090010a760f6c70a839106fe001405f88688207083c14d40f58936058406440bba00214ec02c80bf01d204f407c8e0f2056022c4bb846f017605aa074c13502b60224258818902d502262198f27011102fe20a8eba810b01a428c803706c2001c800853b07b638541c8837f000a21a402c8b311f92024c0ad846f010a0226713842c810b264c75d4069800e146401b90010a760f6c70a839106fe0014434805900d22cc40498e6d08de021424d837907520eac71384f9002e031c0af815b04be08d42994085800e00dc8008e150722146429d83db06fe00140348b31012639b423788690922021479d8eba810b01a45988037200214ec1ed8e1507220dfc002886900b2005c042815f02b602fc1bc8bcd08823c32042c037200214ec1ed8e1507220dfc002886900b2005c0448069166202142998239019103165c98b950b5a2e62042c869027a110c75d4069800e00dc8008e150696146429d83db072200cc1bf8005023621a416b8181010a0054044808b020601a4240848911e2160474a820f0b1229bc2df85c705d6194445f80e902f60bba034c39110d214ec02c8069018a112409e40c594ce126c70e84b3060a3d640b540858a760f6c1c8886900b2005c03480c5018e04a411e872d0f7a0c7a034c3911d7621a2002c037200214ec02c8519000e001404180171cce403c0348ed90f0a0de2034c41d083e0a341db400580d2001400380372002385429d83db010a0d2c09e845f010e25da042c03720023c941e78e1507220dfc019853b07b6001407a82d708e211cc613820d1d66024c16b9001000e0294042813d02d209fc1418533219a08ec0bd8ecf1799083601b82d720020dfc0038e150722146429d83db000a03d4238820d08e501a6019803720020dfc003853b07b638541c880f705ae11c4320800501ea0dec0d9805908fe122c2178f2506f210d475282fd0e9a1dcc0348d191a3e147c753406980d2034c23644739a3616b42d78d2a88e3307c5ca80d31a2d11be29d8059160908367928059032e375c10681fd027a17cc11d85a2885f001c28c8037200214ec1ed80f500b20b5c09e8fc91c1e10ac218842f032e021c24d820d0cf20de475284cb0ca20cba07aca711f923f32002c03720020dfc28c853b07b638541c882d7000a2e4c5ca80690b5a16bc5cc8b970aca08442c7406987a216bc5cb4005806600dc800837f000e14ec1ed8e15072203dc1bd81b305ae001468b8c1d0c8200ec09a8c5f1d861ac4715812705fa108c21384351e4a3f3468e83cf0782346c5b28eaa800b00cc01b900106fe146429d83db1c2a0e4407b837b03660b5c0698c1f026a19045fc801d08da0d8421182fb0e921d3c36086b500d200142d780f515a63082236c3d10b5e308207bccfd01ee2e3a128c25112910ade4b982b716fa2f021e5c4e507961f3a235c59d13350fe61fc819a881733fc67e85ad1a010fc625a836e87db001c71c8f210776395a010c0210e9503ee07d878a830b1d5418b82af03090d961b2819a86e30fb4429431f82ce059407442b781a603445b8429d874a102c0cd413f827e126c045816284d7022c4f64175812605d40c4829d04870c7c1124175844a098c0ba82b704da09bc0c482430cfa4154135431f82ea0a020a5c4b7095e0c046e4879b0f2a052c54c849112fd066e18f819b13d50d1e04d8e68833705a40cd4021862e20cc38f87211b3e008218fc31f11561eec41e402189920c5c0108f8a863f059c0cd42f7a0ae0302177c481224d0b2e2658a4a855312d456a8df90bc20b4474f40b1816217143e4424786ba2ca41ad41df8b4a145474d842d0752) (ReplayFast.packedGroup 6 0x191415f820709520fdc5c5878f0345023607a808c8487090c0d14437896619ba219c1ed031202ac04e8bd28863237c4bb83e389da00461f1801106e910be3909028809f42bc027441f98d609cc6ae440b869627ba1dcc3e907721c742db4407862e100a202c67b139d100e17983f1920a05721f7cd71052a3562142cd45173e0a1469c43e389de0d541d743e18c3e049475f43df991e09ec64643db8902049423f8e1508a10f3e30f8ebe87870a7427082a385460a5c1e143cda136126214cc5bd05310f0e5d4827f1ad10e665cd82971a290e3e64b843b1a2909f6288858b04fa09c21c5c42d1ea90e2639d834683e707cc21e8439194d0e161368c74860710ec69942fb986610ec60242bd96ea09fc5f242bb857630fc1418c34857709ec14a8c3285472edc14a8ba884d709ac31c8633185909ae626863f185d043688f90bb0f6900fe213863f1c49007625884151ec609ac24d401b80362e4c14b8d0880370a0c1758b9080070a8c5c480030c62006c13f82eb052e33340898cc90a5a2f6200dc2a31712007400d83931999006e17d800385462e241c281d500060a3c6fb801c80070a8c5c48cc7070a33340dd827f060631f401e8003005e1ac4715803f05f9000e1518b89198e0e14666827f060631f401e800300362f2c088843b19920e44089810d024e108c7e685af199d043601e827f022210dc0dd87470e9e3b9c35a8715021a3f5c15e82bb01a62462088c11105f90e161518b89070a33541948cc907260a8c5c4838519aa0ca470a8cc8870b0a8c5c4838f18a60e241c5838487130a8c1c48b88871f0a8c18190b887170a8c5c48aab159a0bac14b811319920c561e183bb1d4a2cd2181c303199a0a8c5c4831505462e241818ccd07130e4c00ec01d19910c5614b8f1919910c0e1518b8904fe14f41818cc90722015c0ea8e5b00a90c0e151801d17110a8e151839519920c0c1c48c7c86070a8c1ca8cc90742333429083150606044c70b87311c560bec17e43898606044c1eb83d51812334411e8e30862b0c0c21a808102260a8c7318cc907360a3418a4303873e0a8e1518cc906060a0c49643038546332414a8ccd0dc2084425b828302260eec7f18aab159a0e2418181288713132c72b43038606388a1a4c02b07110a8e399834902260e64668852d199a3f8c151438986ba13b4399434984f63a646664303886a0d2217dc641198d0a8e2d48cce807f10ec66484351d5d007614b838b003a06cc01f843b09fa31f201fc36300b60c0c01f83db053900fe00e81b3071600fc60a8cd2807f0e74089803f198e18fc17e87471aee0f32019c5210c760e3a00eccc70066334c00e82fb18fa10ec31f82fd0e8e35dc1c483ce8067007417d8c7d08760c0c1c5803f06c6016c5558acd0a2a16f40198431073a14ac323830f0c0e059c08982a306163f5c747868d01a6302200ec2fb18fa10ec18183db00390bee1c48135003b00fc629801d005e1ac471583df19a6109c17d43df8716016c53c8363053a00fc151c5bd0c8e1ab46bb811305460f321c4c39d07120f6e2708cd6879f00fc089813518fa10ec1e643ab85de1e0a1c4c303087631f41c5805b03aa13f2181c38b007e016c6638303073a333432083aa8607335c1b18113053a142c32483cd0e6238ac17e83030c7e108c1c48cd2879b0d0c29283d719a21e1c60443ab8a420e3e17e8bbd06850e262de8388871733543ed8328854710d421d862b054631f217dc2fb0c7e331a1c4c36f0c0d0e1613f819719990e0e58d843b080d0bde19282f6870311dc22c437f8a623a6a0a0c14302821dba1bec19b04ae1f721bdc02b048d0da62408ebf1e9a1e0a13bc4b104ed086e184821a8303132c0c08f6280cb1644032823917ad0d2621d872f1d123322181c37b06050bf61bd82fc85f70dec17d434386f60da20cdc54303350186030819a863f0fbc0cd430788d2066a182c40503350bae1c5819a85af118c0cd42ab88b6066a14bc38503350a561c1819a850b0e040cd428386fa066a13fc38f033509ee1c4819a84af14fc0cd425189920f82034c40300d108e62af8250846f0fc437b4127871e049a11ac3f120d908662228dae842b0b5414242118a160d22107c3f121990836223836e80c70c94031417782da05da0cec4af0f29065e28588de8303132c6a8911f0a6e0dd400581de82bf0f8c23d83de809f3a7420a804e82b7110c09e41599bf22c04338412980d605e47cf86ba8237105440c8e9d02320562081c6171c9503d621d8439192903a6295827a811f10240f6408d991610f4689408b8966086461883d280d332a421e8d6680670a742048a62800b14ec28c803705ae40041bf80071c2a0e44002808f0112016403481ed1cda11bc0198bcd017e0d84045856709f20de41d784770c4202342f581f70206065a045c08b093502fe7368379017613e41d48f3b002e07a41a1805c817711dc3108d1103ee0eac4d5408f8066168a045c41506f100ce0458a5b000e00dc0028069011602ec0198211015500ce00281ed08de146401b8e6d000e400470a839109c60dfc034808b01760d8401981990a760f6c02c82d701d20794047856706f213e405f819d0a0502fe0f2808f0ace12447a78037002a085428c81ed1cda0d8405f81351aa239d4306840b01ea204c14b82ab105903d640a881f056a)))) (q (q (q (ReplayFast.packedGroup 6 0xccc46887211b92081c14081ab07ee0afc08f8781065a01ac0d180c7032a03ac1a5806308223cfc1b28b31083e044a029c0531c4d03ce28886c881db0c144d240bf8cba0b9c17482d521020a1a032c41d0f0500b601f8125005a01940b384cb02d21a0c881861f0f160dac1b685a30e1e114c7c98493092a115c5318515019202fa032c02d007e049434086870c3e1e2c0c4870f1f26154c03b8fc11be100b61908169007e0c842658527005a02ac1258064805b049401f8321005a0eac0798e990596188c26584e3079e1b94293813d01da155c12685c903ae06c2076c03f024a0c8401683ab01e63a6437282cb061e168c26584e3079e188c3108487090a120c076402d807e0c8426581250b4603cc1d1839702563bc4894878308aa12042488493092a106c187813d005a03b62a8888502fe1de40e485a30642059c06480f501da182c4248a311b1903d61098ece805b155c12685c9005a06c2079d0210b4600fc19084cb0a4e059c07980f51b0d03ce0648a3105fe0fd414f80f281eb03246a98c4b0c820f2a079c5a311a20fec3c840e384fe09ec5c9408999b60e02016c02d01c500fe0848411007e1384084403f807e04240798410807f04240448ef5024a10440ac80f50276385422a810702c600fc31d82951a760584638403f9a9a00fc63d41639ada0a546c44159824a38541e1813188ae422a084cef5024a385422a8109020e0a72084c1251c2a11540448ef5021206cc098912901ea04ec083831f1a7a05140ac8d3318d605862138e2482b30a546598c731e421b0c08941459aba0a546ba413f842234d2098c1ed1c2a049422a80891dea041c1828d3d03fd0426092804b08ae01e2083c50b1bc902260928107026e022426584e1021235447b186231e9a0dd40058f1b025b077c08ec11d168209fc529411d85d609ec52b4109824a41e408381090cd6188c08e837500160fca08ec107011204243118f1b0cd6138405b829c8213041c04481691dea1a0a05bc02b07e50226028816b02120dbc04482c303da01440838ef50312104419783050f6610cc33383571f52044c0ba819f058e2dec0cc80b71839022608481071dea164c7918fb90cce104478d859f01110426083834100a205aa083c321020e04946d5813c820f041c0928e1508aa188c310912906d23bd408484590a2a0562084c12509960da420684e2820f049470a91291dea164c0928e1508aa18841ed88070996138c77a840d020e11646fe4107824a132c228849509221154310813b042a0e2a07ac13b17c20a2a079c4cb024a38547b140dd8f4e1fca05cc317117502b6658843d1add01fe179807f015a248c40940ad85e607b40b387d3015a1fcc1849031085d02b60f681670f621f4a03fc2f503da0cc472a807f0e42176c409903102ce0c243e987b10fe501fe0f6884d05ea0cc4390890f10a602e40f581670fa6131c03f80ac8173282c3f940af83da02bc42e80f31046037405c40f3862e0bd40f681bf16ce1c84487884c81bb12bc3aa8813061209543e58b0302621f8205cc85d03da1fcc0b387d30172208c25787d30eaa0c5c40d8d9f031a06640c587e0817312bc0c240af82ce1f4a047c1ed02ce1fcc41180dd16121c846e48705055e0c4c5888847011e02e44098825109a12a486880eb1dd6024477987d30e3e367c0c684c9063e100c11f8105015e213c76f40b984f221341a5831e811f07b43e98823055e0c4c58888470f5a196458487230d461c943bd87210e0a1c7c38484cb05e2023c409827904a621341a5811b04ae18342da84c90b2e1d843218599047e041c08485cd09d602e40bb869d04e9023e0f687d310460abc1898b11108e12d458487250ef61c846e48825109a12a477590d1012203ac0478571041e1324201810509c2019e1e988f103ee0ea40338782811f3dc42db87e10a7a095c04780771f262ff4226829c81bb1fcc0f68823055e0c4c2658b1101ba059c42381ed096a138c1f28b090e461a8c392877b055e0c4c29382570b6a16dc3e985990b2e15c426487b91bfa100c11f85cb1026041c08480b90c861b3c307817681bb0c4c419885c80a30594028832303d901460b28050813b0c1406e40639b7e0762028c051067e07b419083450f0212e408e809d044603cc03183350e421c946e486bf034602640ca83f7034e0372031c36f00c60a02079c051067e07b41a283210f0212e404e822306de099c14883330e42031e0a28280813b3cb418686790afe1db47608f1280a307b40b28323064e047412e83210d0e01444ca816300d611fc24580c70b46027415282cf05be3abc07981a1049a0232079c0f30cf215bc78b40f383da11643b6840f07ee092c0fd409d82ca07b406385a300520c9c08e805102c611fc190899500d60c8c12e86870c3a1924322809d0cf20c341258eaf1a1e10ec649409d83da11643b6840f049602740558604818f05941b78223057e0a040d58dc90e420cd4031c2b303320892028c32102ca07b43438323023a0c9c0578051099e187c1f080c70446018c5328206818f3fdc12d8ef50c3e0ce43c586691f2501460f6816506de0c8c193811d04ba0c84343826701ea04b42108161052219641b781ed00a2031c09f849d0976088c1998dcb01e503d6190806b015e07b40b283230d0e047411180f51d5e08bc04640f594ca) (ReplayFast.packedGroup 6 0x142c71b84130d06083c335819f0bae07a47674089900e04948758f930aad021e7e1805c803b0684129811d001a3842008c4150342068c04480b7027604d407f8e9d04ce14dc00e8137059604740968ea50022085200ec0b7026a099c0d18e9d0a6e03fc07c813b0112075c0d0808506da383c0a18f0514c60d44078801d1d4a1a0c1d680870cbe077c27c859f1c420c342dc8291056e09844fa8d3d0226364c0e88be8816f02240d880b706a603b478281bf04ce14ac0928e8e81db105405b82cf072a03b4226813c81db06c420a8515016e0b3c1b580f106a6075c0d181d91086050c21683ad0bce1a0a05bc415036202240d18137059609d412982cf023a003400584fb0859022620a81a301120d2c0d8813705960d5c08d82cf0a6e1ccc0964089869604d470a8266810b068c0d282bf058e021420a834b036204dc1658a6702760472042c1a3057e05640c2825d034a05a417286590b1215f42c18085016e03b43f980b9020a104c09588851f260224070841b06da0b642eb83b5011e216a076c0b7010a0afc17285830afa162432c81a302b2061412e81a502ce05a40768413025622147c9808901c2106c200836d05b21b646cf85d71b921c7c097871281db097426480b5010a0afc17282c7034a059c0b4810502460494076815104d6101c5014151827202dc15f82e50b06111438882de81db19640ac81a31c4e080c0a8849b083614bc22c40b7810a0afc1728589058e09740d2816702d200fc1438107020a02dc07680b504d6080c7c040ed8fe602e626480b9106102de42d82c90992101c0768099127102160d182bf02b20614172866d03c602dc0f182e50cb20afc14e811d1f02021422b41e385ca196415f825f053a078c1b6834f1fa2021212fc2bf05ca19640d1813b027201d417484590836097c17142e986d61772173c9a31b6e2122172c2bf02d2068c0ac8185034a1a0a171c2d90346210c00b845106da3e0216cc15902863752163c1a3057e05640c281a502d23b4215fc0af02d227bc0b480af10620974144c57102df0d1c39b873f1b3e1b540b7426187d20fdc42340af815e1eec12e40af834a216c05781a5108e07d43f982f3034605940c2866704ba0b1c16c828904c20a1c7c980eb149a372439085d510250986082812509920984157882285130a2415f42d987d234f2144c105024a1f5414442c78b0a068c0b281850cce20948298360815f0694057885a84bb059c3e9825d02ce05a42b888a9116a0e24841425d82ce1f4c16c825d034a0b1c28382e30c260b7e0ac81a3089e29e41df83d1069e03c416f849a85c7068c09c8e9908a10b1e0d18159030a06940b38169058d0b7e0a88a3a85b3068c12e81a5026e0b2c16782d5023a299a16ac1a31e9a290a167c25b02720a72163c6830cce0b1a165c1a3124e041c286425d834a059c0b48571034612442498495082a106c45e825d059600fc167858905a90b3e45e82cf060e2322167c8bd0b420c640758f2107160a2c183889484bb059c20a88bd034a15c40d1825d0fa622d416384a9013614f41dc42cb85960dac0b48221034a106c16742cb844206940b381690596049416c85890d050b6620a88bd05ab1f4c454888106761b4a165c2cb0442106c0d28169054a0b3e22c86828597105411081a502ce04e403b8455057e1cac163c7d311960fdc69e425d959e293c0b28184834b059c0d18155034a23340d282c7034605540b487bb140906960d282c702d215c42d08a9901d61e643d08d9f0d7e100460081251c69069616381a302aa059c0b485711152025c25780d9116a1f64188833b0386049412e81a51d290b1e0d1815502ce05a42b8885d058b0c0454c87a50d5220c481487d283ab00140ea41e3853a19640d182a5069e0db422c8fd103c50afe2838412855330fc13f8b7e854b04ac876429181ba211a143c927020e1702032c06504f60a546ad40659ac60a0c6b9402980ca00a2033c06700510a0621b802884f31ee40144277880a00a213ac37b0051099e894802884c70eac014425b8f0600a2129c277005104360868028848f11bc0144181830200a2045c08b0051090e3da8028844b1e7c01442238a4e00a2110c2ef005108761238028842b0b640144213855200a2103c615005108161e4802883ff3dec01441f787ce00a20f7cc81005107b6172802882ab055401440a9815200a20f5c90f0051077e5a1802883b3354401441d78dca00a20dfc4e7005106c688f8028835b30c401441a79cda00a20d1c4cb005106862588028832b1334014416982d200a20b3c1670051062e2048028831319ec014418589c600a20bfc4e1005105de26f802882eb136c014416b89b200a20b2c4b5005105662598028823f00a429a84b3154a10fc27c41098f1a00a207ac4ed06bd03664408f291199031e18283f9108d02ce1e18028803b00a4265801c805300a40f6409f8c720ca2049cde31521018e3cb80518016109201cc27f1a1500a601c8051043a00a4031803901260be40c4826307ee02d40d1809901b2428c35e82c50de607bc0cc82428053027c063803900a2088405980c90051031e17180628073031c03180390cfa06b40ff40c780c6062406340298b4600a461140c7840a3ca40d1406380c6088a049c0930501018e01c832b0d0e0dbc1958267195e014401c8689063a)) (q (ReplayFast.packedGroup 6 0x13a471b8491077e09f20c1cd0b0876323a0c0c18102d20e7c1ca8139000207ec0bc418182da05a400081790302275c0c18d0b087604e464741838002275c14a817f1a2906060b4800102f205b468b82951a123a2409c8d1f087a0f7a0b6c16902da0e8421a8d05027202342858b17071d05b6000817882c30004757415186ee004c37f414582d2280a09fc16910d623cc3ee8a5911f501ce095807310c904ae18b812a825b1f84095c8d111f902c62c880b1042e2f9a088c0570539043e2788a28804b068c1ab8025023504360c5839f14c604f207fc8fd01361f8200ec01d053903e649d87a713dd03de533836081a32fb406880d316f103d626488cc818f0a7409c806904f607ca052c0a517c60a5c5ba40a585d60a0c5b9407b80ae1e5a037c0e105b901960ba8ed8802305a4008405d93ee034406a8b80808f05a403d831f027200040bc80c7005607cc02e84ed0a5614c41af81670276011c83782fb01de07cc032819b03f624043f081cd0c8a044c7648009016a2182023c13b02b2059c27984ed00de369c02380c90cde07ec480824103121632037c06f03e600ac276835f09e602941e880f5083203e412140f5802e375c693858d05a20812052c1f30a6214ac032405d82f207cc09d80f7014a038402e40a58056084407a835e80bb031c0bc81f30c5e04ec07b816700560d5447c82c309f2437c02e804b1bad01760528b5f00ba06642d140f98c8a240207bc0c702f207cc0158f8107a21444070862f09f203dc16185691a4e012c00b40f782ce03240cc8dd081c3105c2de8242818f00ac0e38ea1084a0d740b4827709da038474381790272031c07acddf00cb0fbc03285a901df355c21d8cb280130024899404f8346013a06fc1a303090336066829701bd033670a80cd01be0bac6ac40df9c2a03345d382831759033670a80cd02fe037a076cddb0219037e14b8d6a819b05fc5dc409d8346040c1d4863681171424109405183960c5429b8f5b00a20dd4005821c80a310c4476404380860bac14b8d6080872ea41418bb48073010c14b803880872e4414a8b94803305946fc400f82fe0214045805102fe02740078ced018e00646ad8297175d00660458051001e249c2a786c70aba010c71c866d1d0601ac16b846a801f022c0bf809d19de00647f384231e8e38e40288507162e18c40c4864b06ce06cc0638113027a059c007828f019a357414b8bb0819b0cf479b80ef0b760a1204ec08b00a2141c58b817f018e01ac09c81f2811705fc00e807b8002275a028cea10165007600e80511c59007603d8373026e10540d181a1023a126c1f1835d11be002c00e407b80be0d640e3835b09da28f414e404782ce437a022c08d02f100ce0b48178805304e41c140258346210c22282d880130cf41c24001808e04e4026826701160e7c014876f010a0024000802504b6106c24a84930422115409d8911215a0a84147910303ca0774145803319c63154673864102c100ce0228c6d1aca09b401940458c8208b40db8c6f04de2392004cb4d1e4a02841404001804a04e4023804d04b6106c24a849308aa099c1088029005604ec21a8a5f0096244485682a100f23ae400b828f22060794042807b03ba0a2c00486410a420bf43a38d7706860004022809d045a044c2d78c84813b313c0e28c50801310d40048c7918b218fc13789c8801300246418cf7008a037c31f8110801309b40048cbb006718fc21389ba8013011406f8008804b04e4023804d0052022c3b7807b04b61254133821108aa04ec21a8033027e319464e8a5f1222037c0228cdd051e0026771816d004a0022019c139008e0134014808b0ede096c20d849509261154133813b0066318452f8911215a0a8466c910303ca07741458d370c76109c13989ba806704e4023804d01160e7c04280290ede096c20d849509261244240845504ce04ec21a852112220a3c881809d04ca00cc6a18ca118ce385c02284d4806700cc0228c9b0b5e327a04ed0ad03ca0a8429c81a3086a0d3471b8edd00ba043c6448d03008a00ca045c139008e00fc488404d805601341ca807880e70bcc124404780ee01bc0398139008e3d341ba81d901e9011e037807300ee027407b80ed078e068c7f483ed1fc605fc1dd8159027204ec0b3816904ce08442d28671008e375c045869f0191011e32a828b008e058c17380cc813b01bc0768077007e01cc09c813b02ce05a402d81a3010a03e4133845504b600a4108835f1e42169447880170516024405081831bbe05540328047013a05744fc8831060a0fbc0a285a9084e31ca04ecf530e4a1afc04e40f980ee04dc0378fe900e604e409d8375030203d207bc139083a0b5401440ed827601dc039821c81c3068c0d0841503ae05a409d8a4300222b840e740b78112027e2968926811302dc87580b701123bcc00880850346027c29581d31d1e038410780ec813f3adc04281a3089e0884341841b090211540918139020a3bbc0b380891de6004407f8ee520c603e42a588851bce15bc608809f0fe602e43e9409f81ee027c5c88d0901a6306a04fc3f71726027c68f40ff841e19ac5548e530436005c050850081f33c8423040ed8246068c222830f05163c9416c8e58816f02240d1813508aa14ac0704089810a068c01f8125100e096c13184550902124424984950112) (ReplayFast.packedGroup 6 0x142025ca6b04fe2d5a01ac00b008a00d421e9079006500d65dd827f1b15002e0058363008a10ec01982670261002e022804b001600d401b8c7119d201740b48179015a041c02790ae80bb011414384550aaa013e32381b30d8635b2005c04b001638ba025d08b0a16069c21283c51c86099c09480ad215e072468a404595962b240228cb90096062c0278cbf00ba32c42968e2f013e446400581a3013a395c845405d808a32e4025818b00ba0a5c5c3405d86c6013c65f8045197205a402e85df192d013e0228cb90096062c14a827f196205845c3404b80962e1c0228cb9073e01e2025c05b027a01a465f80451972016c0278cb114c6330c31d804b0f26321a025c069197e011465c805b009e298c6618cb10102012c3be408180d232fc0228cb9035a108c3b88e2b024e329203cc069197e0a5413f8cb106922e1a034c04519721034022839d197101766588cc508aa10e40bc404584c2011402e82831961017602e804507ca019671691190016075c845405d808a09ec65f404582b20f940228223032a01a402e8065170e36ec65883d7180e369c4298439198a0f546608fed21be19ba032c04500d20f9402d8eaf053901761f28079198201945c3805d053901966dd8cb100ca08cc64b407987b2301c64b822f019101a61c98cb100d2168c1188c9680d30f54660406587ae301a02ec0d3051a301a027cb87072209fa025c1bb194901160d18222804f196459c877f04f20eec011cd110a2a126c21686028027000c0d9810f053a0d3c0ac82471d5e37dc80080ba800f2ecc21c8ba2800b06fc08490b511e1000e009818b000600140d9803713fa2d3401181f1004e0a740388141202e06cc5a689fd06120114003822b01c101160b481b3049a0382013c0030a3206cc5a68013004e062c297807c805327dc02e8bc501a62dda013c013031600140d980030a323a8c01380e1053a00dc2d1852f0189009e00181b3169a07f428c8ea3004627f40ac80130316001c0b4800505ee00a4864804b21b2009c14e4029800606cc28c8ea30026062c002802901c20a72014c2db0006001c0d989fd169a0bdc01b851902b2004c0c58169000a0e845588027804e05e4405808c804f037c07484548047004c00181b3169a27f40c58167000e0e3406480c105da0564009818b02ce000c0d9807121be389c1e98a7d01c1004e0018007000a06cc0098f6113fa2d340b3838d019203040598f2113fa059c0808f610aba2cac076813c8027004c0018005036627f47908b4d1a5e008c0d989fd169a0c247908101006e05a43418115008e04f41708ab10539008e79081b313fa2d340ac8167000e05a40c281d7158605e42ae82bb018e18a417b80bc8027000c00281b313fa3c845a6817f17c202cc2ae804f0fed000e0d980270006012c60b4003804e05a40028159005201a400980df02f2008c7288045036613f403c800308ce06d45c8843b170901160138069000a00a400980231ca205a40ac80df02f206cc03c88888027009c00980238a1606cc7724013804e06cc00280290a1603a4034834f0696151c7288079008a379c0098a41023e08f411d806521ee23a4881802280cb3ad4050824507fa0152011c16902f200a40d9802700d2394403c80050a160d2c1a7854701d20114009811f004608ec11e8de701e2023486c811708420192022c16903660f748228044802706cc03c872d079a142c07880e91bce3c3c042817501ee108400a8013048a23a203cc169049a093c118872c80d3009c28581b30ab100a601381b303161582013c0050052009c1e3829c804f04e40b4800102f200a401380050366059c86f804b00f2062c040834d07a201a41c18539215a379c27c8f0f195a0382034c04b02d200040bc8005036606dc0708069049e32b429c83b68053001405180e101c600140c5834d014605a4000817903660934127822f00fa020429c80f3036e00a2079c169000205e409c806881c7001405181b300963bda051c29d031602ca002c53b1c2a0d34002818b02b213e41d480e307a500e61a0824e800b390c00280a302d205840d9824f0071038e0428eae814706cc0268e15072605640c580a301420d341e08eaf034643b41b680f10b4d01f60ac84f91d2a01f2062c4f90e5a064a02cc0f1069a04da01cc039000606d40db8b948073000c1148b8e803f038c0628059007205a46fb8247000a0a3c0b38155000606e400f80f30b5e03ec16287de81f70ffc47e40f38c6233f479b822d1a3a298c62f40e380720e4407140c581c200e402c80e30a7a0e445c980c50b5e2e6c5cb818901e5038e02c80e1081a038a02cc0591c2a00e202cc03900b205b407d8df682db3abc01c405981c20d341a7853d069600e40b681891bee016429d824720020de40ac80bb0c3e28720b6c18b0696056432980df0e2205f4706413f99fa05fc68340398a7a038414e8039031605b40b3817f1736341c32081bb027d05b6070853d053a05fc070853d00720a74329865509fa0432070c16d00ee03820b6c18102da0004141827b166a342a070c04d005606041f2816d030603840a08aff008e0c141be4183834205dc71e83a681c305b40c0813902d200040bc808d02760e3c0ba81830b5e16b40cd843b1926324429885110aca13e471b80e1077e09c20cdc13b1a1a343c28885650a62))) (q (q (ReplayFast.packedGroup 6 0x10442d40198082216c015806d004206240aa820d081a01bc00c82250a1e172c04180a30afe151c1f581f91025020e036829080df00840368847061a0372010c16700da0cac42384ad00421f442ba806f0fb101060b380af065601bc036884703ea1fcc0628041055e0ad441180c310250106195806d108e1f4c5ae87211b922934047806f03ea1fcc06280af0082204c06186c510461f842ad8179104a020c42640418c620cac03688470fa62d743908dc9149a1c8c35187250ef61c7c6cf806f0d32025405787ad0356213413084c9116208fc08280410d3a031c42987e7104606640b887e0818f00ac0088f6307221032062c06d108e12b45b4885c815f0bcc062408f80da024442386990656059c03740839f8e1c8c35187250ef6150415c830d0c620cac0368a7f06e2020c7928eca810701b42b880af07ca16da01cc07700720382025c04b016501fe00b8dd701060a02036c16701a20cac06388130fa61324037808f00fe027442d82b500da0414056808f069605fc42d801105ae214a056c02b0446002a04ec02b02b2081413b85ef013a06240aa82d30afa19541de80ad0a5638da03fc85d0d2a0a9c03f8822818f1f4c068802101a21f4c195808f0dbe2004264806f041a34bc879885b0fe615c485e871f0e4a367c3bd81570b621f840cc88230fce20940bc408f82ce213406980d1065601bc06a87f30196217400080d910b6023c063803f0086061a06cc02b01a208340f68813007e06ac4118dc903b503563e980d1065601bc42680d30952035432c81ef0e162e2c2c4830d10b6000436f880116c222c4082817f00ce02446ce82af056a04f441180fd102503563e980d1004321743d6802081a700ac069818b01a20cac0b3806f10a61f4c42686df10022d8476288b11046041406a8f5308ba055442d40d58f5a034412a8efd03321f8400180210cb616f442e82f7046d034e42682ab10a503460b4883080ff01fc42e40c5837a0312063c7f305e20cac0b3806f018b0ccc38f8d9f031903065ff8aa0817f00ac0188ed9014d02ee0a783f0817305a40bd408b82ca022a033c15900cd02260b48088816f05a405b400982e60022056c1891ea102a6220815080c70e4c03140a382ca0642050c16913dd027e0b28b0e813b062458a408d834238f2037c7d3062e20c2028c02b09262144078402b82d200ac0ca87d300de065401580511196023445a909d11a2420c446833b1b9206643908fc710d9023602881950056232c0d1817901030b5c22e834b117901be0ca802b1151014601581950fa600ac0ca88a900a200ac0ca848d00de226410688cd01b20c2417b903105fe223428b86fb0e42089a037c19500560144179806f0e420cd459b82b3111a01e60cc886c80df0144179802b032a11fc2448dc914e606ac45a88bd033a23340c4826880a30bcc01581a302f2065423f84890676057446887210e4a37243bd889d116a0fdc028889903560a9c45e819d06962334040836503122a1c3888d3a80a300ac0ca82f302ba1c84561820d117a18f4466402b832a00ac14f84bf017a055c028883114621b8c4004051805601440ca829f097e02f45b14051832a168c0648078805700ac18b8831016a0fdc028893b01f202643c782510952041404689f880a300ac18b883107ee02d418d89d3091e123435989ad00de280c0ba816b013a281404b904b00a2002c09c8034813b20c423f81ef161e0a244f7406f82ea05ac41881a302f231140378d83123a18e409c8f0b13b901be0d18179043e066427e89008057068c0bc848d005620c41fb806f028a24dc49d809d05ee0cdc314817502d6360a04ec1a310623f7436c8dc902f226b438989c113de0d2c16b406f805620c41fb809d034620c47ee86d91b9205e423f8489135a1c4c4e0819d13de28141a5818906ca01bc0b58d60813b20c47ee86d9158608344fc863d140900ae0d18179013e00ac04e8847095a028442d80a910463b14365855b055a1b6405188128153068c0bc847f00fe21740c48f2d03fe02a442684f307d6151c15540a1813e0274423802b034605e425f848d09121f9c41182f7102611742ea82b5109a1c84391806d154637243518199149a03fc0758541101e090a04ec02b013e068c0bc84bf091a0284056885b0fce208c17b8813056a027403640ad834605e423f8489065a1b6c42e881300fe1b2c41140a1834605e4247848d109a12a405086b310461174762855b055a216c36c80a38fc208346e4879b029a2172050c84d1ea611740f7885a8057027c0ca81a302f212343f980b9217a07d43d8810502161c84423885d10463724040834b005606ac409830b059a06645a6409f85e612fc7ae409d820a02361a5808182ea002a03cc97502d63102037c1a3028d01a605f82f680cb389c24d405d80ba03445f680d5170501760688bc680a3102c4fc401f803e34a2027c01f1a2d012e0bf8139001501160d18159030a04dc00584430776012c24d40438316004a015c8bd031e2132005c00b008a00ac09d8047000200cc4eb843b008602b403782108087358413d8d688057002c1d9800b17c2002c000840d13ae0eec7f184dd025205ac09d802b008a11f409b843b167a33a463880230d86058a005c00b006b010c03280351af20bac5db403584fe09ec5da400b801600d4151804b026e) (ReplayFast.packedGroup 6 0x9c00b800b00061924325800f003a0cac01181350a9a151c078855302f2001c01489b301ae02ac01880a70266078459280311cca27f4089800911ce06d409f8209053500a600b800b00061924013800f003a001c014802b0652303c68f402b981e3422014c007070e00a4051843917c5008e324832b04c20e4c0f9845502f10076195800102720e6c0bc826103e5003e00580030c92005c013832b063e003c00081391a0a07cc0bc400f8016003c001864b0c92005c01380cd063e043c1958e390a16017c0cb811321e206c44d8800902f2018c4e58007014a0bd42ba80a311b6223a001c00b002e000c09b8023008e0072011c04702ee02cc08e800d004619440548c57085604f2011c4911b56056c011400d823a0c7c01580cf01d20ea402982bd0552028c70d89f48007002c00b8027000605dc09c8135006a0e9402b810f034a110c876844d017214540788065005a00bc27b85e306c2003401883af01960312017c51501e200b413085cb024a0cec08284f9005e0d4c01880370c12253417980b1017611d46e180f4805f210c7e88086805b0d3c08a88428007025c013832b002e000c22b83a5027a002c0bb803902f20694081836d054a00b4027824f005e298c328861f00a900be1a6805900fe01f41e080fa805b05e41d2836d034a043c0ea81b3038200bc0168aa6805f08bc11889f5221a0bf43a786b5005e00f401d8c048073005c0018435006b3abc1d2401f90da02d417988da8007009c00b800b000200e404b805b00ee03841958179009a000c126814100ea01c407781f30c8a007c01a8059069a012c3178e9500fa0c9403f80e901ce3aa2025c13b0b86030408a876e806b01cc04781b700d227f4089401f8606326a001c10f09ea13b4279809703e614c4760833b003e000c2c5808f0895007e08d886c8017005c00f800b012a00d42a68457034d00d604a8159020e115c87d8654803f005c04a8221004e04e409a80350096007c1f080510aa603da028c09502b2041c30d844d0ca5007e04a8159020e00d4082832b02f2007c30d86530a6e3a4a00fc09502b2041c79280350656154c2a6801f034e34846a38bb518ee044c018824f036a09b44a688e680970254083808d1f9a080c02e401f82b202bc34b82f306661c7c6cf8d851169005e013801f02fe062c19580ad0272012c78c83990a1604d409b84dd07ca0f1c1e283bb002e01bc028864f0a56036c3968f0f03ce092a028c3bb078a038c0d6852f0a16022c028406f82fe050c77080d480a3031407684f9216e3c3a00bc0ad1e320e6429e85951eca142c09b80ad0466035400b864f004600fc0974017813e039429484450432036c1ab856d1a4e005c0908a88809705fc0258c570ca5007e0bf802706561034028801f024e409c6f58ed70219007e1cf839d072205fc26e80f9003e01bc813860106fe3c9421480c680a310341cf839d072205fc02880f91626007c0378691204e18046788f250a722c340714051881a0e740bf802700a21954329810d0126045c09480ab04722fbc5f885a917e504a612080c9017a312c62485a9188d024e0d984fc80a310341cf839d072205fc26e8511041604a402886550ca6024c08685670246111403280d5013d04a60bf840d073a19543298cf11f22043208bc11710d9049e118824c803324dc00c411fa0f6006202ec05d003100ae0158c98804700ac011411b95a20062039c0730031045e0958018822b00ac16c40878056021a087c02b02a9040e0158102821700ac11141098056046a030c0610031041e015820682032bc400c40ff8802006207ec3b1003100a6014801881f700ac79d40f98402006207bc02b15bd03ce0d4801881db00ac14940eb8e060062074c02b1db1038e015842c81bf420c00c40dd80561d1206dc02b1c6d0366851801881ab205c00c40d395c60062068ca730031033e0158a66819728ec00c40c780563f0a062c02b1a21030e06d80188133026400c40b5816a006204dc09b003102be1ff80188147033c00c409f8056126a04ec78f0031025e1fb8018812b00ac0c2408f867604b4156802113b5020e09181ae80cb00ac6f4806480df2e6c68a83291a6101b62a38553035d01163dd8018804f05a40a2802b00da22a403781550312009c0bc81f701060004206800b0246023c7178044811f006402590b52116080c30581c9049d009e015806f02aa06240b28435011e103404e8b21092a009a047c02b010707b407c406f83de02840c4809f0ae205bc00c406d9152281400c809701423ca4036806f02890096008802502fe02b2037c019127601bc7ab834b03d600fc36c840080df0064812800311ea1f2c20086d91b921e6c7d18a270e5101b600c809701423ca4020806d0032100436c814b0c7a27e2036c02b0032025c05081591e5201040c2817900da3abc0a2893b07ee02d40f982fb0c92186430e829d1d2a369c86f828080db00640158097014205647948041030a05e409a8121022e01b41bc8f3f1c1a13d4276852d069e0d2c21080b9002e147416c406d8272041414e81450056006404b80a102b206142638f290c9224ec1fb80b5070e054c06486d900d237240a58712808305e40bf818b015a3cfc09c8019127602d41b28ba9187a018406488f504823452010c8d10033034400c884d004201040ff80828083)) (q (ReplayFast.packedGroup 5 0x1c160833b00321c846e480d1116a005c4608001024a00fc056818b0d06004404282a5127a22f411a8012800f0014001801b0e421c8c01082f31b921a8c45a801d113a0abc00b88c1003e226401188bd09522f0c06981490122220436282b1000d008e00281eb104a233200fc005001e000c00d801711821c846e48c2b0356233445e8659004900760078005004222d400b88c1000200fc0218078801b003400dcf410033000c0028fc7067601e40e1400d800a1c846e48019058203440064019800a0084006c8b5001a230400bc0050102000a006c0970019004e0d58898801b000c00280010e4a1dec3908dc90e3e38042da853d0a82095c436818b06960a7445e8363178606ac069815f0122226444086c50179002e0018bfd000a000c009845d02ce22f400681a1012a0d2c00b800302d2001431c800b1151005e007800302d2001422e88bd0d06351468f863f1afe17e475b401382ce004c00b80c9017a310a00bcd4502d2000c00288a9055e0ae403c889c8027000c0b4800f000a00cc0068639002e22a417f83350022000439088bd1b9212a407580df03562f0c44088b51132024400986c510d9005e001800502d218e431a8aed115100360018017003a003200bc003000a059c00ac3071179003616b803280170cd445a80098e42372406f4005808a003c0b4814f0016005c00480a102b21a0c00a801f006600fc00089d301fe0c6c36c80191b9224ec2c48b8b02fe004400d871300ce0a044788ef3016e0034002401f85ae000a00ac00f001602840c58169002e1a0c0048097016a0d2c1a789f90952027449d85891716007c019800100463f4403f80150232107405f80668047003c83b836d0532022414e401f88ba000a00bc1690016005c050400b813603cc06c86bd0582002a00bc097003e042c09b8159012a0eec0568139078e01bc04f80b5099204140a986dd0d7e053c07e80c30132018449d8041002e09042218398803f053c06485a3138a25d200ec00f0021006e001800f1716328c01282d700d5005e47f88f4801f18c4001400b9b920342001c167004e011400188ca801319643414007820221b2002c0051fea02ca002c0490221000e00b800b000619240078007034a0024092812300da3c64002400988aa07641c98130800f009c00b800b0006192404b832b02f2001c75781f2800f009c1958017001605dc001864b001e192404b8139026a00240bc807b000e018400d81c9003d00260878553069e00744fe81130012272c08f8898803b0d2c2a685532022096448980dc801f0984001800f0726009c00b800b0006003c01185470aa600748818082803b) (q (ReplayFast.packedGroup 1 0x5a40018007081a000416b81788003000c0028137000218340848014800f000430680970015000600281691152001400682ff02d2003c002800d0b2a) (ReplayFast.packedGroup 0 0xb380070002062c0b48005115222d4004801a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29559 : (runProg 6 (evenMask 217) (s29559,get4 s29559 0) p29559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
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
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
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
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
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
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1131,Z5750,Z1131,Z1131⟩,⟨(R u56 Z2047 56),(R Z7056 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2993⟩,⟨⟨(R u1 Z201 1),(R (R Z5221 u63 63) u127 127),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1351,Z6092,Z1351,Z1351⟩,⟨(R u109 Z2314 109),Z7312,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R u76 Z501 76),Z5401,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6472 u24 24),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2526 49),(R (R Z7639 u24 24) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3543⟩,⟨⟨Z920,Z5556,Z920,Z920⟩,⟨Z1825,Z6746,Z1825,Z1825⟩,⟨Z2770,(R Z7816 u64 64),Z2770,Z2770⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4847 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,(R (R Z5815 u63 63) u127 127),Z1148,Z1148⟩,⟨(R Z2133 u97 97),(R Z7113 u24 24),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3041⟩,⟨⟨Z283,Z5259,Z283,Z283⟩,⟨(R u83 Z1404 83),(R Z6166 u64 64),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u45 Z2331 45),(R Z7350 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3331⟩,⟨⟨(R u76 Z546 76),Z5432,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1581 93),(R Z6518 u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R (R Z7666 u24 24) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3615⟩,⟨⟨(R u83 Z971 83),(R (R Z5597 u63 63) u127 127),(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R u98 Z1860 98),(R (R Z6838 u64 64) u92 92),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R (R Z2835 u120 120) u127 127),Z3877⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4871 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1228,Z5966,Z1228,Z1228⟩,⟨Z2229,Z7148,Z2229,Z2229⟩,(R u44 Z3072 44)⟩,⟨⟨Z343,(R (R Z5302 u63 63) u127 127),Z343,Z343⟩,⟨(R u29 Z1468 29),Z6276,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),(R Z7394 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3413⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5470,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1652 80),Z6606,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u56 Z2646 56),(R Z7708 u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3680⟩,⟨⟨(R u83 Z1016 83),(R (R Z5642 u63 63) u127 127),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u98 Z1957 98),(R Z6890 u92 92),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u113 Z2928 113),(R Z4770 u72 72)⟩⟩,⟨⟨⟨Z160,Z5195,Z160,Z160⟩,⟨(R Z1304 u81 81),Z6016,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u44 Z2248 44),(R Z7239 u92 92),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z440 65),Z5342,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1494 93),Z6382,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2481 80),Z7531,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3467⟩,⟨⟨(R u80 Z759 80),Z5516,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6680,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2682 49),(R Z7775 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3763⟩,⟨⟨(R u93 Z1076 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2001 39),(R (R Z6991 u64 64) u92 92),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2973,(R (R (R Z4798 u63 63) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4829 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1135,(R (R Z5773 u63 63) u127 127),Z1135,Z1135⟩,⟨Z2067,(R Z7083 u24 24),Z2067,Z2067⟩,Z2997⟩,⟨⟨(R u65 Z232 65),Z5232,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1356 u92 92),Z6115,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2318 109),(R (R Z7332 u24 24) u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z529,Z5410,Z529,Z529⟩,⟨(R u93 Z1531 93),(R Z6480 u24 24),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),(R Z7652 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩,⟨⟨Z924,Z5569,Z924,Z924⟩,⟨(R u44 Z1835 44),(R Z6794 u24 24),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2780,(R Z7841 u64 64),Z2780,Z2780⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4852 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1173 u19 19) u24 24),Z5845,(R (R Z1173 u19 19) u24 24),(R (R Z1173 u19 19) u24 24)⟩,⟨(R u98 Z2170 98),(R Z7119 u92 92),(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R Z3048 u127 127)⟩,⟨⟨(R Z296 u72 72),(R (R Z5267 u63 63) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1415,Z6200,Z1415,Z1415⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7364,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3339⟩,⟨⟨Z551,(R (R Z5442 u63 63) u127 127),Z551,Z551⟩,⟨(R u93 Z1593 93),(R (R Z6530 u64 64) u92 92),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),(R (R Z7677 u24 24) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3619⟩,⟨⟨(R u83 (R Z983 u81 81) 83),Z5605,(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨(R u109 Z1905 109),(R Z6855 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2841 56),(R Z4009 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4886 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5984 u24 24),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2233,(R Z7166 u64 64),Z2233,Z2233⟩,Z3083⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5310,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1477 29),(R Z6290 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7503 u24 24),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3430⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5480 u63 63) u127 127),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6616,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2663,(R Z7718 u92 92),Z2663,Z2663⟩,Z3726⟩,⟨⟨(R u83 Z1022 83),(R (R Z5651 u63 63) u127 127),(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1965,(R Z6931 u64 64),Z1965,Z1965⟩,Z2942,(R Z4775 u72 72)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5203,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1315,Z6024,Z1315,Z1315⟩,⟨(R u44 Z2256 44),(R (R Z7247 u64 64) u92 92),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3196⟩,⟨⟨Z455,Z5353,Z455,Z455⟩,⟨(R u93 Z1498 93),Z6396,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2496 49),(R Z7538 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3496⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5529,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1789,(R Z6708 u64 64),Z1789,Z1789⟩,⟨(R u113 Z2714 113),(R Z7786 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3773⟩,⟨⟨(R u93 Z1088 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z7013,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,Z2979,(R Z4803 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4836 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R (R Z5787 u63 63) u127 127),Z1140,Z1140⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7089,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3009⟩,⟨⟨Z247,Z5240,Z247,Z247⟩,⟨Z1366,(R Z6126 u92 92),Z1366,Z1366⟩,⟨(R u109 Z2322 109),(R Z7338 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3320⟩,⟨⟨(R Z536 u12 12),(R (R Z5417 u63 63) u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1553,(R (R Z6490 u24 24) u64 64),Z1553,Z1553⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z7657 u24 24),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3585⟩,⟨⟨(R Z931 u81 81),(R (R Z5576 u63 63) u127 127),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u98 Z1845 98),(R Z6820 u24 24),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2784 u120 120),Z3860⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u83 Z1181 83),(R (R Z5856 u63 63) u127 127),(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u98 Z2182 98),(R (R Z7127 u64 64) u92 92),(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z3052⟩,⟨⟨(R u39 Z307 39),Z5280,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1422,Z6228,Z1422,Z1422⟩,⟨(R u109 Z2356 109),(R Z7369 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3355⟩,⟨⟨Z558,Z5452,Z558,Z558⟩,⟨(R (R Z1629 u16 16) u64 64),Z6582,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),(R (R Z7687 u24 24) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3647⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z5614,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1924,Z6860,Z1924,Z1924⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R Z4891 u72 72),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1254,Z5996,Z1254,Z1254⟩,⟨(R Z2237 u108 108),Z7185,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z357,Z5322,Z357,Z357⟩,⟨(R u93 Z1486 93),(R Z6358 u92 92),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,(R Z7508 u24 24),Z2435,Z2435⟩,Z3455⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5493 u63 63) u127 127),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u98 Z1752 98),Z6660,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2670,(R (R Z7726 u64 64) u92 92),Z2670,Z2670⟩,Z3735⟩,⟨⟨Z1031,Z5660,Z1031,Z1031⟩,⟨(R u98 Z1969 98),(R (R Z6971 u24 24) u92 92),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2958,(R Z4782 u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5209,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1323,Z6038,Z1323,Z1323⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z7264 u64 64),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3205⟩,⟨⟨(R u14 Z476 14),Z5368,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1502 29),(R (R Z6450 u24 24) u92 92),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),Z7543,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3527⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5535,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6720 u92 92),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2734,Z7803,Z2734,Z2734⟩,Z3797⟩,⟨⟨(R Z1117 u24 24),Z5732,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z2037 39),(R Z7030 u64 64),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z2985,(R Z4811 u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4842 u72 72),Z35,Z35⟩,⟨Z1144,Z5802,Z1144,Z1144⟩,⟨(R u109 Z2116 109),(R (R Z7107 u24 24) u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3029⟩,⟨⟨(R u14 Z261 14),(R (R Z5246 u63 63) u127 127),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1383,Z6138,Z1383,Z1383⟩,⟨(R u109 Z2326 109),(R Z7344 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3325⟩,⟨⟨(R u76 Z542 76),Z5426,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1564 29),(R Z6510 u92 92),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7662 u24 24),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3591⟩,⟨⟨(R u83 Z967 83),Z5584,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1851,(R Z6825 u24 24),Z1851,Z1851⟩,(R u56 (R u39 Z2793 39) 56),Z3873⟩⟩,⟨⟨⟨Z88,(R Z4865 u72 72),Z88,Z88⟩,⟨(R u83 Z1191 83),(R (R Z5868 u63 63) u127 127),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u44 Z2197 44),Z7141,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u44 Z3062 44)⟩,⟨⟨(R u39 Z315 39),Z5295,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1431,(R Z6252 u92 92),Z1431,Z1431⟩,⟨(R u109 Z2361 109),(R Z7376 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3373⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5461,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u80 Z1640 80),Z6592,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z7703 u92 92),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3672⟩,⟨⟨Z1005,(R (R Z5624 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1948,(R Z6877 u64 64),Z1948,Z1948⟩,Z2893,Z4565⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z4901 u72 72),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u93 Z1287 93),Z6008,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2243 44),Z7209,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5330,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1490 93),Z6370,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2470 80),(R Z7513 u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3462⟩,⟨⟨(R Z750 u13 13),Z5501,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z6672 u64 64),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R Z2677 u120 120),Z7771,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3758⟩,⟨⟨(R u29 Z1044 29),Z5673,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1987 39),(R Z6978 u24 24),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2964,(R Z4789 u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5216,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1330,(R Z6058 u92 92),Z1330,Z1330⟩,⟨(R u45 Z2300 45),Z7280,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3209⟩,⟨⟨(R u76 Z489 76),Z5380,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6460 u24 24),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7556 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3536⟩,⟨⟨Z901,Z5548,Z901,Z901⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6730 u64 64),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u56 Z2750 56),(R Z7807 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3827⟩,⟨⟨Z1122,(R (R Z5737 u63 63) u127 127),Z1122,Z1122⟩,⟨(R u56 Z2042 56),(R Z7041 u24 24),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2989,(R Z4817 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4826 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1132,(R (R Z5751 u63 63) u127 127),Z1132,Z1132⟩,⟨Z2048,Z7059,Z2048,Z2048⟩,Z2994⟩,⟨⟨(R u65 Z221 65),Z5228,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,(R Z6098 u64 64),Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z7314,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3312 u120 120) u127 127)⟩,⟨⟨(R Z510 u78 78),(R (R Z5402 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1527 93),(R Z6474 u24 24),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),(R (R Z7640 u24 24) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3563⟩,⟨⟨Z921,Z5557,Z921,Z921⟩,⟨(R u44 Z1826 44),(R Z6747 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2777,(R Z7817 u64 64),Z2777,Z2777⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1169 u19 19) u24 24),(R (R Z5816 u63 63) u127 127),(R (R Z1169 u19 19) u24 24),(R (R Z1169 u19 19) u24 24)⟩,⟨Z2136,(R Z7114 u24 24),Z2136,Z2136⟩,Z3045⟩,⟨⟨Z292,Z5261,Z292,Z292⟩,⟨(R u83 Z1406 83),Z6180,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u45 Z2332 45),(R Z7351 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3333⟩,⟨⟨(R u76 Z547 76),Z5433,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1582 93),(R Z6520 u92 92),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2586 49),(R Z7673 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3616⟩,⟨⟨(R u83 Z979 83),Z5601,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1863,Z6848,Z1863,Z1863⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),Z3878⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4873 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1229,Z5974,Z1229,Z1229⟩,⟨Z2230,Z7150,Z2230,Z2230⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z347 u72 72),Z5304,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1470 29),Z6278,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7396 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3417⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5472 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u92 92),Z6608,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u56 Z2647 56),(R Z7709 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3684⟩,⟨⟨(R u83 Z1018 83),Z5644,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u98 Z1961 98),Z6895,(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u113 Z2933 113),(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5198,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1307,Z6018,Z1307,Z1307⟩,⟨(R u44 Z2250 44),(R Z7240 u92 92),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z441 65),Z5347,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1495 93),Z6386,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u108 108),Z7533,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3489⟩,⟨⟨Z776,Z5519,Z776,Z776⟩,⟨Z1765,(R Z6688 u64 64),Z1765,Z1765⟩,⟨(R u49 Z2688 49),Z7783,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3764⟩,⟨⟨(R u93 Z1077 93),Z5700,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z2002 39),Z7001,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2975,(R Z4799 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4831 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,Z5776,Z1137,Z1137⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7084 u92 92),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2998⟩,⟨⟨(R u65 Z233 65),Z5233,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1357 u92 92),Z6116,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2319 109),(R Z7334 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3317⟩,⟨⟨Z531,(R (R Z5411 u63 63) u127 127),Z531,Z531⟩,⟨(R u93 Z1533 93),(R Z6482 u24 24),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7654 u24 24),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3575⟩,⟨⟨Z926,Z5570,Z926,Z926⟩,⟨(R u44 Z1836 44),Z6798,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2781 u120 120),(R Z7842 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3855⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4854 u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u83 Z1175 83),(R (R Z5846 u63 63) u127 127),(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u98 Z2171 98),(R Z7120 u92 92),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3049⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z5276 u63 63) u127 127),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1417,Z6212,Z1417,Z1417⟩,⟨(R u45 Z2337 45),Z7365,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3341⟩,⟨⟨Z554,Z5447,Z554,Z554⟩,⟨Z1606,(R (R Z6532 u64 64) u92 92),Z1606,Z1606⟩,⟨(R u113 Z2603 113),(R Z7678 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3620⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5606,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R u109 Z1906 109),Z6857,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2843 56),(R Z4011 u72 72)⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R Z4887 u72 72),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5986 u92 92),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2234,(R Z7169 u64 64),Z2234,Z2234⟩,Z3089⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5311 u63 63) u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6292 u64 64),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2409 109),(R Z7504 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3451⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5488,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u98 Z1749 98),(R Z6628 u64 64),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2664,(R Z7719 u92 92),Z2664,Z2664⟩,Z3729⟩,⟨⟨(R u83 Z1025 83),(R (R Z5652 u63 63) u127 127),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1966,(R Z6947 u24 24),Z1966,Z1966⟩,Z2946,(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5205,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1317,(R Z6026 u64 64),Z1317,Z1317⟩,⟨(R u44 Z2259 44),Z7257,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3197⟩,⟨⟨Z459,Z5358,Z459,Z459⟩,⟨(R u93 Z1499 93),(R Z6398 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z7540,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3512⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5530,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1799,(R Z6710 u64 64),Z1799,Z1799⟩,⟨(R u113 Z2719 113),(R Z7790 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3774⟩,⟨⟨Z1095,(R (R Z5716 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u39 Z2034 39),Z7014,(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z2982,(R Z4804 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R (R Z5788 u63 63) u127 127),Z1141,Z1141⟩,⟨(R (R Z2082 u72 72) u120 120),Z7091,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R Z3022 u63 63)⟩,⟨⟨(R u14 Z249 14),Z5242,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1370,(R Z6128 u92 92),Z1370,Z1370⟩,⟨(R u109 Z2323 109),(R Z7339 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3321⟩,⟨⟨(R Z537 u12 12),Z5418,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1554 29),(R (R Z6492 u24 24) u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),(R Z7658 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3586⟩,⟨⟨(R Z932 u81 81),Z5578,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u98 Z1847 98),(R Z6821 u24 24),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R Z2786 u120 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4859 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,(R (R Z5861 u63 63) u127 127),Z1184,Z1184⟩,⟨(R Z2185 u108 108),Z7137,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u44 Z3055 44)⟩,⟨⟨Z308,Z5283,Z308,Z308⟩,⟨Z1424,Z6240,Z1424,Z1424⟩,⟨(R u109 Z2357 109),Z7371,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3357⟩,⟨⟨Z564,(R (R Z5453 u63 63) u127 127),Z564,Z564⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6584,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2613 113),(R Z7697 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3649⟩,⟨⟨Z989,Z5615,Z989,Z989⟩,⟨Z1940,Z6861,Z1940,Z1940⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4313⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z5998,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2238 u108 108),(R Z7203 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z360,Z5324,Z360,Z360⟩,⟨(R u93 Z1487 93),(R Z6360 u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2440 44),(R Z7509 u24 24),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3456⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5496,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u98 Z1753 98),Z6664,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2674,(R (R Z7729 u64 64) u92 92),Z2674,Z2674⟩,Z3738⟩,⟨⟨Z1034,(R (R Z5662 u63 63) u127 127),Z1034,Z1034⟩,⟨Z1974,(R Z6974 u24 24),Z1974,Z1974⟩,Z2959,(R (R (R Z4783 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5211,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1327,Z6046,Z1327,Z1327⟩,⟨(R u44 (R Z2268 u12 12) 44),Z7266,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3206⟩,⟨⟨(R u14 Z478 14),Z5370,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z6451 u24 24) u92 92),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2511 113),Z7544,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3528⟩,⟨⟨Z883,Z5537,Z883,Z883⟩,⟨(R (R Z1813 u97 97) u103 103),Z6722,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u56 Z2736 56),Z7804,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3799⟩,⟨⟨(R Z1118 u24 24),Z5733,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z7033 u64 64),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z2986,(R (R (R Z4812 u63 63) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4843 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1145,Z5804,Z1145,Z1145⟩,⟨(R u109 Z2121 109),(R Z7109 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3033⟩,⟨⟨(R u14 Z262 14),Z5253,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u83 Z1400 83),Z6150,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u109 Z2328 109),(R Z7345 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3326⟩,⟨⟨(R u76 Z543 76),Z5428,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1565 29),(R Z6512 u92 92),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,(R Z7663 u24 24),Z2575,Z2575⟩,Z3594⟩,⟨⟨(R u83 Z968 83),(R (R Z5585 u63 63) u127 127),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1854,(R (R Z6828 u24 24) u64 64),Z1854,Z1854⟩,(R u56 Z2794 56),Z3874⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4866 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u83 Z1192 83),Z5954,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u44 Z2198 44),Z7143,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u44 Z3066 44)⟩,⟨⟨Z317,Z5296,Z317,Z317⟩,⟨(R Z1437 u12 12),Z6260,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2363 109),Z7385,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3392⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5463 u63 63) u127 127),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u80 Z1642 80),Z6596,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 (R u83 Z2617 83) 113),(R (R Z7704 u64 64) u92 92),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3675⟩,⟨⟨Z1009,Z5635,Z1009,Z1009⟩,⟨(R u98 Z1951 98),(R Z6883 u64 64),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u49 Z2895 49),(R (R Z4705 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4902 u63 63) u72 72) u127 127),Z141,Z141⟩,⟨(R u93 Z1292 93),Z6010,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2244 44),(R Z7214 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5335,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1491 93),Z6372,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2471 80),(R Z7514 u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3463⟩,⟨⟨(R u80 Z755 80),(R (R Z5502 u63 63) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6674,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2678,Z7772,Z2678,Z2678⟩,Z3759⟩,⟨⟨(R u29 Z1056 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z1996 39),(R Z6979 u24 24),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2965,(R Z4794 u72 72)⟩⟩,⟨⟨⟨Z194,Z5217,Z194,Z194⟩,⟨Z1341,Z6070,Z1341,Z1341⟩,⟨(R u45 Z2303 45),(R Z7282 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3302⟩,⟨⟨Z495,Z5387,Z495,Z495⟩,⟨(R u29 Z1507 29),(R Z6462 u24 24),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,(R (R Z7634 u24 24) u92 92),Z2522,Z2522⟩,Z3538⟩,⟨⟨Z905,Z5549,Z905,Z905⟩,⟨Z1818,(R Z6736 u24 24),Z1818,Z1818⟩,⟨Z2754,(R Z7811 u64 64),Z2754,Z2754⟩,Z3829⟩,⟨⟨Z1124,(R (R Z5742 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u56 Z2044 56),Z7044,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2990,(R Z4819 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4827 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1133,(R (R Z5752 u63 63) u127 127),Z1133,Z1133⟩,⟨(R u56 Z2049 56),Z7060,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z2995⟩,⟨⟨(R u65 Z226 65),Z5229,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1354 u92 92),(R Z6100 u64 64),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2316 109),Z7315,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3313 u127 127)⟩,⟨⟨Z512,Z5403,Z512,Z512⟩,⟨(R u93 Z1528 93),(R Z6476 u24 24),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),(R (R Z7641 u24 24) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3564⟩,⟨⟨Z922,(R (R Z5558 u63 63) u127 127),Z922,Z922⟩,⟨(R u44 Z1827 44),(R Z6767 u24 24),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2778,(R Z7836 u64 64),Z2778,Z2778⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4849 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1171 u19 19) u24 24),Z5838,(R (R Z1171 u19 19) u24 24),(R (R Z1171 u19 19) u24 24)⟩,⟨(R u44 Z2140 44),(R Z7116 u24 24),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R Z3046 u127 127)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5262,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1409 u92 92),(R Z6186 u24 24),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7352 u64 64) u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3335⟩,⟨⟨(R u76 Z548 76),Z5438,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1590 93),(R Z6524 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2587 49),(R Z7674 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3617⟩,⟨⟨(R u83 Z980 83),Z5602,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R Z1869 u108 108),Z6850,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4874 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1232,Z5976,Z1232,Z1232⟩,⟨Z2231,(R Z7151 u64 64),Z2231,Z2231⟩,Z3079⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5305,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1474 29),Z6284,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2386 45),(R Z7397 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3422⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5476,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6610,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,(R Z7710 u92 92),Z2652,Z2652⟩,Z3688⟩,⟨⟨(R u83 Z1019 83),Z5645,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u98 Z1962 98),Z6899,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u113 Z2934 113),(R Z4773 u72 72)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5199,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1309,Z6020,Z1309,Z1309⟩,⟨(R u44 Z2253 44),(R Z7242 u92 92),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3183⟩,⟨⟨(R u65 Z447 65),Z5349,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),Z6388,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),Z7535,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3493⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5520 u63 63) u127 127),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u39 Z1770 39),Z6694,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2708 113),Z7784,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3765⟩,⟨⟨(R u93 Z1082 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2030,Z7010,Z2030,Z2030⟩,Z2976,(R Z4800 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4833 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1138,(R (R Z5778 u63 63) u127 127),Z1138,Z1138⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7086,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z2999⟩,⟨⟨(R u65 Z239 65),(R (R Z5234 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1359 u92 92),(R Z6122 u24 24),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2320 109),(R Z7335 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3318⟩,⟨⟨(R Z533 u12 12),Z5415,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1535 93),(R Z6486 u24 24),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),(R Z7655 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3581⟩,⟨⟨Z927,(R (R Z5571 u63 63) u127 127),Z927,Z927⟩,⟨Z1837,(R Z6805 u64 64),Z1837,Z1837⟩,⟨(R Z2782 u120 120),(R Z7850 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4856 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u83 Z1179 83),(R (R Z5851 u63 63) u127 127),(R u83 Z1179 83),(R u83 Z1179 83)⟩,⟨(R u98 Z2179 98),(R Z7125 u92 92),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R Z3050 u127 127)⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5278,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1418,Z6214,Z1418,Z1418⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7366,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3351⟩,⟨⟨Z555,Z5449,Z555,Z555⟩,⟨(R (R Z1627 u16 16) u24 24),Z6572,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2604 113),(R (R Z7681 u24 24) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3642⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R (R Z5607 u63 63) u127 127),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R u109 Z1917 109),Z6858,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u56 Z2846 56),(R (R (R Z4045 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4888 u63 63) u72 72) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5988 u92 92),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2235,Z7170,Z2235,Z2235⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z352 u103 103),(R (R Z5312 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1484 93),(R Z6354 u24 24),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),(R Z7506 u24 24),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3452⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5489,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u98 Z1750 98),Z6654,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2668,(R (R Z7722 u64 64) u92 92),Z2668,Z2668⟩,Z3730⟩,⟨⟨Z1027,Z5656,Z1027,Z1027⟩,⟨(R u98 Z1967 98),Z6951,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2950,(R Z4779 u72 72)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5207 u63 63) u127 127),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1321,(R Z6028 u64 64),Z1321,Z1321⟩,⟨(R u44 (R Z2264 u12 12) 44),Z7259,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3199⟩,⟨⟨(R u14 Z465 14),Z5360,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1500,(R Z6399 u64 64),Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z7541,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5531 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,(R Z6712 u64 64),Z1800,Z1800⟩,⟨(R u113 Z2720 113),(R Z7795 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3793⟩,⟨⟨Z1114,Z5719,Z1114,Z1114⟩,⟨(R u39 Z2035 39),(R Z7015 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2983,(R Z4806 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4838 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,Z5797,Z1142,Z1142⟩,⟨(R u109 Z2110 109),Z7092,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3023⟩,⟨⟨(R u14 Z256 14),Z5244,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1381 u19 19),Z6134,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u109 Z2324 109),(R Z7341 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3323⟩,⟨⟨(R u76 Z539 76),Z5419,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1555 29),(R Z6498 u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z7659 u24 24) u64 64),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3587⟩,⟨⟨(R Z933 u81 81),Z5579,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u98 Z1848 98),(R Z6823 u24 24),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2787,Z3866⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4861 u72 72),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u83 Z1186 83),(R (R Z5862 u63 63) u127 127),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z2189,Z7139,Z2189,Z2189⟩,(R u44 Z3060 44)⟩,⟨⟨(R u39 Z309 39),(R (R Z5284 u63 63) u127 127),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1426,(R Z6246 u24 24),Z1426,Z1426⟩,⟨(R u109 Z2358 109),Z7373,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3359⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5458,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6586,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z7699 u92 92),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z3651⟩,⟨⟨Z1003,(R (R Z5616 u63 63) u127 127),Z1003,Z1003⟩,⟨(R Z1945 u34 34),(R Z6862 u64 64),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),Z4459⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R Z4895 u72 72),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u93 Z1281 93),Z6000,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2239 u108 108),Z7206,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z366,Z5325,Z366,Z366⟩,⟨(R u93 Z1488 93),Z6366,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2446 44),(R Z7510 u24 24),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3458⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5498 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u98 Z1755 98),Z6668,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2675 u120 120),(R (R Z7731 u64 64) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3741⟩,⟨⟨(R Z1041 u92 92),Z5666,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u39 Z1983 39),(R Z6976 u24 24),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2961,(R Z4786 u72 72)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5213,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1328,(R Z6054 u24 24),Z1328,Z1328⟩,⟨(R u45 Z2297 45),Z7269,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3207⟩,⟨⟨(R Z483 u12 12),(R (R Z5372 u63 63) u127 127),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1504 29),(R (R Z6452 u24 24) u92 92),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2512 113),(R Z7545 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3531⟩,⟨⟨Z894,(R (R Z5541 u63 63) u127 127),Z894,Z894⟩,⟨(R (R Z1814 u97 97) u103 103),Z6723,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u56 Z2748 56),Z7805,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3800⟩,⟨⟨(R Z1119 u24 24),Z5735,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z2039 39),(R Z7035 u64 64),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2987,(R Z4813 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4844 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1146,(R (R Z5806 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u109 Z2122 109),(R Z7110 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3034⟩,⟨⟨(R u14 Z267 14),(R (R Z5257 u63 63) u127 127),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u83 Z1401 83),Z6154,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2329,(R Z7347 u92 92),Z2329,Z2329⟩,Z3327⟩,⟨⟨(R u76 Z544 76),Z5429,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1567 29),(R Z6514 u92 92),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),(R Z7664 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3613⟩,⟨⟨(R u83 Z969 83),(R (R Z5586 u63 63) u127 127),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨(R u98 Z1856 98),(R Z6831 u92 92),(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u56 (R u39 Z2797 39) 56),Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u83 Z1193 83),Z5958,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u44 Z2199 44),(R Z7144 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3067⟩,⟨⟨(R u39 Z320 39),(R (R Z5297 u63 63) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1438 u12 12),Z6272,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R Z2381 u78 78),Z7386,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3393⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5464,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u80 Z1646 80),(R Z6598 u64 64),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2628,(R Z7706 u92 92),Z2628,Z2628⟩,Z3677⟩,⟨⟨(R (R Z1010 u19 19) u24 24),(R (R Z5637 u63 63) u127 127),(R (R Z1010 u19 19) u24 24),(R (R Z1010 u19 19) u24 24)⟩,⟨Z1953,Z6887,Z1953,Z1953⟩,(R u113 Z2921 113),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨Z147,(R (R (R Z4903 u63 63) u72 72) u127 127),Z147,Z147⟩,⟨(R u93 Z1293 93),Z6012,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2245 44),(R Z7229 u24 24),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5337,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1492 93),Z6378,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2476 80),(R Z7516 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3464⟩,⟨⟨(R u80 Z757 80),(R (R Z5507 u63 63) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6676,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R Z2679 u120 120),Z7773,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3761⟩,⟨⟨Z1065,Z5688,Z1065,Z1065⟩,⟨(R u39 Z1999 39),(R (R Z6981 u24 24) u64 64),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2968,(R Z4796 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5219,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,Z6082,Z1342,Z1342⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7308 u24 24),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3303⟩,⟨⟨(R u76 Z499 76),(R (R Z5389 u63 63) u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6464 u24 24),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2523 49),(R (R Z7635 u24 24) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3540⟩,⟨⟨Z906,(R (R Z5550 u63 63) u127 127),Z906,Z906⟩,⟨(R u44 Z1823 44),(R Z6737 u92 92),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2768,(R Z7814 u64 64),Z2768,Z2768⟩,Z3830⟩,⟨⟨Z1127,Z5745,Z1127,Z1127⟩,⟨Z2045,Z7045,Z2045,Z2045⟩,Z2991,(R Z4823 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4828 u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1134,(R (R Z5760 u63 63) u127 127),Z1134,Z1134⟩,⟨(R u56 Z2050 56),(R Z7067 u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z2996⟩,⟨⟨(R u65 Z227 65),Z5230,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1355 u92 92),Z6114,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2317 109),(R Z7319 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z524,(R (R Z5407 u63 63) u127 127),Z524,Z524⟩,⟨(R u93 Z1530 93),(R Z6478 u24 24),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7642 u24 24) u64 64) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩,⟨⟨Z923,Z5567,Z923,Z923⟩,⟨Z1828,(R Z6778 u64 64),Z1828,Z1828⟩,⟨Z2779,(R Z7839 u64 64),Z2779,Z2779⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4850 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1172 u24 24),(R (R Z5842 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2152 44),(R (R Z7117 u24 24) u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3047 u127 127)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5266,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1414,(R Z6192 u92 92),Z1414,Z1414⟩,⟨(R u45 Z2335 45),Z7362,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3337⟩,⟨⟨Z550,Z5441,Z550,Z550⟩,⟨(R u93 Z1591 93),(R Z6528 u92 92),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2589 49),(R Z7676 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3618⟩,⟨⟨(R u83 Z981 83),Z5603,(R u83 Z981 83),(R u83 Z981 83)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6851,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z2839 u103 103) u127 127),Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1238,(R Z5982 u24 24),Z1238,Z1238⟩,⟨Z2232,(R Z7162 u64 64),Z2232,Z2232⟩,Z3080⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5306 u63 63) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1476 29),Z6288,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2395 45),(R (R Z7501 u24 24) u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3427⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5478,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6612,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2662,(R (R Z7711 u64 64) u92 92),Z2662,Z2662⟩,Z3725⟩,⟨⟨(R u83 Z1021 83),(R (R Z5646 u63 63) u127 127),(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u98 Z1963 98),(R Z6900 u64 64),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u113 Z2939 113),(R Z4774 u72 72)⟩⟩,⟨⟨⟨Z164,Z5201,Z164,Z164⟩,⟨Z1310,Z6022,Z1310,Z1310⟩,⟨(R u44 Z2254 44),(R Z7245 u92 92),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3195⟩,⟨⟨(R u65 Z452 65),(R (R Z5351 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1497 93),Z6392,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),Z7536,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3495⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5527,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u39 Z1771 39),(R Z6700 u64 64),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2713 113),Z7785,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3769⟩,⟨⟨(R u93 Z1083 93),(R (R Z5706 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2032 39),Z7011,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2978,(R Z4802 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4835 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,(R (R Z5782 u63 63) u127 127),Z1139,Z1139⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7087,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3003⟩,⟨⟨Z244,Z5238,Z244,Z244⟩,⟨Z1360,(R Z6124 u24 24),Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R Z7337 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3319⟩,⟨⟨(R Z534 u12 12),(R (R Z5416 u63 63) u127 127),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1552 u78 78),(R Z6488 u24 24),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2553 113),(R Z7656 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3582⟩,⟨⟨(R Z930 u81 81),Z5572,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u44 Z1838 44),(R (R Z6818 u24 24) u92 92),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2783 u120 120),Z3857⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4857 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u83 Z1180 83),(R (R Z5852 u63 63) u127 127),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u98 Z2180 98),(R Z7126 u92 92),(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R Z3051 u127 127)⟩,⟨⟨Z300,Z5279,Z300,Z300⟩,⟨Z1420,Z6224,Z1420,Z1420⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7368,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3352⟩,⟨⟨Z557,Z5451,Z557,Z557⟩,⟨(R (R Z1628 u24 24) u64 64),Z6580,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 (R u83 Z2605 83) 113),(R (R Z7684 u24 24) u64 64),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3644⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z5611,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6859,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u56 Z2852 56),(R (R (R Z4047 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4889 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5994,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2236 u108 108),Z7174,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z354,Z5320,Z354,Z354⟩,⟨(R u93 Z1485 93),(R Z6356 u24 24),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),(R Z7507 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3454⟩,⟨⟨Z724,Z5491,Z724,Z724⟩,⟨(R u98 Z1751 98),Z6656,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2669,(R Z7723 u92 92),Z2669,Z2669⟩,Z3732⟩,⟨⟨Z1028,Z5658,Z1028,Z1028⟩,⟨(R u98 Z1968 98),(R Z6958 u64 64),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2953,(R Z4781 u72 72)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5208,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1322,Z6030,Z1322,Z1322⟩,⟨(R u44 (R Z2266 u12 12) 44),Z7262,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3200⟩,⟨⟨(R u14 Z466 14),(R (R Z5362 u63 63) u127 127),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1501 29),(R Z6400 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z7542,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5533,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1811,(R Z6719 u24 24),Z1811,Z1811⟩,⟨Z2731,(R Z7796 u64 64),Z2731,Z2731⟩,Z3794⟩,⟨⟨(R Z1116 u24 24),(R (R Z5724 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z7026 u64 64),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z2984,(R Z4810 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z4839 u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1143,(R (R Z5801 u63 63) u127 127),Z1143,Z1143⟩,⟨(R u109 Z2115 109),Z7093,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3028⟩,⟨⟨(R u14 Z258 14),Z5245,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1382 u19 19),Z6136,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨(R u109 Z2325 109),(R (R Z7342 u24 24) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3324⟩,⟨⟨(R u76 Z541 76),Z5424,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1556 29),(R Z6500 u92 92),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),(R Z7661 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩,⟨⟨(R Z934 u81 81),(R (R Z5580 u63 63) u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1850,(R Z6824 u24 24),Z1850,Z1850⟩,(R u56 (R u39 Z2790 39) 56),Z3868⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4862 u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u83 Z1187 83),(R (R Z5867 u63 63) u127 127),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u44 Z2196 44),Z7140,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3061⟩,⟨⟨(R u39 Z310 39),Z5292,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1428,(R Z6248 u24 24),Z1428,Z1428⟩,⟨(R u109 Z2360 109),Z7375,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3372⟩,⟨⟨(R u76 Z593 76),Z5459,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6588,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2615 113),(R Z7702 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3671⟩,⟨⟨Z1004,Z5620,Z1004,Z1004⟩,⟨(R Z1946 u34 34),(R Z6873 u64 64),(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z6006,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2240 u108 108),Z7207,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5326 u63 63) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1489 93),Z6368,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7511 u24 24) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3460⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5500,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u98 Z1756 98),(R Z6670 u64 64),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2676 u120 120),Z7770,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3756⟩,⟨⟨Z1042,Z5669,Z1042,Z1042⟩,⟨(R u39 Z1984 39),(R Z6977 u24 24),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2962,(R Z4787 u72 72)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5215,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1329,(R Z6056 u24 24),Z1329,Z1329⟩,⟨(R u45 Z2299 45),(R Z7271 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3208⟩,⟨⟨(R u76 Z488 76),Z5379,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1505 29),(R Z6458 u24 24),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),Z7554,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3533⟩,⟨⟨Z900,Z5545,Z900,Z900⟩,⟨(R Z1815 u97 97),Z6729,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u56 Z2749 56),Z7806,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3823⟩,⟨⟨(R Z1121 u24 24),Z5736,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z7039,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,Z2988,(R Z4814 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4846 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1147,(R (R Z5810 u63 63) u127 127),Z1147,Z1147⟩,⟨(R u109 Z2128 109),(R Z7112 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3035⟩,⟨⟨Z270,Z5258,Z270,Z270⟩,⟨(R u83 Z1403 83),Z6156,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u45 Z2330 45),(R Z7348 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3328⟩,⟨⟨(R u76 Z545 76),(R (R Z5430 u63 63) u127 127),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1580 93),(R Z6516 u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),(R Z7665 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3614⟩,⟨⟨(R u83 Z970 83),Z5593,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨(R u98 Z1857 98),(R Z6837 u92 92),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4869 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1198,Z5964,Z1198,Z1198⟩,⟨Z2209,Z7146,Z2209,Z2209⟩,(R u44 Z3068 44)⟩,⟨⟨Z340,Z5300,Z340,Z340⟩,⟨(R Z1439 u12 12),Z6274,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2382,(R Z7387 u64 64),Z2382,Z2382⟩,Z3395⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5466,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1648 80),(R Z6600 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u56 Z2645 56),(R Z7707 u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3679⟩,⟨⟨(R Z1015 u24 24),Z5638,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u98 Z1956 98),(R Z6889 u24 24),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u113 Z2927 113),(R Z4769 u72 72)⟩⟩,⟨⟨⟨Z148,Z5194,Z148,Z148⟩,⟨(R u93 Z1299 93),Z6014,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2247 44),(R Z7230 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3158⟩,⟨⟨(R u1 Z408 1),(R (R Z5339 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),Z6380,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2477 80),(R (R Z7521 u64 64) u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3465⟩,⟨⟨(R u80 Z758 80),(R (R Z5508 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6678,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R Z2680 u120 120),Z7774,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3762⟩,⟨⟨(R u93 Z1070 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2000 39),(R Z6984 u92 92),(R u39 Z2000 39),(R u39 Z2000 39)⟩,Z2970,(R Z4797 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5220,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1350,Z6086,Z1350,Z1350⟩,⟨(R u109 Z2313 109),Z7311,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3306⟩,⟨⟨(R u76 Z500 76),Z5398,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1509 29),(R Z6470 u24 24),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),(R (R Z7637 u24 24) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3542⟩,⟨⟨Z907,Z5554,Z907,Z907⟩,⟨Z1824,Z6740,Z1824,Z1824⟩,⟨Z2769,Z7815,Z2769,Z2769⟩,Z3831⟩,⟨⟨Z1128,(R (R Z5746 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u56 Z2046 56),Z7054,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z2992,(R Z4824 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29559 ok29559)
