import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s28629 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827138461597726) (lf 57349) (lf 57349)) (node (lf 11068532865973856059404) (lf 8264961092519480180776) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 22414966798) (lf 8707529810309797806088) (lf 22414966798) (lf 22414966798)) (node (lf 9298276040563618513108) (lf 1153051260267364422) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11342520453) (lf 864791194952532022) (lf 11342520453) (lf 11342520453)) (node (lf 134702322573461) (lf 8265006131814288850990) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549304248956272724) (lf 8560172032700990390284) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 141303956119745)) (node (node (lf 5704425491) (lf 819749693805658128) (lf 5704425491) (lf 5704425491)) (node (lf 4362592287) (lf 9298167925027583557696) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 134150485868566) (lf 1990851) (lf 1990851)) (lf 3457325)) (node (node (lf 1335331) (lf 6641602572536254922782) (lf 1335331) (lf 1335331)) (node (lf 963880284776317062) (lf 1269798) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792478797) (lf 114362498285638) (lf 68726792478797) (lf 68726792478797)) (lf 3539313))) (node (node (node (lf 1335443) (lf 918826693899681832) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 7084333445201925619756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8929188018558074372242) (lf 11812274184) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775308983) (lf 1153056760107286632) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5167489035) (lf 1008913531800387648) (lf 5167489035) (lf 5167489035)) (node (lf 104465887019158) (lf 9298167915131978907694) (lf 104465887019158) (lf 104465887019158)) (node (lf 2056403) (lf 130853696028686) (lf 2056403) (lf 2056403)) (lf 3326211)) (node (node (lf 47832447049751) (lf 1116988373152940048) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223028284) (lf 9298276022413756923988) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241445) (lf 107763145932836) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 99517145063557) (lf 8264925058224903012382) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595147973) (lf 16845930564) (lf 128106595147973) (lf 128106595147973)) (node (lf 1067481769849749676) (lf 134153572876356) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3506557))) (node (node (node (lf 13221568645) (lf 954857689941966892) (lf 13221568645) (lf 13221568645)) (node (lf 855780697969082510) (lf 7527136367765052981292) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1098995421161226388) (lf 8707745983091911983112) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141303956300009)) (node (node (lf 17043571204107) (lf 1008922877850550356) (lf 17043571204107) (lf 17043571204107)) (node (lf 1564851) (lf 9298167918430513791028) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 9932423188) (lf 15101305045) (lf 15101305045)) (lf 3408145)) (node (node (lf 118209782145171) (lf 1135007169977434128) (lf 118209782145171) (lf 118209782145171)) (node (lf 680003) (lf 1130531058946473992) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 17181311014) (lf 15638257863) (lf 15638257863)) (lf 3375437)) (node (node (lf 1384489) (lf 7822284265248361283614) (lf 1384489) (lf 1384489)) (node (lf 630859) (lf 891820488761327684) (lf 630859) (lf 630859)) (node (lf 16577896691) (lf 135255500439656) (lf 16577896691) (lf 16577896691)) (lf 94568939094032))) (node (node (node (lf 4764917767) (lf 1008901980485607470) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 7084360467899201519662) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951430) (lf 140753461379080) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224719037)) (node (node (lf 95668115988618) (lf 819741997224149008) (lf 95668115988618) (lf 95668115988618)) (node (lf 4094074925) (lf 8265042170506912530496) (lf 4094074925) (lf 4094074925)) (node (lf 17248821457) (lf 90170020102166) (lf 17248821457) (lf 17248821457)) (lf 3408159)) (node (node (lf 156136825651212) (lf 1117009263874179088) (lf 156136825651212) (lf 156136825651212)) (node (lf 117111478853765) (lf 140747891392526) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474212521) (lf 1108013059601661990) (lf 128108474212521) (lf 128108474212521)) (lf 3375457)) (node (node (lf 3154485291) (lf 9150548917749667250206) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 15973613723) (lf 130306155323589) (lf 130306155323589)) (node (lf 112434676557187076642734132) (lf 1098992671441977412) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 123151745310736)))) (node (node (node (node (lf 1106053) (lf 1008895937332641822) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 7822320299542938452008) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027423944) (lf 936831194992132104) (lf 14027423944) (lf 14027423944)) (node (lf 9298262528114529304756) (lf 1062977069367787624) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1138699) (lf 1008906383028650038) (lf 1138699) (lf 1138699)) (node (lf 134702322458773) (lf 9150485876150976970798) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 1044949472155336716) (lf 761931) (lf 761931)) (lf 141304157438144)) (node (node (lf 12147925139) (lf 954857684640038928) (lf 12147925139) (lf 12147925139)) (node (lf 516151) (lf 9298122893429356281928) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 936857584211116054) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 417827) (lf 7527046288075924013086) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 17181925414) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 127557308907624) (lf 8389500973) (lf 8389500973)) (lf 3277175))) (node (node (node (lf 872488965) (lf 1008898686447255592) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488437388) (lf 9150368781461153497132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704818709) (lf 1044931879700856840) (lf 5704818709) (lf 5704818709)) (lf 1117028513516142774)) (node (node (lf 42334217707533) (lf 918844288233209928) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252682399894) (lf 7379562419573154644020) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956932425629850) (lf 135249460641806) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3514795)) (node (node (lf 10256777044239291965446) (lf 954862082686615568) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 21475369022) (lf 738675560167014408) (lf 21475369022) (lf 21475369022)) (node (lf 16443547845) (lf 129753378816036) (lf 16443547845) (lf 16443547845)) (lf 3522881)) (node (node (lf 6641602578041397330052) (lf 7822230222052832739358) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147913) (lf 2056400) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407344877742) (lf 127556637229126) (lf 131407344877742) (lf 131407344877742)) (lf 3408255))) (node (node (node (lf 11074183301) (lf 1116987276527599660) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176731410574) (lf 9150449846254446313516) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839151175) (lf 8560181037701221892104) (lf 5839151175) (lf 5839151175)) (lf 140754200477940)) (node (node (lf 2080514063) (lf 1135023667417153620) (lf 2080514063) (lf 2080514063)) (node (lf 1466539) (lf 7896071254737473241142) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 13959856148) (lf 16980353237) (lf 16980353237)) (lf 3195157)) (node (node (lf 7896026205551422750854) (lf 963875879145439248) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1728707) (lf 1130538755527983112) (lf 1728707) (lf 1728707)) (node (lf 1108016365787996358) (lf 15570108454) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3359055)) (node (node (lf 57727112224777) (lf 9298023791147809767454) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053954476615417994) (lf 1130531062973005892) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577880243) (lf 16376512628) (lf 16577880243) (lf 16577880243)) (lf 98966985670672))) (node (node (node (lf 13355786375) (lf 819754099167117364) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 7084369475098456277038) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553853078) (lf 81373255860236) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9445872513900345131196)) (node (node (lf 149534722342924) (lf 954849988058529808) (lf 149534722342924) (lf 149534722342924)) (node (lf 8389107757) (lf 7896125303430559924288) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 1044917583901671446) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 157234323775510) (lf 1117015860944044048) (lf 157234323775510) (lf 157234323775510)) (node (lf 7822338331541218279556) (lf 1130531059751780372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1049465172316979368) (lf 17181818918) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3514795)) (node (node (lf 15772000427) (lf 9298275992726942973982) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 17181573275) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104664576213) (lf 9003074065242245660740) (lf 139104664576213) (lf 139104664576213)) (lf 138549404860432)))) (node (node (node (node (lf 1597573) (lf 1134996726899245086) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 9298059825442386935848) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 90169080578056) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1099008065410072684) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476770955) (lf 900827140743299136) (lf 11476770955) (lf 11476770955)) (node (lf 1098977826827436180) (lf 9298077843139431333934) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810635) (lf 140751448145932) (lf 1810635) (lf 1810635)) (lf 3187075)) (node (node (lf 14295408773) (lf 1135001672419213328) (lf 14295408773) (lf 14295408773)) (node (lf 12953575607) (lf 8265096220299510841420) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 140751448227862) (lf 7315693637) (lf 7315693637)) (lf 3424565)) (node (node (lf 1351717) (lf 9150359766565317345310) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 16846028976) (lf 7047028807) (lf 7047028807)) (node (lf 139104127639725) (lf 17181573296) (lf 139104127639725) (lf 139104127639725)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 878297596391964716) (lf 1409392645) (lf 1409392645)) (node (lf 1360121175480811558) (lf 9297969755648862617644) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 134704470319301) (lf 127552476479496) (lf 134704470319301) (lf 134704470319301)) (lf 2039929)) (node (node (lf 112711552835717) (lf 954875284275494988) (lf 112711552835717) (lf 112711552835717)) (node (lf 516139) (lf 8265006135112823734324) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 936857583674245134) (lf 8389402717) (lf 8389402717)) (lf 3211529)) (node (node (lf 10671546503) (lf 1135006070465789968) (lf 10671546503) (lf 10671546503)) (node (lf 12953559217) (lf 10402988040) (lf 12953559217) (lf 12953559217)) (node (lf 7986815079) (lf 8707745998485074772004) (lf 7986815079) (lf 7986815079)) (lf 3260741)) (node (node (lf 8412526040113556504708) (lf 9297969747952281223198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035209) (lf 16846258284) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407344877742) (lf 17181491270) (lf 131407344877742) (lf 131407344877742)) (lf 3539327))) (node (node (node (lf 1105927) (lf 864786796906020910) (lf 1105927) (lf 1105927)) (node (lf 106114751783081) (lf 7822338316140471222316) (lf 106114751783081) (lf 106114751783081)) (node (lf 65426781003847) (lf 130855843463176) (lf 65426781003847) (lf 65426781003847)) (lf 2072827)) (node (node (lf 25840603750407) (lf 1135030262339436640) (lf 25840603750407) (lf 25840603750407)) (node (lf 2056363) (lf 8265042165009354391606) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 936856484565254164) (lf 15101321375) (lf 15101321375)) (lf 3293463)) (node (node (lf 1220745) (lf 954873077803057168) (lf 1220745) (lf 1220745)) (node (lf 97926681115943860034904130) (lf 16845471756) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8121032745) (lf 2097190) (lf 8121032745) (lf 8121032745)) (lf 3539285)) (node (node (lf 128104984289417) (lf 8265060166213724373022) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249052438445024641036) (lf 140750642962500) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727597867123) (lf 17181868148) (lf 68727597867123) (lf 68727597867123)) (lf 107215269134352))) (node (node (node (lf 891795199122014343) (lf 954862087988478004) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 29140480991253) (lf 7896026214343152943150) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510272585) (lf 1062946278478807052) (lf 6510272585) (lf 6510272585)) (lf 3129462)) (node (node (lf 1543675923) (lf 1134993975837704208) (lf 1543675923) (lf 1543675923)) (node (lf 16980123837) (lf 7896161332227578953792) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 114361021677590) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 14966579351) (lf 6715371534432717832222) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 16845553686) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 15570698344) (lf 7315742763) (lf 7315742763)) (lf 3178857)) (node (node (lf 1417261) (lf 9150359772062875484200) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 138004683128940) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104933028021) (lf 1153056757691367492) (lf 139104933028021) (lf 139104933028021)) (lf 774708756708950046)))) (node (node (node (node (lf 1597575) (lf 783718705078321192) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 9298113868637915480104) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 9127116808) (lf 14295916691) (lf 14295916691)) (node (lf 136905775538391) (lf 140753864622196) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7453250302387237781643) (lf 954870336271843392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30239992635415) (lf 8265105211006091182126) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827019) (lf 82472901722126) (lf 1827019) (lf 1827019)) (lf 3260675)) (node (node (lf 30238650327059) (lf 918829986595848208) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819292319) (lf 9298167931624653324364) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 1062939679260983332) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 88255274414894044026257412) (lf 7084333437505344225310) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899512329) (lf 16846274736) (lf 4899512329) (lf 4899512329)) (node (lf 130307497500845) (lf 140753998577782) (lf 130307497500845) (lf 130307497500845)) (lf 3391869))) (node (node (node (lf 4630683653) (lf 878307491996762156) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155279) (lf 7822239236948668891180) (lf 105015240155279) (lf 105015240155279)) (node (lf 134704470204565) (lf 17180983304) (lf 134704470204565) (lf 134704470204565)) (lf 8121131113)) (node (node (lf 112161729912970) (lf 1135019269370642508) (lf 112161729912970) (lf 112161729912970)) (node (lf 1548467) (lf 8265060178308352278580) (lf 1548467) (lf 1548467)) (node (lf 761941) (lf 140751448162318) (lf 761941) (lf 761941)) (lf 3178765)) (node (node (lf 14429642887) (lf 954863182198259728) (lf 14429642887) (lf 14429642887)) (node (lf 1597507) (lf 891797947497889800) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 1153049058962374692) (lf 7986798631) (lf 7986798631)) (lf 3211591)) (node (node (lf 56628540203047) (lf 9150404802561591132190) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044945627757707400) (lf 16510050422) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 3014760) (lf 16510484598) (lf 3014760) (lf 3014760)) (lf 89620801110032))) (node (node (node (lf 4764803079) (lf 954870335063883822) (lf 4764803079) (lf 4764803079)) (node (lf 105564995961000) (lf 9150539918246993887276) (lf 105564995961000) (lf 105564995961000)) (node (lf 135804116164759) (lf 9076842994153359736840) (lf 135804116164759) (lf 135804116164759)) (lf 1711436585662906428)) (node (node (lf 96217938911367) (lf 756691601501437968) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362575925) (lf 8265105215404137693238) (lf 4362575925) (lf 4362575925)) (node (lf 15101321425) (lf 1098992668220751892) (lf 15101321425) (lf 15101321425)) (lf 3473693)) (node (node (lf 1269899) (lf 1008918473160097808) (lf 1269899) (lf 1269899)) (node (lf 117111747322053) (lf 882790748645785614) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835915945) (lf 127557308317734) (lf 136904835915945) (lf 136904835915945)) (lf 3391835)) (node (node (lf 127554691563656) (lf 8265096195010743402526) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912724082829) (lf 1130531063107223622) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528305913909) (lf 1153030369411907652) (lf 66528305913909) (lf 66528305913909)) (lf 116559171977232))) (node (node (node (lf 9740205138888510980100) (lf 1008905283517022260) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11363716799950764785700) (lf 7379562416274619760686) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8120967253) (lf 15973056524) (lf 8120967253) (lf 8120967253)) (lf 25636552766)) (node (node (lf 14161436819) (lf 1116985074618007568) (lf 14161436819) (lf 14161436819)) (node (lf 1135012671898681516) (lf 8265105220901695832128) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892515) (lf 107762206408726) (lf 1892515) (lf 1892515)) (lf 3162411)) (node (node (lf 1581215) (lf 7822176178857304195102) (lf 1581215) (lf 1581215)) (node (lf 127008023060679) (lf 11007123492) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 2097328) (lf 16040943819) (lf 16040943819)) (lf 3375473)) (node (node (lf 59926403915789) (lf 9150368779262130241576) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 140754334695542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664461525) (lf 1098992671576195142) (lf 139104664461525) (lf 139104664461525)) (lf 810737553727979550))))) (node (node (node (node (node (lf 155655) (lf 918841536971112478) (lf 155655) (lf 155655)) (node (lf 11068532865973856010252) (lf 7379562412976084877352) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 22414934030) (lf 1153002877594271752) (lf 22414934030) (lf 22414934030)) (node (lf 9298276040563618513076) (lf 140753461887046) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13490004101) (lf 878307492667850806) (lf 13490004101) (lf 13490004101)) (node (lf 103915996881045) (lf 9150449847353957941294) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549304248285167688) (lf 1153029266142167052) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 141304157634784)) (node (node (lf 3556941829) (lf 864785690750451728) (lf 3556941829) (lf 3556941829)) (node (lf 532543) (lf 9298276011418640646208) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 135249997512726) (lf 1990819) (lf 1990819)) (lf 3506477)) (node (node (lf 303139) (lf 6715389548831227346974) (lf 303139) (lf 303139)) (node (lf 1035937878814244998) (lf 2056230) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501029) (lf 1044943977013116998) (lf 8389501029) (lf 8389501029)) (lf 3277173))) (node (node (node (lf 1597587) (lf 954855485616750627) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 7527055302971760164908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 882802293115224072) (lf 1744981) (lf 1744981)) (node (lf 135805995245751) (lf 1153056760912593012) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1140957189) (lf 1116998271643877440) (lf 1140957189) (lf 1140957189)) (node (lf 135252682399922) (lf 9298276001523035996206) (lf 135252682399922) (lf 135252682399922)) (node (lf 1728667) (lf 140749300678670) (lf 1728667) (lf 1728667)) (lf 3416479)) (node (node (lf 10256777031044682629126) (lf 1135002771930857488) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223028284) (lf 9150593984532266614870) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443613413) (lf 108862657576996) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 125906229469349) (lf 9150368773764572102686) (lf 125906229469349) (lf 125906229469349)) (node (lf 110514274869385) (lf 13288824902) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930401964) (lf 135253084520516) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 954870334929666092) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176731410602) (lf 7822284272944942678060) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 9003002017000365523092) (lf 9076680864566774104072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141303956283625)) (node (node (lf 17043571204103) (lf 1117009266760155220) (lf 17043571204103) (lf 17043571204103)) (node (lf 1564843) (lf 7379562420672666271798) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 11812372500) (lf 15101305037) (lf 15101305037)) (lf 3457297)) (node (node (lf 100615985488007) (lf 900825483422728208) (lf 100615985488007) (lf 100615985488007)) (node (lf 1614019) (lf 1130533257969762312) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 13153894438) (lf 16577847527) (lf 16577847527)) (lf 3391821)) (node (node (lf 22542605918217) (lf 7896071241543333707806) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 1130512371275055172) (lf 15772262603) (lf 15772262603)) (node (lf 16443662547) (lf 17181769832) (lf 16443662547) (lf 16443662547)) (lf 107213926793232))) (node (node (node (lf 4765048839) (lf 1008913530592428078) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 7896017207143898185774) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 1153055654153191432) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304224653533)) (node (node (lf 95668115988614) (lf 864777994168942608) (lf 95668115988614) (lf 95668115988614)) (node (lf 499765) (lf 9150485886046581620800) (lf 499765) (lf 499765)) (node (lf 1153045214564942032) (lf 8560027923010472411158) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440927)) (node (node (lf 1279072875734794252) (lf 1135023662652096528) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 125908377247941) (lf 140754333843470) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835670185) (lf 140753058463782) (lf 136904835670185) (lf 136904835670185)) (lf 3408225)) (node (node (lf 90068884478223274941366282) (lf 9298122870339612098590) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 16846274768) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104933028083) (lf 140751448604740) (lf 139104933028083) (lf 139104933028083)) (lf 123158389325840)))) (node (node (node (node (lf 1138821) (lf 1008893184392585246) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 7896107275837910876200) (lf 130303739125925) (lf 130303739125925)) (node (lf 15034097868) (lf 8559964864919107715080) (lf 15034097868) (lf 15034097868)) (node (lf 9298276040562678857908) (lf 130857454665832) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1006739467) (lf 1008913531129298998) (lf 1006739467) (lf 1006739467)) (node (lf 846776247694688404) (lf 9298059828740921819182) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 190221686292554) (lf 1062963870664851468) (lf 190221686292554) (lf 190221686292554)) (lf 141303889002688)) (node (node (lf 14295408787) (lf 963864884028997648) (lf 14295408787) (lf 14295408787)) (node (lf 4228243487) (lf 9150593976835685220424) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 1153030366324899862) (lf 7315726437) (lf 7315726437)) (lf 3506479)) (node (node (lf 1351843) (lf 7822194193255813709854) (lf 1351843) (lf 1351843)) (node (lf 4899528773) (lf 1441947) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 129756332163180) (lf 7315497005) (lf 7315497005)) (lf 3342711))) (node (node (node (lf 1409359877) (lf 1008913530189774888) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 9297942734051098345516) (lf 1433647) (lf 1433647)) (node (lf 7852433429) (lf 1107982274484158472) (lf 7852433429) (lf 7852433429)) (lf 1117028513516011702)) (node (node (lf 5167751181) (lf 954873085252239432) (lf 5167751181) (lf 5167751181)) (node (lf 1107989974220161174) (lf 7527136372163099492404) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810525) (lf 17181032462) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 10671546515) (lf 963869282075574288) (lf 10671546515) (lf 10671546515)) (node (lf 21475369020) (lf 85221278269448) (lf 21475369020) (lf 21475369020)) (node (lf 16443547813) (lf 134151425392676) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 8412526040113757855906) (lf 7896017198347805163550) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035269) (lf 15570526312) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407344877742) (lf 15973531718) (lf 131407344877742) (lf 131407344877742)) (lf 3441023))) (node (node (node (lf 13221666949) (lf 1116999921515298860) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260750) (lf 9298023798844391161900) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986667591) (lf 1153030365385375752) (lf 7986667591) (lf 7986667591)) (lf 136905708437736)) (node (node (lf 3154255887) (lf 1008923975214694486) (lf 3154255887) (lf 3154255887)) (node (lf 1466523) (lf 8265006136212335362102) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 15973122068) (lf 16980353229) (lf 16980353229)) (lf 3277077)) (node (node (lf 1237141) (lf 1008911876090232848) (lf 1237141) (lf 1237141)) (node (lf 1613893) (lf 140747891343368) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 15838576678) (lf 1908841) (lf 1908841)) (lf 3408207)) (node (node (lf 97318121808009) (lf 8265042151815214858270) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 1130533261996294212) (lf 1679437) (lf 1679437)) (node (lf 16309182643) (lf 16510730358) (lf 16309182643) (lf 16309182643)) (lf 100066497314832))) (node (node (node (lf 10134610055) (lf 864790095440904244) (lf 10134610055) (lf 10134610055)) (node (lf 16308920467) (lf 7379517380278345973806) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 9395552268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872513900345000124)) (node (node (lf 149534722342920) (lf 963857187447488528) (lf 149534722342920) (lf 149534722342920)) (node (lf 1024061) (lf 8265060184905422045248) (lf 1024061) (lf 1024061)) (node (lf 1925349) (lf 130851950346262) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 157234323775502) (lf 1135030259721961488) (lf 157234323775502) (lf 157234323775502)) (node (lf 8412634141899923931268) (lf 1130533258775068692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150634525732254580904) (lf 13154779204) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539297)) (node (node (lf 11745452171) (lf 7379472340983537303592) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 17181925584) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664576181) (lf 1153051260133146692) (lf 139104664576181) (lf 139104664576181)) (lf 138551552344080)))) (node (node (node (node (lf 1138823) (lf 1135014319085289502) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 8265060171711282511912) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 8707601867903835865096) (lf 5839167571) (lf 5839167571)) (node (lf 66528440148023) (lf 140753327751276) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13624254603) (lf 918839888039215168) (lf 13624254603) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 8265096203806836424750) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 1153049057351761932) (lf 2056413) (lf 2056413)) (lf 3195139)) (node (node (lf 14295670933) (lf 810743593928343568) (lf 14295670933) (lf 14295670933)) (node (lf 12953575599) (lf 8265105227498765598796) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 8707908120375079010326) (lf 7315693605) (lf 7315693605)) (lf 3359031)) (node (node (lf 29140078370853) (lf 9297933719155262193694) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528713) (lf 127555161251944) (lf 4899528713) (lf 4899528713)) (node (lf 130307900154029) (lf 140753059053672) (lf 130307900154029) (lf 130307900154029)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 810742501865848876) (lf 2483134469) (lf 2483134469)) (node (lf 1360112928808026126) (lf 7084369473998944649260) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 117112149942421) (lf 129751499767816) (lf 117112149942421) (lf 117112149942421)) (lf 66528440393833)) (node (node (lf 94567463469188) (lf 1008918477656555596) (lf 94567463469188) (lf 94567463469188)) (node (lf 417835) (lf 9150449850652492824628) (lf 417835) (lf 417835)) (node (lf 794717) (lf 1044949472289554446) (lf 794717) (lf 794717)) (lf 3260681)) (node (node (lf 12282224791) (lf 864791188308672528) (lf 12282224791) (lf 12282224791)) (node (lf 17248559293) (lf 16845438984) (lf 17248559293) (lf 17248559293)) (node (lf 7047274567) (lf 1153030367264423972) (lf 7047274567) (lf 7047274567)) (lf 3293509)) (node (node (lf 30239724216359) (lf 7084369466302363254814) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044949476249747652) (lf 1949851) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 24696946792) (lf 15570960488) (lf 24696946792) (lf 24696946792)) (lf 98966985793588))) (node (node (node (lf 1006706695) (lf 878307492130979886) (lf 1006706695) (lf 1006706695)) (node (lf 106114751766697) (lf 8265060173910305767468) (lf 106114751766697) (lf 106114751766697)) (node (lf 65426780905495) (lf 1107999866670202888) (lf 65426780905495) (lf 65426780905495)) (lf 2056435)) (node (node (lf 3154370575) (lf 1135030264486920288) (lf 3154370575) (lf 3154370575)) (node (lf 2056347) (lf 7822338321638029361206) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 936857584076898324) (lf 14967038111) (lf 14967038111)) (lf 3375389)) (node (node (lf 10067542152) (lf 1008916274136809488) (lf 10067542152) (lf 10067542152)) (node (lf 97926090784102505085681668) (lf 140747891376140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047028777) (lf 1062957271447273510) (lf 7047028777) (lf 7047028777)) (lf 3211609)) (node (node (lf 96768365985928) (lf 9150503881753393463326) (lf 96768365985928) (lf 96768365985928)) (node (lf 12249124504285601153036) (lf 140754334285892) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727329415221) (lf 17181884534) (lf 68727329415221) (lf 68727329415221)) (lf 109964249595920))) (node (node (node (lf 1122313) (lf 954870335466537012) (lf 1122313) (lf 1122313)) (node (lf 64324987412501) (lf 8264961095818015064110) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120967255) (lf 140749300662284) (lf 8120967255) (lf 8120967255)) (lf 25636552766)) (node (node (lf 12013707411) (lf 783718697226534928) (lf 12013707411) (lf 12013707411)) (node (lf 12685058221) (lf 8265096213702441074752) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 1044931880640380950) (lf 1925351) (lf 1925351)) (lf 3260711)) (node (node (lf 12819095695) (lf 7084306415907579953182) (lf 12819095695) (lf 12819095695)) (node (lf 5839069255) (lf 1130531059885998102) (lf 5839069255) (lf 5839069255)) (node (lf 16040960235) (lf 15839133804) (lf 16040960235) (lf 16040960235)) (lf 3211625)) (node (node (lf 24741897609229) (lf 9297933724652820332584) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 138005085798516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905641205973) (lf 1044949476047650886) (lf 136905641205973) (lf 136905641205973)) (lf 878296495940796446)))) (node (node (node (node (lf 1204363) (lf 878297596123529256) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 8265105207707556298792) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309215443) (lf 114358336405512) (lf 16309215443) (lf 16309215443)) (node (lf 136905775538359) (lf 140753998839926) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1155085) (lf 963877535526600768) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 9150548926545760272430) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 9529769998) (lf 2056415) (lf 2056415)) (lf 3285391)) (node (node (lf 47830836371475) (lf 954858784151683088) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226783) (lf 9298276018015710412876) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 11812503588) (lf 15906709733) (lf 15906709733)) (lf 3473723)) (node (node (lf 99517413531813) (lf 7527055295275178770462) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 138005219508342) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127393965) (lf 108864805060676) (lf 139104127393965) (lf 139104127393965)) (lf 3416479))) (node (node (node (lf 4630814725) (lf 900827139401121836) (lf 4630814725) (lf 4630814725)) (node (lf 131404458762415) (lf 8264961094718503436332) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269653364932) (lf 7305793433487435923464) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1693419988264583272)) (node (node (lf 918828891447050372) (lf 963886879429279828) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548459) (lf 8265096207105371308084) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 140753461428238) (lf 8389369933) (lf 8389369933)) (lf 3195149)) (node (node (lf 14429905047) (lf 963870381587218448) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 1130512367248523272) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1153055656032239652) (lf 6912794663) (lf 6912794663)) (lf 3227975)) (node (node (lf 56628003266567) (lf 9297978755151535980574) (lf 56628003266567) (lf 56628003266567)) (node (lf 1044949476249747592) (lf 16846340214) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 24696946792) (lf 2097360) (lf 24696946792) (lf 24696946792)) (lf 107212987154448))) (node (node (node (lf 1543626759) (lf 963865983540641827) (lf 1543626759) (lf 1543626759)) (node (lf 105564995944616) (lf 8265105209906579554348) (lf 105564995944616) (lf 105564995944616)) (node (lf 135804653068487) (lf 1153049057083326472) (lf 135804653068487) (lf 135804653068487)) (lf 1711436585126035516)) (node (node (lf 783713206178758790) (lf 774706000279355408) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362575917) (lf 9298167919530025418806) (lf 4362575917) (lf 4362575917)) (node (lf 17248821471) (lf 140751448211476) (lf 17248821471) (lf 17248821471)) (lf 3490077)) (node (node (lf 156134677839884) (lf 1117004865827602448) (lf 156134677839884) (lf 156134677839884)) (node (lf 125907840344261) (lf 1130511268139532302) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608430249) (lf 135253889826854) (lf 128108608430249) (lf 128108608430249)) (lf 3490139)) (node (node (lf 127555161366664) (lf 9150539910550412492830) (lf 127555161366664) (lf 127555161366664)) (node (lf 130305886871749) (lf 140750777180230) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329300533) (lf 1044949475913433156) (lf 68727329300533) (lf 68727329300533)) (lf 116561319460880))) (node (node (node (lf 9740205152082650513412) (lf 1008913530995081268) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11363716799950764785684) (lf 7527136368864564609070) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120868937) (lf 134149814779916) (lf 8120868937) (lf 8120868937)) (lf 141304224751841)) (node (node (lf 7748434236364146507923) (lf 1134999473395925008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 9150548936441364922432) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 108861718052886) (lf 1990891) (lf 1990891)) (lf 3244331)) (node (node (lf 1843359) (lf 8264898036627138740254) (lf 1843359) (lf 1843359)) (node (lf 118210990497927) (lf 1044925283906158628) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 891820490170613828) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408241)) (node (node (lf 11068316684945203691532) (lf 7822230227550390878248) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898083468) (lf 936825697433911304) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664461493) (lf 1107999870830952518) (lf 139104664461493) (lf 139104664461493)) (lf 819744752982736926))))) (node (node (node (node (node (lf 548871) (lf 954852741804097566) (lf 548871) (lf 548871)) (node (lf 97318390292645) (lf 7527136365566029725736) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556937) (lf 82472499068936) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298276040563618382004) (lf 1153055658313941062) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 13490266249) (lf 954863187500105782) (lf 13490266249) (lf 13490266249)) (node (lf 134702859460773) (lf 9298023799943902789678) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549304248956272712) (lf 936857583540027404) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 141304157634752)) (node (node (lf 5704687637) (lf 900814488306286608) (lf 5704687637) (lf 5704687637)) (node (lf 4228309039) (lf 7896161336625625464904) (lf 4228309039) (lf 4228309039)) (node (lf 1597603) (lf 17181098006) (lf 1597603) (lf 1597603)) (lf 3359023)) (node (node (lf 319523) (lf 7084324430306089467934) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 127553751547942) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 1107994371796418630) (lf 7315693613) (lf 7315693613)) (lf 3309941))) (node (node (node (lf 7158066364012550996100) (lf 954855490918711336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 7822203208151649861676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 46734814781461) (lf 891809492369981448) (lf 46734814781461) (lf 46734814781461)) (lf 135805189939383)) (node (node (lf 3020038157) (lf 1135012670153392192) (lf 3020038157) (lf 3020038157)) (node (lf 1107989974220161174) (lf 7084369478396991160372) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056395) (lf 107761669537806) (lf 2056395) (lf 2056395)) (lf 3449251)) (node (node (lf 10256777044239291965458) (lf 864790088797028368) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 175926223028284) (lf 9298167937122211463254) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 13959987236) (lf 15906676933) (lf 15906676933)) (lf 3473729)) (node (node (lf 99517413499013) (lf 9297942726354516951070) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035271) (lf 16845946950) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413527748780) (lf 17181474884) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3359103))) (node (node (node (lf 11074117765) (lf 1008900885470511148) (lf 11074117765) (lf 11074117765)) (node (lf 1071953480082866318) (lf 7896071249239915102252) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1098999269653250196) (lf 1153029265873731592) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1153058410315284712)) (node (node (lf 1140973575) (lf 1117009268907638868) (lf 1140973575) (lf 1140973575)) (node (lf 1564827) (lf 7527136373262611120182) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 107762072190996) (lf 16980386013) (lf 16980386013)) (lf 3490065)) (node (node (lf 118209782210711) (lf 918839882200645648) (lf 118209782210711) (lf 118209782210711)) (node (lf 1630403) (lf 138004682309640) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 13288128550) (lf 16040911047) (lf 16040911047)) (lf 3457357)) (node (node (lf 57727112241189) (lf 8265006123018195828766) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 114362363895876) (lf 13758980235) (lf 13758980235)) (node (lf 16443662515) (lf 135255768875116) (lf 16443662515) (lf 16443662515)) (lf 95668450738192))) (node (node (node (lf 9597689991) (lf 1116999921649516590) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 8264952088618760306734) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553951382) (lf 1153056753664835592) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224653501)) (node (node (lf 9346855575561) (lf 900806791724777488) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107765) (lf 9298059838636526469184) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 96767089885206) (lf 843877) (lf 843877)) (lf 3473695)) (node (node (lf 1302559) (lf 1008923970718318608) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 10403086356) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117020816129425608) (lf 130857722282022) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473761)) (node (node (lf 11745468587) (lf 9150593953745941037086) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 135253890130038) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905641320661) (lf 8707908145663846449220) (lf 136905641320661) (lf 136905641320661)) (lf 136350381572112)))) (node (node (node (node (lf 1204357) (lf 1008913529518686238) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 8265042157312772997160) (lf 130303739125901) (lf 130303739125901)) (node (lf 15034097864) (lf 8707538817509052563464) (lf 15034097864) (lf 15034097864)) (node (lf 2023543) (lf 1099005866386817128) (lf 2023543) (lf 2023543))) (node (node (lf 2885787659) (lf 1135007172595253302) (lf 2885787659) (lf 2885787659)) (node (lf 1098981675319574692) (lf 7896125293534955274286) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827037) (lf 130855843495948) (lf 1827037) (lf 1827037)) (lf 1157563659344150720)) (node (node (lf 117110136283283) (lf 1008900880973791248) (lf 117110136283283) (lf 117110136283283)) (node (lf 516143) (lf 9298167929425630068808) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 1044949472826425366) (lf 7852597349) (lf 7852597349)) (lf 3375413)) (node (node (lf 1400995) (lf 7895981169550786134046) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 2056368) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792233005) (lf 15973613744) (lf 68726792233005) (lf 68726792233005)) (lf 3375481))) (node (node (node (lf 2483101701) (lf 1134999476013858856) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 7084360466799689891884) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 140749300629512) (lf 64327135043605) (lf 64327135043605)) (lf 1117028512710705334)) (node (node (lf 81000834017446539126980612) (lf 1008916280780783688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 516157) (lf 7822284277342989189172) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 1071964472983715854) (lf 6510321749) (lf 6510321749)) (lf 3383707)) (node (node (lf 12282159251) (lf 1008905279020367888) (lf 12282159251) (lf 12282159251)) (node (lf 12953575601) (lf 96767426232328) (lf 12953575601) (lf 12953575601)) (node (lf 15369543845) (lf 135250937036836) (lf 15369543845) (lf 15369543845)) (lf 3178821)) (node (node (lf 8412490009117514285188) (lf 8264952079822667284510) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 16846225512) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040935598) (lf 134153707094086) (lf 16040935598) (lf 16040935598)) (lf 3473791))) (node (node (node (lf 13221798021) (lf 1135001675037114412) (lf 13221798021) (lf 13221798021)) (node (lf 97318524526761) (lf 7822320301741961707564) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839052823) (lf 1044949471886901256) (lf 5839052823) (lf 5839052823)) (lf 140754200477928)) (node (node (lf 25840603750411) (lf 1135024764781297750) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056371) (lf 9150449851752004452406) (lf 2056371) (lf 2056371)) (node (lf 1135030266232471756) (lf 134150351650836) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3211543)) (node (node (lf 10134659209) (lf 1116998268757737488) (lf 10134659209) (lf 10134659209)) (node (lf 46734412161093) (lf 140754333794312) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032807) (lf 1949734) (lf 8121032807) (lf 8121032807)) (lf 3457359)) (node (node (lf 128104984289445) (lf 9298059819944828796958) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551661581) (lf 138004682801220) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 2097390) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 105557411520528))) (node (node (node (lf 13355835527) (lf 878307492533633076) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 7527091332868290822190) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510272597) (lf 11812306956) (lf 6510272597) (lf 6510272597)) (lf 9445872513899808129212)) (node (node (lf 149534722326536) (lf 1008893184392282128) (lf 149534722326536) (lf 149534722326536)) (node (lf 12953559221) (lf 9150503900445091135552) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 11812388886) (lf 1990885) (lf 1990885)) (lf 3260709)) (node (node (lf 1288063580368977934) (lf 1135043453861691408) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412670170696942895236) (lf 138004682407956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020816129196200) (lf 13288996934) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3162467)) (node (node (lf 15772016811) (lf 7822194198753371848744) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 1130533264412213352) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104933028069) (lf 140753461870660) (lf 139104933028069) (lf 139104933028069)) (lf 756694358199435294)))) (node (node (node (node (lf 1204359) (lf 774711505823563816) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 7896161319033439420456) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 1153011673687425032) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 135255903830134) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624270987) (lf 918841539252813888) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675319459988) (lf 9150539919346505515054) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810587) (lf 1153051256375050252) (lf 1810587) (lf 1810587)) (lf 3219847)) (node (node (lf 954862087049461892) (lf 819750793317302288) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575583) (lf 9298122895628379537484) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 96768029409316) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 88255274378863047984037892) (lf 6641611579735509680158) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 138004279984232) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590605) (lf 140753327489132) (lf 139104127590605) (lf 139104127590605)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 819749701120606252) (lf 4630618117) (lf 4630618117)) (node (lf 1360121175480811534) (lf 7379517379178834346028) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 134705007206597) (lf 15973023752) (lf 134705007206597) (lf 134705007206597)) (lf 8121147509)) (node (node (lf 112159649513604) (lf 1008918479804039244) (lf 112159649513604) (lf 112159649513604)) (node (lf 1414164371881738282) (lf 9298023803242437673012) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6241820749) (lf 130855843512334) (lf 6241820749) (lf 6241820749)) (lf 3293449)) (node (node (lf 14429708439) (lf 900819985864507408) (lf 14429708439) (lf 14429708439)) (node (lf 17248559281) (lf 882790748243132424) (lf 17248559281) (lf 17248559281)) (node (lf 7047274535) (lf 8707908128071660404772) (lf 7047274535) (lf 7047274535)) (lf 3342661)) (node (node (lf 30239321546759) (lf 7896026205547059920926) (lf 30239321546759) (lf 30239321546759)) (node (lf 936859236700815496) (lf 2056430) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 24696946792) (lf 1949904) (lf 24696946792) (lf 24696946792)) (lf 116561319460899))) (node (node (node (lf 1543577607) (lf 918829992434565166) (lf 1543577607) (lf 1543577607)) (node (lf 97318457409704) (lf 9150503889449974857772) (lf 97318457409704) (lf 97318457409704)) (node (lf 135804116164807) (lf 140751448113160) (lf 135804116164807) (lf 135804116164807)) (lf 2056427)) (node (node (lf 81604190059559036492267526) (lf 1135043456478969976) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9224227824150015983770) (lf 8265060179407863906358) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 1153030366190682132) (lf 1843297) (lf 1843297)) (lf 3391773)) (node (node (lf 1302683) (lf 1135017065582231568) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 140754333827084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 140750642249766) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277145)) (node (node (lf 127555161366692) (lf 9298077834343338311710) (lf 127555161366692) (lf 127555161366692)) (node (lf 114912724082885) (lf 114362498113606) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727597867093) (lf 936857587298123844) (lf 68727597867093) (lf 68727597867093)) (lf 112155286593552))) (node (node (node (lf 40134926016521) (lf 963869287243235380) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987297813) (lf 9150404811357684154414) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120885321) (lf 107761535320076) (lf 8120885321) (lf 8120885321)) (lf 25636552766)) (node (node (lf 12013723795) (lf 864783491727163408) (lf 12013723795) (lf 12013723795)) (node (lf 16980091061) (lf 9150539929242110165056) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 1107982275423682582) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 14966579343) (lf 7379454321087469649950) (lf 14966579343) (lf 14966579343)) (node (lf 6912794631) (lf 140754333909014) (lf 6912794631) (lf 6912794631)) (node (lf 15906726091) (lf 16376004724) (lf 15906726091) (lf 15906726091)) (lf 3309929)) (node (node (lf 59926403964965) (lf 7379481348182792060968) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707800064226900869260) (lf 138005220016246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905641205941) (lf 1062963874557165638) (lf 136905641205941) (lf 136905641205941)) (lf 783715955963707422)))) (node (node (node (node (lf 1335435) (lf 819747502097350696) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 9298167911833444024360) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1062924286098194440) (lf 14430134419) (lf 14430134419)) (node (lf 136905775440087) (lf 9003074085033454960744) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1140957195) (lf 1008911880586788928) (lf 1140957195) (lf 1140957195)) (node (lf 11437512784544503578662) (lf 9298122879135705120814) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826971) (lf 11812323342) (lf 1826971) (lf 1826971)) (lf 3293443)) (node (node (lf 30238650327047) (lf 963865983540641808) (lf 30238650327047) (lf 30238650327047)) (node (lf 864796144030826654) (lf 9150548947436481200212) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16443580645) (lf 1044931881579905060) (lf 16443580645) (lf 16443580645)) (lf 3522875)) (node (node (lf 95119098552453) (lf 7822203200455068467230) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047028745) (lf 17181925552) (lf 7047028745) (lf 7047028745)) (node (lf 1135037413930598604) (lf 13960249412) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3441021))) (node (node (node (lf 9463472261) (lf 918828892922937388) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221903) (lf 9150404810258172526636) (lf 131403519221903) (lf 131403519221903)) (node (lf 990909030104334484) (lf 936856483759947784) (lf 990909030104334484) (lf 990909030104334484)) (lf 141303956300021)) (node (node (lf 112161729912964) (lf 963886881576763476) (lf 112161729912964) (lf 112161729912964)) (node (lf 1548443) (lf 8265105214304626065460) (lf 1548443) (lf 1548443)) (node (lf 761933) (lf 936831195797438484) (lf 761933) (lf 761933)) (lf 3244303)) (node (node (lf 100615985488019) (lf 1008906378532012048) (lf 100615985488019) (lf 100615985488019)) (node (lf 581699) (lf 114359612276744) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1441830) (lf 16040927463) (lf 16040927463)) (lf 3260743)) (node (node (lf 88859811084653856798556166) (lf 7379562407478526738462) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249731208) (lf 2097307) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986913395) (lf 129757942218856) (lf 7986913395) (lf 7986913395)) (lf 92369915805712))) (node (node (node (lf 4764852231) (lf 1008901980485435427) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 9150593961442522431532) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 9003074032256896827400) (lf 122609976533143) (lf 122609976533143)) (lf 14020088509751603462204)) (node (node (lf 86871016292486) (lf 783713199668314128) (lf 86871016292486) (lf 86871016292486)) (node (lf 532541) (lf 7822320312737077985344) (lf 532541) (lf 532541)) (node (lf 15101305041) (lf 8707908119275567382548) (lf 15101305041) (lf 15101305041)) (lf 3522845)) (node (node (lf 156136825323532) (lf 1135019264605519888) (lf 156136825323532) (lf 156136825323532)) (node (lf 112713432342661) (lf 130852286742542) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835899593) (lf 17181573158) (lf 136904835899593) (lf 136904835899593)) (lf 3539291)) (node (node (lf 1044931881915941000) (lf 9298113863140357341214) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 112713566560397) (lf 140754334302278) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329169461) (lf 1062963874422947908) (lf 68727329169461) (lf 68727329169461)) (lf 123151745048592))) (node (node (node (lf 11342520455) (lf 1116991674574110772) (lf 11342520455) (lf 11342520455)) (node (lf 99517816152213) (lf 7822284274044454305838) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967241) (lf 17181016076) (lf 8120967241) (lf 8120967241)) (lf 141304224751809)) (node (node (lf 1220629) (lf 783720896249823248) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 9298122889031309770816) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 13959872534) (lf 1925315) (lf 1925315)) (lf 3375405)) (node (node (lf 1843393) (lf 9150341752166807830558) (lf 1843393) (lf 1843393)) (node (lf 127008023044231) (lf 140748495478820) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941613) (lf 114362364067908) (lf 1941613) (lf 1941613)) (lf 3457393)) (node (node (lf 11068532865973856059428) (lf 8264952085320225423400) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 22414966854) (lf 1152998479547695112) (lf 22414966854) (lf 22414966854)) (node (lf 139104664330421) (lf 140751448621126) (lf 139104664330421) (lf 139104664330421)) (lf 864780749256523806))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954870333990141982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 8265006128515753967656) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329734856) (lf 7231799291609604079624) (lf 123159329734856) (lf 123159329734856)) (node (lf 9150688575524852891828) (lf 1153056757825585222) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 900812293645844612) (lf 954870335600754742) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702859460757) (lf 8265042160611307880494) (lf 134702859460757) (lf 134702859460757)) (node (lf 1549304248956256328) (lf 8560181039900245147660) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 1157563659344150720)) (node (node (lf 10182981059645083369476) (lf 918828887084204048) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309023) (lf 9298113886230101524552) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 8707745990788493377558) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175)) (node (node (lf 352291) (lf 7379472335485979164702) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 17181138982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501005) (lf 140750777352262) (lf 8389501005) (lf 8389501005)) (lf 3252619))) (node (node (node (lf 1089541) (lf 954870334661230632) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 8264925065921484406828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7852433477) (lf 114361021562888) (lf 7852433477) (lf 7852433477)) (lf 1117028513516142806)) (node (node (lf 5167521805) (lf 1135014321366990912) (lf 5167521805) (lf 5167521805)) (node (lf 135252212596886) (lf 8264961099116549947444) (lf 135252212596886) (lf 135252212596886)) (node (lf 1663131) (lf 13959806990) (lf 1663131) (lf 1663131)) (lf 3482023)) (node (node (lf 10256777044238822162438) (lf 918833285130780688) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028284) (lf 1130484879457419272) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676901) (lf 127554355527716) (lf 15906676901) (lf 15906676901)) (lf 3506497)) (node (node (lf 125906229502117) (lf 7084360459103108497438) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 1704091) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040935654) (lf 13960265798) (lf 16040935654) (lf 16040935654)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 1008913530458210348) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715651726) (lf 8265006130714777223212) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 936857583271591944) (lf 1761367) (lf 1761367)) (lf 1153058410315284712)) (node (node (lf 25840603766799) (lf 1135023665269669972) (lf 25840603766799) (lf 25840603766799)) (node (lf 2056383) (lf 7822284278442500816950) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 108861583835156) (lf 14832804045) (lf 14832804045)) (lf 3522833)) (node (node (lf 118209782145159) (lf 954868679756480528) (lf 118209782145159) (lf 118209782145159)) (node (lf 1663171) (lf 1130537656016338952) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 1703974) (lf 16577781959) (lf 16577781959)) (lf 3539277)) (node (node (lf 57727112241161) (lf 9150449838557864919070) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772246155) (lf 138002669535300) (lf 15772246155) (lf 15772246155)) (node (lf 16577880275) (lf 17181802604) (lf 16577880275) (lf 16577880275)) (lf 107214061027344))) (node (node (node (lf 10134560903) (lf 1135002774548742190) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 9297969756748374245422) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 78074720927756) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445872513900345131228)) (node (node (lf 1224988445433233416) (lf 918821190502694928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 499757) (lf 7822338327135587500096) (lf 499757) (lf 499757)) (node (lf 106994141370981130044981282) (lf 10066640918) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 157232243326990) (lf 1117010363385823248) (lf 157232243326990) (lf 157232243326990)) (node (lf 8412670172896167502018) (lf 16845537300) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117020816129425576) (lf 135255903092774) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3490145)) (node (node (lf 11611234443) (lf 9298167906335885885470) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 138005219770486) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905641320629) (lf 1153049061109858372) (lf 136905641320629) (lf 136905641320629)) (lf 136352529055760)))) (node (node (node (node (lf 1335429) (lf 1116982328389730334) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 9150485872852442087464) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159329734856) (lf 792723703497785352) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121147479) (lf 140753059315816) (lf 8121147479) (lf 8121147479))) (node (node (lf 9597722763) (lf 900825489529700416) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675319574676) (lf 8265060175009817395246) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810643) (lf 1107999866938638348) (lf 1810643) (lf 1810643)) (lf 3162371)) (node (node (lf 12147925125) (lf 1116987273641295888) (lf 12147925125) (lf 12147925125)) (node (lf 516127) (lf 9298276015816687157320) (lf 516127) (lf 516127)) (node (lf 7047258181) (lf 1107999867609726998) (lf 7047258181) (lf 7047258181)) (lf 3391797)) (node (node (lf 1466531) (lf 8264916051025648255006) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 138001998282822) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639757) (lf 135253890302070) (lf 139104127639757) (lf 139104127639757)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 783720896249823267) (lf 4630585349) (lf 4630585349)) (node (lf 11142112669538808283150) (lf 8264952087519248678956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726246480931749908) (lf 13959757832) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1112522164304265398)) (node (node (lf 112711552835723) (lf 1135017070347386952) (lf 112711552835723) (lf 112711552835723)) (node (lf 499755) (lf 7896071253637961613364) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 1153029266276384782) (lf 6510321741) (lf 6510321741)) (lf 3178761)) (node (node (lf 14429642899) (lf 1116991671687872528) (lf 14429642899) (lf 14429642899)) (node (lf 17248559295) (lf 138000521560072) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 17181212708) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 8412526037914533249156) (lf 9150395795362336374814) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595131529) (lf 15838961772) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040902830) (lf 135253218738246) (lf 16040902830) (lf 16040902830)) (lf 3506559))) (node (node (node (lf 7231862348606289805445) (lf 1135014320024813612) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106114751783085) (lf 8265042159511796252716) (lf 106114751783085) (lf 106114751783085)) (node (lf 7986667543) (lf 1062963870396416008) (lf 7986667543) (lf 7986667543)) (lf 140754200461544)) (node (node (lf 2080497675) (lf 1117015865977405536) (lf 2080497675) (lf 2080497675)) (node (lf 1400987) (lf 9298023804341949300790) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 17181081620) (lf 15101321431) (lf 15101321431)) (lf 3277079)) (node (node (lf 1237129) (lf 1135012667535654928) (lf 1237129) (lf 1237129)) (node (lf 42336097181701) (lf 698136016963354636) (lf 42336097181701) (lf 42336097181701)) (node (lf 8121032777) (lf 16375513126) (lf 8121032777) (lf 8121032777)) (lf 3490127)) (node (node (lf 128104447385737) (lf 7896125284738862252062) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285601153092) (lf 1130537660042870852) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2007157) (lf 135256305746036) (lf 2007157) (lf 2007157)) (lf 105564055535632))) (node (node (node (lf 13355901063) (lf 918833290969448500) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 7822239238048180518958) (lf 1482805) (lf 1482805)) (node (lf 8120885333) (lf 114361021595660) (lf 8120885333) (lf 8120885333)) (lf 9335178535360133824700)) (node (node (lf 1204243) (lf 1116979577059786768) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 9298077853035035983936) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 891809493309505558) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 10671546511) (lf 6420223629252828135454) (lf 10671546511) (lf 10671546511)) (node (lf 8412670172895966150788) (lf 10403102742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117020815994978472) (lf 1704112) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3309923)) (node (node (lf 15771984011) (lf 8264916056523206393896) (lf 15771984011) (lf 15771984011)) (node (lf 130306960629901) (lf 140753058881640) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104933028053) (lf 1153055658179723332) (lf 139104933028053) (lf 139104933028053)) (lf 878294296917508126)))) (node (node (node (node (lf 1335431) (lf 878296496611885096) (lf 1335431) (lf 1335431)) (node (lf 130304812916909) (lf 8265096200508301541416) (lf 130304812916909) (lf 130304812916909)) (node (lf 16309199059) (lf 96766150361096) (lf 16309199059) (lf 16309199059)) (node (lf 113038991888536552793096246) (lf 17181819088) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13624500363) (lf 954868685058244672) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 9298113871936450363438) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 675618011981463566) (lf 1827027) (lf 1827027)) (lf 3227907)) (node (node (lf 1237015) (lf 864786790262095888) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 9150593979034708475980) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 11006165028) (lf 7852564517) (lf 7852564517)) (lf 3359035)) (node (node (lf 88255274414891845003001860) (lf 6715398556030482104350) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 15973351579) (lf 7047028805) (lf 7047028805)) (node (lf 139104127590573) (lf 17181819056) (lf 139104127590573) (lf 139104127590573)) (lf 3375485))) (node (node (node (lf 2483200005) (lf 864785697394393132) (lf 2483200005) (lf 2483200005)) (node (lf 1360121175480778766) (lf 7527091331768779194412) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 121510330671253) (lf 135249057988616) (lf 121510330671253) (lf 121510330671253)) (lf 8121147497)) (node (node (lf 918828891447050372) (lf 1117004870861127756) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564861) (lf 8265042163909842763828) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1107999867072856078) (lf 8389369941) (lf 8389369941)) (lf 3326217)) (node (node (lf 12282159239) (lf 918834384642424848) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231151792) (lf 1130511267736879112) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986798663) (lf 9076843009546522525732) (lf 7986798663) (lf 7986798663)) (lf 3162439)) (node (node (lf 30239724199943) (lf 8264961087021922041886) (lf 30239724199943) (lf 30239724199943)) (node (lf 8560226109437932765320) (lf 16846323828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 3014764) (lf 16376266868) (lf 3014764) (lf 3014764)) (lf 116559171977283))) (node (node (node (lf 2617319431) (lf 954858789453594670) (lf 2617319431) (lf 2617319431)) (node (lf 105564995961004) (lf 8265096202707324796972) (lf 105564995961004) (lf 105564995961004)) (node (lf 118211661586583) (lf 8707908112678497615880) (lf 118211661586583) (lf 118211661586583)) (lf 2072701)) (node (node (lf 96217938911371) (lf 1135043458626453624) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548349) (lf 9298113876334496874550) (lf 1548349) (lf 1548349)) (node (lf 23623114844) (lf 1044949472692207636) (lf 23623114844) (lf 23623114844)) (lf 3440925)) (node (node (lf 1269907) (lf 954875276826345488) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 738675560569667598) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915977) (lf 130855171833894) (lf 136904835915977) (lf 136904835915977)) (lf 3359067)) (node (node (lf 1044931881915941000) (lf 7896161313535881281566) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130306155323595) (lf 138002669551686) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727597867061) (lf 8560181070686570725444) (lf 68727597867061) (lf 68727597867061)) (lf 112163272884240))) (node (node (node (lf 9740061023700435124228) (lf 963877534721294388) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11363464594523139899412) (lf 9297978763947629002798) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6510256201) (lf 13959790604) (lf 6510256201) (lf 6510256201)) (lf 3129406)) (node (node (lf 14161207443) (lf 1008898681950502928) (lf 14161207443) (lf 14161207443)) (node (lf 16980091053) (lf 9298113881832055013440) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 140749300744214) (lf 1892547) (lf 1892547)) (lf 3326247)) (node (node (lf 8191210140077751713934) (lf 7527028273677414498334) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821732469624815622) (lf 90170355662884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 16510222454) (lf 15906726059) (lf 15906726059)) (lf 3285391)) (node (node (lf 59926403964941) (lf 8264925063722461151272) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 17181925614) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905641074869) (lf 130855843971142) (lf 136905641074869) (lf 136905641074869)) (lf 878297595452440606)))) (node (node (node (node (lf 1597579) (lf 864783498371137576) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 6715398563727063498796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16309182611) (lf 140746615472136) (lf 16309182611) (lf 16309182611)) (node (lf 136905775440055) (lf 1153055660595642472) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 3020005387) (lf 1008911876090257472) (lf 3020005387) (lf 3020005387)) (node (lf 11437512784544503578646) (lf 9150593962542034059310) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728715) (lf 114361021612046) (lf 1728715) (lf 1728715)) (lf 3318163)) (node (node (lf 47830836371463) (lf 1008901980485435408) (lf 47830836371463) (lf 47830836371463)) (node (lf 1581121) (lf 9298122900026426048596) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 140749300858916) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 125905692598437) (lf 7895990176750040891422) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614661) (lf 13154607172) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930598572) (lf 15973515332) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3473789))) (node (node (node (lf 11074084997) (lf 918841537910636588) (lf 11074084997) (lf 11074084997)) (node (lf 131404458745999) (lf 9297978762848117375020) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269653364884) (lf 8560172030501967134728) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905775554793)) (node (node (lf 1171471) (lf 1008922875703066708) (lf 1171471) (lf 1171471)) (node (lf 2056381) (lf 9150593965840568942644) (lf 2056381) (lf 2056381)) (node (lf 1024093) (lf 90169885884436) (lf 1024093) (lf 1024093)) (lf 3375377)) (node (node (lf 118208171532435) (lf 1116992771199516688) (lf 118208171532435) (lf 118208171532435)) (node (lf 614467) (lf 1044920334828765192) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 127555160834086) (lf 16577798375) (lf 16577798375)) (lf 3293511)) (node (node (lf 88859811120682653817520134) (lf 7527136360068471586846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 2097403) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 134155988795496) (lf 7852679219) (lf 7852679219)) (lf 107213658325008))) (node (node (node (lf 2617434119) (lf 1008901984982138926) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 9298167914032467279916) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 1153051256106614792) (lf 135804116066455) (lf 135804116066455)) (lf 141304224719085)) (node (node (lf 95667109314694) (lf 810734797835190288) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389140541) (lf 7896107289032050409536) (lf 8389140541) (lf 8389140541)) (node (lf 17248821469) (lf 1153049057888632852) (lf 17248821469) (lf 17248821469)) (lf 3359007)) (node (node (lf 156136825651220) (lf 1008922871206674448) (lf 156136825651220) (lf 156136825651220)) (node (lf 125908377215173) (lf 138004682358798) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899561) (lf 1062977062656868390) (lf 136904835899561) (lf 136904835899561)) (lf 3318163)) (node (node (lf 1400875) (lf 8265105202209998159902) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 127557308735592) (lf 130305886871693) (lf 130305886871693)) (node (lf 112434528969722038816768052) (lf 130855843954756) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 123156241842192))) (node (node (node (lf 13490004103) (lf 1135006073083625524) (lf 13490004103) (lf 13490004103)) (node (lf 134702322573477) (lf 7896071250339426730030) (lf 134702322573477) (lf 134702322573477)) (node (lf 1549291054145634376) (lf 936856484028383244) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 141304224555201)) (node (node (lf 3556941843) (lf 810742494416699408) (lf 3556941843) (lf 3556941843)) (node (lf 4362592303) (lf 9150593972437638709312) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 127553416003606) (lf 1925283) (lf 1925283)) (lf 3391789)) (node (node (lf 15033958558) (lf 6420241643651337650206) (lf 15033958558) (lf 15033958558)) (node (lf 1035945575462789314) (lf 11812429862) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8389501035) (lf 1044942877501489220) (lf 8389501035) (lf 8389501035)) (lf 3482023)) (node (node (lf 11068532857727317475340) (lf 7822239234749645635624) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 183623408467982) (lf 936826796945555464) (lf 183623408467982) (lf 183623408467982)) (node (lf 134705544077493) (lf 1153049061244076102) (lf 134705544077493) (lf 134705544077493)) (lf 864777994370547742))))))
set_option maxRecDepth 524288 in
private def p28629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x61429c829b037d3e9e0c2853b037d3e9619e853708960dda7d1c04b02a53e8610a820705a93e7e3af86f49f3b12641f84f9b8a1615522d8c4fb0b613e662cf8f9789f6180279fc33b0a2a109c1ab4469868a0e8c79f446788ce125c2344f95882a11927c9c5c10a52141a7c8c42906ad1ca61a187289f1f010c7ac4f8d8a6e114c1bb4f8b9eee01643ba807b0d6b1d7c35a42a98a8e01a41c242a7854e0b041544f89830a3e1a35ec7870d793e1e29a805f037d0dfe1a2837e9f0b049c7c1c6f31f031ddc367429580da0e0a148c29505720a427bfc6751efb38fc0b44a31826a134c232460b8c162ad41748a2c8c170b7c16c82db146106a60c580450351181606480cb12dd169630584ed0c09168e2d284eb0b453dee20284c307f51c063bf87009ef3175c2ec8af69eef14cc2aa4f758a5a06c27b9c43309513dc604780b29edf17043014f6d8b8214a430140a98152322a7b5c31705413da628180249ecf36dc6d94f65819632d20cace57046900ce0c1803303f206526dbc6391b6d3d8e32886868c5b126c16a462b8c5613d43164f39856a3ce43cb4f1f86263c7a7b0c0df03ce023c1134f5f86861304261836e9ebb1ec438ec2b50e561c7238ac7910e293d6e110822903ce02d27acc08f01693d5e0ac80b49eab105c2e64f53811e03727a8c18d03ce00927a7c0170a0d3d3631c8dce9e970cf403183769e931bb43c1c7770f053d1e13082d49e8b0af425449319e8a24c42ea89289e8b175c2ec89629e8716bc3b847378e6e1e4c3574f13802a3c4a7a0c1e504813cfe020836c9e7b141c32985c709513cee29e85669e731e9c38b478f85fe0c8a352c6a50f1d0d5619d83549e6f1e4c39b4f3583060652799c53d0ac9170e32985c309513cc628783970aa93cbe2fe866a9e5b0f0425783d0817b04d42698176817302e400580bc9e57131c1ac83f29e530c2c069816a8bf317e42f485069e4f183c3384f2585be12c4791c4d71e430c9c3b387690e4d3c7e0f2824f048d3c7632884c90bde19ba783c42b02bd19b6265866c9de31944335866d0b82148c283469580960da2349c0070d2a1a4a675c4d70cee001671e8760800300140008ef099cb147c1b34c979e0e015402b805319ca325c675823d0b593c6e1d2856c9e330a2408a4f1789c205fa21ac431086a12a278ac4d502fd3c4e00d80dc9e2309a416a4f0f898e0fda783c05700a63c1c64d4f0d8bee192a785c6ad02cd3c1e7838ef7047a015c6a64f0984c20a8a783c0571a793c166d986371b711d5617a82f703611a6e34d875509053c0e16d8e389e030c7c0bf4eff8686062c02680249dfb10542544b5f8a4a0fa41b746c98f2a1b223c2c2ed02fd1a7e34f878496bb2d7c5ae84a89df714b4026836a9df31d4c375c7950dd53bde0b780e09deb0e94779c5411dd502660ac80989de3120c75883569ddf1ddc3aa4eed812a03721c0c34507013bae1a283829dd315141214ee784fe14ac2e286089dcb06740124edf8a8a169a36fcedf0dbd3b8e1ff8e598d4e1b92356c6ad0dbd1d3672c874c9dc315cc2d34edf8f4e1d8276ec10b0222009276dc4c708791d2625983ff0d5a1d221c3c345070d3b6676184d69daf05e44c74ed5898610141f94ed382f22c02768c7a70e911b2e3bb86ca9d9f17043004ecd89860fca765c4c505ea3b26328866c9d8f1e543974ec58df21d8a353c6a70e991bfe3cd86fe9d871e643b146ad8d5a3b063b084d69d7f094419b4ebd8e661d7c3774ebb89960fe275cc2ef1d053ade2be85ba9d6b158c1de4eb389063ac639787950ea53abe38887910dad1b5626b87630d471a8c36a815e9d5b1cbc3ca87729d5705540ac80dc9d53175c17286589d4f184474f47a58f4a16da3cec7110f221e72752c1e504853a8e29f85649d4307942cc819f044115be27486288adb15b4274856e9d3f15447484e9d89ea13ec2d34e9b89d213ac2d34e998db61e8274bc09b1d2b15f47414e938a8618a2748c6711d1f16e43d2c7a50f4e1de2746ce670b121e7c745c5b70efb1a9c3be4e6785ce399a744ce3d0f2d39de1718e7685570aac743c2c904953a160c6818f05a93a0e0f282249d030f142544e7f8ca20bdc2cd866e9cfb15442dc4e7b80ca021c00580dc9cf301ac06e4e77897e175c32c4e758e461be63cd86d48d8b397c19146a98d521b12348c6910df2078a739c19b05e6087a738c7230e1f1e6c3874e6f868e0d242544e6d816206941134e6b81fa173c21f4e698b120802733c4bf0b12196a732c2611cc539360648e4c9cc7079417982d49cc312fc0af4e5f8f321c8a72ec2250336096272dc4bf0cb11ca6294836c8de31ba42d7c7930de116b62d684f30b5d038e0648e4481c3038400980e28d571aac394476d8d221db42734e579cae19da72cc77f0f59395e3d687098efe1c2272ac3130d091c163d387049ca7105421f4e518b6e196c3bd87998f361e62727c06501b9393618083271c9705ac724c7211c8f1e9c36f4e45861e390e33b8e4182d638fe3d786e78ed21b9a71ec7a70f4938ee17982209c730c0c71bc6771c6b0c9c719c7a50f4e1c82718c2ff1c5f0b7419380a50e4e058436dc6a90db538b605281611c5703a452ac6d50f361b02195c32b14aa029c487432b814a02ac4ad432986560ab41944e2989660b740af4e27860205a2712c3c307e1) (ReplayFast.packedGroup 6 0x1962849c6a50f55424638c87aea11f185433a508d8612422e3088674a11342141e850879d363c1a842c7450db1420e2a38feca10314ac0d5507f8e8a0f4a83ec43f20f710ec0258794a0f3148c301907789f6167283ac1170c1a0a92839c521035541c60378380a0df05ac836c0e920d71b0c372473780ae0e4c29d807b0e6e06f2834c429090e3bbc01c873120493ace21480391d660d5a833c521007e06b23c3c3a90f0d1e2e28f878aa0cb147428f8de8a0c714ec0c24c97992e01ea383c6990e0e08d2830c6430acd417e0368fea9f8300bc7e08f3e9fa710b47e9505d845616b282dc0450359413e296904ea0b317141365057809214ac14481aea0ab011c1b450538a5a01341b7505189f613ac303504f809a0db2826cf3700c11b2e36581968ecf0e7c3b34f9f80d63e7a825c51f07561d9a799c04b1e651d9e0238766a073147c81c50498a3a190c2b2504780de3bca81ec541207941161d58568a087044c1475041878615ea81fc26105491b2e3658106a07b0e9414a503b8a8215a281cc3a106d540de34786b9015940d629581aea067098418b82a4a0631234232502f89d23baa816c2f31d0540ae0898e52a05304bc07d50278a4206b2812c42906ad408e28c8f351d7a0d5a810c52d035d3d767ae8672a03f14b40d6501d842206b21c1c0690705406e030844d0d371a6c39e501980d23bca376c0690752021a365c6cb0dd9405e02083af010d0fee11e80de87eb0fd424883fa92cf259c4b4846d12c13f2619a817e80c301847e44ce1889a338280ac311066d404e130828aa02309a47aa500f83da141a806c5f70bea0dba805c43906dd402674d8f3aa00f14f4802c51b0acd0d4e2438eb106a5400e28e853f0c7e159a7ffcfa508963ffa800ce9d0c5d3ffe39e8eef09093ff62a283868e5f1cbc3ac4ffb898210f2798c5c10c7a3cc27fac4c307e1043608680fa9fa714541ab4fb18a3e0daa7c9c53f0c7e3f4a7c8c4c71f1710f424f83f29eef022c3494f3388721ca2797c06907011e1e03487869e0f14f42b44ea1878a0262155c317055539a6670829b1a5938b628d85688f4f146c2b2479b8c9e170432647958a4a0daa3c9ce9b1e651e4674e8f308f131b2c00347878a820e123bfc4b31e0d03de73780f68eef0e547c5476f85ce38b22d8c5430b61114e03184528ed30ba4734476786863fd23afc3911eed1d7629e8fa68e7f0d0c7c9437780c61cfa1a8c6511e5d06660c18198832f060c0cb433b86760d421a9c33b06a506f619e8376830b06140de475b849a3a823acc3971f211cae31e8fb08dbb1cac36e46c78e561b1a38cc7690e311d3e3b487668e3f1da43a746a18e3e1a8235bc71f0d6d1a763af869c8da31d7c36847458efe1d12361c77f0d851c463c887108df71e6c37d46998f361a623a1c79b0e851c6e3d3871a8e271e9c38947578eee1e220f1c78703c51aee3ca86ba8d1f1e4c34744e78ede139a245c75d09151c6e3ab848a8e331d6c24546fb8eb2122a15ac71b05691a6638c82b483c71bec0f140078d32001a34bc697000d1a3e34780068d3b1a7400346a18d42001a7ccc65f0a463e627fcc54506fd0aa61a282a89f770e4c7dd4295868a0a527bac18b1ee93d563298f548067144c01940bd82aa02f2336c6510cd91a561a186948eab062c3aa4b5f86862d7a672c34319c903ee0ab80fa8b9b194c2e643c9868e0f220d8c18b036106be0c581ae8357062c0d541ad831606b21b4c34306d10dbe1a1836e8af719542bd466b8ca219aa334c6510cd1199e3288666870b0d141c2426d831e09b2210c349084105de0aa81768cdf19443374e5b85d6396a1b5c34306d50d9e1a183669fb3151c7ec4efb86863bea73fc4cb1cfd3fde29a8eac9feb0f8c1b54ff385920b0c1514ff1882a11827f7c12b00493ab61cb8eac9e871a2c2f78688837f14d40c28f43037d08a614082d48447088c15d82289f0f0e8c7754f8380be06147e28f831f0d3fb60348eea9f2300e47c84feb8a8a3baa7f4c5730b393f9e12c8e6304b5399618b8e649fcb0f141fb4f318a86189a756c0391e623ab47c84f439e8615527c8c33b0a1e3e427f1c02f00f53f8673a83209f930cf47e440f78b8612a407b84209fbf086412d4f73803604522d8c5b10c4d10de21b8f7286af0cec1ab4fdd830a06fa7d8c5231f613dde28686391eed3f6e2ba84a89f7f116c7df4fd9868a01bc22f83849faf131c21f4fa783a215a27c2c515085a177a38bc05901e2114e14d84531f0a3e9a367c7a70e2e0ad2359c6cf0eee1aca7dac5411f693f5607884290072041a7e9c5c10c4d1cce17a828a87070d142a083a907051bde30b87330ded111631082a68883110424784449fa30bbc10f473b8c42119a1b6c34306d91af635e873a9f9f127c24c84609f9b0b241204fcb845609527e4c44d06ed3f1e22786168e5f1cbc21487950ea6121a7e2c0f1024d3e7e0b780dc9f1b13dc27c80248e7f0cf414d8f8d1f4e3e7c39f4fc380ae01ea7e0c72f0f2a1ac403d43eb80aa01ea1eec3eb07ba12a27dac51f1f693efe22a84a89f7b010c05a4fbb80b23e927dcc65f0d091e2e1d085688e671c7c3c5469f8d3e1cca103c0430122081c0594fb789da159a7dac3a10ac93ece29e85aa9f2f3e5c2ce4fb18b82197c3004faf8df21b827d6c1ed05a93eae0178f3e9f53)) (q (ReplayFast.packedGroup 6 0x46961ac8440a347399c25f8e99222546868cb82a2a33f0b24113519d8266466e1308f6aa333088c11381e504b1465e30d861f0a0d46560cd81dca3270c3485650938612424a7a2c4cb1e8945161c691448e5f0e5c3975191861a19da298c50d0a61457e28b915ea27b00ac89e50458a3e4112811c03b2045409601c90248d23061c34841e3830e078a8b9c2e7226d423e184908ea2df0bd48b950db85d645ba831c06320c5419628d9064896f12dc86d4fab87323eaa7e9c0391fa53d3631b8f4c87d3149c1f451678502459a805c5292015407e026901ea1f70bc487d5067839e419a7bac04d1ee93d1632883e107aa3d14764518b861e391c71e918aa31f435c8c6c00509ad462e8c381690c1a045c2325189895e135a879d0f303f544de25e9136864b12f41928e75226d461e1878674a16b0bac25f86f90f32057c85a8e5aa30b0bd408985fd051d460e16d8320a30312e4889516b897a45aa8bfc5f7087d41ae0b5906b01d5041e0458031020d45f60028674a2f70c5c1205179878212d42455177891a125c371c5f70dc545d60998319054145ce2f88668a2e30b2415c819b0441427e179909f051945be25f8160a2db166c336516b814e05827b1cf6317d545a601f81cb1e310fa6022821d03610f6e1ed83e909514516017850f0a6601ec3bb86b10d5e3b1c79b835708de45120b3cee302cd459e0799058a017012c8055019875e40628b2c03b0a320d5a8b1c5e7051d45862b98ede9f2f148c7cb45318a6218cc2aa515f84ea065a8adc0091dd5450626a86889f0b1f4c06488009e9f17bc3354bd597aa0e2c5e24bb38a322eca79ac14f08c92ece01d8bb29d7b00ec28c8f349033055c0ac8819103600925dcc0191e9d2ece1aa8ebd1e692e8e29e8ee0970b0eac8a04b7b873e45025b7ced90cb506ae0d58b8a966301145b741ab975e2cc445d81c117662cfc29e85730a360af4165818b1e32084c02480110356167c890828e96f3013478c4b3196622eba5bbc21907ce02e2598c8bb16572cac5984b3f96f22cc2594cb7716522cfa34fc69f1f092de65c081c316f12dde5bb8b8503862dea5bbc1c703922dda595cbab038e2e02594cb2b038a2ca25b7c527043a06b245dc14f02a2456c5dc81c122be2d945b78157093a12542518159075e0ea421e8b9f08c62e8c214844d117a22ec03f8024a2bf2dbc24e84a3010e01a42318ba3089a457c89f8ba6a2bf2d9424a84a3087a2e7c214838b16092ee60e0804116de2d945cf8b8100be10a404190fd1c5a15b45d1853f0c620e2c34d8bb8a2bb016c7e2515b97562e2c0e0915b16f207145c0515b807e3c6287ec51b20753c6610990fc887310e478c46cb8a2e09d4365478b8a821e2a8acc521039a15a2378c6f11e69455e01e8086a2ab05640aa8e4e9f13071c7c45153897e0bac32d5151897e196a78bc4bf21992e4e0aa817e96ff2dfc0e38b928f13055478b41078f12041a39bc44d0e6d453e065899ea27f149402083ad227d2d3e0648b4e9f6715cc7d9514d82ae05641a180410049452e09d815297830e4c1cc8bc0a24f012489351498a7a169a8a3c5431dc1325e0148c96a28b01640de514386860d141dc51418a4a44fa7b4c15702b214047b4513f87c20daa7c6c15702b23e3289ec05500ed44ee02a8fc4a2730c04192435189920bd41a8469b88961a6c7d251378156058289ac11302a544ce1a4834508c544c62928523087544be2698621028a1192896c6550af212a2895c4b30df544a620a843ca24f0a24124512586860d1c1f85123895e43a2890c5eb0bf6141a0cac1e10196065288fc4f509d2181a88ec3bd076a15041c34195861a065288dc4b3222544662599113222f3b1426b51158d8e1daa101c49f093211920ffc203055e07fa889c2e7014a0582888c3150d15443e71e90d69a33304c69a81c71a31092629581b0848b09241618244a21b1834151510b8ef616e27f9cff304850c8e19191099c6619d287dc4c521f5441e20e80faa20b0bc47645103891e1192880c71104f143fe6b9865f1ae943f629381aca16b03f485a50fb8cfe3b2287cc4bb0cb53d763088f5ca1eb43d411a50f78a4e06aa87ac6e70e1508be0d9822ea1e70acc13c50f184be09e20b1c7030db6058a877c1ab0a56149c33750ed861219d2875ce3d0ced43a61e083d2a1cf19ec872c5f10cd5438e18190ac8d3b15f433744e78d3a139a870c5cf1cb5437e1818674a1bb1e8c84b45b185420a8c09d85b0a1b70b942ee8658a1b3066c131828aa1af0c3c33b50d584c20a3a863c5ef218d434e24c83f6a1a315446b850cf8a4a0db2866c3232197397c32d50c9893e0fda863c2f70cf61314335479d87820f3a371c113087d184e172879d0cb105b618381210c2605b414f87150dc54316294836aa127184433a90930c75430e20c80fa9a7f070c69f50c18c1e19d285fc21f217b149c0d750bb8cbe088285cc77d0b7142de20a8462a16b173c14750b383660a72858c3c1080142be2a8863a841b083416a826d09da41da856c7a50ced396672c8400a003150c80050ab84be06cc15a8709046142a630a8f5d84be3d72720c30f1c8219d2853c54706fd42963a683fc8f3b1e7413d50a38f521e6475450a18cee1d34200509f8592088284ec4150875426e1618220a13312dc2ea8658a12f175472d50959d12) (ReplayFast.packedGroup 6 0x2b2c18486770f521eb43cc877d21c216e42a5864ea5933734963d1f50d113a2e2be8e8aa58b0a4428d815103b94b0e94986530caa141a960d0d113c94afe071897aa3c326dc8f08e44a56b0c2487551f585e60464127833702f23b4c8fa86829c870c3c72151f585e6093c19b92b504c20a8c8fa92baa56b4ad471e90d7136e4af61848676a4730bac91c52bb84c20a8294ec09b253948ee17584bf24754ace90a90daa47b1e8c32e4ca3994630b2918ce3d211d046693e92b302322b2c72bd1b502fd046608c8e570336074c0cd8ed305e6054491e828a9caf49f49598a8124fa281c0d983051cad2dfe1799230965b2dfc59652b98c020a3291ec4bf05d60b248b88e730afa48f28fac26105e618f48fa52b7853634f295ac4bf05d60bcc36987971cc2436c870865b01fa026c147857d05920892959c119255f05e4954c0e12547474c64e529f836634f294bc17901c148c60d3851d05191c2e5b08b4b01ca2d4a08cced30e1648c408c5275a4ea31f2918c26105461834179923113420c3c94b523184c20a8c30682f32545046695781190e163b4c918885d05e64ac454f89a1061e18442a892971ba6370c13292518a7e18a286ec2eb1cc21b7486e5231866a4a7a430c54f0b7121769548a728533108425441198e164a7c9188ed3066a4abc1379251256221744308a7313423544175830f036a341414d82990232390438986d30f2e436c72d8e61255b10ac0835251822e354495689a1061e05a437086e70f321ebc8709251230d4ac69568d50a55f48c438592a6a55b06cc95452ab861e423c0908f7ca5534a544db52a793ee28044bd830525154a9618690c0a5470c3494b470b82f24a7a354c6a90e154a8613e82d4a53f48c412c506b81fa054a72bce5720d54a7636d90daa52f19d485a87a8a463094c0bf91b504a6066c769923100e6442e0ec854b221548c6129868924fa2a0494b8aff15960c147698c3903a21934918860d0f5219ca94cc54b1d6d4a5e93e825315022b2c1828ed321161ea4918c2eb2461442e1759231221548ce06391d924661b92949cb8b1cc93b4e93e8b0125260c4494b82611da6279c151929d25322a8294ec60d03ca090494dc0bf1c814a66949826124fa2c0418882a30c1a3b4c4f380c71c814a5e93e8b011da6279c1278aa1252b0c2c945522d85e60b54916810f1ea14a4e56d8ed313ce4a4618390d70f5e1b9c8e44e4383ca090405f8e42a51f05441454ed3a4fa3b4a946c6f902b94a2e8ec92899c7e435a8d0d23723414a1e2138da4a50b18840a282a4a0d7032c11b4f49819241aa2efcf490bbd495692a8adaa4ff0b7c32c47138e2638f48c3927f05394a0e8b5911314a54a064c7918113b149ce1819272994731cc0728ca2a4ff26840d9897aa4fb0b7471c527b8bee482293cc5f724ef044c148519f85e6467c145527581ca30e2939cfe102bd49c62be8200a4df4724064906ca4db127c231526b9fc245aa934ce6f1de1499e7d791c8a4cb0684148526381fa044c0af815b0972029452b5261849a473292fc40b1b75497612c8d78a4b7197c1485259817e03a2192c2dd0649495e16e916aa4ab28740d98aa0a4a745ac58b52518c1a1922927d1a3131d493616f8e4ca49704e41bd8466a4931c8472391c8a0eb461c83a8168a48f123c24f83f8a48b0c6c05e52278226098c913524383220a428f5c18f23d5490616f8e38a47f0c0c362523d813648ee32d8e9921b548e63cc86f9097e436c32d809b0afa40b2869c48d21a548c63cc86f905e612fc85a8e6121b6396c32d82c901fa026c2e79230a46f19540f482d49fdf0bcc0d385f5051904c60988feea46b019404352338e1208da918c57d1cb948be7f08e60a45b0bcc16a828b034a3d42915c9cb06e6277a914d1a9144d489e09590c29c930c847248168a44b066c0ea522381363c3a910d1a3148d487e2a585b8a43b055c1318e62a43712fc175921502bd47de06c91f6a43306940878290a42f031c185816aa42b3a6472d52138e021b62908d16b15a947fe37c82f323fd483e1ac9128a41b180414751cb898e472a905c72306514826148901f0881481e08b8152a40b0bcc164827d043d480e2638e6ea403468c51351ffa3fe0b2485a51ffa37a08928fec261216947ee0ef82d49cbb397414842cf85920aec167900ea3f30b2415d828ca3ef035c01251f582960a3a8f9c3bb07c20ee28f8c5630c9d3f4e13285cc8d3f1a7c7e951ef851a0a3c02481ac908f21144238506a3db397c19451eb84c600928f4c2f31cc63a141328506a3cf131c1ac91b108754796794830b21e9478e3a290e88b1b0ba425d858d0cb61e8436d9136a01f3a1480782d4a3c303244db51df808a409a73ace75065147765dc8507003e037a8edc26505a94766063816a962345ac5884293a33e0a4a8ebc9f71e5225ea8eac2d51d0a07a428351d3819603244d051d1a2d6284a2e3c5c70a0d473e1de83b300d20e1a8e6c40b1b2108c61598230a3970d641f851c9819205aa8e3c08503b5471620b843aa38707a482051c1a34628ba8dfce5b01fa173c22051bd8136436a8ddc30102d546e639186f922d546de0f4857aa03b011480e51b584c245d28d9c12102d146c624f83f0a35f0d6425f815f01fa110287cc58721f146b61ac91ab822611028d4c4bf2225469e13081330549))) (q (q (ReplayFast.packedGroup 6 0x44363d7867889cf01cc07542b589ce0bd488692cb25a24b3417380a503c2490c909825d25a619bc2be82010e0248f417f82b4a5a7078417384ab1c6248f2966d2cb25994b4696792cb89ce0bd488692cb25a20b9c05281e12486484c12e830d0d9d4b469658119252a3b5a965c179258147ee8fd9212a583038c4d052659c7a461a8f1d1e30db11da6087926489cf49f43b441b986060c9a0dbc1b9036e139a921c2e70da61bf40ad924303f5484e173828d051e064407e92128ce738f43395213a426056a921c0fd2485480626981768ed304649008768a47b097413086cf060a2b2a900c119240205e491e5201a4022a82886d10d25964b3493e8a810bfa2bcc25c92c0a59f49f454052cd823249f452352cba21a4b2a72fce5f1cb54b2e08c927d0ed32c045408769148d4b06065876e9917162c645529f898e0fc2914c4d3028a05da886c17924524a7c2fe85f102320c34960826106224a5494086d31c7a443433952c389721dba960d29513ca4a044db86d31c7a303a958c2e723022c4294fd29f0bfa2a4c05291810db21b0c8e980e8a5470cb4636529f82324a4e4c79295144d48a60bc9228a5231b6c3d752298232173c91e9228a49f1afc074523d82320c34927923d0ed3078405291a90db21c043b4524fa516279a91ed295131d485690a91a8a427484c0fd52299542289c91484bf05d6162491cc6dd247948b692789e6a3af029452f4d3f814a263a1e8c4a1092610f214fc6d90e0207fa11ac30d045f391c8ec4119853e066c117811924fa08d473f829115d603f425e80a702e61b643a283d10afa43a21e8c22f023208d41e882f30d1619a2354c1e5049a088211ac119046a0bcc8b6822f07a21a2a11ac22f02fe49f408c889d11420a7c0cd82350afa164489091931502093418d82af9d4a14f40ea4235845e49f457580a7053e04642fe8af30972066c1798235051603f408781731eb61b6412686c31a2a2a0211ac0a7045e49f414f826122e22b2c1268a81060a34748b582af019603a435482349a3b1b643618d15819603a21e8c22f24fa0a7c0cd81190be239fc1488aeb01fa044c25e80a715e605cc36c874515d612f40a8840b07820f441a5834d1d6a2b82614ca5501d92dfe5bf8d1d1a7e30a25bfcb7f038e072468a4e57885618ea14fc22f1cae0a7a803d17502fd0a7e117900724fa475c503922d045e49f408c8651243a2b2c44e88a102fe0554731825d247239fc90c8aeb23ee029c25e80bd15f20c2430a908f0f521eac3d686f90e2a1b0c0ae80ed01fa01cc903829ea473046432881551cc6099411785f115fe154457f8acb0d1618446e992511b8548b61178259200d475e0bf831b04b1422e0328240a00f401c08c86512526422a84dc1371ed5422e117927d113a228480381190ca2422c90e909b15fe475c90c817f23ee02f457c862b0d16183c6cc51d7a00e422c11781e5023219441798b931cc609fc110865f1af1426e44e88a10ca248740f285f1243205fc8fb8240a117401c1179290a0df0b2413f8220a00f08bc93e8a071502395c94f8aca9f1f03946104d419f1e0902117c119045e0bcc1298d41066e066c803865f185a0a42803c19b05e645c491c4d418336094c17982c1247130b60a881d2982f426c19b4c0f860a422a5cbcc2d1a82070c68f4b7f981e071460b46e586de414c023821e8c0b13dc27e85a6845f05e495f8119045e093c1798313066e05e433e81e51d4a181472192c08c0b0bcc79d9007034e0882117c179045d16c672391d6845f08bc19a811905e645b42d889f70c0a25ec50980a7061641ba2d8c22f0dca0cb408c82f322da19442d88b9713ca26dc4e880a70aa209849168b7f0ace14fc1514b978dca08bc1969295254516c65cb818f04c2222c2d852a3a59229ca916cc9317de3e82372c22f066a1b944d0897b052e4ac2372c22f066a0a5c95386e5045d2e5e17985f122de084c14646e5860e1b9408c82f322da217c4318a8f014e16c49518551212631f42e782190cd116c617985f122de165c2c88213051a099432785070a7e1922117c1190ca20bcc117880d258626dc18883370cfa098495d85b1026e04b45cb922ca58725ec94f89a095ab4a544fb422f845e04641798ad5065e4b2442e4f7f8c1a045c7bf4ad5a2da0cdc17d831114e62b5406391d9014e41b2117c297254e0a5c11792a30c2235dc2a88d711f6f14fc7db8628a5470c1c54f86e5836648ca117c11905e617c433e8e7f0cd60cdc25582c1051e03f495180bf060e05ac37086e50df21c240af8173055e08bc5474173814e057208cc11902e60c4c948c31b02fd4a3e175916aa2170a2c870cf490dba1e8c8704fd38c1e39027a4c0fd1da70bac730417382e6066c76981191e920bcc160828b02a2442a0b9d27d1e922a0408c8a071fa60c640b98acb0366032c64d4fd39e9205fa34bc41b0c32179c7e941e383c61a5a91cd28f03a53d2608c8f4923eb0cbc6bc4fe7829e119a7a4c32d023127161838f48823349f48fa88a1113a04644e28ea51da63a6c7f3830915960984151854325853f9e33b92390f5127168fa927d1fce27149488acb25934aec963c1171efb0c3c7be90d6a5233f9c8fa927d252227127f3d2c7259246d48fa927d1596055408c824d25962bfc3088bbf1ba63f9c2a182650c514b2e8fa927d1da6) (ReplayFast.packedGroup 6 0x2b6a738c119056a173c9598f391582297c580825f03260b8417e83211ce209e279cc5cf22020b9412f8f39148e4b2e8f68e5aa56705e496c5233832634ba79cc1931e7246a2880c119158248545174f39a2021b5a15ac5cf02320ad40bf92331e7227f45038a1d14020b9417e8e5e9e73046479c8ac115b62c0417182fd1c6d3ce608c831b03ca05542e78f39177e0b9416a85c520b203d40068d05206a34bc6a892b31c722b2a959c29b038a374c6e1863f24ab14743015233856a4972855c09b07e93ce6558830315623abe16f8e5f9cbe0c8215ac2b50e270c4c1278336856b05e415a45b19d5e09ea15ac2b5254e077c2e78119246621742d8830d252a26b417290aa8b632994172825f06123ce472d42b5856a0cdc2e7811924aa4acc113857d0e2627f450e82e5097e19742d887968e2715f40d581192466217495885cf14ca2efc12f83091cb60b546a8879720b203d4682829b0e2517ce2f98506a567026c2e792b32465495608c8211206a00fc005800d0012036c82c9254a56306cc6a85255977e1c2c16a523395420c3491942b58b9e046416182fb062a0cb4940857d24660ad410f809b247312fc175923921b50ad65989035007e002c00480db056948ce55092552466279a940c2250442011481a5265803a003c05a526386920d0c21d52138be2132c90951fb808a010c14551b58c2218545915109a6162b2a82dc0a5148d3e3e9328720993b2794966906c98ef41b4940469d98ee30bc0728ca68bc30c0c33b42b598da3e3c64e41ff8dfe08020a1d109065104662f092db05ea194415a811902fe055418d927d1d0a291c45080a5028646d4565869d20b61da48fd826323ee02f457c868b023249f452382e7014a4b6c17a908f0f521be437f926323020a4457981911e3a15f40ff505ba5b617c4345469d8bc249f415a817f0286046452380a511420c6c96d82f50ca20554742835115e6460436c87010d3a19ac3b4866923f612342be826303fe47dc0c8817702960a4234ec11924fa291c96d835115e612e415a831b0be22bfc3b780bf017a11bc57c41438232178493e8a47014a228415a817f06364b6c17a865102aa3a1412d92b10bc2046493e817f25921a2c565811904b6291c05282b506364b6c17a85f102860c2482d84cb0d3a42b2964c25b1af14ac613092b11f5a44848fd43b79ea601b403283b6a4270bd4909866ea58b0a3c024828ca563098495d82a302de150c122518582ea39bc8fb505b881631ba3c1c0a520d9178615a831325b60bd42f082510f0609847b5814f029604ec15181db1f260a3a3c1c2b525b60bd42f0831302f2094419b867d20b6197c962865117163a14958858f0f060b2413291850a0e038c406518584860904749853d017e076c7228085081a4bc23c1d2db02f246143c152b182324ac42d052c583464b12958d2db05ea2e2c08c82b525620b242b98242a5633eb414681a30b41416e96d8b770f071e0c9734d3f803e0044059478381c627648c092eb0da51c0e88786d28bc3046415a83130bc205e43818d3f056a4b6c17a811904c2484c32f878318f93a9e18781688e07046415a83130bc205e43818d3fa59234fa381c119056a4b6c17a85e10f061c0c336833518d91e0e13092e120b51c0e08c80b918da0cd463e45e18f060cd42f08119056a0c4c96d87030cbe4ac40528ea6a563046415a814318d91c0e3c183350bc2046496d82f52562132c33785cf25964b340528a3b0e0627ba965d2db05ea04640bc82b5062631b49688009021e416c1648f5304814ac608c80b9259631b25bbc2f50bfa13243374783a5b60bd42f092b1099619ac2e781190f06029496d82f5256219b415a8313066e31f45bb8dbaa563046496580b923df102c648509382a24c424e2c30f02d51e0e51d89ef14ba1c0e2a890928bc304640bc92db05ea17c433e91ef04c2271408c92db0cfa0bd42f8866b09964b2c05c91ef04c212ac8b7857d06a218c40bc865704de4ac463d8703032200b428b8291021e2d7c63a83991e7e109c39887830bc11c0e0ff87030db6444a958c119131e41b451d49c582324b6c17a85f10cd6132c9658351138a30a495849c58232271298ac6111d213a9e51d89ef1d4e2972989c4c707f2127c2215311a5de00fc145530f9c7a4232986d1a314b547be8f7828d0a42193a985c30921594c261bc83baa60f0bf4190530583863542981c5210a3a0a424e2c98f138a28ea980d241148d4bfe20a92fd86b23b6a97dc6891af14be61b98d80a5ef148c2cf52f5831a090a2dac77d0b694bce6b98d1b03f231b2978cf0513c94bbe145817103594bb60328f52a5d738f495e91e0a5d3149c2cf52e782324b96071898ea5b74b6c93e8119148e468c5804fad8caa3eb2971c28f25c3052c7b552df882a4b762638359087541b6064906d25ad050e96a92d0827b050c09e8024a5b705e408c92d981c648b296bc3072391476e32991daa5ab010c0228290a5a727bc90a8a1ca5a33dc405981eb04814b360528a5c9dfb131c77e52cb814a029c5294c9f984e327c0728c6ea50b184431d456f8b8215bc30052438a4e0a3291ec319250922ce45988b50049416e0b8905b051547968e980e1066a327283ac30f1c8e38f483a4171851614ac14740f782e203da8ecc1e123c943d606390f523b1484e146852723dd)) (q (ReplayFast.packedGroup 6 0x1a2c31881fa8b0b1bf40bf8c790b09322e0428152990b02040a94c7985ce0c0c19387211c7a437c3d2c60d2649161637e80a503ea297c2c284cb0cc602e42058c8b15d51616345813322ea0a9c15c860d0c7a19c43378e8b0f5907ee05282e7215a19dc2c287a90f5a1be436186a70efa444c0ad80ed0b721224081877707f907d60fa86fd05ce38e450341f58dfa07d478180a505ce2bac75f913683eb1bf40bf81fb14be132c3d286fd05fe07d4781831b02aa31e426980bd190a02fc9618af298f32be48f785ef0c9247c420690a725f22b820fdc6fd02fe297c26587a503f607d617386fd14be07d495946ff871210320fac0a505ce046487f8f031596442418492bd0afa1ea47ae86670dfe1c3c0fa85cf21e507ee37e82ff14be1e940fd8f0318f1321626586510bde105433383db087531e618d80a518f202f48f78af90bde19248f8840d214e2b841b98c8498f308f463c51d3803a003c05950a98996474a0fdc6fd05fe297c3d2831b05ce046487f90a9060607ec0ef92af017a092c8f78e9d0bde4c7c32485590c5d42a608c82e721fe0c6c5658309255e02f48f78af90bde4c7c85486490ab2077c3178e9d04954abe7b8816f00864aba8f7cf0315962be457983090c2a460433cd2910cf11e963d280b9014a47ba95fc1d525b2076a8f0c5ef0c911e9637e817f14be04cc8ba82a705721834336857d0f4a19c287fce39156138de1848e411eba02fc0ef82408dfb1bf40bc92be8dfb297c17f8e370dfa02e41288c9d814a31b237ec17902321bf463bc0e3135906c6295804503611bf60bc8251014a4cac26582e70cfa31b499691e1193a4bac36986fd0e1a31dc33e861106123d746bb90ff0c56197c729532d97160c4c17884cb0ca2010c05981eb05aa35bc8b383e70cdd4cae1288c6d265645ec9968f70a6570b240f58f6b0166053c995532f8c561522938c5c10c5138de0bc82ff14be0bc4513897b014a0b9c71b82b101921dbc07484ab0d82441437f92709c6f0bfc52f82f102f2289c71b897aa52712f487452298afa441275fc4bd0b16478a513c3131d7d0bfe51382ff252507ee05281faa3a716542f6866683f707ec3919182944f0bfc08c8a27135a29940f090f5861643d271bc0a524dd289e51382ff1342029471b50ff85e219bc2e790f303ea0cd487f4e37861e49ba56dc5410a0d289e17f91d3061a48a217fcadb144e05e452382ff023228bc1718e36a65b0204995c04503a54c7e2f7864ea5cb17bc33352af807a054a914c1e1014a48a436080e8a45302940fd51d78012037a56dc17902322b6c5588a6505ce0be617f832705f21c8256dc17915b541b618c922895b70b8456d8e3915012b6e05281e1061a07ec3d491908d33170488f862884e3132430341fb85ce1be437f869902b609c40fd4a5f94be05fc9728a5f13ce475c957924f154246a48368adaa49f031c98f924ea653158c0ed51a9a512094418789c502d202fc08b91a922f54b968d18a5f25c94c9e2e78e52a603090c8d4c2c91ed5297e8d48a5f02f24c02992c133054d4c067818b00a443099c7b551a982f20bac91081b90e461be48d49300a5b300fc12446a181fe040c35052afa55e083c0bf52af943a12fc4f791130df21c8c08c89fd05c605e40dc8a06a5070c3c8e44ad595aa25ea107c179041d496674d81ae841f083c96d522d83ca3a0c1108045238314840d74f5584d217947aa4a57816202bc0128edd04ce04b4861420fa5b20cd4107922d2382443c3cb84b70da60b9408c84bf2346398486d92831cb6196c52b80fd0136173c13a857d26263dd468d420fa55e4b6419a8333041e0c4474b877b0b6e3a5c36081e50afa3a0c04d925904814c8e0a883bca643064c63981a91a3d4b669578d79049e4b6298fce4713894c6e74b82378f52435a119c237056208ca957d2af066a4c662d68dcca56304ec22251c18232470217cce3d23210ad68878796841f0ad416b9319041e2b6c58082fd06421c8471e8b0105fa19da107c2b502324c6417c82d725622a9c565931b041e0ca439186f90f32398472d82750d1234ba958c2b526324c6c958868902320be410782d71a5e4b3473082751cb64ad695a8796a5630464958531d807e054a98dd2fb26330ad419983311af14c5e2b881e2a617398469792f184ea396a851c2e3097204140af42b5a1461a2415a52d385d612fc08c86f90f324a3c73090db0cb62bac07e809b0afa4b4a973c723260d4b862be854b2502192a74bc2eb097e1be43cc8e96a147428c0bc92db81c6279a851c2b5066a428c0bc92d9254f4bac8d751e5a51e3a6487c51b3860e46ca8d7c2eb097e1b4c3cb8e97a1b63a5c32d50a3a146096497d50a382f2479415a485d897e428c84642b590ba280450e92a725b60ad48d752db86260cdc12791a313dd4a9e953925ca5a74c4c113836506c606ba953c85d02f24a9a42ec85d25a62c0416e8e3916014b4e08c885d056a46bc5538acb25a30b9471c412b825609b28d7c11925620b946e885dd259a4a3c8d752cda56a1b4a959ce3915fd46be1848e390cee36ec5758af30f52103437c91aea563490455851018a7e18ba42ec85d06260cdc12792b2a04303d4136485d90ba497279cc275198139c6026902090bb39c40bc885c9ce305e495892c0856b173c15a92d3056a173c7388a3b242a) (ReplayFast.packedGroup 6 0x1032331c57d04451716547830b13a10fa617591e483eb02c410f41258b96107413640ef81de04941f48663140e17144bd830f03ea0bdc08c89fd05c60c9c39186f923a2428c8b68e7f1e86285a331c5c512f607d408c89fd05c60794127841f0e0647422e2c179140e04642c289fc883f0bdc2cd92811cfd0fa6077812503ea28741f4817f12f60fbe12782ef26350fa60778a1d02f2281c1818e350bc2281a077c67301de05fa157c269054509e612683171c8509c612683171d49083620f85cc81df04940fa824d0ce603bc17b92fa83af02142b240f3881a3642077c1f5024a09340798e8304f219cc34580ef0b364982077c1f5024a0794126831b048207d4092824d0ce609e434581e501e6087c0ce80ee81e70554092831b03ea0794079865105aa3a1413c8673049a0464345916d04e216441f481d70482055418d865105aa3d6420585c5008e010c6928cdb1bc619ac70c842d09922aea0ebc31b049a0fbc752803d0b4e14f40eb40f38ce609e43438125063605540fa824d03ca1c5c33180f304821aa408c824d173a055418d86870e2e0794106875b0162164c8fb8aff055e141a079c1f5024a093418d81e501e60902229c11910122a9a079c1f5033a0494126867304f21a1c077c15506361c5c5ce81e523ee3a94077845301ea03cc09281f5049a19cc34386e5039e054a404c58515951b960ed8085081a36ea331c31b049a3a9474d83ef033a02c47f486a887df0c6c1268ea50c0a07948bd80d901ae202401280ef08a509e6092831b02aa19cc0fa824d03ca0fbc32882d51d0a09e4741821f033a2024120811902aa0c6c0f2865105aa2b542cb85910b363a1412680d723ee0f242058aff01f203d428385591d4a45842a1866314be386c6ae8d111c1e37f43728377071a378a404c31b049a07948bd826710123a9213cc31b03ca09341208b7502aa0c6c0f2865105aa09741268119017e3a9474e826d001a3d648b6859b1cfe1aa42e786430322076c13c927d156109e6039809b01ce1b0438782e304f1198e3318bf8957709d455d4b7582aa0c6c3288e8503ca0b54126917b04ce3a9474a88098c0a47da1f7c1f5024a19cc1268b9d07de07d409281e5049a0c6c120868903ea04940f2824d043e3a0c8e681e502aa0c6c0c5819d23ee2bfc344819f049a164c7528b750a0d0fbe0fa81250ce62024092831b02aa07d412686890e2e0fbc5cec8a111a63a5c9054717973a3a121f7c689024a07d412683ef2399083618d81551eb2102c006819d17d6083435443ef824a0c6c0fa824d03ca090409281f503ca09340588689063605548fb80ef15fe3a9422982cd01ea03e4079871707be0fbc5fcc17509511c5e092831b03ea093475280d90d121aa45ba868917f20e1c317864d0ac6073c2068c5519b6357470d8dfd0e2e34425fcc4d302a6118c042905e96eb15642a1864c88a70c6c0aa8fad05aa169c5c485430a8a05bc5fc8bdd08a62dd257fc65304d60b52404c31b049a079408c917b1d4a035c7a78aff1d06087c2b9818b033e06744044f4f90f6228496888d295ff09340f2917b01b2035c18d8ea502aa3a547ac875b0c0a31e457f4e95833a00f40e94c7989f213fc2d34aff804a099c8d04ad58a02008c1364a9f8036003405a4809a32e04f41534673824a07d40bc8a9f05de289c189811910121a0c3398c7694af0efc2544673849a0b8c3398a57221e1b4c92986fd2421295e17189b713ca274418486110cf245aa339c59b1cfe1aa42e7819101c60b8c4db89e50612097c30882790ce61c32404ca9f05de09340f28119235245ec4d680bf05c620244e880a722d61b64361877d01ce01cc0ed81d30a9606742d98f591d2920261778a27049a46a41898ea503ca45ec34189ad05c62034404875b0b3639fc741809b1d3a3d4c3038a5700ca04e415381530c1a03f4338929102b52a7e126831305de297454f92a725b52a7e18982ef049a29740f291a922f6279c8d78e3d1da202fc33884030c1a0a9c09d814f265248aa2e2d059048200347ac42718d5219a4764819f0b8a09c2092c125153e2b5252bc25306222bfc096813714ae0894111819d1ea12c4616c81b895ff0a9c7c982a103b60b2403e8a5704492a7e092817f03ea094c09292a894cb0b74193412985c62c42092cc7902f21a2c53240038252000c0924a6582f207d408c8a9f05ee45b457f8a6515022a3c17191b903712bfe0bc81f521e62a7a550c2dd24d52a7e63c817902322bfc5328a9f15022a8416e923f1ced2bfe7a7811915622bfc58082e31cee12dc3cb87a115e638f436d92a522d6398457c8aeb01fa1054263843f087a3db451851ef8bde39fa68ece611cb603f499344b7a1463a6425b4c7982f24b3c63c817903ea0c347a782f702322ac468e859b1e3a2bcc89bd0a321d61b4a879c2f722da34747a7c2dd05f12c468518b109a3b04645588aeb05c6029c68e916a9c6b0bac71a4ebf833a02040ee4e8b85c60c9a71bc18b03a931e60bc86892631297e2648f4e94bb19f419b45b1820a16c251dc19d0162088a17fc03d01690a9613382a483eb07d417f8119148e28bc2c2c2e31c710bfe0fa8119145e0b8c4f782ff14be0bc418982510b0a28ec0bc8a27131e19f452e86fd8c2238da2c2d1a91dad07ee2698f9483eb3c0c2c286fd15960c2408c8ab103ea)))) (q (q (q (ReplayFast.packedGroup 6 0x36ec9a3c3b11f4d3d2e79b8d510a763d2a9a2c14f1a094cf63208da50a7e0e2499e53439bc60e2c6fe53418c8214fc9a0522f81fa0c0c917534189d6169c6e6533f8da638f4338522f85be48ba7f0cfe11c514a1e9438dd0a31b1be476950dfa31a437a99ec38b073230e47f68db0a677130421d533982f226c299bc4d7000a461a99ac49f092210ea999c4cf216d4cc624b84e29c2338442138ddca2af4b4c8ab4d29986634a40e18d4aa60b34bc9828c38a65b0bac88b8160a6570c248be5329898e10ea60bc2ef182d4a3694687629f3b130c7ce84e2a64f1304729429385e6066c1494fdba262167432a8fdaa307098482150cb85be16248659182a64317c4952531f89ae16dc3be87649d2b19f474a531b8a820dfa191c30306454c6618790c0a5f70b8c0af4173897a05ca8a2c0592289172617b85c8a2bf00dc8af420d84d608327aec3091eb92dbe2588b6ea5f30c2453452e585ba4b92978c2e90cb14bae1738160a4f704ec39d4b1f822649ea584d08f13652c1e58f8b0908da2c1a58fc47108ee2c7a972cfe102c11ace08486b2a5b742344da52d98a520dba96ac76309ad4b4e009800901654b3e7be92109a4f349c26b52cd95ee11b457e52c393864ae623689c09ab307240e18d58a56707bc2bd52afa55e28242368a0aa55f11dc2388a14a5530b7479152a7893e124421f52a585ea19ba8bed17d09ad4a8e16082b705194a461818f22a4a7062c9295275a5aa3d62937c2c90485043620c810ca4d710640a4526189661dba92ed04f04220fd2929c18d044148fe16f81b8a053413c1fa46b3883a40a2091c6b3024548d609d92baa45b3bec1b386950a520a42915c51d0a420a32914c51f06d94886308861515f53b0e7618658a4234844239847913ad48464ed846d13c141be179906ea41b0bd4890866ea417132c1f8429984c60b341328298a3cb0b7489c51d7831607628e8d1d111b547560c581d2a3a345cc473404f8342013a56fcadf08fa2bea086c263021940a61319028a37329ec8b58916a35f407c21e828908754686148828f05e606b28b6c2f323a9454637c8160a2131be48b950ff8a4a0d9a725c069007e021a693c6df02d130c61808e4a983300fc91a4c11986230440e281c91831304660881c71a2d30c66938d49038630c287ac16f02a5069e0d3851d213d43ce69e8c21038e35c27a7cf4f15f611e457850b9826a118a859d1b3126541a627a84e90c013eb60c5818f1f59416e035806502a53fa64f4847913b91b1616f86c524fd3ebe0cd81d29f5b140c27892b89f43135c7bfc6df02d53dce7b98af508ee2b8a7b9c47d08f22b727a7c47308da2bd276bc28f0b8205c49064e899f5e46ca2f9c015001204522f2c5e50be5398626492e4853f02ac2c5829f22e538d62da87ac9983125491481aa8cc70bac37c879921b6454404d86628b6317642d84cbf9d12196a13dc5cf04f531de09b82a698d710742c14c698a56180a06dc71701b6141a614d27519552ae601e8f589527002c8eb47118016002406e45c79cde171c25440db9772007c06d461384da0b522e4c5970bda19a20ebc1d503ae074a2e2c0a5060249ba2c1c5c904d9114e06590b0846306cc11890b28567132421d42778a46182211ec12d244107fe2fb9042825307fc3bd40ef823203bc0948c76842b15f4916412981de3b5c094811915fe2ae40bc8ab1041f0c0c5504129823203bc56082eb02f243fa077c0ef02fe3b5c0948aff24bd04a609480ef25f504a60948e3501de3b5c1078453259a16145809109047a0b8c730916b214612fc2be8215256a03f45758af31576196211ec1e516020b8c85192bd097e4ad457987a90cb2173c969420fa4be45d412e820e845f19c42dc860d0a961932107c585026603bc094831b16020b8c25f84b71b9a39446dd8af3047a160c20684c7054e02f40bb838906b21e4424b8da50c6210ec83485cf0c2504a671a925d01df3b5c17787131dae05e41078aff025208bc96080ef061a4a2c4f282e322d6154411ad0b90db108be38889d082533b5c1778179041e09dc0948311045d04a676b82ef02f2083c57f8a5f185209dc1598128845f2bfc52f8c29045e08d452f865102322ef463e8f4f0b892a3e17186fc8e234a54547420f9c6a083a36bc1c5189909de177916d0232297c0bc8337062608bc11a8cc32546010c7b98fbc825345b452f8235045e03bc171812915261b5c2e787110cd209dc10c81c318d530a6094822f1851171652f916d01de17141178c688b8b084465f81c3198108be09480a70da61714547822f13a108d6094810504692a4e09485b1046b1b4c549823513b13d3e7d0804304ce045276bc1191dae0c7c7a78a2f05b643fa7a7c5851daf046476b8ab1023205e463b4ed79c6a04640778ed704b6291c82d93209daf3d3c0718ed69e9f38d407781190326083c1788d2f210243dc3344f3d85e20c4452e4e9585e2297a71ac1c101dd2fe630c841b08c12fae2a38f3c94e7149c0ea427b81fa09ea159c2b304be26dc87a8a72973b0c5c1878f6b1efe0a8a5bac2dd1c992bfe17b916c83eb06740fa4ad585ee0b5255dc5cf1fae127c3394aa7812a19ca50bd2f11cc119ce26383f90ce60fda404c5290c0d16c617185b121451d6e05782268e2f007400b80da8a9b15342dc46e58036005406f467386b2) (ReplayFast.packedGroup 6 0x2e842258050872b0cd43444051884e2c72017cb8d072a1484028904b00563cec2b3853f005d0f4601586530ca2415c1e88600805f06fc0158bcd17e22fd401785111f761ce47638f3f204a2fcc82b8b6c872b120c825839500a214842a5802b0caa194c15f8651059a062c2ab8507177200440d691c10422121c25283fb117216e485a877a87f7007c5a883cd01ca2f341fd8b5a894b1fac2c387d6890f19542874395805614847838b9900561484783805100b206fc241856d0dd6103c3188bf509aa3ffa028c02b00a20e548258b2e872b121c1ca8b42890f00ac028c03f0762021c028802b037e15b437586310812103424184d51ffe2e6a1cac52106e200ac24d849309422cdc2888487168e0e542b3853f087611845a484270c6a112c58e4395894a0e545a444a5968e2cdc2908371037e1954329849b092612840c5860d08761184213844b160a22f42ab8506890f2cdc29081bf0056194c3289057164e0f4430086310c7e2d242258eb2890700ac25284932096120c1fc41bf890e06fc1c48555209e2cea2aac5810aaa00ac0248113238116062aa8389005615b424381bf005616047388b3a8b03124c250917e8aab16a424381bf16820e4c5ec4487837e0e242aa85810a6a121c77d4581972215560df85810b522f642aa8b8e8b030e442c045a9837e41122c0c581175a15562aa8065071200ac16882c70a421d74125840d02fa09622c0c581172a14f45cc45818aaa006432a865303162f3c283852107162f222aac02b007e0e240434535978e0e2c5eb41bf871200ac29a8e4b037d121e01584a509262de424383f68a6b0e742988bac837f14d459b81bf179d14d61cb802b0a620e645a083891c9514c60c5852106ed143e2d38bf08677160419d44398dba05721cdc68302fa1a121cac64116990dde32a8653068a2b6a169c04d087106fe2a28b44805700ac5d08bcf037e0ddc5d241bf85a606fc5d642d380562e845e78fc316662e0c02b81c10a960e540ed81858a5e412c5d88bb50a862eec31b8f9b0ee216bc82e8184805700ac5d281bf175a3f0c59981c1228906fe0e68b8c80571954329818b068a00ac5d6852115b500ae5c1818b00563f0c5998057037e2eec1a282d306ef15145da42d38a723f0c599805703821954329818b0a0e068c29887710b5e06145da822b0b5106fe1a281c10caa129432982d30936124c7ec845f0a8e2fac1c4862f0c4e14242af82970c6206fc5d6402b9f86070416382cd05422e340e68b3317062eb45b880570a6a0ddc5dd839b00562e8439b850f0ca615543188e9317691cde3ba86b51fc500ae7e18b33039a2eb41cd85350caa1294169849b0926062c1a1852d17d62e945e1849b03160d0c2498655094a0b4c2968beb174a3f0c59981cd175a0e6c29a81c10ca619443af8bb70056066c1098c69176218c47cd402b8936062c1a184930caa1294169852d17d62e948938b6700561cda1cdc39b072a2e845d28547179d14c632986510a1e0e6c2aa85310c6231a45db4377971a07345d681c11f862ccc1ce860d06ee3b7e76f8bb486ab0f341aa504b8caa19448254edf8caa3b7a825c21325d13f8e1cd8fe2978741343b8437797062dc45d2837717752cee59d8b3707262f0a59dc38b07322cea822c391174940665d2806317053f0e0e58b8c979f1954329818b068614b4283450d8a1e14345e74fb3a09e10148294fab8a524c9a7b7c58716dd3d2e2c5858912b93bde22585370c2d325e31f8f6e98fb0c3479486e722191dfe06991d88ecf0ba42c48b6e8e6312c47d046ef85de3a5a375c56d268214fc2b446bb85ea131487346b18e461abe37c87990efe396a0ccc0370a2e06621a9c2cb058a0a8203dc45b214d01e61e183f6806719041a980330a7e3bda019c07907120d4c31f86411ba24d040e08033009601340238041199e34bc61c915f07261bbc6d886b51fb21aec89e8d04806707041c4853f00f630e41c98dbb1b621d9c5bd903d18fa1aec6e38cab0052014c03b86b10dd600cc7e1407b83a235e203cc64100f230e49a2864106a601e461c90191b624d0431f8dd1075e1cc43188d510a76406a03cc3530c8214fc7d98c7d00f23eac64b40798c8201ec68280791b6211347a586ae9f6719047d9835280f319041a980791f661aee0398c29207a36ea03cc64106a601cc03d8d0507423e8c81c83cb00aa4d0429f8dbb0ece2dec81e8c7d1b8e32ac014808b00f21ac435d80ad03f23f0e69791591af11cc6211842b06da012c667407b86a6190403d8db107423f6203dc6411aa20d4c320853f00f61ac435786eb0b5e1cc463e8fb3a09636ea398c6411af20d4c320853f0e623eae0e08ef7a08a36ea398d063045636ec6e683ab1f6645646e380331a5d01ee02c8dbb209631f40149045038201ea35bc1cd0905121e108901e86a719046bc864106a636ea241c21123bd0d4e3208da50c7e37449a48c391f561cd435b802f267a4d0429f83530ad207047e18d5086a719046d2863f1ba24d2461c8fab0e623bbc99e9287268218c41d285631b62120c61c80591f561cd435b87311dde1cb42d7844d1a0a354429d934b1a5e121c61c802f06a601e426a8ef723be06b4614800b1f3d3bde1088c2902de3bdc127817e890f0f2c243934d89aa102a9a5c1c3204606140f88fcaa69319049a0853f1af2)) (q (ReplayFast.packedGroup 6 0x124c01a850d885a0d141a18dd5072e37cc0e88d80892700d4216834307160e446ed81d11af910b621683450686124a221c035071200640088087088513962b48df28887031401a83450686110c249cc3d0716311a221c0c5006a10b61cc84e487cb189c76940c58dfe00d601a80c50672230425b877086eb109438d433987ca14c42868555018a22c41f487da818b16040628035098e110a062c34306921bba01ac4bf09ae1dcc2d783e506720d1c1a187610ec61d943b587051da21be43cc842d0d861df476990db1cb6454c07e809b006a173c28a857d0e5a1cd498983f90f6a124c24a87db234615fc04e88430a9a03142e985bf10e60a4c4138375019608cc07581c70b710dd642182eb10b21a441e88e650e3a226417e8886818b145434f876d0d4203141ba84028a9b1ed419c85d10a9a1db23b9c3e50e6e1d8c37c879921b60f348a94737897e135a2d7c4bf09ae0f941a18763085a22aa221c0230032004400f877311650f9628782eb097e008c00c80110686007c1f284430e6e1d8c26b88b30fc60f048b580a72111110e1f288650a1e16bc46043e590ca143c28684bf06920f9472d87a10db61d3c76980fd25fa135c46043e58686369428788650b9e27ec46082eb0a1a0f942218b6f0afa12fc26b87630ed61aac3ed91a310862314456887293f7131c93148c584de13bc00888b7035e09bc1a188c5004600441a18cc517422e7c9018114918b09d469048b7868a0d0c2b18085077122b68ff833506522262432c50f097e12dc3b884d70ec6208e37c87990ebf3b4c2158e5a888712fc246844309ae1d8c37c87991da6396c2158347068612fc246844309ae1d8c3cc91530afa1be486d809b07f21cdc2d7c75f1161110e287834306921dc425b88c10b5e498a1f2c50f097e208c996850f10460f9404d886508860d0c17584bf09ae1d8c3cc9153213215f41fa88ab8e6e22c2221c4bf068622dc22183f490cb143c3af882287cb0f942878823097e4cb21f2c50f10460bac25f834307ca1f9c26b87630df21e647698e5b213203f42e784410fb51d7e1758f6e87cb026c28788230b56029c05283e48b5712fc221c57d1db2454a1f2c3e50a1e208c25f86570a0a13f427b84ef0a020d0c221875f098e180434688ab1096135c3b183d123ba21942d580cb195922ae25f84d705d612fc3b187650df21e643be8ed321323aa407e884310e60a4c73e88268ebf143c4118443097e195c1a1875f0999110e1a3834307f222dc22180fd21ba3b4c45886dd0f46396c2e7926288870d0c1a48479087a22c21f2c50f10460bac25f834706860f9426b87630df21e6422190db22a6026c2be83f9115642643ed916b11610f962878823097e195c277850106860f9445584c70c0223146f7842b09ae3b1476948ab8fce00441a1801f016a22dc0538c8287cb0d0c2878823097e195c1f2875f8e6e4b521f2c479091a007c266875f0fb60f94899814f1f3e30a2287c8ab09c2137428748ab8686378c5e38bc509b5208e46784bf0cae13bc28083430fc61dc408c84b71d52180c46087a108821b6c7a44555880a15523bac0850acd155626185548ee70fa43f147718fc6046443d44db89b6137c737475f917a11cc46247378df21e648df8ed28b53134c85c450d8b5222b425f84d70a1a1d8a377c5af0875189e74c9152885b1be43cc8ed3085a396a2c0c343069213042c085afa1c210f22d4c343069216a445484c30aaa13842d788ab0876438476d45af89861554298850e8b530fa43e9458186860d2499d444386860d2437c87991da6396c07e85cf088515561a38343224a0fcc2be8533813648ea298c4270852486a287c34317a22f4c26c8e6e8a1b1e6437c83431cb63b4c2e780fd0856110445544e5868a0d0c1c98dd4890f0ec42b6407781ca01da241c5fd23050fee17485890962196a1e8c24f0ddd00d62888034873f10f4862843e86ab0ebc28f875c807700ec1ab41bf8a8e1cfa015cba907f600ac31883d1177d061608c88f6805f1874230402b805e2f3c0df802b030a2eb4298853f07562e945dd9019209e108c34d402b805600bc5e7852f009a06fc1d68e4b010e413c5d280670846406c5b84185805600bc7388355037e2ccc0c28ba5073e2e0c82781c70bee283a0c2cb3300b200bc5e781bf1706071c0c28b8c87f713845df43d18ca21a0a1aac02f179e0d547d9904f07561944241864b0d062efa1aac02b005e39c415f82cd20850cee1758f1680a3053c07d402f9dbe2e940178ba8806b00d41aa402f805601441fd8533005e415c1e8863117423ab45b3402f974200bc2138bb6805f0fec28684a1092610ec028802f06e206fc01582bf0ca20b34504882314320ee401f8487029a0a3c0d789fb0a4e2edc299833d0ebe18e42e987730ee23ab43b68ec706762daa243c371093612842318a15089a2dc21fdc02f17590146017805117590f4629583d080a3014459981c717050146015805120ae2e845b3802b037e00bc02890570a560f441fd87590e5a3cdc243863d177d121e1b88bbb20323e921fdc63117922da4214814f16e6113480d84e51d6501460178bad176e01441fd84a106e2126c08b84630ca60b1c16682a10c5e120e2a18bb487f7053c5b84051805e128431c84930876192c02840018896000434d405189360dc425084611776) (ReplayFast.packedGroup 6 0xc4481f401f861a33aa000c17902fa12ac259800080330c4c1278ea48003135c3b08e471c7a00043028019003e037478f8505250646443fb40a98afa4c7a01ac67d22dd004619a81dc800305f425584b3000234fc054817d09560d1c1a180110f861f9c3df80350fd6154426b87630eca1be43be91730b761f5c2be8eba802305f425584d70ec61be43b0817922260e3a000c17d095605e405b867d00220bc40008313066e12cc26b87630df2031c88987f2818f05f425584b309ae1d84723867d068a0c3c99b81690c1a045c23382b2802312cc8c787ba800305f425580b7096619f40bc801109de02a40d6800109ee095406380bb0ad20ec45cb40c7902e1efc3f7881b018e1dba05dc8631a3502de0be80bb095502a6054817d095605e427e84b3016e1eec18587c689fb12cc675442d85e2297205dc4b3006a445c3d840b789ae1d843b18e3d0df2446c8c88830815300040be84ab016e02a425984ab09ae02ec205438fa21e1fca05dc7650efa152c69f834706863adc75d40a9800234fc0be84ab09fa13bc1a3859f0152102c339838f0ec602ec423847910850e3e0be87e3095502ee37c879922a61ec2054c8b7015102de1288d3f085a14c43e98c9d107502a621686fe80031ed400084f709de02dc2b480bb0c4e02dc05481d11b1502a61a180bb0c4e37741a28df50002313c1c780a88c4f13f427785a0816f13f427785a1017600041a283431bea3774704838d015322a441d8011003e02dc05487d281770004216883b0b1622a2000c343068a0ecc27e84ef0b420e241a28343076a419c69287750c6202ec31388771bea377432186410a3238440008dc481771dd41a18345076a419c69284fd09de168433e80ba8d3f07e46c540bb80220d0c00f8e1301761a7c41f8c9090ef13f427785a110ed21ee0538c6e90ef189c709487398aa070c6ae4865861a032c850484391921624421483f83f220fa431cd3d038a35c242cc2ed2029213e1848cea909732fc86b48479096162446b46278c4e213c2c588b8905703249304827868e0d0c8b58161112a026c75d4813a2a21d8a406c0fd01360572403c2f521c9200e88b9172900300ac16882bf049e08823f1c4b309ad1dd61a283430ee91f6e12784928f6b13f42778347068634fc1f983f50996167a3bac3b509ee13bc1a283430eea0eca159c2b30966135c3b187650df21df43da88bd214621dc2f8916f2532193a3dac46d0ec61be43b08e47100e1f6c88d92171086093c42c47b18fd6446c4274773a2121d8a3b8c2f71d911bbe06592608a6302148a145018632469a255c6ef09fa13dc27783470a020d0c29888a105ba00d446987e306521c8c37c815f02b645ac255809b014a22d41fc859b108d16be71e85e08a6314c4431830d02f2203494587e28a6314c427b84ef0ee220ac19a85af119e159c86847718ee221ec17185af0f6246a43b947b1919e0944189887b11161bf43b9c17910191dc613787708ed70bb486a473585ea0a3a38ec68b01dd16be33e85ae8ddf1bbc46785af0566230408287708ddf03f431884ef0a020d0c3f187710232041446084410c060d0c1a484c908791a7e6f183cd192116fe8588ed10da514163dd8f290f8d129608b8e26888717dc8d543398dba45e206fc1cf035d008e25284e1004610b425285bf0672131427e84ef01be0af45c58ec90afa16840d587bf04a6438c3e840df894a110c19c4023894a037c01183b106721294011840509c2006428284431d561c2a221c6510885141632880111eae110a26dc24f1d710ce62168339094b13f427b85a717c6136a19cc4fd09ee169c27784e106721674282815517ee110a19cc4dd09b213f427b85a70672110c0aa8baf0a0a055425245058b7e10140718800867313f427b85a709c22fda06fc343068a008c1d984dd09c20ee4202842d09fa13bc00f82ff01be19442218155057a45545c58ec90b4245a445d81f1010a1efc3f78b4f02aa0d0c053869f16b22ecc5ab40df86860d1401183b3080a0ee400f82ff006a22e43f580a709c22d4c5aa8442804710b4011817d1121008e21686ef0046037c22186510671037e0aa8f84804710b4377802309c22d8401184e116c6110a011c4dd0a0a008c00c8011003e037c75580dd230a194437f46ef885a1bba19cc339115d1bfe01a88ae8ddf13f427b85e10b4e1ec435584db0ca248fc45744db97c2136c70b46a18c12193a34fc0c91005189e2c38589107d129600f801901ba0d1c1a484a50c4e200c0648b5c8c4f161c40985d187820c3c06490a08b7f10143e94581899e118a286c0cb1941139601a88a689270c4c7a0442d89ca124c2c08343071210b42df8d7c89cb0e2427b84ef068a0e2c1cb84930a1a1392249c4930dfd16fe27b84ef1f4d16be01a88d28b030d141a18dd50722376a287c4cf09c510b61c4850f085915561c9839d0732375a2a6c38b072230fa159c5ef06860d241594535899619aa287c50f081914c607787e28a1f0d0c1a28b3b085a143c1c58393166a110a28ac3971891143e2168343068a2cec2878b390885143e2168343068a2cec5e08443868e0d2422140c5860e349a01ac035018a124e2878345068614542498bd509c20e2c5ed45158a1e0d141a1853509c20e2c5ee4493868a0d1c1a1834909b64d0c221c4dd09b212a2062c0c50886))) (q (q (ReplayFast.packedGroup 6 0xb740c7818b051603f433c815e96672334955888c9087063c0c5860d0c2a223415382a3022e0adc0b4828b0dc21a8e07e86a2901f210c16e817b101e44e4887872090870c0c599884311992cce18182dd031612fc5978e5f1076173c2eb80fd052221d2597c30310852c9e258927e8ff70c0417e87fa9197232c43a88cd0962175c93f4b1d9da620ce07e932685b70b6416d8832960b02940ad4a1589f213c40c58a1503ad2b6e7c78328942b38dc6bc86430c824754199818b02a2053c14882a711aa21bc4348881106a22241708a0f86060d124bbc275198523566bb92b719d90cce8fa83329157203c2eb87f886672e34199488b831e062c14581131f5921260c7818b22160a32199c18d031e0ccc178888a866723544bb884d097e0bb4419818b066622ac424886f108a234c96a48ab85da13c428186311156180c1998dd092ef2354199897723a631cc0c581f91a3d23560c6818f1115230e46188d510fe176446348c3918621c42ea887c93f7346c61081c31a79230e2eb85dd118525de5c58e8509fe13c42cf83331b2925c60c6818f05de222a3f2c7e50fd2175c3e448cf8b360bdc9294315862a0bc4742478f9c661e3a3f8c017003a037463c87f1019232ea460c58510fd21be0be88c110de233c45287e902f6204418092491d1524ee33192e691af05ec3dc48cf91824b4446748d38f321be4172930a919f1f3c0bd88c981c61ff2462c2e5247e1c8c37c87992615230643787c910fe05f40bd886b249a1fe245ec18f247922de20284e290df21bc0bd88b705c605f471c87fc916f21bc2c288b69177003c00e80b315fe499245bc17d02f619ec3e7800f002e007406e80c9116e2bfc05a8893014e319a45bc7cf001e00740598837014a319a437c67b116e21c40be817b10d61fe43e4830124ce1f248c0925710dd22de33d800f031e297c45b82b705ae0bdc07e883302f6052c3fc87c90de20a84052887510d23a240ad48b98bde394a437c83315fe21ba45bc67b098a39842f784410c9e10fc5c29330916b0fa443748b1977e3a12457c8110636219a456c68b1d9122ae41985d7109922a63208566914f30c419448a1856e0a8244dc081113306740e948138bfa40aa282c9690c2224f21e8cf4b120e161c4884281881610341d583f882db2e2c0b6427d893a128c230416d82da026c13e84b319d6135c156881284fb05b413e831305da0cdc14083d1043a496a1e8c313050205b41ca8e6303ca38ec83780451cfe3d641204281872a39940be811912d624f495e83d10f5105b61ca831303ca0bb48ed8e85205a087c29382810a0a05b244ac59b0d0514162938313003215cc29e87c6850301dc00c416d86260e5473182ed03ca087c13f902d0a0a192c140814f08ce05b2282d147003105b618982ed03ca087c0d283951cc63994120817d1d0a48743e880bf04ba141444a889912d224f40b68964913312cc44c8473127e048478548999276135c1838f7e912b23bc475847311d9141618981e5048202fc140807302fa141408c40eb81d6224688a84d68a0b03ac36187650fc5124e08c895285030e5418982ed1d0a079410f81a5243a399412087d11cc609fc81683370032451c282902d06260bb419b80190ae643cc0f2821f0a4e39cc2ce867f1c86124a13ec1e5072a0bb4189827d240a222a13ec3950626079417682811c7609f4445cb8b05a90a0618981e5050216646a048878a9a30ea249c97712e225ec257884e85030c4c1ca8b8b1cc60a040f282ed0086090c19b85730f8e150c29e84931eb214162cd864b0a09091e12392f50fa1220e0098009016921de2218efb24f121b608993268b7f16fc8b5486386e6100a429c51d1d9d211e3569282827f107409f8464908743047198328907f0b7c866483b85ba49ca41cc6f90f323472418c0fd2319209e0cd81e50afa38ea378c4c5099e138c73085ef264e427485b804b16f5086e37c87991da639ac32c405785ea19aa016c02d0386015c3788fdc8417082c10d82d4903703bc3ef4817810601fc01247f78522407c98945078a863b242b9850680771464214803a8b8701b41c040778ae615141f540538b8610d4304402980a600a403b47f38f2e1e8472386db02d6041e769810721b51fbe1668651057e00ac145860882cf03241e081668fd7133c7f847e78aea024c1e44001800245b23ebc00124191f4e00091ea8bcb00042f2413d800204f2098c00102611f4600091f68f8f00048f447c38002403a167c001059d1efe00091968f77000476e47b5800244823d8c0011ea117e600085f88a0f000477843eb8002141a012c0010049048e77584f30791015602a80f102460faa3bac68301dd1bfe0348f8681bf00fc06f462780820da2302c2510d110fae01683ea8b5f18f42d28f6d087914c61268086872b2e345df8651072a2ea2282c17d0d0513f63219254872b13841ca44f780b20e4c7ff44ef8ca64942272c001044a08840478ee489570b2415d828a871f4d042b442af8b820aba1a4d1911c7e3ca2000c3490e420ca400043498b5e00021a3c2dd068b12cc791402384c241d2000c0010fa20d141a483470ca2008c25584b309ae05fc3b0876302aa38f437c911b107216a444d908f2322220c4298e6510da0b8c0548826868f000427243438d162bfa159c67d15fd031e259918e816f) (ReplayFast.packedGroup 6 0x19ba410c1a50fa52066078805b0d1d201632f8f968ffb099c88346cb81e21b2a3fcc6490feb00cc32747f3880a4a7a3f7c3991f811f9e2c3923a8d3f1a7c63747e58ca61fba105c02b041515361c9854c8a1f130428747d9899222e209fc4d3027d1ede17787128f670c44784474789824272241c2f50905121e0e884868e4b147464b419984ea0662167c2c3059d0f7e1ef87e681bf148406f47178b26470a363c65124d108c618282308d8b0b8c50b429985960a622b8c2c124dd1296109925c85a3146c53941a78a36069a167c2d1059d09a613485cc87a7194456a432585ba24ea190c97106650b6e16e929084ab12943f98850841f032c06487f480430f4c328800f002e008417b820f1d0a05545c98971066a094c1278aff1982206441087ed014e493a107c20f065a0cbc45d8570841f0bec01082f7031a062c107831b04aa089c2be859b0f6e464c550885484ab083c18d82fb0642008417b83d301360c9493284cb0b36233c16d8f1d04b2475c039808501da1b0c3928a6504a90c961e9868b11750c861e9811910f2227416c83210e4238f41924021801e00740598020864b464442f42db8cda19bc321868a80430084362830300420c941e9811905b638e21a3c303068d1b161e986c4864b0d1c19246c5913a0c9688c883685af12e4082883a84ab225c23b888e8043194417883150ae20cb43a383351d0a330401082510fda20ac40a40218ae20cb419a865105e23a146608021099619ac278800f04aa0b5c0a881d1010a0c943188e9506da2e045b28bab1fee2e7a192c6c5093a128c27885030c0e3b6c7a28be885af0c5438b870a8043194427f84f10d8e008419a82f1065a3a1424a85a122090086010820f87a605fa010c0210ca20554107831b1d0a0b5c1928a0f11250c962579291106e446c37c87632311083e3d9820f05ce0c923d9c83d112621542598e30864b083c19286ef10a10c962579290841f083c41b40218d8e0f4c00780170042007442288b30e8e22740bf8325031e0bf48ba88888e8f0f4c19a881a8e670b8c8b546c7966e31b2362c18f03161cca358c18f200d0f4e0be927d0d6222ec3628c910d6249f40be86c511760f4c63946c5814a029c41b8aff11250f4e93e817d0d62182426284ff09f213c43d986c50aca101444983c1014e12f43ec8ec90afa16841e9824d0e8e21443638d148fb312f405382d705ee45ac41b86d90b1641fa362d27d0c1205f445186b1117613143ec8ec905ee20dc0528c950b16224c20286c5111d1f663d9927d0c1205f445186b111761f9457f87d88fe70c2c3fe47e589fe13e427880170b4220dc20283e1014a223c775854f190e0e2c64047d98afa13fc27885a1049a1ede8c988508f6749f4304817d11461ac445d84f909e2159c40f825b0aa22bfc44980a719251b162a78c928d6319fc0bd927d1191182635d886e8ae306340c582f1043e0cca18ac1550ca20c52252c8510f9e4a2c3fe434581a632d20f1c4b1107d06e671a90d6836f1fec46841b5813a21aa0c0c2ef066a0cb45c48b871d09046e0c7818b05e60a2a04ec09d08461fec43c887f036e06e43f187610ec6391c37c87991c522c9c07e85cf03c621d43d98181036a1fe4180816b1c4e016c08d810683ef113c8c341e3917a105472986210ff21234252846483730b7443482fd068906de3fd887910fe027421182dd10fa06dc0dc886905fa0ca43918fe10f3203f423988cb082a13c4281860310fe3f5c45a87e4837306d43fd8879013a108c43f887d036e22ac18084b30f660b740c08e4925ca3f8445380f100b64ab20dbc7b305ba060490d8b270f2e1e8c72386ab08e64c1c43a8869036e1fe4180816b1c4e016c07887f2836f063c18c81450541027627885030c120b74419809d118e21fc85186f90e4606e204ec09d10e20b740db87f9036a21a417e8fe1036e1fe40da886905fa12cc21586c4836f0b7418086b1064d0276010800f022a02720dac18f22e9027625b81b5104a0b740c781e3013a44e4983880522ea221204ec4b70f6e0b740c0818f03161c8439186f90f3238a486d8b2722a6040c07f85db0ba609cc0fb91750fb2221488d809d05fa2104367893b0ae209340db8856836b078c0da8e751c5106d625b87b705ba06040c7818b020603fc4248d2b04e60ca439087230df21e6486d915303ee45d43ec88852236027417e86cf0ae206d20fbce470f6e060440283011c9205ac367805f045a022c0fb9316909309d48f68b2683c7062c68b8f391a9d06d60d981b503c520ce3fd88d110f212dc45f483185ba0bf498388311cbd20462e78832901f440c27147fb90921714407817b10220c0c3fd481185ba204472687e88ff712fc27885030c060b7419386c50e46230c37c8b1c8b8b203c424888b056e48d40bd87fb0316171425f82dd064e20c436245c59092222c17985c4909305ec407886f2562062c93c87fb10920bcc59988c7109a1fa425c8e2e8f8b1ee463e87c4966f0294053883c9093063c0c5828b109203f446384b910752cd6179884890870c0486545c5909a05ec40885c50fd120c62e7872310620a42407c80f108621bc599c18b119b4b2c2e7922f0521210e0c5886f24f20b740c788cd118e0c0c25c817b1022210c5998b35056e0bcc150884d022e05a437086f922261fa259ac30310de)) (q (ReplayFast.packedGroup 6 0x4a8c95d45c5849a45ea297c559033638ec0d3909f03d2179c010450787c243fa281c2a709ff18343384493889e112c67d42ab89262ada024ce710bee413a01dc04909fe190c15585570a7e14f427486310a0633346a78dcf00c63e9439c8ec70b8a34ac01d85071b4201041b684230a5d1716031869b084610a48278da08a07012429e8ccb0a0610ac2e245c79cfe1a222e2c6310a7a14fc27f852f80c61a6c6e545038a7a3532024c53d1a9a14fc29e8dcb09fe018c321853d0a5e18c47d2844b0e7a1d5c02486170b7a3722024c4ff0c6214f429f85590aae0aac32181510a060124031829b0296044c34d8d01209e109c67c450380c617147d2873d0eae141c69585bd1dee052c28145c5986e070c6964507838630d2281ce69038630dc14d8c04809301248e044ff8a8214f46d544fd83ca092a278c2c11d0d0aae2ac855709fa2834155834714050aae27f85590aae13f4506853f0a7a140c74a8a09095a135c3b08e471c7a46444fa817912ea4cdc75389c5022e0a6c05f82ab09e1140e2598a110ece135c4f58761003238f48c889f489ff15642ab84ff140613f4506853d09e613a4281867d0966141c00f89f48a0f284400c89eb0b3e16246b245038a7a35a227fc5590aae14fc29e8541060619dc6ab8d670f5e112c3738a0b08ce045c713813512e913f62ac855709fa1a0433d8a032482284227ec53d1b9913c62ab853d09e20064535854b061a13e6747867689e3155c51a893502fa4464568427599f6112c681419784ea065a272c5bd0c6a3f1a0cbc5df032d0fae29f86410ac90dde29185750041003e007881680ef003c03b4333801e141a193c00f09c906fe00781be8643003c1bb4315801e1f5a0f1c00f0b8d075e00785e4827b003c09e4131801e04c20dbc00f0fa1063e00786c68317003c3df414d801e453206dc00f0f75027600787b480c3003c39f4025801e17e2010c00f07d500760078024802f017c7d4400f862a027406d818b0176070400780170a060c84010801d09fa20cc68d8d3d1aea1bb480b808703ae35ac1c480630a76109c8b2872d1e6e01847d28ced1aee0534320844111850076190802103c606dc18f809d001e063c0c5801d05e617140598c6d02fe02948ba884d106220d2190c727036d078e18a809d01b6062c05d81e3064e190c19980210f920c8468d8d7502a225da199c315036e0c9c27f831f0d110c9e0c5809d01b602ec27c81c109e2159a190c0db013a20ca0f1c09d01b6062c05d8315038213e4278818f20c20a320dbc09d001e00740f181b70f9e1ac4177809b016a494c467857d24761fa20dbc315013a06dc1978b8d064106de0f18021114a2cd418a8021036d078e04e800f003a0ccc41b80b3193a1f3a0ebc09d1ad906362258d86823710ac01b86ca81b70c54193809d01b628540c682f702361a220c6c3270236027406d8a15031a063c5c581d707a61a220ebc09d01b6285492982fb0afa0c9c08d80db013a13e4278818b03aa074c0a781d70c820a9c46a88890f9600840f14327813a0e546bc832f06410c5604e8d7885fb0b6494841e39102078c446411b81b6027427c84f10316075c04e80db142a062c4378c2d0235036e18a881f0f12198c416818f01b60c9c17e91751039036e18a881f0f121fec41480db10290c560c5809d06660bbc0c682210afa198c18a882d0a661ac2331c6630f1300843de46638fda198c40f8301105a1fec79288288cc720b404e818d03160ccc35882ef013608842be923a864f0b7c04e818b064e198c39146b1813a06340c58fd10665072668c81c91abe070c62b41c98392071460e460985ea181a27fc6090ff506de342886f0d1106d66e18d51038a34ba0c0cbfd03f2317a06dd1190f79027606d87890302135404e87e9107a2e4c45281b50d1208ac27c84f10a06063c63c88c101c60bcc4578bf70f8506d688c884c813b060406d809d036a06dc3e787b9049e443c3e0879707f506de0da809d119206d43c480db09fe13c419a824f0b3e371c2c487f0836b060404e81b702f2036c18d81550f12060425884d50d12135c3b188b104b61e240c084d50d12062c17988d3036906de06d824d04a21d9c41b409d830213543c4831f0d12062c0db88cd013906de0c588c483031e2435883350d121ac419a8789030206dc4524181866a1e240c083350f121a1459a886e8d631e2440d817d01b61ac45df883f10821f1c18d87c48f8f062c5be84ff09f213c428187c70ff621bc30181b5114a228c2eb8d3a8f8b1e240be87fb0f8920fe06d824d0f1205f441f4841903635440e2817d0f12036c358824d09f213c43fd88a51b862cd44378566907f1fec40f47c591921f3a358c78902fa06063fd88370f9e468c45240db907a1e240c0868910360d1c06d433186063c9212ac74f0e6d036e06d8851041f0c340d9c4b119d506063c487fb02f6095206dc0db10821e244528867111a094c0c081b31059036e41e86b102f613fc27c850309e2036c3c4818f0ff6095419a832d06620a8c41f860d041e1f12420c257107b0cd45de883c907f2d845b18e84907b0cd4196833111611f7e84a93188f131e2419680210fbd1e26010878906621f7e3e7872786521c84393874f0fbe443c46b47df8fc61f7a3c4c6511d0a2ef419a8789174d20ee18d83d29067062c4fd48258996) (ReplayFast.packedGroup 6 0x155c32188b590be19ba459c8df11d212dc478485b90b602bc00e48b1a09e433c11348af9e52245a455cc8f18a6039465b48a783b20962135c26b220d049e09389da914b067c01045dd914a2acc58185dd15e922967bc8ab50baa2ab2451c93f08f224e244fc6890c9122762479030912f25b42ee892e912723a423c88ee911f16642c9802090b7216c00e4849a17a2122446c1e5049a087a445c5f11cfd22262d68e16910b18f4147487f80564a8243cc303061a4be243ac5570aba0082376c31b0dd921c620d8464908b445407641fb83f6211478e486fa25a1c5a42dc7b11d4121162cb85910e7d20de20d85cc906704ec81940c38272030a414c6b1133919fe13383d2847b0b0488342318c2208c20b6c415098e1b8a093c5dd0baa26ba061c12f00390306036801c8047135400381b315fe1094011824f2399008e01184d5000e06cc57f840b1089008e0bc8424800f06cc212880b0cfe19f4003802314b6029452d8119157a0304591833502f221bc4ef91a9143615440c98d711a36477c63640c18c562b648da83351aed008e0038425101605e4259911909ae20cc4c640078366109433e867f10160cbc19a800703ca05b40bc8023157a277c59182e3221e1bf43698ad90e6609e420f8b12804705b40f2867d05e2008c060859b1cfe107c138917b047a3cc463b8326818312cc26b8761221e26ac34d89ce804712cc26b87611c7a443c43a4007884a0cd419781b30cfa19fc405817910de008c2598829106e0a5c26b84b30ec21d8c72386f9138a485c06180c110b6298c75392fb01e2049c0818006905321bc43888288047008c73f859b10de2ddc8378879096621c426b90750ec121c67608e471c7a485c54d908d14e1008e43784b310e2135c43f87610ec6391c71e86f9242e1ccc54d8a63211a008c5384881895642ec148487f803e2a3243ec19b1ce6088c32f91f890f320dc25689d6905318ac4148d76908b202c42280e1197121d696d89e090e3273c257883690df2a6494a89de90d739848f0858f0315109693e842490d3062c32447f1880a0d641da4425884a1fc4405486785ee297a212c80b084a2be408c8585157910961a381b3101612cc88c84d7148a1d8c17b86f9084a2ba457f859b1cfe1a2c78e85f115e2428c5574425901606cc25984d70ec21d8c37c87430966029c399817322463cb41e08aaf0afa1c6c5bb842515e1219609380079f02001a42fc5970b22008241ad221159106ce41a817d03662bf40d9880b10be2dd44f1485f82f620d242bc2e302c120d60d98b25106a031c4f1483582f206cc592834715f906ce0d9817d1069215632486eb0c9d21464418f52909b3a74309484386ca110241ac1b3101649043f8c17b01c6270a0d9d241036509563f881da836706cc41a8254907f3a5c41f4835901620d4986817907de277a41ac84302f212c48c78834908712c43a6c2ef049e3a5c96a42558e9a0952408c84309ad095657c82550ece291212acaf915f6204455782551ced204657d8f4f09620bcc08984d70ec21d8c71e8799211a396c4088ac88dbf135c36f92d68ff3396c04d80fd15751d3657c84b10d12135c3b187991cb6173c3fc420f908646220d9c74d02f2202c107830f03664a5454c48499ce20fe2422c0c9229d1d3657c84b10e99210e3b186f9251d1ab63569216841f083c4ef48418ca63c4240cc2f31cb90cf619e8818820f0cf40834007867a001a347c33d0d1d1db619e876c8d270cf434945378ce214dc1fe474d803e29fa229c4530e9a464241fc7630e6d20f61728f6e841f278c107899e906f007c4cf41f383e634ba41ac767131920ce88787609053278430889b4902f0f0479480d31cb110860068420901720a44b28817101520c657f8f431cfd20a6259882905b62522414c81702f223aa066c05b019a1cc637c879910510c2e18580d30e6120b625f884284ab09543d04817902e0d2448e4829867a0bac25f8ed302c243e40788031206d207e176881d84c242d4363481b84c22e7240bc81712560b8c40d4817902e242c173881b818e25940be8e3912911dce3b99188902f205493e8948902b093c0b6480b82f623aa36dc33d0bae016c73b921b0f4203c408186db024e436c7bb86cc8d8f1b843d491871d4e183408b80b6868314a41b3433f8be21b1a19ec33d09660d0419f912b25a91f862fb876a8e7f187430c8020867b1cfc19e927d113d0cf639f87e10e7e05e419e880a9023173c86a47ff8aea3b222d8c25f0b611fee2cb866e8fe3020411e807d00391fb634480ee8fd30a6c7c147d7878600823e8c7990df23b4c4088e5a8f9f133c7ca47cb81b600741b2843c8bfb17f473f47c9808e1ca23e3c67b15fd1f161bf838109d200241b547c186d61d1a3dfc54705291ef61b48367001240ba39fd27d0e7d1eee1b091288f730d6490792df01fa197c855815a8f6b1be48de461784c248f2299c3590c2e173c8f393350afa14cc795473f82fa1cfc0bd87fe8f134b4c88e433d861e0cf419f80c91dc6472239fc33d067e429486b473985be44e239ac4c3116d1cb626990b68e4f0bb47a346ff8a8e1bfa016c29b00591bb60db81768d9704644b546c784c21cd2358c01f0912219234dd1890d033b14399466385d62dba30bc4c72436396c07e87a1253a3e2a2fcc58f00411796262866e8bbf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13542e345cd87523f9a2e3c40b0b6b16b46c645a980aa16b42ce88bb10320bbc2d4871702f2185c879854b0c86190443a924b0836173410684b30592216c05882250afa135c2da87648b5301542d6859d0cfa1354259840b193e026c0bc8f650d5e16a407e92070b8d2306246849907f122ee40c805504a622462b191c690e740ec233481989aa10342ce8d6e8c2f12cc8c786168e931d2464f479ba0d61aba00cc26d1d3a00623afc05504a613542d6840d1b191d2604d80b1015e030c0a986ff81fa12cc357d28d09ad1aa60cd91f91ce51a863cd86a08d1b14ac39f4617803e25ba2cec33500a9149e1128527043d15ce420888e828f051c22244a183ca3d4c10f82250a4e16742b98ff2824b128409282d48b8f032478544af896212bc54845a9934a1f9c2d444698836049491b8020879f1cfc2c1923682e7253449989470b62249209fc39d072e30f202ac0550e9213540bf83cf027e01541a8841509aa134c20586a9026a1a3423286ff216d015626a817f00aa12cc0b9813f03ca1acc47580a911a901561a3817308d20f3c09f844709aa102c0bf81650d6623ac09a81a5021e34446928cdb1ee60e240418c5510e601520b9c34710320f3c0b98aff068e11a425984d70ec61d9437c87990efa171c23c875f1605171e57b8af51cb618e42dc4469868e04fc23484b3231e213c4718617126511a62e3813f09aa12cc0bf889108d1191617586ae8b8f135409f86450b5a1c5c0bf85c7117519161a384b302e6007c48b402f8be2201c460848f091a1874017864506f20df47794173868e05ca475c4d3026a1bb21e7c4d50d1604fc34485f10ca20f3c78a84d30636487409a92190dd9235e070885a8d5f1abc3d441738966135c3b087630df21d0c00f8a7d02e629ea409c4c9102522f606480cb13310f3e1a383cf1033245c3ffc4b3003d0f3e26a868b027e1354359817f026a134c5c982f30d2e1aa4344888b0be222f41e7840b0c3a190442f87ff017a49d440c48bd868e04fc26a817f0d5222f246ac2f31cd9234e24791b08283051c0a0885a9197044c97f48c98a7e49c2463c3c71f7d230e0f480209183217c8b745c78b8e1cfc2fa93410c9d22ee518841b026a119c44586890c9219342fa8541004222e62d68716916f151c29f83ba913f020c0a9481995260bcc952848f08c60dec7b087b110fe20623ffc63d05824a8c442905326450f3e44e83ce80df1054230806f1f291d2626a817f027e131c20a815509a621bc20a8113026a28c476d8fd7037e1cb2346c31b08163d8c90e84d3082a108c0f8868d026a02f437685ab034a0d8404183891a4a378c43990228dff22e4362d135010a420a354c4150226110c09a8a310e5a1bfc0a945a9803e266a273c54108cd11a618d86b3026a02f40db80bf021e139c0a943ff83361aa21e7c8b70c950d0e2658314827f04fc1a184b3068e24941ba894709ae1d8c37c87430f324bec07e92ff128a0f041ff894d1cee253c17b84c922520d2c1e7857d11923b221ffc945124a03f44a382e30fb23dbc4a74375a22e428a1a1c13f24fa0dd41a183ff0966135c3b186f90e664bec07e92ff108e26fa1ffc13f068610541ba927d02aa134c25982e309ae1d843b18e3d0df21e6439992fb02c203f497f85a914620dc42a383ff118e39dc5778651099212a421f83bf0bd21d2405f88ba87ff28c4306912f21da2b121a1c37524fa0d0c25984d70ec61be485188c086870dd493e84d507fe12cc26b87630df21e6485188c315ea39dc1a18af687ff49f41ba84d509660b8c26b87630df21e6497d90a31186058407e809b08d22bdc32c85cf109e2b1c310889e86eb49f409f84b309ae1d843b18e471c7a3b4437c83751566232c3ff8ab50ca21324362841502aa134c25483bf211a2a948368145017e0ffc39648cba4fa2ab493e837508f22aca464c4d50d151ffe464928f15550dd693e84b309ae1d8472383750d8b4a0c4d34375a4fa12cc26b87611da238f436292bd154905ce25980a7078205cc1ba8f2c831f1ffc0c743ff86e20ffa464d2df21c24bfa39dc4b305f91b1683681450e7602fc1b8840288d304d43ec859b09962bfc73f87fb0c7a28c4233815308d2491a09fc4d5027e12cc1a3892509ae1d8c46486f92146251c97d80fd0f320b8c465894f0d8a196441c85cf098e11042038efb1a4923463588994919f1ac44d148cd9382428c4d348cb882a132417b85ef0fb23c7473f907a827f135409f817e9183211c4e048bf8162216a09fc4d5081a04fc45f84150b5602f4345831b111122fe09f83471ee516ae09a84d314621efc23141fb8a42159209fc4d5081a04fc20a81fb026a28c4396861d052a4914444413f89aa10341a385ab027e22f625988bd08ee007c53e48bd8d6229e22d5c4b3117e135c3b184770df21e644608af70b5622f241dc1e5107504fe09a84d302aa079418d80bd07a604fc465927b18d6118a09fd2b1052a13d430e813f04d9232e0b784669193253423e8942918f029c57648c5808a3d62461c73325f6041457348979262225a460cae7041e2bda45ecaad15ee436c36288bc917f2b7455484b715c922f6692809b20511e56020879483f704d434482f703f5225e44b89608eb704bc09c80c30f621d6a45dd06d0c51171e31e85c68ff70bdc2f687fa917309646c848b785ee) (ReplayFast.packedGroup 6 0x3ce26a80f2875700442ae40438086119a1d2c0cb0192268a197c30b0acd0c5604c8821044d0b460f28e9304da119425182d48023135402a806b00220b443ed8179112a136c04d8f530dfe416a168c05500220c4c12781e500d60bbc26a8b8b062a04ec420804705a2067c42f8682862b015400882d1049e2e2c40a81790626079403584d50d060f4c789801885a300443ed8054843b41dc136419f849e079417785cc828317644ee40118282067c008806b00aa135410e817901c20cd4205831502a2053c03f808305a10c56205817901c20cd434190f3099639fc2cd83a50756400c9258fcf08ce0fe409788be86170de429f846685a3216c35991070592107c341421d80220154104c1790c2d07ee1dd83b50a3e3cea0f4c41b07b5067e2c181418b3a16d207dc4b301f6153c4fa89750616284207dc9f90d5a25f2008c055252e0042023c625054d010e20d862880230044042875e8023004402a825300d6135402180470d0639fc2cd8a3b02820a9c31288b90049011e008804300aa01ac26a8415065e094c1778047193e2e2c20692df06b24bf48b392370d0600941bc855b0771011e12980b1015e030c0a980db00e20dec3ad40438022015403584d501f60cbc12980470d06102c264825305de327c09d80431eae16b40ae8153021602d43d880931082067c45b83790ab615220cfc4c910be19bc2bd8024808f04ec3ad84670c4a07ea021c415008e010c21e40fb8022015403584d501f6184c197825305de102c64f8f570d06194426485ad033e3ef40e9801b03ce066c10e82d520b219ba0cfc4c9082a10fc21e865f033e0eec2ad802524e207a47e7857a833f3ed40ed40fb80aa094c03584d5081e082464f4011833e03ec008813b01020b42008c0fb033e0154129806b09aa16bc34185ad0b3628ec38b8141054e188c31280210ac2004207dc0fb010a16ba0cec4d70ec61be486d88570d62299a07dc19f01f60154129806b0b5e06740a980fd0d4239fc265859b0b5a1c5c34c91950ab60c5234cc69908ce0e940ed46a180aa05e403584b309ae1d843b18e470df212cc0af8ed3055a47247f4461384a622620cec253027204bc0e9819d10b516be07d858389aa1032234c623004109a620d8268833f4d3407d4011833e004213ec19b110108261ca832f04a607ec27a875b08d214fc13e889b03a63ebc34180b504120f4c00d826c88d30cbc12982ef1d7e00448ca8f57016a082400d861285a301f438941a7a1060a9a0aec37b00e103ee07d808500aa094c64f809b02f212cc26b87610ec6391c37c816102ba0ab417180fd02a6045c7d7816911a103ee02a825300d6135407d874905a200f403e814f02a2216c359910704ce069c23386830d3239fa168c2ef034e020403e814f02a2216c20e910708c60b24246849911620fca0d3c25309aa01a47758ef309ea13a491286071cfe1a0a07dc05504a601ac17784d510521a8407d81a7007a3d5c197825305de0bfc0f38093029e210423386250d0616b442f8f5b0af622920d3c4d5029e119c31186250d06217c1118225033e230a07dc6a100fa1a84414839500aa0cbc129806b05de03ec01e82ff1eae006c0f3814f02a20b5423385830336220491281a71d9e0a4207dc05500d620a4350825301f613a41b38179029e12cc26b84670ec214fc71e9225223e18742d740fb80aa094c5c5806b0d420cbc17787a706d205e40a78151096603ec40282d10aca3d9c3fe40fb844608940cd819f05921ec423480fa8f4f067475f87a704451a86414805504a601ac64f88370d4208740e94837872a0cbc12982ef03f613d40ed81d30a7e066c5c5820908ce408416a482980aa094c035875b210601a47758ef309d2075478283670336447c0bc84b30ffb233c30e86ad15291d6e0fd854103b51c4e0a887fd10b509a6311826883f7076c0fd81d28d43094c177813b02a6010c7de8f5b0036066c08a468d8f620c9a2d7d0d71051075e2d7843e80d70154177806b0e26075a2e6c4db118a08820ebc1d700d62bfc2aec4d5081622220ebc06b00aa0bbc3ad84d5066e05e416085ad0aba07fc48588910c2e17342ab81d7081635ba2e6c64f21e602ec04190348abb01543ad806b05de05e407085ad066e0b0c160890b0d42185c48e87170d1a157443a873f0d2e20dc2e692811ade0f9c651468d8d1a02ea48ec4d50816385a485c4d5081a242a350c563244a193c350852b03a9049616a81250b061192485c06b11111a36326868d0c9d22ee6928c2f0386351a3adc4b300aa16b42d4825300d60bbc26a861711761c5c485854b123a10341d2887517f21864246849908ce135c3b2877d0b7615f4140821101621d6a48ec06b1b75242e326864f0e7e14ac0da48bb80d6211626a925e8c3b1874213842902a2336230ecde102a210ac668438f8c3a0e3a40cc04125b11abe6e18c39038e35422e3cd251b6607146a341d7a5be1c5c0eb420da08e1182035c05505de206410681e5102a093c18985a90fb6171c38886af04863d4c74d806d00d606bc233914704411abe12781e505de42fc26d45c7849e2242106c20d01c216a60bc8054841b22ec40c80550b3a16b42d485c70e2e05e403f808310b61074359812f0d5e190c320820d10e91abe30b8073017612cc2da83a708c6123424c884909ae026c42245c78b3a)) (q (ReplayFast.packedGroup 6 0x2a2c54b88cb15221dcc0118a2a820304042598921266e135c88c87611452391c011844f1d4d040623981011026001c1a8410188e611e4011891b2232289204fc9a3134a11cc23c899f10262672018c2e725d6027c0af8031020114060518f14895f04ec023449d917a245a0e3c7610ec638f43cc908f143e399c53b40a381460d1c0e3817914c108ce25784d70ec21d8c71e86f9211e29b49478a76838f05e448b84b3038e44645108501004629a443c87f2838f2a0c48b91190e5a28820ddc4cb093905be35387f6814705bc1a387b50dde05bc1a3802302f2028c2398ab2814718c405140eb837608ca051c4b309ae1d943be86c30ec23b4438280cb1a2a03ac11985b90b6e100c051850b038e1dda377c16f068e1bbc3dac17912491bbe0b7834702f21bba2e5c5cb04d91bbe3778a2c8e1712c433184d70afa1d8c3da924689eb2b7c239847115c50fee27a883482df0d1c0b781790d62253440091910f521e6418684d5120620841fd8945129e20dc265870a90030044400416f82f20d1c42086b123221ebc3a7816f111646244a2416f80220bcc26a8689129e1f7c0b74841861a1ac44818821215a1d9c4a2857d129e0bd42f88824907322dc317416f8c8a251a086c16f021920de2be91929053183c30a893e8fef11241fe465b8f321be417590db1da6196c04d80fd0afa1fda410c58b2159203617987de900f132c2cd870a8133026409841e783ce3a82400c47308491cb623980228d8b105409a872d0d8a28c23fec57d21c51fce30a917c8a030bcc0aa831904c214047f792370315186e30d8f548fbf17dc0ff91830c9e192413291008f97131c3e542a5825a0a923edc57d24451f5e067805b0e611eee1fa8f0f06c61f5a305c00d0012052209fc13f0c151e9e6de8c33038e352a3cdcc4d0722311a3c7c04b06d50a8616182c90541184e26486128ebf0dc42a4475b85722282133c2670216430a3a8c5510e4d1d26130922b0ace14fc3d947279ae241cc68d47138b6a0092385c2f5264222b225dd0a910d504060808864868716541a1429d85d6161c25d884a846308c4607422d845a0a72197c32f0ad91c262f888688dff119c44e80771d911bc62a88e568db70424087801c8d5b132417182f725f6058407e809b087e197c7414189897e432a017c697005d061e0c381890d9d0b962eb82e50fbd1aa60d2801c8d430f0485042d9a1ae0b643c742318f5a1c243d5871504610fe61fc918a8d33130421f421b85d6086a255c19b1ce61aa487084aa8827104c84890c08cff12f42c580ab23c645ca13ec87d101a09f2316c4e11b65185e3088ada8c270bdc3378b772501165e17b85970a3a19ba305cddb073231322e6c1e5062e19fa2e2c555110d16d61de85410769041e07881068b3b045c3e7451785e616720cbc517032d16be49b80a5146d10e621c8750855b0ab48b545a9a2e62422102c20509550f3e0f583ce851f0b2415d828e8b3b066c4464583a2e6240a2aed2310ec1149e1e0867107fa114437d44f5a442183c56644a1a11e26e224ec67d100d103e73b87971c8e3a9c36d89c487f3104438d43e7a57a28ca1e7c3171e8d0eae2f88648871f13243dd432d871e15b2141c28310fd0c9e17990d885a30444421424786221c9a11ec51b1d45087e1ac87f2843b19ec37840238022008a0cfc1e50b89057631f885280a714a4029414785d620e2035c31b048d015617a85fb0cd101161e392b280330b8c305401180aa0bbc0ae824f06260cdc02a815d0626093c0f282ef09aa05e440a8011027612cc00c92b10fb63c4c3418895083e136c193809b21161e6a00cc15d00aa004409d8047049e205418981e505de13545c5884100321a0c42f84db033e088412185c5008a496200cc24f02f20c4c177867d028e188425087da80230574008805509aa0064035881502f20c4c12781e505de1a0c44a87db0ca2107c78983270486087409c8e9d093a0b42035c81502f219f43ed80bf0e2201ac20a821f02b2127475580c300da118a10fc1790fb63c4c40a8313049e0794177821d0b320f3c1218e9d22c209b43168460843b0c4c12781e505de2004426824280d73914459401980aa057440a81790626093c0f284d500d61a0c3ed8f13171600641e9406b902a05e4189824f03ca0bbc33e87db033e3c4c4288b8b0a4e01ac10f420b8a821182104c0d312410676479834911b1057602a8179002203ce25980f302ba034c0ae830f033906d6020836e833b3e840aec01f11b903ee85188de81e7463c46e402d8a7200b2035c21d0415004602a80110f6e01540bc80e1075603ec02a801100d603cc177808300fe053c0a8885b047a0cda079c5a901c201ac00883ab15fe13546518d91013602c405780c3081a057442d86b3033901ae07d805501e600441d5806b065a16a4070808300fe216c359812f0412107403984b309ae1d9436180ed013636ec1d3848708c606d4246849910910cb607d805501e60044035817901c236ec104832d05de1abc9828f1b0056084c10282110a421c2c2b382d509ea0c2c29f813b027204bc7e7831504d903ee02a84d5081a01ac079856d00220eac57f8e0f02f2038465c80fb0aa2154c0658a8881e700441d5805501e605e40708253010a2bfc6518d9101360f9c60b819b033903ce02a8253002203ca0cec4b30339) (ReplayFast.packedGroup 6 0x23e488c89f0834312cc3fb92d480d701ac4f8410da45615aa084c159079d03de834828e813b1354027817e813327cc88c88fa80d7446c47c404fa33a013a02cc2870451013e0358099009e05e426a8059029e02140a8808108d6027414281790132013c02c814f00d60214040846b013a01f41c0842509aa101c2e785f50bee06d48a0934308da068a04ec42509aa101c343862b0531016603581c1009e135407b876908d60274086864923e2429c43b8407245a37f470c8de318aa01643f740f780d6013c04c817909aa027442585f50bce17dc21284cd021206840ec85631f26156401080f7080e052c14c40f789aa054c3f280f7081615e470b41098bee17d418d81550c0a190c42181dd00561f0a04ec099009e05e426a8687108901ae0bc804f021a1354205825b1b21013e027809902f20274084806a850b0a4483386890c9d042642684d5228247c43249001081a385a035c04f013a21340358151052200fc1f9406b8132013c0bc809d109a135414283f323f20a4408486891056096c03543f3835a409c361864a850b02740bc810f105e0c6c87a825b04810276027809902f2173c2fb809d10961094238846d034602142b181d90343068418d815500560a1477382891091027604c804f0bee12cc2e7817909aa0274212846d09ae1d843b18e3d0f32396c8478ad683472c1c4a892151499043626a817901321a2204ec31b026a02f4235810f113e054c2d591570082123c24f8071881a0fca027c09d013205e426a804f0ed211ac2128421244e044c8d29277021a068c259856f026202cc00e86ed00fa01c424c837f09e6167a2c1c1cd059d11ae35988ea809f027404c817908d610942c184b3009e04342d4856f8ade135a2d4d2270262007403e91348adf1c2404d856e809f0264259811302f210940408365009e026c26b856f896615ba2c1c099013a11ac0bc84208adf1d8c37c88010f6911ae18d84d3026a02f435986c511d615bc834810f0102068444f829508d6106c300930303b1036624b86ec813b05e404c84d50d0e4b2204cd19d013a17c406c876905ea16a405c809909aa16a404e80d90816160c2f8876902f22134212886508e211b44a84865810a158c75a864b0d860dba2c1c5a9017202742f880d90ed205e4426842505ea11b42c18099a44e45dc08981ff021a1bb495382c90131214e8478ac48b5302742f882f5104a15f4259931e81b302740bc85f1109a03644298b1f0966109426b87630df211b42d4895690a7036404e8b1f02f217c4426842508da160e25984d70ec21d8c71e86f9211e160a06cc179013a17c418d921304b6098c7e680d701b206dc36d8291007e43d2426c4d3026a1acc376810f263a0a42425c31b09a604d405e86b30dda043c04090f48b072b4c92b8ac68843109426a8f4f08e611b418184b312ce38bc52c41758b06251204ec17909aa1a2c04e8175108a0bd4265866b0cda0d4426a84211b75212616a81eb0262054a210c5eb0b1e132c328840d07ae021440e80f703b20a240a942999a22113c70d417582f2096c26a868b239a05e426a868b05ea132c33585eb0cda02741a881551092035c06c81750db60a641eb8dba85330bd4328829909521084977484982f21354345825b013a109418d872d0c56063204ec4d3026a1acc376810f190a05e412d84d50d16473412d84d30d6604d4376810f09aa1a2c17a84cb068619b4335858f0bd60274424831b026a090c2a186fe90930b2498881528b5f029c2d745c59282446451f4555947a446449f434389d213ac1a1454d9c4a169a28ac5c50aaa153428a410d821a06da2cfc59f0ce5210e2ac81da9083344441bc44d1bf91f0e2f382850f8520d624790c8859f0914120853d059d20be16482bb258920ae80086488f873b9c3e148218d5e409c982418d831a366240ec55b0ac20082396c72d048903de0aa80f690031d8c37c87611c7a12cc88990db211e28fa3fbd0b511f61be488d90b513e51ed686d92eb12211dde50c876713d91d9680482448087010c231474f85da289a396c2411d3a3a6c2a282ce8e1307ac75046c389da13a431745c992c611e44b6458d8b12212a285c7ff005d140610d8762846735bc19a8dba838f00444a7858d120505ae4848479121d041e4c884791315027e2c482e9109500d67338730805f00bc489802f01461b0c4ca402f813e028c2808035005e041c176802308da207432b92ab122a08cc53785f7235a11c45354035805e041c25882ed0046135c3b087631c7a423c8fe8996805f041c259802f0046142c18792ab22fa135c30687611c8e3a9c08b80b714ee3a54537402f934a19f401a81bb0b9200bc2c8899b2312267c38487612462265a083c10702d61bbc32b84b10ece23f4512820f0226288c26b87e102da071c0d946ef8c8a435a0b5c1070ece25fa083c10702d61b0e259884682d7248c47e81bb0ee62462083c9a512fe06ec3b9899a813f140404f80a3020e268c17686c31452008c258816b09ad1b0e41589208a1711b4011416b8ec21d8c72390b52366098453a41078e5a028c04f8501020e0bb4258850b08461d9c41782eb09ae1d843b18e470df242d41308a1f060e031402d816a8a171d9c23c8a24820f23748d1872d12fd04063a7918880b7016c083815e813f028c04f8101154611cc23e8479153a))) (q (q (ReplayFast.packedGroup 6 0x1d8471e831901f601ac86b898a86330c64256918e863303ec035804f050a260207dd11901f601ac06388e881f74464027806b018e12b488b80fa853312844f0428f88e6276a142c4b306e9099e01790a314f907de7048ddb079a32220e3c12d04cd04d60358f1480db0564036412b9c8e38f40fb8ea6820f31dc18b82a5003904062278cf081af491c76d40a9898e10fc220841906ca1bb204cc133025501b626384a9078a1f2a035c17900d602a421284d3026a3e5404c806d01ae12cc30684d721be1d8c37c9119020d035e04c806b0152109403684d3026a3e5430684b321be071c4a2406d80d602a421284d3026a3e5430680990966035c036810083471a8c3d4406d89a604d47ca8155082a118c26486511f7e151c2d5806d012a0f2406d84fb071e18a4133801c81af12cc20a912f2656068a04cc17900d602a421280d70452135404c4101826a480417d917c81af1054269813508c60c6c05e85ab00da035c0804229882a134c09a84631f2a151c0aa86511dfa0f0c01292df265216ac1ed9201056e20920b5c68109ad02a6054817902d644641a3804f14821a6c516416b82f202a425984d70ec61be416d8174815305e4054816b22320d1c2398a4882d712cc16d8473129902a60b58179034601ac099826709aa01c405482290966446400f8347144108a637684970966131c027911909ae1d8c37c821b068e292c51685ef04524bea054c4d500d605ac0bc81a30266099c0388319096613541428497093e05dc7b880a90ce50a16259828505b6240a142c4b305ce0d1c3b384d7129e1d8c37c85ef02be08a607e8fd680e3131c005800902220d943e58153093e00f40418070834712cc0d184b322320b6c51941a385b624ca0b5c4b302930c243f9412199e211346c0410181b64bf2062cd0f089a37ea04cc5ad04ae1a246cb406b82f201ac0628347013103160bc806b12123c0c4a34099a232290a035c4ad00d60dd40278179124a4464516406b860612b4954404f84de142c02784d51e021354027809900d604042fb8113018e04843b580c48243052426a804f013201ac0808b1f02d606cc3f187610ec638f4847812082931354027809900d6040458f816b0366031c08989850fc21f8c2ae898280d7052403541a186121a82035c06b018e013c0d181b3034211cc0eed11911dd068603581a30366031c02781a0834701ac0638099009e0d44241800703421f8c3b091191c7a23bc84688e0834311cc4c8406b8132204c063804f09aa01ac062416d963611cc58a416b822605b443b8563010a3c340a9845f08160eea090c7991cce1712035c68300d5041e5258903251e2902080ce9502fd03de4dd908f13c503164c287671391026602780f7018e12cc04c810702020312083c04f01ee031c08340f7896603dc18182e71e4503de090804f018e02640b581bb01ee4b0a0b5c0c7009e05ac3b989be82d7026409085f10cfa1fd41d540f7837603dc4e084771379048602780c70341040617a8651036a0cfa07bc6970be20bd41a188250b1e1cfc43a864a8133026407b8101009e236a080c09901ee04043778908820303dc04c891081ef031c04c804f013b1d9c478405b80b63a9a035c74f00d5026606384b3009e026488c898b08da263404e80c5909e260a04ec621106502660279119020d01ae04c84b3013a044c07b806b036603144b6847d12aa4bfc401895c818b027408992090b9e03dc2598ed925e101ae04c84b30292013c23988ef129a01ac49f8121018903de04e8113013212cc488890f05d611cc23e9209036624142e788cb0cb2241c08087a0813b02640b587670b91026688c81a301ee027403584b301321b7c51f40998132135c18381dd0ec503de0d1804f0966264c07b92d4834708a404e806b223212cc36f8a3908f228f2035c2ed034601aa114c04f1fd21d9c08341dd8f321be486d8e5b03ba16ba07bc6f90f32436c72d80f703bb173c32d41a384c2424a0a4c31f013903de05380a5131102660648fa080d701ac07b810f1042135402780f702fe02643288785036a052c0358335029243cc2b6830b0ace13b42fd851b0c522274952414989aa013c07b80990ca21e140da8113051e001a07bc153022e01ac04c84d5009e1e140bf80f702920d441148cab034612cc06280c91145068e08381a1a232224a0a4c4d5009e05fc02784d50f0a01ac19a90f3066a4c0c3b28f3b050903de3a490f3066a1aba035c0990ca21354027878501ee044c0da81a10966135c3b087631c7a1be48c3806b0c2211e44ff40f78132054c02780f70292204c08b81a10966135c3b08e471d4d06864bc847912f9052608b84d5009e1e140a4825b066a0d4496740f782a613543c282612136120c809813b203e05fc3a481dd070e151c3d9409989aa1a0c04c80f7021e208207bc09909aa1a0c0d0804f02a6068c07b8415241217fc98286af235e159c801848d0a823fc20d1c60b104103de26a804f01320274189868304524c1435785212012159c07b824a8133026408981a2813312cc0d1809924120bac26b85cf1d850a3e908847325561552142c7110ae24bba0a4c60b25de0b04131814884531c4441041a189aa013c3c2809d09aa1a0c3a482610d5e06820eec3b9255d06d6130909b02121b6a0d1c77708f2068a0a4c60b02924bbc82d8fcc8347) (ReplayFast.packedGroup 6 0x26a42ea89b081b3175c0a040c7818e3d346df40c78b9e18d47a68dc081530f8c82a409d81c20272051c005123e31f4476409d8b5a102c002891f068a23b2038c5e30cbe46dc010404f824e27a201dc37108c500be18b8fcd2135008e00286ca803f001408c4011800a03bc4a54005868e008c03884b1029201c426a8005009e007c40a86570d12027410784b103ca0044017831b00760bcc562866309ae15f43b0876311aa38f437c879921b6396c04d85cf044e00ac90e81b7032e04c4376848d0932434c33882810c1a191c1fd409d800a013c00f8011005e0c6c01d8023102a0bcc499908f08e619144a687df128d01c6002804f003e00bc18d803b00462054259807102922b3a038c4b3000a013c00f802f063600ec011881509aa201c26b87610ec638f4768852710a500ee09992ba805f0014027801f102a3c52002c005003e027412782ef107e00ea002c03b00e2083c01184b1005e00141a384d715561d8c37c87991da6396c07e85cf234a11c45544071807600141988924807700ec259800500e2463c99c4071805e12cc01d8023000a3a540bc8473231e26ba01dc00500e212cc01784d70ec200ec3b14071868e2ad201dced11c7a008c04e84b3000a10041a38527155500be00284b3005e00ec8c78179135100ee1a38aac805f11b40114005805e001400f809d004604d4038824f05de05e441f801f0f6e093c18984b308e2079400880a3139a135c3b087631c7a1be407b885701360f3c26d803b0c3e3ba48f9814f054d028e00f824f0626390a038c005026a0274008807109aa1a2406382e30966008c238801f01b2131c05184d70ec21d8c71e812b0f32086c84789bd0cb2125c3858433158604cc2e780a881b312cc011828509ae1d8471e812b257204cc682844f0ce101c61a384b3004611c400f84d5259a2b9426b87610ec638f409586f9211e272497d8acf01fa071c09992fd00e2036209ac4b3013a001400f81350e9a001426a8689108904d6259813502f205ac34d918f13a905ae8c788f0826b12cc09a869b05fa2bba09ac4b305b6253a051c4c70966068a017c0a3000a007c04e8023049e0bbc2398471096605ac017883f161e04d4369812b02f227a2017c01f013a008c239801102da0fbc1338179005d099e0118179077105b60b6869b12d905ae011846d08e6027400f800516420fbc0bc828e8147008c239809d002205ac00280a3096600141a384f509ae3b1409a40a3868e028a0b5c005013a008c008847308da3d3c59080c786060dd2002c00505e2007c189809d049e29740b5802308e6001400f809d002212cc063859b09b605e404d88570da638f40958298818f0014011847302f2031a0b5c02308e6001400f809d049e079400882f1062a3cf40bc80c70b36107c44d917b04e21a343c88c76818f031c477869b13a500161a3816b04f60b8c259801f013a008c14284c90bde47bc00282c903ce099a002c3810d360e3c002438192664aac4714285804611b40a48ac684f709ec1a3809d004611c417b82850992219c78e85ef0ff616440c590110c9600ec42f4285813a008c23684b3128e106457f8e7f0c7a135c3b0812b264a270213dc73b02d7008c239809d050a10040b54267887e03f436a40d7a5fe09ec96f4005937e2c24002918881470e04576406ba55624ca00fc023003e05e41a3826707e6007c3ff806b0802028c54284b309ae198c3b1857d0df211c406b43f389660fca133c7ff0966007c05184d70ec61be417e826687e71ffc00f80a309ae1d8c37c82fd07e5106634d8ae68803135441840f39da21002017c4b11022274a00fc0230842106407980c709aa11ac259801f09ae00bc4d287630cc61be43cc857d25f61fe442b446b813a47bc35884731345108601180c701e61ac4236899c883303cc06386b1005e1a6c4cd440fa166238a084c2f3021206d4130901321361aa21bac3750e6d101e0cb808f154d05ae259894d02d62bb2142c28515e9035e53c84b325f6215c1ac80fd0136035a1f9c2e323710f3e0f2824f05de136c5c585728047008c04e43b988e623ba1d5ce2b10ad015613082f500aa17ec921438fa5562b121c0c83d16050dd61718f2080db01b43e5433f8a42160a07dc49901f50c560ab85cc8593055441d41e781f2172a0cbc0af03cd063e26487b8828f0b2418a40fb8922063a01bc037032d027606380fb00d60274027898113120b8c8c487630df245ac8e8413586b24bec42b80fd01360cfc8d2852301ad03ee0638135028e12cc07d84c700d602744c9898703470d6426b870b0a0104d60a380fb00d6027409a80c70966013c4c0898d130e0b8c26b81a325fd04d604e80fb026a01ac2598e9509ae1d8471e837508e60e021bace9506e90e06423890e828f02740a383810966135c3b08e4708fa4a0c4874381828e01ac04e847d13210dd67938990828f03ec09a8e950966131c035809d08e206cc26b87610ec6391c0a38993250624421a1c85d081d0cfe8d292fd082e180a04ec0c70139077634f8d2483471a8c3b1409d80d6027409a80fb1d2a0d0c03581dd05ce12cc3b9911911ce11cc405833f03464bfa19fd08d067e04ec281434380d60d0c04ec4b3222e446c04e4343826a01ac07d83751d2a0d0a1bad11911c90d0e23e81dc867f446447043198f2e454a07dc4b309ae)) (q (ReplayFast.packedGroup 6 0xe02065c2e305ba0ee205ac29b1931006e0658272802335b42268cec801b003403a834705a20b2400884b109f6006c4038e7f20b218f4992401b880212c400d801f0e660ee200dc6d30dba38f476892bd0ce242c42488131017e41b423b400d80ea0d1c168865109620c6c00d800d062a487424883b901ea134c27d8477257a18543d486f901f2100420580b5014e323c8008c8c81f347bc851847c81eb01d41a382d1059203d418a849101f2194418d815502ee02fc0d08309080242842658a5685a3001425842cd83261c9a158c1930ea10a7e05280ab09410a363e0825d8e8e012c99341a5a3f606948cf425586060c34139425184a608c41474229833608848b891fb0f6103ce214850a81db16542fc40e980823e8a05ec69506d201040a940758962029403a8273019603a43b786bf091203ca03ac22908fa19fc20080bd084a12c4052801f07720b840088f4300ea124495e87a90f5a1be4353911302b6122407e83fd234a146a03ac22908fa12c433f840100223d0c16880a5003e0ee417081f10266071c376849726523f5c7ba835901fa05441fd815b01da01d436c82db0efa487c0ec4229896246043698e3d257a19c43d28490817b0c6c25891a30832007c1dc80bd017e0eac200876f045212e423e40cda1ae3df472280cd0f51091e2b385b50ad908762cc835b1ef508066928d590dae306a0fec79b073a0e4c6f941f3892636ba0f6c4c50b2d06e686783690e5220920dac21d02961f620d5c67b14bd015e262805683234af42484185a56a399a0b1c4050255050e13092e2825318440a140d9856204a2011c1f504a2008c06c40599cce09ea011c335051e01641e7824f0702008c9194059851e008c176805920260a440b185f1066a06420b1c02305da0164145825d0522173c80984d7030a093c1c0827b05d20cd40bc8421060e12fc91c865d0f2e07cc3674059830a03f41f280590226043c176824f066a19a424583810cd614d45af84a1017202ac63d842718e90166089848b09720bb41278023030a06e40da80fd051e06ac1c0831300b2077c0f68163015612840fe92f70376197c0c841fd82a234a20dcc2cd0ca219545d892f70519064614085010aa2374c4648dc2830b093c1c0857d04aa162413d82f1066a19b20b1c2e702c60802011c1f5049e008c84090f7030a0e0412a858904f60bc441241858046093c87b83351b8d008e0c2801f04f6093c1c08023005606442c48baf05d2454c3cb879f1c7a1c040fe81df048e4af426b4185803e06441768023049e0e0419a866d053e1282011c01f004605e421040238afa0614011910f0631061600f857d030a093c1c08191053e12840dd82810aa206e2076c0ed14aa056a128c25102fa03660fa84d4809f036402742df9dc2153212ac3d121f612842c5838080cb3aac03282cb213600242038b8b049e09540be8155051e0b7c198878305f9101e1288b8a84ab2cfc8138b2a83eb0cd4077413d849e108400f825504ce0bbc74b87a90a4e07d41278421003e095413382ef1d2e1dec3d481e5027a19c42db85b90c1a4b820fac24f0842007c12a8504827b0bbc1298271033e11ac0f281f5096e3a5c24187a90a0604f474e814f080e210c44744db84a611e6266842101c216b4286425588d60b8c73f85cf0b360bbc26d81e5015e4a0411081910aaa1ea43d5870f0d4a43c423c846d0a9609522aac59b09b602bc05882b308662bfc79380070186140c293d2bd08d911e673f85cf056610cc23c928508d911e673f85cf056610cc29384790c1e18ea293ce7f0b9e0acc219813b054e183431d43ab814e12f41d5451b86e60fea1f2c3e50045016e3d487af1c821be43cc86e7212e016a172c4bf05c90996132916288570ebc020836c833310ac0cc8ef90901142e1cb87591d6211fa002c0050fd914160028774855700141554185800a0612280c0050a0913de00284f689f7001438e40ef800a03ba27ac0050e5d13b600287dc89af001449e44d5800a247a266c005134112ce0028b18896300144a544ad800a2c5a250c00512b111fe002847e890300142404485800a1212248c0051595122e002895e890700144ec447d800a2bca23cc00513bd11de0028af888e700144e54471800a2742236c005136d11ae00289ac886700144f24421800a23b220cc005160110060028aea87f7001457043f3800a28ba1e7c00512590ee60028ab0871f001455f4385800a2b021c0c00512190dfe002898e86eb00145294347800a291a1a2c00513f90cee00289f6866300144f742fd800a25ea16fc00514010b6e0028a06855b001450e4299800a284a147c00511ed0a160028a0c850300144b4427b800a25aa139c0051501099e00289e6841f001458641b7800a2c2a0d1c00512a5062e0028a86830f0014527416d85ce2c120b5c30f0fa21ea4370918702d218342ce4149829205ac0e28cff089a36a20b5cd45089a339a0a4cce11a4504f609e8e7882830ab48e44135a58e1192098c4bd07820ff4228848a8257131433d84e28207194c32a802081ff062c99240eb80d20e12056c0052581023625f82df23ca4b94757833b0e421c8c2e985db0afe161c38281870df23b4c07f810304e61b3c04680ad0d721a3c348876d01a203aa093c7d702d104661bf90a70a82193207bc3592396197c21d40d981b2) (ReplayFast.packedGroup 6 0x45c267880b255624cc37c90a3233624921a2c00109a24a24471434380021344127433b92e63a7c4e340a7814e26fa19bc8e3137e0fa44e4415782b2055c00742e985d20ac447c43318082028a0a0c48f113a420c2c040e7814e032407386bf0d82391c37c8140863732f42268cd2863313041cf422585e60892106c4cf041a42da18acd7f056a360a188c2cd1af50c1e1c4847e86030e2424242ed87120d5a0dec389037903e61cc80f885d3154c07c42e7872e03e2172c47b01f10b6e1a780f885ab11d407c42d1872603e2166c39101f10b261c680f8856b0e2c07c42b3873a03e2158c54f01f101c62f68070834b0bcc0d240fb894e03ea123c4c9048d0ab628f842a80af015c04e42ab845a4a92120c6bb0139086e25f821a828f0ae40a341e38206078a106c4c1099e1f3c20a93270a8e10f4775800900c1079e7ca8415041902d664d80b51951078676486090ccd06ce0038425220a06ca097c41500de3e54097806c82631864438406588d611b4219868b00620dfc170930f0f2e11b4219846b1eba39dc0ef878d0ef211b4219846b0c22099c328868b05e200c41bf81e1099a008c189824100ca0b54098886103ce11c407c82ab215e18ec17e854b238d0aae2e785d925ba120a14cc44d089633d214bc53f11510a3e677844f1b090a1626182231f660fda140c86301f109f61e185a684f720d486983f708ca0f0c234425388ae11741ed4251940a17444b9424f9efa238a104c3a5041223ba123c5e9238908c6123813f827e0ef407c422d898a027210ac02b1df6413c1ea8efc841f0dcc07c41fd9052202a0ddc3bb03fa03e20dbc51501f1068e1a680f88183025406041a181c611aa0c5c4c7097e0bac37c8799043605848a9849f0fb503e607c927d12860fec071817b1379061e053929281f305f40bc809d0062061c0d182ab08e603bc19a91a3041e19f407c8059252a062c8d482b10509061e0188186831310547ed41278602062439087231c8e0c0409391ba82ef05dc70f86371c4505de31c86351c4104f61878e471c7a3a9c33a9319022e18343e784248263162c2db40f981f249f457140f982fa06da06bc317072a034690e8108819b123c99840b7899e203a056c0a7014a2942051c36b1f560da2030c7290a52018421a83c306d5027e18b930080ab0dfc8d182668063016c04e8031000201540bc8fc901c60704177846b027a11c404f87330cfa1b64219877d0aa235c410a85ba8063016c0bc8fc9006211e202ac17900aa027400082fd06920d14011833b03ca0fbc88782ad0da6107c399829880ab00040bc8055015a01540bc834909b5027e13383e908e101560008179013a01540f2825322f602fc8d4846b027a0b8c2df847080ab05e402d8001013a015404f8179006204f204fc0a30cfa027c25983ef08e1027e1f48267013e0e12051c38f086612b404fc7030e65027600f800080b703bc00040598c62000427d817900ab18c4000803108da184402a80ef0c563f246bb4055806211b4000801f08d616c4241825f05c64c3c369870d0e6611c406b84730a9e4c52018c0e3000313b402c8281019a108400084d7006209bc02a84bf05d6140402d40558062000404f8131019a016413d83510916108426b83070502140433a87a90f561ebc37c86a50dce3a9c02a82e707022bfc40a809c80ab045c25c80f88063000426b809f019a108402c8281079e0b8c018850101460c4c12786fc80630f3c1718381079e135c21082810a021dfc051802306261bf2000c177088e027c09880cd0842016414084ed00020f3c1a1827b05e240541a48022800304c40bb809f06220a5c22380cd084213b442c8261103e1b1c011827b0df204ec40980550ca202dc245860d0c46189425c91871c8200843d780d10dce3a9c01883810b22000424a910482ef027c09880cd08420164140880b03420f3c172827b05e210840bb860f202a008c11580a283430a040bb881f04f60d44237848a82ef4aac26b4131813e0164066813109ae05dc26a8023045a0684405842105020f3c8d4828f0aa21a0c88786d32146122c20a81bb03ca184c3568895097a12820ddc28f03760f3a116c17709aa04c426b80cd103610820d0c42106220a04237848b0d0646a498c860f05e2132414787ab0f5e39042a886a50dce02fc31d8ea7089a173c08b81a10cdd06ee166838083431cb40f991471b5505de0668349084104c6066842100b20a0414b813102ee09ec1788501255608c48c88e4110160a3c3d487ab1efa1be438a81a1079e204c24584b903760b9c1c0825104f906ee25c811723221eac35287a90df208c4147815f01fa322c0d1854f1cad068618382e304be08b47ae417780b2195c341405b80b64232098c0cd0842016434184d50626008c14b82810a024aac547918710160f3c3d487ab0f5e204c40a86f90d4a1b9c24583811d4e12e4173811701f3057c07e86f1051e322c23d81a281eb1834191405980b203360bc809f89620b7471c84b080b301642508421102e05fc2108059094213540118313085a0a7413d4059884213b40bf805909aa027c13d82b301e901660bf842100b206ec40a827b07020ad4733405982fe0f3c171822b00460c4c21080590f6e0cdc1c082f104f612fc2c640598cfa443c13d879707de01641c0409f897e027c06640f58efe)))) (q (q (q (ReplayFast.packedGroup 6 0x4ce12d825703b2466c7ba40d581aa05fc19a837481ff4ac406440d582fe00c496940c98ada0d3c75140a1827603541ca80ff099e138405087cf216e18948418eeb00124124030c13f00c202b65ef82b31679028609d82a701aa05c433080ff09c2189482480a121063bac09f80090371028606a80ff02e2189482486230cc2197c270817d02f64ac409d85810376127c0a881270142482c82886070b4e14ac05680b91106214401e8399010e09c410482e502de0324494894705b2246a056c0ad0542089a056c13307260cac05681f7011905c606a80ff02fa4ac4342413381720b941958392824f01040dc40ff801a05fc206823281f700340bf40d580b64ac409d84cf01aa03ec260850f1f2a42dc0be86230c4a1efc0a981130eb603fc3018c6924aa076474d81331ed6049a099c4f1024f09646cb40ff9d9203b420440fb81aa4ac409d815302fa3ccc07f81b7027e137415386230c4a1efc77585f3050e0a2495d919b03b20b0c16282c71f7e03ec1bb8ecf09d60e2c11382571b26328c17440ff81fe049c11e8466824f14742a0856481ff133c07f8ef3054e17cc765815c81ff147423384630c46057424781e081ab035409d81a708ce1894311814101fe03b43ad8ec881ff04ec26781410812138a06ac13b034e4ccc95885a50276069c2338623017a12bc26784e32562102406a80ed1d95035609d846702a24ccc1308ed7056e48d2050c261014212bc267813b229643540b892bb054e3dac16186230e5600842d681a724da15ea050c4cf0276044c85b81a72295017617590f90f3e1df43a287971da238f42c384bd0782435c3f386710a6e4644858879d0e3616cc1fe80a10592114402e80d50d7a06f2046c08d069a2512046c0ff11ce0b740468927024e2574120895b0c2e24dc40d82f91231049e07f88e70faa049c39c408d869a251404682d712ad0236000808d01fe239c1a68133128902361a680ff011a25744a2895b000219ec47382d715b6255c30691e0811b0d344a280ff11ce02344168906811b251407f88e7061e07c404641bf9a16113c703416b87ee20d41fa8203078606fc2c040f5921e0d3448182dd01ea242407f88db0c2e0b5c48088ff02d60be447e416b81fe206c46d40f581ea202c1a6890302d6204c2c288fe82d703d44058001122205ec0b588da826709d458840f581ea0d3448140ff82f6000207acb2f121d00360bc800d09f60002006c179001a000404e805b000a3d0c26480cb01ea38e403a40f58ff60bdc337859101fd01d603a8346801b05e404e80cb001a0954992860d01ea11f41dc8679214500360bc809d019604cc00680f5054d0a6674785e0851f0a64147424383a2090a1c4c4c31fc90b3e1e681f9059d0d3e74d834f0a3e158427483891fda377c07c8c508713147c2b0835703a20bf21abcd7d056a36021a7c561081a13842af85610f260d3c630851f01f237b21a7c793090e365a19fc39f05a203e46ec43138a720d5a17ec2fd187a0b446ea42fd81f20ad462342f19f7e429a167c34f14810abe3c7843709d20a7e0e680131dd509ce23086410375099e37581e683ef0ac40fb42498cf63982116cce31816070c67441cd89d60d8c1e441b18362123c260810d02fd06c667281a99bc603e462a410d8b5641b205ec48f0276123404e84650c42130c26080bd095e08b426e81a9027e0574086809d098204ec26e84c3017a06a41c4410d8276098491a85df056e073408641a9813a04ec0a0419584e600340bf419386fe06a40d8826f06fe03bc178867d099620942198193032a1334189826721de09241fd80590e220abc19f4267a5e60dfa0c9c37f032a064a0d8c37f08e20a7c2c58c712326064e07782fd004635cc266802303260dfc13785890b16099c23882f1104a10040d882ce880309bc03242cf86260abc95f81d30a3a4bb416742fd80460dfc077867d0353099c2c48d7283270dfc13782fd0352064a1f2c1bb09c20e5e1cb82d107c905b607e816c87f708ac01192be87df170440443e598960acc6ff43d9856616e21e8c2d11b0d0f3e32f88d2862b0b4415a8c2286230c541738310877b33dc2268d868327064c68d43bb88a610021d5d085030d0316062844f089634221d2cbfb056632221cfcc45056a312a1cecc5b05ce31121ccccb3059a32c21cbcc5b059a312a1c9cc7f05ce32221c8d32724d61a621c5c09307150e3614181148183130420a90b7018212a21c5c3d907910e2661380f91af90e0661382d11b010dd664f800086e7133c77e4369819a16021abc01705361bda1a7c329120e0dd4390834f02f626221a7ce470606472213ac13d0e4107ce13a844d03e50d360be8000846f27c43bf89f882df05bc93e89c082df05f424140d1862e034207bc26901d901b61ac865101ee01b421d83c300fe1c4a0adc00109a2238c0ad894f21ae1ea411b8947091a125c10d415b82b6000411b894702de133c40584d111c619ec95584bb1265056e00084cf101625341a1894d0002133c405849902de056c16a8345880a3caa0adc09b0002133c405894d02b60d0e237894682b7253400084d111c60c3c267880b21821ea437c816f092e0b5497e80fd02262494171815a82df251425e80010782134447184cf1016435c3d487ad02de1bea11bc00109a2238c11b800109a2238c1a288af0686) (ReplayFast.packedGroup 6 0xb5c0aa81250ca2166c2c78595018e039c07480f51efa045c197830b103a322c023804308360dec04b86db1e0605ca074c0e3030d039e063818705ae4b1c14640c781ce03a40a780c708ce451c04740c781ce01cc074818705ae055484180c701c649f44a640e981ce04943288065037604fc05690cf04a603a2073c1250ca201940739309037604fc0f480ed06f60d747b4825281cf019409285950b361944039817b030e0b5c0aa8151029e020c042825b035a0624076841b04d6039a0c4c37908ce18348a380bb03124a6c12241899ece08da0b3c5dd1c9a225a092c06502aa05ec05a80ff05ae1a12073c09705ae05ec061801d08c60dec174820b219e04fa04bc0b502b23a02039c17b00ca02d407f82d702aa3ee2032c2d702f6019416c82cb036d01960c3806501c60232032c57d030e01942a583c1097a01c60bd83f90ef216ca032c1550ffa061c16b80651ece01cc57680e7129901960bd82d700ca0b643fe818702aa04fc0dd852506de0dc4074811708be031c57681671299019617c87fd05ae050c0aa817b02f210540db913105c60de41bd8103059606840ce81b10746052c08580db1f2a05647df81890aea0f7c04b86650b4200841348125063a01944468c1100e101960328e708597197c83c85a30312044c17982cb1716084c14542f985f205e420a81b720fa0b8c32f82e9015a062217cc7fd02aa0b5c0bd82d921fe04fc7b3861d15e906260bd818885d305ec8418f3485c709740a781ba841705ec00f80c904150b664028f97018203fa0c3c155028649f416b817b030e1a141718336830f05540a1927d11c60b5c4e3857d02f6194406080ff0cbe19946db85b30ef21dec71e86f90e8619dc3388187013218344df812f11990b5e0a181550afa05ec09582d905ae438c4e442e3816a03fa16bc0e305ad0b662be82eb097e394216bc17b0256050c0aa857d05ae454c3cb87a31c7a1aac91f90d711c50b5e93e894e858f105412841e9837604fc328817b058e0d741bd80ed1ed207a2164ccb305662ffa163c30b26110b0e046867f01e90a3600f80c909cd06260bc8188851302e40488e3a850f05ec21a408f9c160b346fb4001811e0002050c0a1000105ae0b58000850b0e2400041ed83da000213acecb00010926124800084e30cc4000426da666000212fc369000109762c0800084af0d14000425586320002128cffb000108f61b9800084670e44000420d841a000209ec13d000108ae1428000844f3b34000421f9fea000210ec6990001082639a8000819b033400040a3814600020fbc28d000106ae0d5800083eb431c00041b5836a00020f0c7c70001058e0b1800083bf0874000412b825600020edc62d000107662f28000839b1f3c00041b9843e00020dbc50f000106c64368000834f1fac00041a18e8e00020ced327000106567ce800083273ecc00041919ebe00020bfcf7b000105f676a800082f7133c0004179898200020b8c4d1000105560be8000828705ec0004141880a0002086c67b000103fe271800081f7138400040ef89be000206cc4dd0001032e26c80008183131400040b589860002052c00109c2016a04ec4e906d9026618683091332050c4d940958b0e26fa03ac0691ff901c612888f480cb09340ed405987ca000202ac7f1000100c600084cf01810016682844d1b6100060028000803f15b41a7856480374d0428e8648801b35ac18a80f918490016002801f0062006c00682e300aa038c0c9837f0afa029485680d90b6d01560fa80048037006c00280ef0cfa007c137817901c6019200dc005006205e40718054800b02740ca817f045602740778075001a124418280592222001400d85ad0776025485084f91cfe1eb41df854b0c7a1a9c038875f0805016604e800501de1a2c0068491060a007c12f807502aa08ac13780cb00360eec3838e7f03be178c31e83d3013209b437280b4803f0274077801f077203ec1c2867d071e016400681a081f7007c04e83b90062468c1f9409d813a0c7c0658e38812b17840c8408f812a023c76a40f7849a0912050c41d0b01011e7cc80f68047008c206804709c2008a023c0470046103401180a102761f3c99987470c4a3bac1a9801301f60f541ca837281f71d1c993825d099e0e54086404780464ac409d840d008e069c23380c901ab370c1668db0816f38141668e1e808f04ec05b804707ca0cfc05ec0e92451011e0238eea816f008c05092b10276452c2f980b700b63ecc2ef40b781920a9a02dc39d056603e46f340238276008c02d80d5099e143c05b836909c6189484184c3017a3bac0d880090be6028c09f40d581f6016e011817d00b5008e958813b01aa119c01180c90375008e09d80d508ce02849588023038203fc9998151019204cc6d382b5059a376c6868cd7209e046c69241339bf20b3470641279b520ab46cd40ff8002035409d8467001a028495880c91ece038c219402381fe049c0188d6f1f96008a093c0fb01ff04ec06a84670c4a028413492b102824ccc0be875b01fe15b4342866f10be096c18840ff824e1a1206ac13b034e04ec153862508b6115414a8eeb01fe0352086c69506d6073421b40d5815a04fc1ca80d507ba220a06ac10d01aa327c0ed90f3005e067206ad2b1021a035426f817d027e1894050826902761a1409982f71169)) (q (ReplayFast.packedGroup 6 0x2ac7758009014502e605a83d505e100de6278b430a962ebc2de8037016a0f5460e80b7088e05ec10a84a90392115c0568c0c816f06cc838844f181900de31c8b430a962ebc77d8c130f7a108c0e4803718021f140bd80aa815b18cc04b40ab855e1a52050cc5505a237f204ec27d07ed025e2de8312812713a49a0801e8123053c062408b80323cba009c0130286393a043c2fd029e001c0ca80870a7e38b40e88356810f055404381d11fbd021e05a80ff02f6020e1478424800f0bf401382fd000e020c0e8856d029e1904062408385fa001c041856d029e19041474083869e0fac0a7828e80cf15b40f0825a80cb019c305808680c70554212405f82f6030c22c8096807b407c82980af050900660138019007a0eb46a34019807a009c0a78019007209b41568d45059a352201ec14f0032009c01c826d055a00f402f82cd03b6370a02fc03d029e0064013803904da02840aa83ad001e011c223853b00c606f439e8eef06020eb4156805f10323d9a02fc285015e096c6b7403d829e0064013803904da01041a58151198e33ec093803d075a369a01ed04f0e52348c6d681c5023500e602080690746021a00dc56d065a006c43940278032053c0a8844700ca00e40418cc519f2350c013829b2106368a013c05f1c9634840c180f100d2021c01e8c75004e3f1436686930116329482f8d9e810701941c1803905ce054422381db012500e60328019029e054422383a901060e9c023809100723322048c065074e367201cc42901e600e418387531d8e1b2417685090a3214446898d351faa09bc0d7406580ca02441d980fb02a2111c049cdc3199e03cc6d24091829e0194041825d093e123c233801902aa05ec1d8804701fe0fc43208031065e470434281ed04b602e468d8d731ad60b3c6364065829e119c00c832d00e603ec027c0650126376a009c00b0026021a00cc14f02a2021400c80c701f6013c233809d0c6200cc04882b519aa13d46ff409d851a01ce04882b51b61013e0428019018e03ec1c180ab1b490066042807d0102053c00c90831dd6073404e401980fa020404280cd015a01cc1f1817b029a085489f80fb07aa02d40a781510286055413682ad0e52199c00c885b045614c407040198c9e0a4400c80b702ce013a066c0850102053c066826d01cf0ab41b680db9d36023a066c085072a01f40a68081029e0544775820d0139031e0238073010a053c0bd88d305d2118a056c14f083a0ba405040ab85ce370a048cdd9059a379a039c073010a1022039c151010a0204051814f00e63674146809080e705ec0958151010a020405182c7028601cc04680ab01c62752055c0850102054405182c700e60234023814302aa49f44df8ae7252a12dc8d18a7b15562904126819b0a5e0752039c0731b3902260bd8179082a06dc0aa81511e6a00948bf81d680e7021403981d1012101ce039808503460f2c3138047011202e448481dd0156419c1c94089810a008c49c8047015a088c04482fe815b073c048c2e71b650226048804704420bbc17b8947064a258a039c0850796189c04081c1008e01cc0e881cf1a4a060c6be82db015a07c41118ebd153e0bfc55c82890dd2022408a8ca71992053c19e8cfc815b0f2c03981d1017221ea039c08500fa01cc1e58627015a3fac03240ad810a0f2c313807300fa376c15a8feb1be501ce04283cb0c4e01cc6ef4093856a37ca039c2e71c15019616682e71ba9010e2a0801e80630194981806500621acc012804702f6024c29f84ef24e203247db8043055601ca049c14300ca00c43598025008e05ec23384611f9e045c0a78139083635bc0498205019a1a141558661094602b418e82590b5a03841e991b7028e20743e482fc815b0814126856d03f608c405682c104720a2c0d2885b20a502b615583d3049609fc7a9919e8127024c90f87790f0202b471e86ab06520f9a056c7790ef6391c37c9283230205ba049c0f51efa3c0c4714073810a04e41da817b08b205741489053012e3bfa032c03102f6052c233853f008500c63598025008e05ec011813b095e098412e825f08ce123c24f84a30062054408783b50a3e078c1b7827b065e1a147b582ab05a6074c10385ad2081018625c8439085d00c6257813b2606322c2b34025882a05e40bd806500e605440a581111f2a09b42a38025072a082c05680611f7e04fc14f81f6804b01cc0a5826d02f63e542a381110216044c0a88065036e05e4023837b01b60564012813f20160d7c08180311f7e1a1404981d905ee1a74161402582b2151c0bc903903421c9432888c7004901ce0328415033a09440398361018e40e40d3826d0a7e04ec93840c7882a094403982e30746031c22f8152818f067420a82510a5201cc171837902060d840db817b039a030c0ac8435078e00943424073882a09440ce806502f60e54105827104aa0b8c056800b0012048c21a4065882a05ec03292ff033a09441ca820b06ca04bc17185471fda0182032c1b7082a05e40bd81510296044c0858f9500ca4b7c1ac806d0e4a04fa032c14b04da05ec7ca8547022205440db8415008e0e541058061015a0a5409f823d06c60f0c0108e9d0d0a076415b82bb0eaa092c4538d8c808f05ec16b806500e6011c20a92df265206741ca820b07b60544056404782f6019405a80ff030e) (ReplayFast.packedGroup 6 0x421c07d80d4801b05540e0825900220032009c317006e0912007c01b001e0042000c0011c9d003e00d800f000e070401081c10282004c0e08141210e039c0aa8259003210940a18037062e01940f94021807e008429f81550032024421240218286055412d803904b20084447851f03da06541fa92ed010e00dc43a8e54807f055412d9149007313ac27983c30e2e164c9a38355043d0076612844b1855006e45d800f02aa001c00e8039084a07040a0801b0ad900e60078141000e007422380a4803b07040a086eb02aa007423381f3084900760a081c107c20f541f1856d02aa02d459f89fb00ce096c07d80cb0296466442a919f057e014a007c007001e00640aa809f0849003e0dd814100b1001e01f81c1001e00e4003801d00a23042007c1c1000e0074028803f028205f40bf8499078a01a42a3813f041202ec19a807502a2166c10b8f910d0a192c13b828b04c6003a034c007003a0704028814100d101d619a825a80d304fc00c91ce80a315041d0817d02fe0f0c43a9004803b014401f801d02aa070412d80ba80a3055400e803f0382096c1c189fa803b001c0a080b5011200742a0888f1c4a21d401081ed02820e6c0ca401d811202bc058803f000e05040e080ad00d200740aa81510032050c03a83b7017600dc10c82c111a60142056c089015a001a044c1c1007200fc00383a1182101e605a8021111e01e201fc1c1000e022401f4077816a01da044c141016a15041d08521004201de1e18e251662089a01fc0070282070403b8069074600fc00c838709d206b40378d6e80ef001c0a080b5038204fc1ad835d203e2cac879901d1e3220d4869886f004215146da406f842608440bf401f80421c5c0d640078382001c725806e800f0054003801f003201be00a800701e1007e79790a720e20554212808901d6113c17382b31885001e00a931b0a82001c00d801e800f00540e090fd000e010a00ac1c10f16070401c801500de15147fc8feb00ee002407480f31652040474d836c820305ec1b187bb082a040c1ee40f38a5a413c80e87ba81d33fe40bd81c1007203a4595821480df01bc074c1c100723042037c0e907aa00540e0802b032614b40268e71035a1c5c010854701e605ec11e806f1f1903ce0aa85c30382096401b84f1058a032c0e083d5086e10d48d040e9802a070405a80e901e614b40268e71035a413c80e85fd106a434c07f83350dc61a12079c1c100720802074c1c100722de46084015802a363407d8d96802b070401c80150a5a2dfa00acfeb001200547fc817b038200e45c6836d01d22cb477e40778a4a01da072c3b505f902b60a0813e8127113c0564011812635bc1d38155029e006400884248127024c0aa8019084a039479780f31b0611340a78cf281e7006479782cd01f6361a072c155003210940498d89059a3604154814f0202363a049c15501ca03cc2238787029e0a3c04983eb077903ce22387870762053c09040e58032109202fc0e5022205ec02f40eb845a113c62c8d61038634da073c3b10dd503960bd82c706ca017e02f812e81b7205c48b40a581f6016c98d833e8037070400c80db03820294321801b208e0cfa06dc0fb10a9001e10f8195000e150498d9047014502ce2948191206a2de480e83f72019027e0a78148811303cc159822c808b0e9445582c9089e03946044041816a0fda012c155004900be0aa808b029e006421280c5005e150c29f808e805f109406281510082036c01740418082039a017c089084a03143178151013e0c6c0a1804106c61eec0e3802125da011438b885b0b5a01f40179087203a34942e380ea808b109497680c50166455c0f78045038216b48bd875d03963494075c10f0c7a210204fc089084a031402090cf07da149477080db01da18bc010809f038e15dc750801d00fa15a4047409f8636022402090cf016a050c72780e11cf607ac0e083171ed6027c121826122d234940758431021f04cc08d8cfc81d703140eb884081b7105c2e0821c8113010431387951f620dac12484e9011203ac06d40f5841e380a079cc0705ce302a078c0a5027d03a61e183c500420df400e40cd82f6099a063c4b702dd02e60bd80fe815702d42a282de806f096c27e82588017002c01b80fb015502de82d823281570b44700403781f6317a005c00b006e03e4627403781f6002c07c8c5e8017002c01b80c7016e02ac06687a71abe02d45d78e0907aa02e46e280e920e206cc2278d1281d314e45d7844702f612a422b8d130536005c3798f810eae44ec2728cdd1e663872066c0ab001600dc0638baf0a824c6c7799047001248a411e80a31f6902ae01b8de50a82411c683931b088e02dc6a9800b016a031c5d7801f0c62028c7df8dc5015615a40e083130b7a37a43218dea815714848328d310b7a070c18940a382f604c41e1820326820082005c037018e2ebc00584091bb9002e3e2817b0156028c00580091dd6048c2748367086a07da063cbed1796147c19040b7806e310462b851f0a8202dc8ad836a816f147c5a18baf26363bcc004836d047a0f546274037975e152c1598c411686313c01b8c5d1e66300406380b507aa02e46e28c1d016e111c0bd82150952072422b87e91819031e294834106d6002c00487c502460a1a01bcc4f16862ebc01b8dc500f701ec05c8547214e))) (q (q (ReplayFast.packedGroup 6 0x1c40581550f9a3df472290d7023e1ea43cc80cf0069001e0158155007a11140aa8039000e1a1401581550286238c01c8349122e00dc00088f504f2240c40d892505c2435c3d486f92146006c4a3403d822e05141274039804600aa01bc00f0836188c09a402b801e055449983090f9a00ac01c81630286253c47186771efa00dc72240398056055449983090f9a050c4718033021a19dc7be8e45129e00de3d4811d019e061439840338286238c96380048057050c0aa8933061219dc3d786e70f521be4471840f115e3a9c212811700661a1401b894702e612e417a80fb008e076401585eb0136000497588f507fe240a01bc0fb004900ce0038004802b1c7c00a403182aa0262010c0210dfd006e00d8006805b02d404e402b816a05aa014c1410a65002e0b2800a804f04348f0402181820cca006c1550019007e0608770803b0434854401b8282063a00bc2f30451004e187830311c5003e0aa927d001d004616e8322801f05c4007801102f6109424c848d092e271c307867106760b5423787a90f5a1ebc042816f0d4e086c00a89c9137e050412b835900261e2200ac4bd0782002422487188027166c0dc4011802249f40ad4011801e05ec21281710936126424b927d0022272419b8e8d130a00543d4874b161219dc8c8867105f6266430682a501a231dc4d384b702de186c3e58001002625ca00ac00f24fa05c400889c91d1a261425f82eb066e123424b86f90f32086c0b0815f22a6233404d80fd0afa434c460919f0282413a009c19f015e02fc12b82808023043400886d30db238f43be822e80230904086927d001e05c42468497119a219c2f7898502da10fa007d10f0e42038c8f2815a801b02340a180e3137d002e069849c80130f041fe40058012002c002808b00e50016004838300160024013800500c5002e0048d05001600640318f2f106d002e00480191e5e44fc06c80050365002600480a10352003470782b318a900260078009072e002c02d839500f5002e5a582b317dd0026007805b1a0a0054227806302f6119c2328f950836064c28380a90016004439480091fd631841598d391926358c28981f90059004600a844f00b605dc0088012802b31941598e208027004c1598c63182a300c0c081988027387c69c8c9319be07e40cc40118d2a005400882b31ac6025c70f401198b6318c0498c1e801f003c1b8833f1a0a1134031826d0179003e682800f00220cfc025804d19aa34cc00b8155084a06fc06480130dd5005e682828d08ce0cb4009c63f0382046c7024011801e002477a400f8022003c07c8c388023147c7d883e103220044021828d019206fc0d94011a452147c0c88fb107c2004413681b3006606fa008d229263605ec01981e6801f102419f80430c6240f46578d05188a15045e88395016a4c6c6aa844702f6028c7df8131095237c40008411002e0a6c18986f30dea16f47c08eef0d6a4574240802900c10036779931b001206dc914400782f60822000c0070382003c0068141028600441d980e500ee148483388750002007c0378f3b048900460068141001e00ac00381c10a5a0134738901f05e6004c0cb801b00f200740dd801902a201fc0ab87d32342007c00880d10a8618ac44282450166126410440118382407c738801f0056398c008823b0a91007e0aa81c104b2004200ec00d001e14b40e0901f002639c4026802b075e0074068801e803b001c0aa800d0282003c29681c1203e004c00d80791ce2155c018853f075e1a740fe8db88037004c006800f0382407c026852d0286055480e801d0022006c18e801f828216b400f88b7054e04b409b885a803700340a081c1001e14b480e801d002239c402685ad0036007c13088b70545006e00e81c1001a0504003800f0a5a40740aa80110376407c0098197009a02d400d85ad0186007c21288b71ada112c6c7401d801e0704296901d001a0504003801d002206ea00ec00f00560704738901f01a2004c0cb804d0a5a02d4006814102aa001c1d7801b0186091421281fb200218c46b6801d09ee35da00dc01b084a20e4147401b81720a5c2334013801a0d6400781c1203e39c4026852d0282050c0aa80071e2603840f280130376006c01e80dd1cf2008435b8037047e007c45b830b010500de0a98b8b071900860f280b507ee089425382390506416a00dc00d0282050c070800f0382407c0098007037605545bc888f008e166c29e88b70aae10947528e550319004e05a800d0282050c00781c100fe4bb477683f716f20042006c00f0056001c0e0800d1832004c738901f02863c4c070810900b2413c7388143022630642b68049016e054a009c02101c9003600780070382004c00d80e5009e0034843856d20ce037c12284430949006e009800f000e0704738904f203e17f400d81c11ce2407c179904f02aa1a140ff802f058206ec84380370701006e82781c11ce2407c05a80ff22ee15b401c808e8027003c01580070382004c296804d1ce2413c80f83d502260bcc07d80cb0072007c00d814f007e0d4c21a90d48037006c02c403f80321f7c2b6932e8073050c0aa81c1210e16b402c80d700320194212900103e5006e2b680cd1019004e00381c10026006c010c0fb067d006e0a181550032019421280fb00e6039c0f94013800e00340aa81c10026) (ReplayFast.packedGroup 5 0x44e38241021a00140f081f5003e0034466857d075500160078241134e04340098163001600140b788cd029e052c08286d918061df41ec4013930a19fc00640018012271c4e4800707d226fc8d18985002610940108001013602c405790db0da638f48c88b09133213fc0834001800e0fa44df91a3130a008c0a88001134e12dc0b78029005e3e42000c15105e609940008973064e145c03e808111ad008e003842507d226fc8d18985004600a40ef816f096e269c179802701fa0994000807912e6156c28b819b114e12aa013d21b1da6173c369803121d5008e003820f004641c42e190a726360112011c1bb1bee2e8c29e802c8043109407d8141000a083c08c814f1896016407a90870b5a09341e84013800e0fa44df91a3130a006400980fb028200141ca80230296017c4d9816f257a12dc3d489a70df21e6434b90db22a6396c000809b0afa173c14989728027003c00383e9137e02d407f80470026436c04d8041106a0efc139837107fa1d2c0c5882302dd004e003804707d226fc36986dd1c7a1e8c8c88671257a396c4cc860d1366173c419802323ce031c4d3400981c6001e009815524fa001c4a7810d0011001e003805d011900260aa927d001200844054009801e055493e8007011a050c47184bd0782435c7be87a90f5a045c004401382aa49f4003808d004e25340098947005612f40a188e3053a04f44a786d30e820d440ba8925003e4bec2be80fd058e0d2c3ce402b901649f40aa8027004325343078007011a005633880150f5d004e93e8155004e2534003808d096a050c009802110160f042094021a4fa05540a188e3004e001c04684b50846008401581728043055493e8007011a009c0a188e3053a253c25a894d05ea015c13a85eb0a4615f406d83c10cfe3df472280711206045c05f8551004203dc47a402b801e055493e8007011a0f0486b803d0f521eb4004c6fb0d4e104401d8008804f055493e8027128e001c046814311c6004c14e894f048244dc492402782aa49f4003808d0286238c14e894f035606d40fa82b9056e202c0ba806b20ea1b4a00ec5790b4d006e00780b502820d64469806d02160942002c00f04120012005c00f016a06ac12485ef003a043409582bd0b1e193c1eb80270a7e078a003d27d02860554003880b003625341a1800b0036055401a80330d0a0d6402a8247010a000447a400b80560554003880b006a006c4a688e31fa602fc98c800b062e004c3d786e702d2045c0a0846f128e0d6405582a1049500d60aa801b000e202c16a894c8067003c0aa80328037003c0aa801b00670824019401b82860554086894f11c6)) (q (ReplayFast.packedGroup 4 0x1434289c9001e0254709400d805e0554004802502de12e44c2933f00410016017800902aa00c400c88b70ca2011c01282f703b249c400680d10009003601785c10c0e0fbc28e813e801700240aa8011001626fc00a8424801700040aa84250016050416a400b805e00040aa8009016a1094018800d0d0a002c237816e8007000c6dc860f0001002e00d81510069000e017800100c6002c00b8143004a000c31b800902aa0a644d98005106608d4466400380c6006470d80ef00122f9c5f2803100c60de470a801d0026115c68780030da21bd46298d5b1f123a4200bc03100160dec0a18001005e05540048611061200940c3816f0cea1ea437c8033000a0cec46680230d66261412680170a2d002e0008155001200b401b814302763c1400589b2806f00043088db880670c240194031800200ec018803680770004004814300730b940b7403785aa018a01ac141001e0d6497e83cf088100ce09480008037003c0a08359003616d412380ec80630094017c6310003050c000402d818a119c2124001a4fa0002003c0a7000d003e00782088057003c097402988a6001a013c733000d008e8c080068043444c003401f801e1192009c00f0951003600780fe8017152c14c4005800e266407088bd0b5a3d9407d8cba8003055400380e3000e) (q (ReplayFast.packedGroup 2 0x3440b7841106722332003c1550002000c204800705aa1092003c00100120e54002860d005600e2001c0050c1a000a002c02f001205540088005000e26fc25e833b0cfe00a4338898513321ea412686f90e86009c8748827134d0016000800502820ac47484005805e055400480110016011c0188003001a) (ReplayFast.packedGroup 1 0x50c00081550012001400180070282183c21286110c1a49f44d989bf066e04ec33f80290ca2073400f89851332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28629 : (runProg 6 (evenMask 217) (s28629,get4 s28629 0) p28629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h39 h40 h44 h56 h63 h64 h72 h76 h80 h83 h92 h103 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28629 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4216,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1119 u24 24),Z5358,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),Z6759,(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55)⟩,⟨Z2993,(R Z7790 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z181 76),Z4470,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1343,Z5537,Z1343,Z1343⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6995,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3309⟩,⟨⟨(R u14 Z466 14),(R Z4801 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1556 29),Z5745,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2518 113),(R (R Z7350 u28 28) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3531⟩,⟨⟨Z830,Z5209,Z830,Z830⟩,⟨(R Z1813 u103 103),(R (R (R Z6406 u28 28) u83 83) u92 92),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2742,(R (R Z7652 u24 24) u40 40),Z2742,Z2742⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4278,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1143,Z5420,Z1143,Z1143⟩,⟨Z2133,(R (R (R Z6818 u24 24) u28 28) u92 92),Z2133,Z2133⟩,⟨Z3035,(R Z7842 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u14 Z256 14),Z4536,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R Z1407 u83 83) u92 92),Z5579,(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z7114 u24 24) u55 55),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3327⟩,⟨⟨Z531,(R Z4823 u72 72),Z531,Z531⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5850,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2552 113),(R (R Z7512 u28 28) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨Z923,Z5230,Z923,Z923⟩,⟨Z1847,(R (R Z6496 u28 28) u92 92),Z1847,Z1847⟩,⟨(R Z2783 u120 120),(R (R Z7694 u28 28) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4342,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1195 u83 83),Z5455,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R Z2186 u108 108),Z6843,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3083⟩,⟨⟨Z302,Z4656,Z302,Z302⟩,⟨(R u93 Z1489 93),Z5645,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z7216 u28 28) u83 83) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3393⟩,⟨⟨Z554,(R Z4847 u72 72),Z554,Z554⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R (R (R Z7577 u24 24) u64 64) u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3671⟩,⟨⟨Z989,Z5261,Z989,Z989⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6534,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2921 113),(R (R Z7721 u28 28) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4403,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z5510,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2236 u108 108),(R (R Z6880 u55 55) u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3197⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4772 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1505 29),Z5712,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2481 80),(R (R Z7309 u28 28) u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3462⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4886 u72 72),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1753,(R Z6166 u64 64),Z1753,Z1753⟩,⟨Z2670,(R Z7621 u83 83),Z2670,Z2670⟩,Z3758⟩,⟨⟨(R u29 Z1044 29),Z5300,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,(R (R Z6614 u40 40) u55 55),Z1962,Z1962⟩,⟨Z2972,(R Z7745 u40 40),Z2972,Z2972⟩,(R Z4031 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4234,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,Z5375,Z1127,Z1127⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6771 u40 40),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2997,(R Z7803 u40 40),Z2997,Z2997⟩⟩,⟨⟨Z194,Z4494,Z194,Z194⟩,⟨Z1353,Z5548,Z1353,Z1353⟩,⟨(R u45 Z2299 45),(R Z7010 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u76 Z488 76),(R Z4806 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5777,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2522,(R Z7362 u40 40),Z2522,Z2522⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5213,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1818,(R (R Z6448 u64 64) u83 83),Z1818,Z1818⟩,⟨(R u56 Z2749 56),(R (R Z7661 u24 24) u40 40),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4294,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1147,Z5428,Z1147,Z1147⟩,⟨(R u44 Z2151 44),(R Z6823 u24 24),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3047 u127 127)⟩,⟨⟨Z263,Z4556,Z263,Z263⟩,⟨(R (R Z1411 u83 83) u92 92),Z5598,(R (R Z1411 u83 83) u92 92),(R (R Z1411 u83 83) u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z7126 u28 28) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3337⟩,⟨⟨(R Z537 u12 12),(R Z4831 u72 72),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5974,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z7517 u28 28) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩,⟨⟨Z930,Z5240,Z930,Z930⟩,⟨Z1854,(R (R (R Z6504 u28 28) u40 40) u92 92),Z1854,Z1854⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7699 u28 28) u92 92),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4358,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u83 83),Z5461,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u44 Z2191 44),Z6850,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u39 Z309 39),Z4668,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1493 93),Z5657,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z7240 u28 28) u40 40) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3413⟩,⟨⟨Z564,(R Z4853 u72 72),Z564,Z564⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6024,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2626 u83 83),(R (R (R Z7582 u28 28) u83 83) u92 92),(R Z2626 u83 83),(R Z2626 u83 83)⟩,Z3680⟩,⟨⟨Z1005,Z5266,Z1005,Z1005⟩,⟨(R Z1920 u103 103),Z6548,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2934 113),(R (R (R Z7727 u28 28) u55 55) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4422,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),Z5521,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2240 u108 108),(R (R Z6906 u28 28) u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3206⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4777 u72 72),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1509 29),Z5719,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),(R Z7326 u83 83),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z4895 u72 72),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1760,Z6212,Z1760,Z1760⟩,⟨(R Z2677 u120 120),(R (R (R Z7629 u55 55) u64 64) u83 83),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3763⟩,⟨⟨(R u93 Z1077 93),Z5310,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1967,(R (R Z6626 u40 40) u64 64),Z1967,Z1967⟩,⟨Z2978,Z7760,Z2978,Z2978⟩,(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4246,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1133,Z5380,Z1133,Z1133⟩,⟨Z2083,(R (R Z6795 u28 28) u92 92),Z2083,Z2083⟩,⟨(R u63 Z3006 63),(R Z7809 u40 40),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4516,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1357 u92 92),Z5557,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z7015 u40 40) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3318⟩,⟨⟨(R u76 Z500 76),(R Z4811 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1580 93),Z5797,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),(R (R Z7376 u40 40) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3566⟩,⟨⟨Z883,Z5219,Z883,Z883⟩,⟨(R u44 Z1826 44),(R (R Z6464 u24 24) u40 40),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2769,(R (R (R Z7666 u24 24) u40 40) u64 64),Z2769,Z2769⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4316,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1170 u24 24) u55 55),Z5441,(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨Z2170,(R (R Z6833 u28 28) u92 92),Z2170,Z2170⟩,Z3052⟩,⟨⟨Z292,Z4596,Z292,Z292⟩,⟨(R u29 Z1474 29),Z5603,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),(R Z7137 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3352⟩,⟨⟨(R u76 Z543 76),(R Z4836 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u80 Z1646 80),(R (R Z5986 u28 28) u92 92),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2577 49),Z7526,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3637⟩,⟨⟨Z934,Z5245,Z934,Z934⟩,⟨Z1863,(R (R Z6516 u28 28) u92 92),Z1863,Z1863⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7704 u28 28) u64 64) u92 92),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z3886⟩⟩,⟨⟨⟨Z88,Z4378,Z88,Z88⟩,⟨Z1232,Z5474,Z1232,Z1232⟩,⟨Z2203,(R (R Z6859 u40 40) u55 55),Z2203,Z2203⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z317,Z4702,Z317,Z317⟩,⟨(R u93 Z1497 93),Z5667,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),(R Z7249 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3428⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4861 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1733,(R (R Z6060 u28 28) u92 92),Z1733,Z1733⟩,⟨(R u56 Z2646 56),(R (R (R (R Z7587 u28 28) u64 64) u83 83) u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3715⟩,⟨⟨Z1034,Z5280,Z1034,Z1034⟩,⟨(R Z1946 u40 40),(R Z6566 u64 64),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2947,(R (R (R Z7731 u28 28) u64 64) u92 92),Z2947,Z2947⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4442,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1315,Z5526,Z1315,Z1315⟩,⟨(R u44 Z2247 44),(R Z6977 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4782 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1530 93),Z5732,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),(R (R Z7335 u24 24) u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3498⟩,⟨⟨(R u80 Z757 80),Z5196,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1765,(R (R Z6252 u28 28) u92 92),Z1765,Z1765⟩,⟨(R u49 Z2688 49),(R (R (R Z7637 u24 24) u28 28) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3793⟩,⟨⟨Z1095,Z5324,Z1095,Z1095⟩,⟨Z1971,(R Z6676 u55 55),Z1971,Z1971⟩,⟨Z2985,(R Z7768 u64 64),Z2985,Z2985⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4258,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,Z5401,Z1137,Z1137⟩,⟨(R u109 Z2116 109),(R (R (R Z6807 u28 28) u83 83) u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3028,(R (R Z7816 u40 40) u64 64),Z3028,Z3028⟩⟩,⟨⟨Z244,Z4528,Z244,Z244⟩,⟨Z1374,Z5572,Z1374,Z1374⟩,⟨(R u109 Z2319 109),(R (R Z7057 u28 28) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3323⟩,⟨⟨Z524,(R Z4817 u72 72),Z524,Z524⟩,⟨(R u93 Z1591 93),Z5809,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R Z7496 u83 83),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩,⟨⟨Z908,Z5224,Z908,Z908⟩,⟨(R u44 Z1833 44),(R (R Z6480 u24 24) u55 55),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2779,(R (R Z7687 u24 24) u64 64),Z2779,Z2779⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4328,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,Z5447,Z1182,Z1182⟩,⟨Z2182,(R (R (R Z6838 u28 28) u64 64) u92 92),Z2182,Z2182⟩,(R u44 Z3066 44)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4616,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1485 93),Z5620,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7151 u40 40) u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3372⟩,⟨⟨(R u76 Z547 76),(R Z4842 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1659,Z5994,Z1659,Z1659⟩,⟨(R u49 Z2590 49),(R Z7556 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3644⟩,⟨⟨Z954,Z5255,Z954,Z954⟩,⟨(R Z1868 u108 108),(R (R Z6526 u28 28) u92 92),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),(R (R (R Z7710 u28 28) u40 40) u92 92),(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64)⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4396,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5491,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2231,Z6872,Z2231,Z2231⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z343,(R Z4768 u72 72),Z343,Z343⟩,⟨(R u29 Z1501 29),Z5693,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2470 80),(R Z7269 u40 40),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3455⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4871 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1749,Z6130,Z1749,Z1749⟩,⟨Z2663,(R (R Z7606 u40 40) u83 83),Z2663,Z2663⟩,Z3735⟩,⟨⟨(R (R Z1039 u83 83) u92 92),Z5293,(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨Z1954,Z6580,Z1954,Z1954⟩,⟨Z2962,(R Z7740 u64 64),Z2962,Z2962⟩,(R Z4022 u72 72)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4450,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1329 u28 28),Z5532,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u44 Z2254 44),(R (R (R Z6988 u28 28) u55 55) u92 92),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩,⟨⟨(R u65 Z452 65),(R Z4796 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1552 u78 78),Z5738,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2514 113),(R (R Z7343 u28 28) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3517⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5201,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1799,(R (R Z6358 u28 28) u92 92),Z1799,Z1799⟩,⟨(R u113 Z2719 113),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3826⟩,⟨⟨Z1114,Z5337,Z1114,Z1114⟩,⟨Z1975,(R Z6712 u64 64),Z1975,Z1975⟩,⟨Z2989,(R Z7773 u40 40),Z2989,Z2989⟩,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4220,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1121 u24 24),Z5363,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),(R Z6763 u64 64),(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55)⟩,⟨Z2994,(R (R Z7793 u55 55) u64 64),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z182 76),Z4472,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1350,Z5539,Z1350,Z1350⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z7000 u64 64),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R u14 Z476 14),(R Z4802 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5750,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2519 113),(R (R Z7351 u28 28) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3533⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5210,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1814 u103 103),(R (R (R Z6408 u28 28) u83 83) u92 92),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2745 56),(R Z7654 u24 24),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4285,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1144,Z5422,Z1144,Z1144⟩,⟨Z2136,(R Z6819 u24 24),Z2136,Z2136⟩,⟨Z3041,(R Z7852 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u14 Z258 14),Z4542,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R Z1408 u83 83) u92 92),Z5584,(R (R Z1408 u83 83) u92 92),(R (R Z1408 u83 83) u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z7117 u24 24) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3331⟩,⟨⟨(R Z534 u12 12),(R Z4824 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5854,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7513 u28 28) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨Z924,Z5232,Z924,Z924⟩,⟨Z1848,(R (R Z6498 u28 28) u92 92),Z1848,Z1848⟩,⟨(R Z2784 u120 120),(R (R Z7695 u28 28) u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4344,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u83 83),Z5457,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨Z2187,Z6846,Z2187,Z2187⟩,Z3089⟩,⟨⟨Z305,Z4662,Z305,Z305⟩,⟨(R u93 Z1490 93),Z5653,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z7227 u24 24) u28 28) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3395⟩,⟨⟨Z555,(R Z4849 u72 72),Z555,Z555⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6012,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),(R (R (R Z7578 u28 28) u83 83) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3672⟩,⟨⟨Z992,Z5262,Z992,Z992⟩,⟨(R u109 Z1905 109),Z6536,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2927 113),(R (R (R Z7722 u28 28) u64 64) u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4404,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z5515,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2237 u108 108),(R Z6882 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3198⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4773 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5714,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2482 u108 108),Z7314,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3463⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4887 u72 72),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1755,(R Z6168 u64 64),Z1755,Z1755⟩,⟨Z2674,(R (R Z7622 u64 64) u83 83),Z2674,Z2674⟩,Z3759⟩,⟨⟨Z1065,Z5301,Z1065,Z1065⟩,⟨Z1963,(R (R Z6616 u40 40) u55 55),Z1963,Z1963⟩,⟨Z2973,(R (R Z7747 u40 40) u64 64),Z2973,Z2973⟩,(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4235,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,Z5376,Z1128,Z1128⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6773,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2998,(R (R Z7804 u40 40) u55 55),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z195 1),Z4496,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1354 u92 92),Z5549,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R Z7011 u40 40),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u76 Z489 76),(R Z4807 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1567 29),Z5780,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),(R Z7369 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3542⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5215,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1820 44),(R (R (R Z6450 u24 24) u28 28) u92 92),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2750 56),(R (R Z7662 u24 24) u40 40),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4296,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,Z5429,Z1148,Z1148⟩,⟨(R u44 Z2152 44),(R Z6827 u24 24),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3048 u127 127)⟩,⟨⟨(R u14 Z267 14),Z4564,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1412 u83 83),Z5599,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2329,(R (R (R Z7127 u28 28) u64 64) u92 92),Z2329,Z2329⟩,Z3339⟩,⟨⟨(R u76 Z539 76),(R Z4832 u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5978 u83 83),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7519 u28 28) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩,⟨⟨Z931,Z5241,Z931,Z931⟩,⟨Z1856,(R (R Z6510 u28 28) u92 92),Z1856,Z1856⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7701 u28 28) u55 55) u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4360,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1200 u83 83),Z5462,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u44 Z2197 44),(R Z6855 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u39 Z310 39),Z4674,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1494 93),Z5658,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),(R (R (R Z7244 u28 28) u55 55) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3417⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4854 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1712,(R Z6026 u64 64),Z1712,Z1712⟩,⟨Z2628,(R (R (R Z7583 u28 28) u83 83) u92 92),Z2628,Z2628⟩,Z3682⟩,⟨⟨Z1027,Z5272,Z1027,Z1027⟩,⟨Z1924,Z6552,Z1924,Z1924⟩,⟨(R u113 Z2939 113),(R (R (R Z7728 u28 28) u55 55) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4426,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1299 93),Z5522,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,(R (R (R Z6960 u28 28) u83 83) u92 92),Z2241,Z2241⟩,Z3207⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4778 u72 72),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5720,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2507 113),(R (R Z7328 u55 55) u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z4896 u72 72),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1761,Z6216,Z1761,Z1761⟩,⟨Z2678,(R (R (R Z7633 u24 24) u28 28) u92 92),Z2678,Z2678⟩,Z3764⟩,⟨⟨(R u93 Z1082 93),Z5317,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1968,(R (R Z6628 u40 40) u64 64),Z1968,Z1968⟩,⟨Z2979,(R Z7762 u64 64),Z2979,Z2979⟩,(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4248,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,Z5385,Z1134,Z1134⟩,⟨(R u45 Z2084 45),Z6801,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3009,(R (R Z7811 u40 40) u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z227 65),Z4518,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1358,Z5567,Z1358,Z1358⟩,⟨(R u109 Z2316 109),(R Z7026 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3319⟩,⟨⟨(R u76 Z501 76),(R Z4813 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1581 93),Z5802,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),Z7383,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3572⟩,⟨⟨Z894,Z5220,Z894,Z894⟩,⟨(R u44 Z1827 44),(R Z6470 u24 24),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2770,(R (R Z7677 u24 24) u64 64),Z2770,Z2770⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4318,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1171 u24 24) u55 55),Z5443,(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨Z2171,(R (R Z6834 u28 28) u92 92),Z2171,Z2171⟩,Z3054⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4602,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1477 29),Z5605,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7146 u40 40),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3355⟩,⟨⟨(R u76 Z544 76),(R Z4838 u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u80 Z1648 80),(R (R Z5988 u28 28) u92 92),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2578 49),(R Z7538 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3639⟩,⟨⟨Z941,Z5247,Z941,Z941⟩,⟨(R Z1865 u108 108),(R (R (R Z6518 u28 28) u55 55) u92 92),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u56 (R (R Z2861 u40 40) u55 55) 56) u64 64),(R (R (R Z7706 u28 28) u40 40) u92 92),(R (R u56 (R (R Z2861 u40 40) u55 55) 56) u64 64),(R (R u56 (R (R Z2861 u40 40) u55 55) 56) u64 64)⟩,Z3923⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4380,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1238,Z5476,Z1238,Z1238⟩,⟨Z2209,(R Z6861 u40 40),Z2209,Z2209⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u39 Z320 39),Z4704,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1498 93),Z5673,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),(R Z7257 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3451⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4863 u72 72),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1734,(R Z6098 u64 64),Z1734,Z1734⟩,⟨(R u56 Z2647 56),(R Z7592 u83 83),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3726⟩,⟨⟨(R (R Z1036 u83 83) u92 92),Z5282,(R (R Z1036 u83 83) u92 92),(R (R Z1036 u83 83) u92 92)⟩,⟨(R Z1948 u40 40),(R Z6568 u64 64),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2953,(R (R (R Z7732 u28 28) u64 64) u92 92),Z2953,Z2953⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨Z141,Z4444,Z141,Z141⟩,⟨Z1317,Z5527,Z1317,Z1317⟩,⟨(R u44 Z2248 44),(R (R Z6981 u24 24) u64 64),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4785 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1531 93),Z5733,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R Z7337 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3503⟩,⟨⟨(R u80 Z758 80),Z5197,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u39 Z1770 39),Z6272,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2708 113),(R (R (R Z7638 u24 24) u28 28) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩,⟨⟨Z1101,Z5325,Z1101,Z1101⟩,⟨Z1972,(R Z6692 u55 55),Z1972,Z1972⟩,⟨Z2986,(R Z7770 u40 40),Z2986,Z2986⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4260,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,Z5403,Z1139,Z1139⟩,⟨(R u109 Z2121 109),(R (R Z6810 u40 40) u83 83),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3029,(R (R Z7817 u40 40) u64 64),Z3029,Z3029⟩⟩,⟨⟨Z247,Z4532,Z247,Z247⟩,⟨Z1380,Z5574,Z1380,Z1380⟩,⟨(R u109 Z2320 109),(R (R (R Z7096 u28 28) u83 83) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3324⟩,⟨⟨Z525,(R Z4819 u72 72),Z525,Z525⟩,⟨(R u93 Z1593 93),Z5814,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7501 u24 24) u28 28) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3594⟩,⟨⟨Z920,Z5226,Z920,Z920⟩,⟨Z1834,(R Z6488 u24 24),Z1834,Z1834⟩,⟨Z2780,(R (R Z7688 u28 28) u92 92),Z2780,Z2780⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4332,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1183,Z5449,Z1183,Z1183⟩,⟨(R Z2183 u108 108),Z6839,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R Z298 u78 78),Z4650,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1486 93),Z5633,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R (R Z7169 u55 55) u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3373⟩,⟨⟨(R u76 Z548 76),(R Z4843 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5996,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R Z7565 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3645⟩,⟨⟨Z955,Z5256,Z955,Z955⟩,⟨(R Z1869 u108 108),(R (R Z6528 u28 28) u92 92),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R (R (R Z7711 u28 28) u40 40) u64 64) u92 92),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4397,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5494,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2232,(R Z6873 u64 64),Z2232,Z2232⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z347 u72 72),(R Z4769 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1502 29),Z5700,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2471 80),(R (R Z7271 u40 40) u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3456⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4873 u72 72),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1750,Z6132,Z1750,Z1750⟩,⟨Z2664,(R (R Z7610 u40 40) u83 83),Z2664,Z2664⟩,Z3739⟩,⟨⟨(R (R Z1040 u83 83) u92 92),Z5295,(R (R Z1040 u83 83) u92 92),(R (R Z1040 u83 83) u92 92)⟩,⟨Z1956,(R Z6598 u64 64),Z1956,Z1956⟩,⟨Z2964,(R Z7742 u40 40),Z2964,Z2964⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4452,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1330 u28 28),Z5533,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 Z2256 44),(R (R Z6989 u28 28) u92 92),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3302⟩,⟨⟨Z455,(R Z4797 u72 72),Z455,Z455⟩,⟨Z1553,Z5740,Z1553,Z1553⟩,⟨(R u113 Z2515 113),(R (R Z7344 u28 28) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3521⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5203,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1800,Z6378,Z1800,Z1800⟩,⟨Z2731,(R Z7643 u24 24),Z2731,Z2731⟩,Z3827⟩,⟨⟨(R Z1116 u24 24),Z5345,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1976,(R Z6723 u40 40),Z1976,Z1976⟩,⟨Z2990,(R Z7774 u40 40),Z2990,Z2990⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4226,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1122,Z5364,Z1122,Z1122⟩,⟨Z2067,(R (R Z6768 u28 28) u92 92),Z2067,Z2067⟩,⟨Z2995,(R Z7795 u64 64),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z187 76),Z4486,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1351,Z5540,Z1351,Z1351⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z7001 u40 40),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R (R Z3312 u120 120) u127 127)⟩,⟨⟨(R u14 Z478 14),(R Z4803 u72 72),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1564 29),Z5768,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2520 113),(R (R (R Z7352 u28 28) u64 64) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5211,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,(R Z6426 u83 83),Z1815,Z1815⟩,⟨(R u56 Z2747 56),(R Z7658 u24 24),(R u56 Z2747 56),(R u56 Z2747 56)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4286,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1145,Z5424,Z1145,Z1145⟩,⟨Z2145,(R Z6820 u24 24),Z2145,Z2145⟩,Z3045⟩,⟨⟨(R u14 Z261 14),Z4546,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1409 u92 92),Z5587,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2325 109),(R (R Z7118 u28 28) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3333⟩,⟨⟨(R Z535 u12 12),(R Z4827 u72 72),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5855,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2554 113),(R (R (R Z7514 u28 28) u40 40) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617⟩,⟨⟨Z926,Z5233,Z926,Z926⟩,⟨Z1850,(R (R Z6500 u28 28) u92 92),Z1850,Z1850⟩,⟨(R Z2786 u120 120),(R (R (R Z7696 u28 28) u64 64) u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4350,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u83 83),Z5458,(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R Z2188 u108 108),(R Z6847 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u39 Z307 39),Z4664,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u93 Z1491 93),Z5654,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),(R (R Z7238 u28 28) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3397⟩,⟨⟨Z557,(R Z4850 u72 72),Z557,Z557⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6016 u55 55),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),(R (R (R Z7579 u28 28) u83 83) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3675⟩,⟨⟨Z993,Z5263,Z993,Z993⟩,⟨(R u109 Z1906 109),(R Z6538 u40 40),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2928 113),(R (R Z7725 u28 28) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4412,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),Z5516,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2238 u108 108),(R Z6883 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3199⟩,⟨⟨Z354,(R Z4774 u72 72),Z354,Z354⟩,⟨(R u29 Z1507 29),Z5715,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),(R (R Z7320 u24 24) u83 83),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3464⟩,⟨⟨Z724,(R Z4889 u72 72),Z724,Z724⟩,⟨Z1756,(R (R Z6190 u28 28) u92 92),Z1756,Z1756⟩,⟨(R Z2675 u120 120),(R (R Z7623 u55 55) u83 83),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3761⟩,⟨⟨(R u93 Z1070 93),Z5304,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1965,(R Z6622 u40 40),Z1965,Z1965⟩,⟨Z2975,Z7754,Z2975,Z2975⟩,(R Z4038 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4236,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1131,Z5377,Z1131,Z1131⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6774,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2999,(R Z7805 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z200 1),Z4506,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1355 u92 92),Z5553,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z7012 u40 40) u55 55),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3316 u120 120)⟩,⟨⟨Z495,(R Z4808 u72 72),Z495,Z495⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5781,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2524 49),(R Z7371 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3563⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5216,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,(R (R (R Z6452 u24 24) u28 28) u92 92),Z1821,Z1821⟩,⟨Z2754,(R (R (R Z7663 u24 24) u40 40) u55 55),Z2754,Z2754⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4306,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1160,Z5432,Z1160,Z1160⟩,⟨Z2156,(R (R Z6828 u24 24) u64 64),Z2156,Z2156⟩,(R Z3050 u127 127)⟩,⟨⟨Z270,Z4572,Z270,Z270⟩,⟨(R u29 Z1468 29),Z5601,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),(R Z7133 u55 55),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3341⟩,⟨⟨(R u76 Z541 76),(R Z4833 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u80 Z1640 80),(R Z5982 u24 24),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2558 113),(R (R Z7520 u28 28) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩,⟨⟨Z932,Z5242,Z932,Z932⟩,⟨Z1857,(R (R Z6512 u28 28) u92 92),Z1857,Z1857⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7702 u28 28) u92 92),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1228,Z5466,Z1228,Z1228⟩,⟨(R u44 Z2198 44),(R Z6857 u40 40),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z314,Z4686,Z314,Z314⟩,⟨(R u93 Z1495 93),Z5660,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2381 u78 78),(R (R Z7245 u28 28) u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3424⟩,⟨⟨(R u76 Z593 76),(R Z4856 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1723,(R Z6028 u64 64),Z1723,Z1723⟩,⟨(R u56 Z2633 56),(R (R (R (R Z7584 u28 28) u55 55) u83 83) u92 92),(R u56 Z2633 56),(R u56 Z2633 56)⟩,Z3684⟩,⟨⟨Z1028,Z5275,Z1028,Z1028⟩,⟨Z1943,(R Z6556 u55 55),Z1943,Z1943⟩,⟨Z2942,(R (R (R (R Z7729 u28 28) u55 55) u64 64) u92 92),Z2942,Z2942⟩,(R Z4005 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4428,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,Z5523,Z1304,Z1304⟩,⟨(R u44 Z2243 44),(R (R (R Z6971 u24 24) u28 28) u92 92),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3208⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4779 u72 72),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1527 93),Z5722,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7332 u24 24) u28 28) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3493⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z4901 u72 72),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1762,(R Z6220 u55 55),Z1762,Z1762⟩,⟨(R Z2679 u120 120),(R (R (R Z7634 u24 24) u28 28) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3765⟩,⟨⟨(R u93 Z1083 93),Z5320,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,Z6656,Z1969,Z1969⟩,⟨Z2983,(R (R Z7765 u55 55) u64 64),Z2983,Z2983⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4254,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,Z5397,Z1135,Z1135⟩,⟨(R u109 Z2110 109),(R Z6805 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 Z3018 63),(R (R Z7813 u40 40) u55 55),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4520,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1359 u92 92),Z5569,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2317 109),(R Z7030 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3320⟩,⟨⟨(R Z510 u78 78),(R Z4814 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1582 93),Z5805,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),(R (R Z7489 u24 24) u83 83),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3575⟩,⟨⟨Z906,Z5222,Z906,Z906⟩,⟨Z1828,(R Z6472 u24 24),Z1828,Z1828⟩,⟨Z2777,(R (R Z7681 u24 24) u64 64),Z2777,Z2777⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1172 u24 24) u55 55),Z5444,(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨Z2179,(R (R (R Z6835 u28 28) u55 55) u92 92),Z2179,Z2179⟩,(R u44 Z3055 44)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4604,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5606,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2334 45),(R (R Z7148 u40 40) u55 55),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3357⟩,⟨⟨(R u76 Z545 76),(R Z4839 u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u80 Z1652 80),Z5990,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2579 49),Z7552,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3641⟩,⟨⟨Z944,Z5252,Z944,Z944⟩,⟨(R Z1866 u108 108),(R (R (R Z6520 u28 28) u55 55) u92 92),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R (R (R Z7708 u28 28) u40 40) u55 55) u92 92),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩,Z3946⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4386,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5478,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2229,(R (R Z6862 u40 40) u64 64),Z2229,Z2229⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z321,Z4722,Z321,Z321⟩,⟨(R u93 Z1499 93),Z5675,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R Z7264 u64 64),Z2435,Z2435⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4866 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1735,(R Z6100 u64 64),Z1735,Z1735⟩,⟨Z2652,(R (R Z7596 u64 64) u83 83),Z2652,Z2652⟩,Z3729⟩,⟨⟨(R (R Z1037 u83 83) u92 92),Z5283,(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨Z1951,(R Z6570 u40 40),Z1951,Z1951⟩,⟨Z2958,(R Z7733 u40 40),Z2958,Z2958⟩,(R Z4013 u72 72)⟩⟩,⟨⟨⟨Z160,Z4446,Z160,Z160⟩,⟨Z1327,Z5529,Z1327,Z1327⟩,⟨(R u44 Z2250 44),(R (R Z6982 u28 28) u92 92),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4788 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1533 93),Z5735,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R Z7341 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3505⟩,⟨⟨(R u80 Z759 80),Z5198,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u39 Z1784 39),(R Z6292 u64 64),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2713 113),(R (R (R Z7640 u24 24) u28 28) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3799⟩,⟨⟨Z1102,Z5330,Z1102,Z1102⟩,⟨Z1973,(R Z6696 u55 55),Z1973,Z1973⟩,⟨Z2987,(R Z7771 u40 40),Z2987,Z2987⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4266,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,Z5410,Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R Z6813 u83 83),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3033,Z7834,Z3033,Z3033⟩⟩,⟨⟨(R u14 Z249 14),Z4534,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1382 u28 28),Z5575,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2321 109),(R (R (R Z7107 u24 24) u28 28) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3325⟩,⟨⟨Z529,(R Z4820 u72 72),Z529,Z529⟩,⟨(R Z1604 u127 127),Z5840,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2550 113),(R Z7506 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3596⟩,⟨⟨Z921,Z5228,Z921,Z921⟩,⟨(R u44 Z1838 44),(R (R Z6492 u24 24) u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2781 u120 120),(R (R (R Z7689 u28 28) u40 40) u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4334,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,Z5451,Z1184,Z1184⟩,⟨(R Z2184 u108 108),(R Z6840 u40 40),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3079⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4652,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1487 93),Z5638,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7180 u40 40),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3385⟩,⟨⟨Z550,(R Z4844 u72 72),Z550,Z550⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5998 u40 40),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R (R (R (R Z7567 u24 24) u28 28) u83 83) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3647⟩,⟨⟨Z959,Z5258,Z959,Z959⟩,⟨(R Z1870 u108 108),(R (R (R Z6530 u28 28) u64 64) u92 92),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2895 49),(R (R Z7718 u28 28) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4401,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,Z5500,Z1254,Z1254⟩,⟨Z2233,Z6875,Z2233,Z2233⟩,(R Z3183 u61 61)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4770 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5710,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2476 80),Z7278,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3458⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4874 u72 72),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1751,(R Z6154 u55 55),Z1751,Z1751⟩,⟨Z2668,(R (R (R Z7611 u40 40) u64 64) u83 83),Z2668,Z2668⟩,Z3741⟩,⟨⟨(R Z1041 u92 92),Z5296,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1957,(R Z6600 u64 64),Z1957,Z1957⟩,⟨Z2965,(R Z7743 u40 40),Z2965,Z2965⟩,(R Z4029 u72 72)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4458,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1341,Z5535,Z1341,Z1341⟩,⟨(R u44 Z2259 44),(R (R (R Z6991 u28 28) u64 64) u92 92),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3303⟩,⟨⟨Z459,(R Z4799 u72 72),Z459,Z459⟩,⟨(R u29 Z1554 29),Z5741,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z7345 u28 28) u40 40) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3527⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5205,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1811,(R Z6398 u64 64),Z1811,Z1811⟩,⟨Z2734,(R (R Z7644 u24 24) u40 40),Z2734,Z2734⟩,Z3829⟩,⟨⟨(R Z1117 u24 24),Z5347,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),(R Z6730 u64 64),(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55)⟩,⟨Z2991,(R (R Z7775 u40 40) u64 64),Z2991,Z2991⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4228,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1124,Z5368,Z1124,Z1124⟩,⟨(R (R Z2078 u72 72) u103 103),Z6769,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2996,(R Z7796 u64 64),Z2996,Z2996⟩⟩,⟨⟨(R Z190 u72 72),Z4488,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1352,Z5546,Z1352,Z1352⟩,⟨(R u44 (R Z2268 u12 12) 44),Z7003,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R Z3313 u127 127)⟩,⟨⟨(R Z483 u12 12),(R Z4804 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1565 29),Z5772,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z7357,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3538⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5212,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1817 u103 103),(R (R Z6446 u64 64) u83 83),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2748 56),(R (R Z7659 u24 24) u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3854⟩⟩,⟨⟨⟨Z35,Z4288,Z35,Z35⟩,⟨Z1146,Z5426,Z1146,Z1146⟩,⟨(R u44 Z2150 44),(R (R Z6821 u24 24) u40 40),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3046 u127 127)⟩,⟨⟨(R u14 Z262 14),Z4548,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R Z1410 u83 83) u92 92),Z5593,(R (R Z1410 u83 83) u92 92),(R (R Z1410 u83 83) u92 92)⟩,⟨(R u109 Z2326 109),(R (R (R Z7120 u28 28) u40 40) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3335⟩,⟨⟨(R Z536 u12 12),(R Z4829 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5964,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7516 u28 28) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618⟩,⟨⟨Z927,Z5236,Z927,Z927⟩,⟨Z1851,(R (R (R Z6502 u28 28) u40 40) u92 92),Z1851,Z1851⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z7697 u28 28) u40 40) u92 92),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4352,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1198,Z5459,Z1198,Z1198⟩,⟨Z2189,(R Z6848 u40 40),Z2189,Z2189⟩,(R Z3100 u92 92)⟩,⟨⟨Z308,Z4666,Z308,Z308⟩,⟨(R u93 Z1492 93),Z5656,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),(R (R Z7239 u28 28) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3399⟩,⟨⟨Z558,(R Z4852 u72 72),Z558,Z558⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6020,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),(R (R (R (R Z7580 u28 28) u40 40) u83 83) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3679⟩,⟨⟨Z999,Z5265,Z999,Z999⟩,⟨(R u109 Z1917 109),(R Z6540 u40 40),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2933 113),(R (R (R Z7726 u28 28) u64 64) u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4414,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),Z5519,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2239 u108 108),(R (R Z6890 u28 28) u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3205⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4775 u72 72),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5718,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z7321 u28 28) u83 83) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3465⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z4891 u72 72),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1759,(R (R Z6192 u28 28) u92 92),Z1759,Z1759⟩,⟨(R Z2676 u120 120),(R (R Z7628 u55 55) u83 83),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3762⟩,⟨⟨(R u93 Z1076 93),Z5305,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1966,(R Z6624 u40 40),Z1966,Z1966⟩,⟨Z2976,(R Z7758 u64 64),Z2976,Z2976⟩,(R Z4040 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4242,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1132,Z5379,Z1132,Z1132⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6794 u24 24),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u63 Z3005 63),(R (R Z7807 u40 40) u64 64),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4514,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1356 u92 92),Z5554,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2314 109),(R Z7014 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3317⟩,⟨⟨(R u76 Z499 76),(R Z4810 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5786,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2525 49),(R Z7375 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5217,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,(R Z6460 u24 24),Z1822,Z1822⟩,⟨Z2768,(R (R Z7665 u24 24) u40 40),Z2768,Z2768⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4313,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1169 u24 24),Z5438,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2161,(R (R (R Z6831 u28 28) u40 40) u92 92),Z2161,Z2161⟩,(R Z3051 u127 127)⟩,⟨⟨Z283,Z4584,Z283,Z283⟩,⟨(R u29 Z1470 29),Z5602,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R Z7136 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3351⟩,⟨⟨(R u76 Z542 76),(R Z4835 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u80 Z1642 80),(R Z5984 u24 24),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2575,(R (R (R Z7521 u28 28) u64 64) u92 92),Z2575,Z2575⟩,Z3633⟩,⟨⟨Z933,Z5244,Z933,Z933⟩,⟨Z1860,(R (R Z6514 u28 28) u92 92),Z1860,Z1860⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7703 u28 28) u92 92),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,Z3885⟩⟩,⟨⟨⟨Z87,Z4364,Z87,Z87⟩,⟨Z1229,Z5468,Z1229,Z1229⟩,⟨(R u44 Z2199 44),(R Z6858 u40 40),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u39 Z315 39),Z4700,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1496 93),Z5661,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z7247 u28 28) u64 64) u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4857 u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1725,Z6030,Z1725,Z1725⟩,⟨(R u56 Z2645 56),(R (R (R Z7585 u28 28) u83 83) u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3686⟩,⟨⟨Z1031,Z5279,Z1031,Z1031⟩,⟨(R Z1945 u40 40),Z6560,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2946,(R (R Z7730 u28 28) u92 92),Z2946,Z2946⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4434,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z5525,Z1307,Z1307⟩,⟨(R u44 Z2245 44),(R (R Z6974 u24 24) u40 40),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3209⟩,⟨⟨Z406,(R Z4781 u72 72),Z406,Z406⟩,⟨(R u93 Z1528 93),Z5723,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),(R Z7334 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3495⟩,⟨⟨(R u80 Z755 80),Z5194,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1763,(R (R Z6250 u28 28) u92 92),Z1763,Z1763⟩,⟨(R Z2680 u120 120),(R (R (R (R Z7635 u24 24) u28 28) u40 40) u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3773⟩,⟨⟨(R u93 Z1088 93),Z5322,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1970,(R Z6670 u64 64),Z1970,Z1970⟩,⟨Z2984,(R Z7767 u64 64),Z2984,Z2984⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4256,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1136,Z5398,Z1136,Z1136⟩,⟨(R u109 Z2115 109),(R (R Z6806 u24 24) u83 83),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3023,(R (R (R Z7814 u40 40) u55 55) u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u65 Z239 65),Z4526,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,Z5570,Z1360,Z1360⟩,⟨(R u109 Z2318 109),(R Z7055 u83 83),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3321⟩,⟨⟨Z512,(R Z4815 u72 72),Z512,Z512⟩,⟨(R u93 Z1590 93),Z5808,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7490 u28 28) u83 83) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589⟩,⟨⟨Z907,Z5223,Z907,Z907⟩,⟨(R u44 Z1832 44),(R (R Z6478 u24 24) u55 55),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2778,(R (R (R Z7684 u24 24) u55 55) u64 64),Z2778,Z2778⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4326,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1173 u24 24) u55 55),Z5445,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨Z2180,(R (R Z6837 u28 28) u92 92),Z2180,Z2180⟩,(R u44 Z3060 44)⟩,⟨⟨(R Z296 u72 72),Z4612,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1484 93),Z5612,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),(R Z7150 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3359⟩,⟨⟨(R u76 Z546 76),(R Z4840 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1654 u92 92),Z5992,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2589 49),Z7555,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3642⟩,⟨⟨Z953,Z5253,Z953,Z953⟩,⟨Z1867,(R (R Z6524 u28 28) u92 92),Z1867,Z1867⟩,⟨(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),(R (R (R Z7709 u28 28) u40 40) u92 92),(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64)⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4394,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5489,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2230,Z6869,Z2230,Z2230⟩,Z3158⟩,⟨⟨Z340,Z4724,Z340,Z340⟩,⟨Z1500,Z5691,Z1500,Z1500⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R Z7266 u40 40),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,Z3454⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4869 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1736,Z6114,Z1736,Z1736⟩,⟨Z2662,(R (R Z7601 u55 55) u83 83),Z2662,Z2662⟩,Z3733⟩,⟨⟨(R Z1038 u83 83),Z5292,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1953,(R Z6572 u40 40),Z1953,Z1953⟩,⟨Z2959,Z7735,Z2959,Z2959⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4448,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1328 u28 28),Z5530,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u44 Z2253 44),(R (R (R Z6984 u28 28) u40 40) u92 92),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4794 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1535 93),Z5736,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3506⟩,⟨⟨Z776,Z5199,Z776,Z776⟩,⟨Z1789,(R Z6350 u83 83),Z1789,Z1789⟩,⟨(R u113 Z2714 113),(R (R (R Z7641 u24 24) u28 28) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3823⟩,⟨⟨Z1105,Z5335,Z1105,Z1105⟩,⟨Z1974,(R (R Z6700 u55 55) u64 64),Z1974,Z1974⟩,⟨Z2988,(R (R Z7772 u40 40) u55 55),Z2988,Z2988⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4270,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1142,Z5419,Z1142,Z1142⟩,⟨(R u109 Z2128 109),(R (R Z6817 u64 64) u83 83),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3034,(R Z7841 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u14 Z255 14),Z4535,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1383 u28 28),Z5578,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2322 109),(R (R Z7110 u24 24) u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3326⟩,⟨⟨Z530,(R Z4821 u72 72),Z530,Z530⟩,⟨Z1606,Z5841,Z1606,Z1606⟩,⟨(R u113 Z2551 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨Z922,Z5229,Z922,Z922⟩,⟨Z1845,(R (R Z6494 u28 28) u92 92),Z1845,Z1845⟩,⟨(R Z2782 u120 120),(R (R (R Z7693 u28 28) u55 55) u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4336,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1194,Z5452,Z1194,Z1194⟩,⟨(R Z2185 u108 108),Z6842,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3080⟩,⟨⟨Z300,Z4654,Z300,Z300⟩,⟨(R u93 Z1488 93),Z5644,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7204 u28 28) u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3392⟩,⟨⟨Z551,(R Z4846 u72 72),Z551,Z551⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6006,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7572 u24 24) u83 83),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩,⟨⟨Z960,Z5259,Z960,Z960⟩,⟨Z1871,(R (R (R Z6532 u28 28) u64 64) u92 92),Z1871,Z1871⟩,⟨(R u49 Z2902 49),(R (R Z7720 u28 28) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4402,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z5501,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,(R Z6877 u64 64),Z2235,Z2235⟩,Z3195⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4771 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1504 29),Z5711,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2477 80),(R Z7282 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3460⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4884 u72 72),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1752,(R Z6156 u55 55),Z1752,Z1752⟩,⟨Z2669,(R Z7618 u83 83),Z2669,Z2669⟩,Z3756⟩,⟨⟨Z1042,Z5298,Z1042,Z1042⟩,⟨Z1960,(R Z6606 u40 40),Z1960,Z1960⟩,⟨Z2970,(R (R Z7744 u40 40) u55 55),Z2970,Z2970⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4462,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1342,Z5536,Z1342,Z1342⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z6993 u40 40),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3306⟩,⟨⟨(R u14 Z465 14),(R Z4800 u72 72),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1555 29),Z5744,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),(R (R Z7347 u28 28) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3528⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5208,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R Z1812 u103 103),(R (R Z6402 u24 24) u83 83),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2736 56),(R Z7646 u24 24),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3830⟩,⟨⟨(R Z1118 u24 24),Z5356,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R Z6740 u40 40),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨Z2992,(R Z7786 u64 64),Z2992,Z2992⟩,Z4211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28629 ok28629)
