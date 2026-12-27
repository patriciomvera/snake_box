import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s13683 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134705073340496) (lf 155653) (lf 155653)) (lf 8523341879) (lf 3522869) (lf 139646433263656)) (node (lf 1433735) (lf 1513262256791076880) (lf 3187075) (lf 8053751860)) (node (lf 10625756950164884619280) (lf 61029808136231) (lf 9060483124) (lf 1144026463994544204)) (node (lf 11879702695) (lf 2105589) (lf 6442876952) (lf 1103472078591655956))) (node (node (node (lf 1335435) (lf 828744804740546580) (lf 1335435) (lf 1335435)) (lf 175926223028256) (lf 3547567) (lf 864785692092792876)) (node (lf 1204243) (lf 12765570287955625000986) (lf 3489857543) (lf 7527136373262611120182)) (node (lf 55528894308389) (lf 2089199) (lf 100064887046198) (lf 6711672916)) (node (lf 12953460911) (lf 1153061708849987774) (lf 94561490010152) (lf 134701583253536))) (node (node (node (lf 581639) (lf 792723699739787300) (lf 581639) (lf 581639)) (lf 12027736546106338197510) (lf 3359067) (lf 1144008871808499756)) (node (lf 18143619751945) (lf 14832853197) (lf 105562176487464) (lf 981884781036519478)) (node (lf 819750800901554310) (lf 2023669) (lf 6845792267) (lf 1144034160576233562)) (node (lf 1499191) (lf 3326217) (lf 139646432870440) (lf 1103486373450989606))) (node (node (lf 11611021453) (lf 14765629642) (lf 3359079) (lf 105558753935412)) (node (lf 2214846487) (lf 53332689952801) (lf 94567060504620) (lf 1144019866924777536)) (node (lf 97318390292621) (lf 8523817079) (lf 9060679782) (lf 16443179016)) (node (lf 12886417590) (lf 3178785) (lf 119852807913512) (lf 16443179076)))) (node (node (node (node (lf 286739) (lf 999880487445102600) (lf 286739) (lf 286739)) (lf 140200686117039) (lf 3522871) (lf 918828887084269612)) (node (lf 7600842271574581133446) (lf 1728707) (lf 3416479) (lf 119853613269044)) (node (lf 3422904355) (lf 16040681643) (lf 6711312395) (lf 112156897706060)) (node (lf 16040452267) (lf 2007229) (lf 139646432870424) (lf 1103473178237517846))) (node (node (node (lf 7158066364012550996100) (lf 828753600833699860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1153027620231151792) (lf 3260743) (lf 864785694508711980)) (node (lf 10403094675) (lf 122610245001371) (lf 105562176487448) (lf 864791192066850870)) (node (lf 11544076450) (lf 17114718383) (lf 105562176782400) (lf 8053882964)) (node (lf 12953460881) (lf 2105537) (lf 94563637493800) (lf 1103473179177041956))) (node (node (node (lf 9739988966106397196292) (lf 101166210383910) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 13893214411) (lf 3539291) (lf 94564711661612)) (node (lf 10671579283) (lf 69825498701915) (lf 9060515880) (lf 1144014369366769718)) (node (lf 26940786647049) (lf 2023651) (lf 119853613269003) (lf 139646433280096)) (node (lf 11437512784544503578646) (lf 3211535) (lf 100063611633704) (lf 134701315129382))) (node (node (lf 13758472325) (lf 1695823) (lf 3309935) (lf 105561169854516)) (node (lf 4228112411) (lf 1585320401323032608) (lf 100064618266676) (lf 981890279936835648)) (node (lf 846773498580123788) (lf 8523800631) (lf 94560953106456) (lf 134703730999304)) (node (lf 1573049) (lf 3162407) (lf 8053751848) (lf 134705074077790)))) (node (node (node (node (lf 1138821) (lf 90162369658888) (lf 1138821) (lf 1138821)) (lf 864796144030826654) (lf 3506491) (lf 94566053478444)) (node (lf 2214731785) (lf 12544308438262509879316) (lf 3539325) (lf 6845890612)) (node (lf 15235063971) (lf 15168258218) (lf 8053489675) (lf 112158239916108)) (node (lf 8781505959783715651750) (lf 69826438225983) (lf 8053751832) (lf 134700241305622))) (node (node (node (lf 4630618117) (lf 999881586956828694) (lf 4630618117) (lf 4630618117)) (lf 5033746499) (lf 3178833) (lf 918828888426643500)) (node (lf 10000416900) (lf 990912328639266970) (lf 9060515864) (lf 918834386387435574)) (node (lf 56628540153895) (lf 17181819056) (lf 981896874993221643) (lf 139646433427540)) (node (lf 434227) (lf 3318163) (lf 1144008871808172072) (lf 1103486373316771876))) (node (node (node (lf 352267) (lf 104465953226814) (lf 352267) (lf 352267)) (lf 14698504387) (lf 3490145) (lf 1144008871808630828)) (node (lf 10403094669) (lf 14967070927) (lf 9329115176) (lf 918839883542921280)) (node (lf 11745468587) (lf 1859763) (lf 9060515936) (lf 139646433427556)) (node (lf 101717107859607) (lf 3326223) (lf 105559559241768) (lf 134702523875376))) (node (node (lf 1187975) (lf 7449747535) (lf 3252619) (lf 112156897542196)) (node (lf 6375858207) (lf 1859747) (lf 112155286732811) (lf 1144019866924875840)) (node (lf 3288719399) (lf 2023607) (lf 6711214104) (lf 134699569905676)) (node (lf 172626681348122) (lf 3178801) (lf 119854821228584) (lf 134702925742142)))) (node (node (node (node (lf 1138823) (lf 122052099178504) (lf 1138823) (lf 1138823)) (lf 9371810785588483047582) (lf 3408193) (lf 819749696892747820)) (node (lf 5436088337) (lf 52233044189211) (lf 3441023) (lf 139646433263668)) (node (lf 1351717) (lf 1957999) (lf 918834384642424839) (lf 1144026463994839116)) (node (lf 11215841098488869093392) (lf 1720444884026638398) (lf 8053882904) (lf 1103478676064174106))) (node (node (node (lf 11074183301) (lf 792723697592205344) (lf 11074183301) (lf 11074183301)) (lf 55531042021443) (lf 3391829) (lf 981879282807242796)) (node (lf 12282224791) (lf 6241869901) (lf 9329115160) (lf 100062001266742)) (node (lf 819750800901554310) (lf 811091) (lf 112157031759883) (lf 119853613351002)) (node (lf 12282388643) (lf 3178761) (lf 5637570600) (lf 1103503965503078436))) (node (node (lf 1400971) (lf 59928820162635) (lf 3424613) (lf 100062001020980)) (node (lf 120958896783500) (lf 17114587343) (lf 981879282806915079) (lf 981890277923520576)) (node (lf 1417261) (lf 958565) (lf 8053850123) (lf 16441933832)) (node (lf 9076653869361651925142) (lf 3195163) (lf 112156629106728) (lf 1103492971191943216))) (node (node (lf 1302667) (lf 14966972619) (lf 3449251) (lf 119852807913524)) (node (lf 14966841503) (lf 13134604257418382426148) (lf 119855827861556) (lf 981896874993287244)) (node (lf 7449468971) (lf 25233924212) (lf 94566053412888) (lf 1103492968776024076)) (node (lf 1564735) (lf 3391797) (lf 8053850152) (lf 134706147213380))))) (node (node (node (node (node (lf 548869) (lf 1103512765488545886) (lf 548869) (lf 548869)) (lf 106115691372719) (lf 3359031) (lf 139646433427496)) (node (lf 1695879) (lf 1728595) (lf 3219847) (lf 139646433132596)) (node (lf 2617548835) (lf 13208400242012121219142) (lf 6442876939) (lf 981896875664425036)) (node (lf 12819243183) (lf 2105565) (lf 6711312408) (lf 134702523645972))) (node (node (node (lf 1335443) (lf 8191029990041315360788) (lf 1335443) (lf 1335443)) (lf 175926222913568) (lf 3162439) (lf 8043645201829859950636)) (node (lf 1543675923) (lf 12765570287955624935450) (lf 9060122648) (lf 864791189650931766)) (node (lf 55528894341157) (lf 1958095) (lf 100064887078966) (lf 6845890644)) (node (lf 106114751766673) (lf 1153061708313116862) (lf 819749693805658152) (lf 134701985955872))) (node (node (node (lf 1237127) (lf 855785095276511268) (lf 1237127) (lf 1237127)) (lf 1663051) (lf 3391835) (lf 981879283209945132)) (node (lf 1269787) (lf 1810651) (lf 9060384808) (lf 100062404018230)) (node (lf 26940786663461) (lf 2007267) (lf 9060679764) (lf 8053882976)) (node (lf 34638307581975) (lf 3195149) (lf 100061195714600) (lf 134701315031078))) (node (node (lf 13758505101) (lf 120960038027404) (lf 3457383) (lf 981890277923356724)) (node (lf 4228128799) (lf 1585320401457348688) (lf 94564845453323) (lf 981890278326222912)) (node (lf 95119232770189) (lf 8121147495) (lf 8053899275) (lf 134702925594632)) (node (lf 12886417590) (lf 3244321) (lf 6443139112) (lf 16443179078)))) (node (node (node (node (lf 548883) (lf 792716001010696200) (lf 548883) (lf 548883)) (lf 140200686117023) (lf 3359035) (lf 94563637559340)) (node (lf 1187857) (lf 14698569923) (lf 3441021) (lf 119854821228596)) (node (lf 11208532131) (lf 15973761226) (lf 9060532276) (lf 112157031923788)) (node (lf 12819226791) (lf 1810621) (lf 100063611633688) (lf 1103478675795738646))) (node (node (node (lf 872488965) (lf 7010510426915794632724) (lf 872488965) (lf 872488965)) (lf 1153027620096901296) (lf 3342663) (lf 9371810775139363586092)) (node (lf 10403111059) (lf 999920078253867210) (lf 112159246352408) (lf 918834385179476022)) (node (lf 94569074278532) (lf 17114718415) (lf 105562176798784) (lf 139646433263700)) (node (lf 864788446912544912) (lf 3195139) (lf 94564442800168) (lf 1103475378200330276))) (node (node (node (lf 9740061023700435124228) (lf 101166210400294) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 13758980291) (lf 3277151) (lf 94566053838892)) (node (lf 14698143899) (lf 69825498701855) (lf 9328951336) (lf 1144014369366786102)) (node (lf 1400875) (lf 2023635) (lf 119855828107354) (lf 139646433427552)) (node (lf 11437512784544503480342) (lf 3244303) (lf 918839882200645672) (lf 1103503965637296166))) (node (node (lf 13758734477) (lf 5436465227) (lf 3482023) (lf 112155823800372)) (node (lf 6375596059) (lf 1859683) (lf 100059182432267) (lf 105559827939392)) (node (lf 846771849111306380) (lf 7986798647) (lf 3489988632) (lf 16442327048)) (node (lf 172627486720042) (lf 3260711) (lf 139646433132584) (lf 134706147819630)))) (node (node (node (node (lf 1204357) (lf 91262015504392) (lf 1204357) (lf 1204357)) (lf 1144019871287656622) (lf 3522875) (lf 1144008871808237612)) (node (lf 3288473609) (lf 12544308438262509764628) (lf 3359103) (lf 8053850164)) (node (lf 11476983971) (lf 7315693645) (lf 9329115188) (lf 1144026463994675276)) (node (lf 1450033) (lf 1720444884563640414) (lf 119854821228568) (lf 134700241387542))) (node (node (node (lf 4630814725) (lf 828753600967917590) (lf 4630814725) (lf 4630814725)) (lf 14161633475) (lf 3211601) (lf 918828888695078956)) (node (lf 1237015) (lf 1810525) (lf 9060532248) (lf 918834387595395126)) (node (lf 88858040197222780681601030) (lf 974947) (lf 112156629106695) (lf 119853479100506)) (node (lf 450611) (lf 3449251) (lf 100059182432296) (lf 134701180813348))) (node (node (lf 614411) (lf 8043708269824413548682) (lf 3514795) (lf 1144008871808794668)) (node (lf 103364428988556) (lf 17114587355) (lf 94567060111404) (lf 918839883945574464)) (node (lf 11611234467) (lf 1728691) (lf 9060532320) (lf 134700106678280)) (node (lf 105015642742935) (lf 3162391) (lf 105559827677224) (lf 1103486374122078256))) (node (node (lf 1302673) (lf 5302214727) (lf 3375481) (lf 112157031759924)) (node (lf 12819095707) (lf 59930162520133) (lf 112159514787892) (lf 105561170149440)) (node (lf 4228259887) (lf 206716307161204) (lf 8053391384) (lf 1103472078054785036)) (node (lf 12953559213) (lf 3211569) (lf 1144034160575987752) (lf 16442245188)))) (node (node (node (node (lf 1204359) (lf 101166210138120) (lf 1204359) (lf 1204359)) (lf 1144019320927797406) (lf 3440961) (lf 819749698234925100)) (node (lf 5436219409) (lf 52232909905947) (lf 3506559) (lf 8053899316)) (node (lf 29139809902627) (lf 69826438291535) (lf 918834384642424843) (lf 119853479051348)) (node (lf 11215908654132681310224) (lf 140203773386943) (lf 139646433263640) (lf 134702523695130))) (node (node (node (lf 73735) (lf 792724797103849504) (lf 73735) (lf 73735)) (lf 55531042086981) (lf 3424597) (lf 94564443127852)) (node (lf 18143619768341) (lf 6510321749) (lf 139647037456408) (lf 100063611879478)) (node (lf 95668720124038) (lf 811059) (lf 112158239719435) (lf 119854821310554)) (node (lf 12282388627) (lf 3211529) (lf 6442876968) (lf 1103512761596231716))) (node (node (lf 1663115) (lf 59928820162629) (lf 3457381) (lf 100062269456436)) (node (lf 990895282450497676) (lf 17114587295) (lf 981879286095626284) (lf 105559559405632)) (node (lf 26941055131685) (lf 958549) (lf 6845923339) (lf 134701180551176)) (node (lf 9076626847213796245654) (lf 3244315) (lf 112156897542184) (lf 134701986218032))) (node (node (lf 1433739) (lf 16040714443) (lf 3473785) (lf 6443139124)) (node (lf 53330676293657) (lf 13134604253569890156580) (lf 119852807651339) (lf 112156897607756)) (node (lf 4228243495) (lf 958573) (lf 105557411659800) (lf 134699570298892)) (node (lf 4362592311) (lf 3424565) (lf 139646433230888) (lf 16442327110))))) (node (node (node (node (node (lf 155659) (lf 792714901499052040) (lf 155659) (lf 155659)) (lf 106115691372703) (lf 3408183) (lf 819749693805723692)) (node (lf 1433759) (lf 6107603027) (lf 3375485) (lf 119853210615860)) (node (lf 2885984291) (lf 13208400242012121219110) (lf 9328918580) (lf 981896875798642764)) (node (lf 11745452199) (lf 2105533) (lf 6845530136) (lf 134700240994326))) (node (node (node (lf 1597587) (lf 101165002129428) (lf 1597587) (lf 1597587)) (lf 106115691389105) (lf 3211591) (lf 864785692898099244)) (node (lf 1812127763) (lf 12765561280206010400794) (lf 3489857547) (lf 864791190456238134)) (node (lf 88255274378863047984037892) (lf 1958063) (lf 100064618807350) (lf 8053850196)) (node (lf 12953460909) (lf 2105599) (lf 864785690750451752) (lf 16443179040))) (node (node (node (lf 1368199) (lf 101166076166180) (lf 1368199) (lf 1368199)) (lf 12175202411205714526218) (lf 3440987) (lf 981879283478380588)) (node (lf 6107160603) (lf 1810637) (lf 5637472267) (lf 100063611977782)) (node (lf 22542605918217) (lf 2007251) (lf 9329115220) (lf 139646433263712)) (node (lf 11437260579116744491030) (lf 3244301) (lf 100062001020968) (lf 134701315047462))) (node (node (lf 112711552868493) (lf 120960038027404) (lf 3539303) (lf 105559559241780)) (node (lf 6375612447) (lf 1585320401457348640) (lf 94566053412875) (lf 981890278594658368)) (node (lf 97318390243469) (lf 8121147447) (lf 139646433280011) (lf 16442228744)) (node (lf 1515702) (lf 3277089) (lf 6711574568) (lf 134703731900490)))) (node (node (node (node (lf 77978150488493595035746308) (lf 101165136265224) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 140200551833775) (lf 3391803) (lf 94564442865708)) (node (lf 1140957193) (lf 14698569875) (lf 3473789) (lf 1144034160575987764)) (node (lf 11476967587) (lf 15973761194) (lf 6845530123) (lf 112158239883340)) (node (lf 16040452263) (lf 140753864720572) (lf 105561169854488) (lf 134702523662358))) (node (node (node (lf 2483101701) (lf 855765297758978068) (lf 2483101701) (lf 2483101701)) (lf 4765294659) (lf 3195211) (lf 918828887621337132)) (node (lf 1220629) (lf 999920078253867162) (lf 9060384792) (lf 8043699250522946633782)) (node (lf 11074289796) (lf 1958065) (lf 105562176946240) (lf 8053899348)) (node (lf 1466419) (lf 3252619) (lf 94564711235624) (lf 1103478676735262756))) (node (node (node (lf 106507) (lf 101166210482214) (lf 106507) (lf 106507)) (lf 14698520779) (lf 3318163) (lf 1144008871808598060)) (node (lf 14698111123) (lf 69825364451407) (lf 9060679720) (lf 1144014369366933558)) (node (lf 3154485291) (lf 2023603) (lf 119856096542810) (lf 8053899364)) (node (lf 105015777091751) (lf 3260687) (lf 105558753935400) (lf 1103512761730449446))) (node (node (lf 7527046280383705464964) (lf 5436465223) (lf 3391859) (lf 981896874993221684)) (node (lf 4228112407) (lf 6913040483) (lf 105562176487476) (lf 105559962157120)) (node (lf 846773498580074636) (lf 2089207) (lf 112155286634520) (lf 134705073340424)) (node (lf 172627486720026) (lf 3309863) (lf 119853210615848) (lf 134702925643838)))) (node (node (node (node (lf 1335429) (lf 96760244731912) (lf 1335429) (lf 1335429)) (lf 1144019871287656606) (lf 3350935) (lf 7084369473998944649260)) (node (lf 5435957257) (lf 1826967) (lf 3383707) (lf 139646433230900)) (node (lf 12013887651) (lf 7315693613) (lf 139647037456436) (lf 112158239932492)) (node (lf 35737416605737) (lf 1720444884563640382) (lf 1144034160575987736) (lf 1103512760656707606))) (node (node (node (lf 10000375941) (lf 828753601236353050) (lf 10000375941) (lf 10000375941)) (lf 124258908455107) (lf 3244369) (lf 918828890037256236)) (node (lf 84022336846697872777953286) (lf 6510321755) (lf 8053260295) (lf 9371864823832450269238)) (node (lf 88859811084653856798556166) (lf 974931) (lf 112156629106699) (lf 119854821277786)) (node (lf 417827) (lf 3547567) (lf 105557411659816) (lf 134701180829732))) (node (node (lf 1155211) (lf 1679437) (lf 3375461) (lf 100061195714612)) (node (lf 120956615032972) (lf 14967070879) (lf 819749699509993516) (lf 918839885153534016)) (node (lf 11745452195) (lf 1108019663920054450) (lf 6845890571) (lf 134700240912392)) (node (lf 7010591510958326464662) (lf 3227927) (lf 105561169854504) (lf 134701986119728))) (node (node (lf 1433745) (lf 6375989319) (lf 3408249) (lf 112158239719476)) (node (lf 14966579355) (lf 59930162274341) (lf 5637570571) (lf 1144019866924908608)) (node (lf 7449485359) (lf 206716307161204) (lf 94561490010136) (lf 134702523580428)) (node (lf 1581245) (lf 3244337) (lf 6711672872) (lf 16442327108)))) (node (node (node (node (lf 1335431) (lf 828753600296828940) (lf 1335431) (lf 1335431)) (lf 1581121) (lf 3506497) (lf 9371765739143089799212)) (node (lf 11879456909) (lf 52232909840411) (lf 3539327) (lf 139646433280052)) (node (lf 29140078370853) (lf 69826438291503) (lf 100064886947894) (lf 119854821228628)) (node (lf 106114751783085) (lf 1153061708850118878) (lf 8053899288) (lf 134701180551200))) (node (node (node (lf 188423) (lf 101166210138144) (lf 188423) (lf 188423)) (lf 55531042021381) (lf 3490133) (lf 94564711563308)) (node (lf 13745439023113) (lf 6510321741) (lf 9060122664) (lf 1144014369366638646)) (node (lf 100066766635142) (lf 679987) (lf 112159515148364) (lf 1144034160576069722)) (node (lf 1387172460461703204) (lf 3227913) (lf 6711312424) (lf 1103478676869480486))) (node (node (lf 9887652990688889487364) (lf 44535388872717) (lf 3506533) (lf 100063611633716)) (node (lf 120958896734348) (lf 1144036915530023070) (lf 94567328907308) (lf 105559827841088)) (node (lf 59926672416805) (lf 958517) (lf 8053882891) (lf 134701314785288)) (node (lf 9076653869361651826838) (lf 3277083) (lf 112158239719464) (lf 1103503966308384816))) (node (node (lf 1695883) (lf 16040845519) (lf 3506553) (lf 6711574580)) (node (lf 53330676293649) (lf 107598678076771388835266596) (lf 119856096297012) (lf 112157031825484)) (node (lf 7449468967) (lf 893021) (lf 112155286732824) (lf 1103503963892465676)) (node (lf 8523358271) (lf 3473717) (lf 6845923368) (lf 134705073340486))))) (node (node (node (node (node (lf 548875) (lf 101165002031112) (lf 548875) (lf 548875)) (lf 140200686117047) (lf 3424567) (lf 864785690750517292)) (node (lf 1695903) (lf 1794259) (lf 3391869) (lf 119853479051316)) (node (lf 2886000675) (lf 13208400238163494748198) (lf 9060515892) (lf 981896877006602316)) (node (lf 12819226795) (lf 2007261) (lf 8053489688) (lf 1103472078725873686))) (node (node (node (lf 1597603) (lf 999880487445200916) (lf 1597603) (lf 1597603)) (lf 1153027620231151800) (lf 3227975) (lf 864785693166534700)) (node (lf 10134659219) (lf 122610245066955) (lf 100064618266648) (lf 864791190724673590)) (node (lf 94569074278532) (lf 17114718415) (lf 1144014369970962486) (lf 139646433230932)) (node (lf 11879686289) (lf 17249067201) (lf 918828887084204072) (lf 16442228768))) (node (node (node (lf 22541666230281) (lf 855785095410728998) (lf 22541666230281) (lf 22541666230281)) (lf 120410416455883) (lf 3490139) (lf 981879284820557868)) (node (lf 10404368998033136959498) (lf 1826911) (lf 9060483112) (lf 1144014369366736950)) (node (lf 26940786663433) (lf 2007219) (lf 139647037456468) (lf 8053899360)) (node (lf 11437512784544503578662) (lf 3162383) (lf 100062269456424) (lf 1103492970520854566))) (node (node (lf 11610988677) (lf 14765629580) (lf 3285391) (lf 105559827677236)) (node (lf 2080595991) (lf 12986944728738600452128) (lf 94567329103916) (lf 981890278728876096)) (node (lf 846773498580123812) (lf 8523800679) (lf 139647037456504) (lf 16442245128)) (node (lf 12886417590) (lf 3195173) (lf 6845792296) (lf 16443179088)))) (node (node (node (node (lf 1106053) (lf 999881586956746760) (lf 1106053) (lf 1106053)) (lf 140200551833759) (lf 3440955) (lf 94564711301164)) (node (lf 5435957261) (lf 12544308438262509879364) (lf 3506557) (lf 6711672884)) (node (lf 12013838499) (lf 15973564586) (lf 9060679732) (lf 1144026463994642508)) (node (lf 16040583343) (lf 2089087) (lf 112158239719448) (lf 134700241289238))) (node (node (node (lf 4630585349) (lf 101165136347158) (lf 4630585349) (lf 4630585349)) (lf 5033730115) (lf 3391821) (lf 8043699245025388494892)) (node (lf 46732801155093) (lf 999920078253801626) (lf 119855827861528) (lf 918834385984782390)) (node (lf 11544076420) (lf 17248936113) (lf 981896874993221639) (lf 139646433280084)) (node (lf 3691421747) (lf 3260675) (lf 94566053412904) (lf 134702523777060))) (node (node (node (lf 221195) (lf 999900283486847014) (lf 221195) (lf 221195)) (lf 14698537163) (lf 3440993) (lf 94566053871660)) (node (lf 981871590588432522) (lf 12913153249393756454942) (lf 8053391371) (lf 8043699256020504772672)) (node (lf 10994466657705893576714) (lf 1859795) (lf 6711672839) (lf 139646433280100)) (node (lf 105015777091735) (lf 3293455) (lf 981890277923356712) (lf 134702523826218))) (node (node (lf 81605370723245044590002182) (lf 6376005711) (lf 3424627) (lf 112156629106740)) (node (lf 6375596055) (lf 1859779) (lf 105557411659787) (lf 105561170116672)) (node (lf 3288719403) (lf 17114783927) (lf 5637472280) (lf 134706147213320)) (node (lf 172627486654490) (lf 3195179) (lf 119853479051304) (lf 134702925660222)))) (node (node (node (node (lf 1597573) (lf 12348293128) (lf 1597573) (lf 1597573)) (lf 1144019871287591070) (lf 3375425) (lf 7527091331768779194412)) (node (lf 3288604689) (lf 135254830104726) (lf 3408255) (lf 8053882932)) (node (lf 15235113123) (lf 7315497005) (lf 139646432870411) (lf 1144026463994691660)) (node (lf 35737416605713) (lf 1720444884563509310) (lf 8053850136) (lf 1103473178505953306))) (node (node (node (lf 11074117765) (lf 747687700647411744) (lf 11074117765) (lf 11074117765)) (lf 55530505150531) (lf 3342673) (lf 9371864818334892130348)) (node (lf 10256524826167014998022) (lf 6241869909) (lf 9060679704) (lf 981884780365381686)) (node (lf 88859811120685952352403462) (lf 974899) (lf 112159514984524) (lf 1144034160576036954)) (node (lf 417811) (lf 3383707) (lf 112155286732840) (lf 134701180911652))) (node (node (lf 1269899) (lf 44535388921925) (lf 3391845) (lf 981884780365135924)) (node (lf 120958896783508) (lf 140202699612367) (lf 94567328809004) (lf 9371864829330008408128)) (node (lf 783720904639398026) (lf 991349) (lf 9060679776) (lf 134700509380616)) (node (lf 9076653869361651925158) (lf 3277079) (lf 112155823800360) (lf 134701986136112))) (node (node (lf 1695889) (lf 7449862223) (lf 3424633) (lf 1144026463994478644)) (node (lf 12819095703) (lf 13134604257418382426180) (lf 9328820276) (lf 1144019866925072448)) (node (lf 3154468903) (lf 206716307161204) (lf 94564711235608) (lf 134699570200588)) (node (lf 1548461) (lf 3375413) (lf 6845890600) (lf 134705073340484)))) (node (node (node (node (lf 1204363) (lf 6493929535256949604372) (lf 1204363) (lf 1204363)) (lf 175926223028272) (lf 3522881) (lf 7527136367765052981292)) (node (lf 11812348044) (lf 12765570287955625001034) (lf 9060024344) (lf 139646433427508)) (node (lf 55528357437477) (lf 1648378493358686254) (lf 981884783653765174) (lf 1144034160575987796)) (node (lf 11879702701) (lf 1153061708850118846) (lf 139646433427480) (lf 134701314785312))) (node (node (node (lf 319495) (lf 104465953177632) (lf 319495) (lf 319495)) (lf 1468216364241534982) (lf 3539285) (lf 94566053740588)) (node (lf 18143619768329) (lf 6241820749) (lf 100064618266664) (lf 981884780768084022)) (node (lf 100067236438150) (lf 13651122103079349665842) (lf 119855827861588) (lf 119854821326938)) (node (lf 1387172460461703188) (lf 3260681) (lf 8053489704) (lf 134702523793446))) (node (node (lf 9887797105876965343236) (lf 100344827939107644646129676) (lf 3539301) (lf 918839882200645684)) (node (lf 2214846491) (lf 53332690051105) (lf 94564711235591) (lf 105561170018368)) (node (lf 97318390292645) (lf 2023543) (lf 9329115236) (lf 134701985955848)) (node (lf 9076653868811560468630) (lf 3293467) (lf 1144026463994478632) (lf 134702926594110))) (node (node (lf 1302663) (lf 1513254010252525584) (lf 3539321) (lf 6845792308)) (node (lf 10625612834976808763408) (lf 13134604257418382180388) (lf 6442876935) (lf 112158239785036)) (node (lf 7449600047) (lf 208914994790492) (lf 119852807651352) (lf 1103464382010146836)) (node (lf 69823350956087) (lf 3506485) (lf 8053882920) (lf 1103512764146368586))))))
set_option maxRecDepth 524288 in
private def p13683 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15060d585409183103c43e88aa91770b0412682aa916b10f423e8372887710ec148455b88ea0dca2aac3a907190a8e1d282a28a930a1c1564541809e014446042a38546155229cc19f1175143615b88b489c70ca4044441191620882151c50d06fa0a8c29c8411088e013c02982c309c514e61b6804f00a20c841cf81f903dd138e2a488b50a810a8e286837d06da013c029804d00a2156c18983150a72138c19081f700d60e741cf838d0ef20b1c0fc824d03de152420884470545143628682bb0a811436462804f00a214340f8c215036222840f848c785a60e82462c35d0a19230e190839e9183143445bc1b103e11116222847706e522d614282a49147061c451486f858a21ec0fa886e90cf0b041584241805e090424ac8670091124616882870555053e0ad814e891f0bc4460406d858a01b21d8c36f073902d60e180b5076204ca12ec285053d017e015825d009222d402f432f865e0e32244c32b0739121e190830e890709c41e3448181f2084223cc22d047d0c8e191808888df07dc0b5446b836207aa210c25d00bd0f460de83f90832087a0b1c42107a20ee40b1804b000608fa1ebc42107ad0f5645283d5018d11a61de804a88cf0db41ce43f381ce029445242fd90d20bf20a7c16f020a0fcc0a7434d86fe107c11041dd88060fda0eac1d5069a0772097c03f025d04de0be8136833705c40cd428184de0a02231c04d116d02de07080b6809700ec02540498076012217dc35905f50bf61ac82fc826700fc099414f80a2053a063c04f018d0906020824080bb013402e424580a6091211fc041047d04d601f813480bf013402f41bf86ba06fa149c35b05250a461ad8290837b0d740de428f86b60a3a17fc35905fd0bde1ac82f685f30d6417c445988f211ba203c479080d114e23c8458885f1224243442b891210ba210c4810855107e210841e88271084209440188421002228c45308a1111e2298446887b114c21e446188d6118a22dc46b08b510de24a8460882b105421b444d889a11a21f2c46707c90eae24183aa87cf120c1f3437f89220dfa246c48f06fd121e243837e891712341bf43af89160dfa006c3af00190eae1d5800c914f0d74453487780b221da129c05b04a501b602a806c8273011409c413d808a04f209fc045027d055e02c8156828301140a048c185de00a206ac1f302cd034e06a838b01a502d6074803f038602d245fc2dd08970a1c15843cd86420e8e1d283a2859f042c0c6813b808a04ea037c06f079a119c22582ce917b0f34037486788460ee21e3c06f10ce0f1a0cdc03b033510b6241842c9177069c044486f8112015406c419b828e066a242c06102d9066e0cd848487970f2c0374867890210c413f43cb87960ef402543d187a201ba05bc03b017e02da236c2e110cd10ae1e3806e825f04bc09a419b90de066a19fc48908da0cfa1fac3bd07e90a06170828087b701ac0b543d587aa0f6a0b1c4150855049e01b8163021a049a1e4c3c900dd219e037828110ce0f1a45cc1a502d103fe05f80fe916f00ec046805d009222d61de83c4816b029405a489186ae2242459c039006e0372206c1fd043d0f8e24b81ab8912103207fc03b0122038407f80b507aa0f8a04ec09d02ca06aa458c477083522be0fe83ea86eb0dd4456c37f08ea1224243437786ae0dda113c1e5044d110e244844288ef11e423b437786ee0a1415b8475052210e6244843891570d740d881be915306c40f64417843e102e20b840a914f06c40de48a381e6086a249c1b3040207b2238c495092622621f5c35d07d50fbe01b80d887d706c44514137807e0f341f5806f063604da1f6c14f00de0fb41f743bd88e20ef2452c03d016d228e0de888703d9228624a840a912f0d740de889706e90fce1f783f303310f0e24183c287e30fc40cc43b7876e0e5a44fc3cb00dd109e238842687e7120c1f9489d913a01ba1eac47107a922761e6886b01690f4e24083d287bb119c1ee43e989020fa21ecc48307b1108e240842287db120c1e443d787c204021e7c07303550eb603783cb075a0f5405b43b187ae119c1f5412f87da01bc1d883ce825304a400a812e890b041c09943f180de0fc424083c688130d8444a8394876f124c1db8215890a0dfa067c057019d084e10a808504250ed61da8408910f221c205487b83ea0b1443d489589260edc44a489b86c60dca44cc361072d2206440840a912f11d41fcc48907f10ece23b83b30836087a44ac47306e5224e0c9821e91230d841bb4417876e105a447c369072d223607d8220911708840e484170807125420143fb87f608841d9841a9113124c443c49507ed22160df811186fe04441fd488385820e32237c46f067d10ee23c843a888312542204881892a11ca43fc3b3080e072243ec47907f506860d481a1011121ee03180d890bb0d0c42e487983ea0e3243bc18702ad21d6160824d04c121ce171844f88ee11e4227487186d207fc0e3486f87d212041f8486d885221ae23383d690d30dfc22c811188f2122a087c10f02220d52173c2c905cd219e240843090cb0dfc10f848709121062431c2c510c307dc1c6485f868a21760fa82c50719216e1ab837505f211d422bc48908ad216615a82a090af1254249437986ae0de242ac35706ca0dda429c1b303f607aa0a0c113030a05021b9c35706e5) (ReplayFast.packedGroup 6 0x246a38dc2bb056a1c6a4a9c2bb056a19e24a8c11f0ad50c160988304921708ec147890b05fd0a2606b80d9006b00d40584235851208d2456c3571159239e05788e70851253e15e82bb0cd5253606180d6929702bc21448b586ca22d4147487390e60dca42cc28510b1159619a856491b70a1446d473585760adc39a469d86c61a720cac195043d252615d82b70dc5251e15a871c8d970d841b283630d95251615e82b50cd922161ae8884928704740de42a581860a924a0c11d123524fe448885b90b611d419d882487eb0cdc1fa453786c20c4c46b44558a6e115249ec2bd056a1c0a49dc123024216aa49cc123024216ba49bc66f05721a1249ac691056a1a22231c35708c51b4649a86d105721b8a49ac2b5057a1b3a2fac11d0be9232e3a282bd0e251ae61ae88ca8d6f1adc15a86b88c7318e415a863a92670d7421749318246249a1d9c3b306e50f4609181ff07a113ce18a842e88bb13cc22e45a5824604842d2492f84760ce2496c2b705761a1239bc2b705761cda495c0af037d24a61fa845480430d740104927823a1792492c1210b61248e15f848a92430bb41b1885a912707e4449491f823e16e21bac36106e915961ad8564923b0c64198491b835e06f248cc3af08a60bda465c8cb06fd13560c98166837f13540df49178242115248ac31302690dd61ae837490d321a417c48b7818622da489c0c301b10dde0578376922307a43d7490f86d207fc1ca490d815a030c06d4887910e11aa440c1fd11222204235490b887a11720dfc37308ea0fe421c81be908f211c1bc490988ea0de2222c28509a20d842224907859211c2482c3410719113e227837891a722dc44388a68823104442a433d86ae0d6c3404291834a23da086c10d025906fe148833d037d22b61b0837488c722b41bc4003812a000a210c03f11a502d60bd80b48337024c0cd426585820992047c08f0841017e047805e85030264140402b8056118a173c2b505cd23d607a88f491170b14445490383fe223a47ec3a711f924060278051116d23fe13e8189011123f6103852091f7047c18a8454827b060409f40138046004c096410b821604f21a9c35303b51c56396823b0e2923e625d8409096d0e4e1b0839291ef0ea419843b1842e0ec410848f584f20aa416e451d85de092c18542f786260bda09ac36305da14741b94071860204d2036c071001e01b244ac2c501b910ce0718470851f0adc142828e872722541c9412f820604ba122c245086523ce1d98378885b0d141a08296848b10b412248a5874a0e72070c0e101462292077c0ef114923c6160826291d70db425d4133820604ca238c471112104be0a1812e88530adc4754185830a22aa002c429084e21ac44f8005114923be17682f691d30d841c948e3849a0c2a445c06b04cd21e61bc847310ae21be0fe8898908f11d4412c3f90379208609088a689b7136c1bc4819875221e2407c0b1100f010c403480d856a0eda25fc3b9084608fa149c0af0525070e0e184be87a306bc1e84241845a0902294c4ed024214a21fac537037906661fa8198900f203c40c8807008602ec40648198086205c407c80f017e0304410480f904a02f441748098036003c05844e18086203c40c80bb1011134e0fb884689931324269811d02421382422c2c3071910fe21f88aa8a8b0114021820703a914f61c488e280070efc214823f00060122097c171025d11a607380e9111504d60be8134886b11a421a4523874a1222290c36f073d0f5616082470921029607380a501760f5228fc0fb0a0f10441bc44c98a3e132408e85068a3f048c08f84bc8a3b11d422b82f689ab0cd419b88e884cb093413244d1856a0b2414f448d83ee01ac0b4412b86ba0442010c3af10fa06f200cc01900b6015421d401980320794268853d0a8a139c00880210abe04ac11d811f1089006626a848d00321482279c43d051d123626a8019091910ee1628262803306cc1ab807d00f601e400c805500ae07d406c80d310de0acc16180ad087606fc200837f062e13ca246c35700aa015c29181f50a3a0aec246843d01b2034c16180ad0a3d137618c839489b711d41fc88aa89af06140df44d589aa0d940fa84dd09ae0aec1b984750872015402b80d901a60b0c05688eb09b523b602a801100b2008447148b980aa01640b4453788b60ff227ec1f31171044608888a689ef11d41fc88a689e70c5429b443b86ae13cc27b84fd062e10ea475c2850521147e14882850a3d23a614888e7837e10fe200843e91cb015402b80d891c704b40b548b980aa016445c48e180b6016424348df8356101243fc87f09310616200818491bb0ed423f4523862a148a46dc2c90541116622c849888770a1421d83ae8acb159414748d986420cc246bc35706e9061623f837282270614089813a91ab060446a4115822a045c1aa48d5821604ea469c17b01e2227a420c093012a210224ac367072911c623884728397125411f41c5838a0cdc0e548d1807202c2467c18304210eb601e83ac883721f420d4847858a01ac06e45638262211a22ac2ed05f110de21b845484bf0c4c12f42a38546158a466c06b02d9232e0d784010379159621e848c8a830b2415a82e48547150423a82a31122159219cc43908ae0bdc19c828e84bf08ec12f48c983fa07ba462c371052d07260d781ff0391)) (q (ReplayFast.packedGroup 6 0x1fa4156879b009e0e1c1c480d902c201ac3e78253020a1f843f2800d053a20c2055c78d06820d1c0ec87df02721efc0a28103016901c600d801f070e0e240d3819f00e203240444071815603bc29e81a503d2004c3d787e7012a01c2055c0ab01ad03be29e81a503d216d406087a480e314f401682690142008c0cf815900920ee41dd83c107a60fa420a827f065a04ec03887950f221e24180824080e301c43e180ef04ae1f2c13c87c680e30f9c016803b028a040c09280710fe608ec11b84c5075501c607780710ff2200c12b82790ffd16d60f487828a7b06941d6416b822623540b543ad83d21d8200bc027002e14f2005c3ad000a002c11f446f85ba01e404441118b6a16942e9408f86ae044203ec05500b211ba03cc07d00f2016c02b808e90630f74063407b80f601e400c8210905f0df430c482d85a6119a3c9c3630b091e3e340823b0ce909063c987910f1e0254120482588ae209419d82fa8127025404987da8b7716ec347811f0c1917d649d85f50c9106f619d81bc905724c441585a888cb0ed4232482b824218f2413c1e90f49117e4bd845e90470d8c4b6465b862a196a001c09500050b6616c8522903f016402d8310902f161c091859890171674057869a900b048427b430586d60c1226ac1fb10a6087c0a584d48cb7048c1fa43398672156a30cc12107e90e861b682db0741181610083650a4a23744484525826214922b3c2c911d1158610081b303d5035e1c4838701ad155e1b581310aa1154e2ff85bf024616ba293c11d023e1a5a285c50b0cb6047430c450b8242047c30244e9805a01221afc1f501b1045608a887683db06cc0f642e386be202c402427184ee09c417144e1849a219a0c6c18d027d0fd6270833307e9138642d83728333024c0cc804a84d709ac13f44a986b2235c199886888b311641cb449584f2094a128c25105550f2e0f981a512c507261b481c8845f0da443f888e801b08bc019800c878f00ec1e5411782ae045c185435f818202fc40f422386420c3210cc0930095078e02184e103c6209c05f882283c702f40608830838709c407e83c6810302041b8836d09290206285801b001e020425483710ac102062a984c70102070c25782c911d5070e1b8835f098e0dcc23f841f0a16011402180fb111a088c0f18817107a20bc0a381c281030b0c1af84c701020dcc23a81ab0aa60b1c1a582ad0186086407d855703f622a210cc55306be0dcc23f841f044207e416383cd06be0dcc23f841f044207ec1b885268103142c1b8808106da1452040c4e9098e020403f838f03fe086425181e301f620fa2b1c09b0445149e0fe85268aa70dc428585530036003c2b0c1e3101d154e2a9850b095211c40ff855786e2129a2a9c50b06e2078c2a9880711d5154e1b680ad06be0dcc23a83f9115614522a1c243061514960d981c68a1f030c249450b86da0dc428584958ac2143c2a1801b001e12dc05880af0a4a159c040807f008a086c455820107ee20ac416885706021252285c36d06e2020403f80450aa613a428a850b0436080425e81e50ac5154e1af84c706e60db41b881f50aa6155c23a84391132151c4a584ba8aaf0d7c1b9847507f214fc25780af1155154e0fa834105861552280c36d00860a1c1698296898f131c28085568aa306cc0fd81c68a0315442a9836306e611d41fc88210a0111a608c814b02cd038605d80e0879f0b0c1e741cb807a227205bc0df08d1001601e8004800700bc0244001817e000c43580b7001600040e544f386b213ca0d1c359085d06760d1819d01110ebe15c83ae89c70c9c27142098416082404449458592223a49bc945126d25be161896e9017030405d880a92df25bc158849101ea02224bcc9790ded265633d828f0d09264e0d8898283bb04740ee499182b6087a19bc337072d263e0ad846a931b052c235498b83fa07724c4c38501b9261e0fe81948e4f1c9c39282bd0dfd1c9e15d82bf0e191c063808727057e1c3a4c2c2bb0bd5260e0fe81ec912b033c05488948c43188415d862485d30aec174496b83d2075a1e7c0cd12d5023e45f82ae810b02141e740318062023a4c0c32d061903ce07980ce92ff06940b6497d835611aa119c23304a50fee1fd81bc853706ac19f829b03d90cf61ae833c92f7100445340c98192035a4bcc1fb0d9925660fe822083bb065420d88a68393246c0ee81c88e6f032c15646a983fa1aa20ddc361112211d41fc81fd1102229c0ad83b283730474453407592b21cda039c07500e6085a07fc1b90375028e05180fe837706ec01446a984021aa24bbc0cd056103de0c380f7042d1c0615d82bd0e01147e0fe851e92eb0b1c1c9443b80d610ea0f8c35d03e125ce0fe840892e307f40f544998586032c1584407880e12624b7c2c30555221e45381fd110d13de27b88909113222448748478362211a4b6c4f706e525ae14682ac8d3b0dcc448869c92d307fc20449678b260ae42c7496583fe087a48fc91f0c151c7638e82b705721bfa38ec71d057e1c1a4b1c3a904511afe15b86be91330b2444c43f587ea0be244cc3a908e6215c44c81f9044d178615d85e0927f0d8418a8123127d2586164859292bf0e941d0495d874a0e7a4adc3a50a411cde39b8726924b048c492495985760ad438f4925924a184a4abc2bb0c71255648188899112) (q (ReplayFast.packedGroup 6 0x3c23240ff801e03fa147c00f0a71068600781a08113003c0444029801e00a2144c45f05f10846190824d0422238c08b8349030e11b213cc00f03ea0b0c1d2832111c20e341a082d708da0824128c1a9066108ce10f814b032612320eac2bf04760754199833508ba0bda0f1c3bb0ab507661d28863001a23620c2c1f700d610ec06d8243054904560c38117030a045203fc48700fe088a0c2c34b046609e424440d3874a1272067c00f0516094401440a386aa020e007848e80ff0bbc24a406d90be22ea007c00f0986131c15d800f093e133449584bc80930c4c1d7401d823213da00dc0af0309003e00780a3003a0acc26381e5096e076425684af058a12ac14784bb05920d8422288ad04b221ca007c0a3003a012403f801b001e079405881d9019e0a24041820707160e0c02480d304520694036408389f2131c041807f03c61452144c0a303ca0764007801b0162007415984c7010601fc144853f051e151c0f1c2dd0592078a147c23f00910a2605781bf087e152a0ecc2c30039028e00d800f101e007425684b7058a0b0c25584af0146129c42a847508720a3c11d84b081470124041807f0a8a0b741a9404582861d72021c44f05c9007602481f500fe006c007801d051202c40f28807096e129c02184bb0a02033a021c60509650076007801b0162070402481f5043a010c007801d075204b402284c9071a1e043ce875b01461e1a022c049075201140d2829107960a5c0ec838d063207e447c804500860b8c05d8789028e1d5205dc0bf01761d4a14bc04905070c84148404983d2012209cc3e9077204e212dc1fb1322214a0eac3130671020618982ed1231012627684ad009213b4251404989da130404084c7096e0a0c163804906c612ca024c2bb10e60dcc23a84730872110c42b81d5097614042578285051e235c12d804909550a0e15d835b00860d4c14b84a705060a1c1b281af10aa12bc23a88b5085e0cfc17984b083ab01140218471120607e40ea84a686a701140218353118913b64048806898314ac29684c109da14a4411434f91c60d3c45d405d80ba082410b452583f6149446e889a854f17d42dd400b83ee059a003c73b05921d0a002c00b000e001213cc2a704f208ca145c28d051600a201bc037025915961788153061914f602c88fe8a4724942e080f3823e048430940dd81a6037416180f287e721b41f9416f80a205bc44f451d8a3a1c4418b864e8a3b0c541898634872f0d9c16483968a0f052c0f744e983da237c2ab44dd86c61a22262c2c910f109ee13d8252844308844588890897f0544187443f887e10a219bc1fd066e260a0f6c1fb03d902960fd81b3014a240a05ac119115d02ae05580b4893b0c8441643bb86260eea245c26d08f111b61d288c281ab069406a42d986da0b62232c28712dd10d6189890a886707cc4bf4431856e236a1a9c34b06a50ce615e823b06710fb62b288d687cf0af4189842e80930a7c121804887a70dac29242d785ae148a030c061013d0f160fb88cc877b02b44a643bb857e24ba182c2ed06090eb60fe85068647039421942eb80a20fb2154c83d106602fc40d429d85da06520dec12103790a06169827f850e22ea0dec35d09160dfc22d8401037a0be2135c2eb06661374186416582ca0d3c270422f83fa22b4448847108fe0b7c20f8958814b08bc24b849d07f206ac20f88ab12b202944c1426983420ea40b04245891e0c42000c26d00010176104805d09c509061b18896847f0c8447e4103820609b425f42378a4a119418242198642085e1b6895c83130c5c189864482af009c0ab81890a390846126848683b307641088815028a20ea108c1490286204a0ecc8391022051c41b41cb824225b20d3c35d10c9067e1928322832b08ec17b416b83fe06520b2c24d0621058e39a89470e4905860fa822882bf0e0c4c4414f8076058a015c02f0055049607281248273051c10c4005800a08fa092c26f08d9040e04a804a81df07dc03080dc81cf065420d894281af0c541898636819307f437940b58d9207ec37a40ab83fa080435340a181421854100862a814307f40fd861c813b1aa44bc408d85da0c1a038c2d505861cda02ec3a50741012616282608057025421a80a8802f025c0a7400d834a0eb40d281e90056005c00681a50f4a024401a85b501821f9c274804907820f4c20a805d05021fa202ec29501c21e32024c02d08620ee40488049050202fc3f482950f1900ae03880950712005c01681a502b207a4015805d078a0ef4025814502d61efa038c1a503d21f9a015c1e90ee90096122827e802f067c0d28017012202343ce809d0ee1005e00b800d034a056401289110f4e00ac3bb4025802e05943d94017802e05841a18980802f0694413802f001a0e1c1c4826700e21dec3b9815f004a005c02483c1082a0a043be80a104fa02a43bc825305520362054c25704d502861a1830c80e300340d28159122200ae0158025818223442da400d834a07a429e800d01221e92006c01b003e003429c826900e2029c3c680a90f36039c027853d00261ebc0508023070e0e240cf81a50f4a02fc05580d902c21f3c10b8211064e07043f581790395003629e8071014e1e3400680bf0f4900360438071014e1e34054879b01ce004c3d7853d007602840128023070e0d140cf80ab01f2) (ReplayFast.packedGroup 6 0xdae1b583670d99131e2a984070a4e24e430844af92c2167a203c5ff0a4e193a1d9c98f0765071e1b481c7080e223a22fc11901a909ae1d484ba82e3080430d41438baa07f4301413382e2050c099411188be0444333811d0c4d016e31e89270cf9015602a805b04c5088e19d822304d512ae1ad8922893f11d4239844310ae12ba244c8170af105de4258275109d041e083817705d50f9e221829e86b30d641f3446388c6178c15b85ec88c70ad42f0445d8b9a0aec2e8411f854e0aec231811f08b9118e243812108dd117609185b8879f15b411d856e85df0bbc2b481210ae90d7e3a582bb0e6101a6034826481030d6415f808086a71a4c15d868086731b7c15d86ee85eb127c244863a85df048c4a8425b8492045a125c9850bf508d632682bb0c8108664a4824a83cf054c06741a3833e0a42050c33906a50216445812900f6079c042887500f6084c1bc84750142210c0d182f510a102161d288d9010a233c10c40a180f61174050825b08c6196c11a4267858a01a4133425b88c624841fa893484971b6415a86da846b11fc20f8475035608d415a865704b6198a11ac47f083e11d40d5866504b619620d1c1a307b6196c115c92d12a619ea067c2c3079e033a0c3c24b05de08d203dc1870506061c1d381f500f60794115407b830e0d7c0d482d900f50d7e0c383a709560b140fa8229120a0cb41cf41878956061c03582c506be06941e588a30919130e1d4885c844f018c132418789560ea442e84c3030e089a261c4ab02520b140fa855503ca1fa43d287af054e0b843f344c185c20a9a113c1f5044d061e07c818704350ef645583bd115112ae2558283097d12ae25f81a5075203540b081f909820c6420484ab0835130600981f5034a1594096806700720372193c3270e2d12fe09480d489030c54240449d875207cc259444b881212742384065849a0b0403c828707aa112c45d80f504c6019416b819f097d12ce160824d11060d141a182ab10ce238c07a8329033d12be2b384b309a112b647188bb063225d2193c74903aa1cba111c14b12e1076e0ed822284a7034c12942af862a0c4c304425187520942092c099024909a61938268819f0abc06740d581aa0b7647082dd094d12ae38084ab03c7078c0de85de83c7078c2f581d50bf512ae18985df0242211a0f1c3130c3103560f1808f0752069406a814b06f2058423a81f912f9078e0f18699083719dc34a81d50d050eee48e856683c7023c079c1a5095d023e04781e301e6035c32d86190b6103ce04781e301ae170433b80f30d2a0af4254431789e611d20f1c89108ea023c0f1893f100a12ac26041e383c60eec448847508ae23ec20d84f283c70d8430481e30c15023e18b80d70d321804328811d1196023a18bc4c3112211d41fc84ad062e22b40dc8671057e19f218bc89108ea0fe418b81b90ce1130e30786330c7a0afc4958576877712ac4488475095a130449f85b9077616da260c5a70b4216a415f8932895b176c2f282bf095912f611d82fe86730ce441783e8895f0ea40b081f908120c6447b44ab895e12aa157c05700b60aba25dc1f5108912de0c988f289670c642a144b186de11b2257c313062a169a256c3611122235c23a84ab09e60c4c2d344ab8b5a0c5c2ed44878b560aec2d441db85de0c840ed8486894f0c841d28330893f0af415d862c892b10bc202855684a70c841d2836d04a6086217bc5d30b9617440ea85cc84a7094c17b839c8903047c24740818476020217ec35905f90326064875084a70e94190825308d90ec60fd858a84a712041ce40d781ae127a0edc3a5092a094c1d180870761061e0c78187061903de07b81da894707b40b28852822b0e94190836d01a604541ce41658296030c0b2449f8e260c5c328449d858e124618c834e890b08040fe86a082af0bbc0ab8484891f0d64434448584960c420afc24f092103760af80dd0451020e186830f00b6020a15cc57d057215fa214c36f12bd061621480ad03090f360fc83cc811301f41478485011110ee21d871b056e1cca244c2bf0c6111be30582bb0c19119e090891a842f0de423a83f90371063609e818d0661062e09f818d0316085a0ccc147033111960fb84d488bf1694088811f0c0d0e2e1c5869481230d8c29240018122000211bc36b046d117605583150141113e39582bb0e89111632482bb0c7910fe35b82bb0d7d10ee38d872086a70d4c2f182bd0bad106e33982bf0cfd0e161c28166833305c40cc42db85b6119a1aac6eb05761b7219cc33906aa1c221f4c94f0cf60afc33743658de20aec37040af86ca06bc05784d687b7255c31c82b70c850ee608983b886530194131420d841a0ca44ad43b9827606040b343af8bee0aec2f3438b83fa19921aac2bf0e4101c61438070822f045c187435385760afc2ec416983ee00de0b3803702d10d2e1b082b5059221ca1a4c8a70836103219cc2bd05761bea102c20501110cd606181f701b301ac16280d886670b244064185858a061217cc1b1125104561d28321022a11b217bc18700fd0bce1b688c6822b045403f407b840e01ec10442e5815a134a171c1f707b50b760d4805d85b20172007c00f0a790a2e007828a848b003c1224269801e09a20cfc00f033d0176007805c85af003c237419d801e0672104c00f04110a9600784e2852f)))) (q (q (ReplayFast.packedGroup 6 0x26340b3418586260af40de4177805215cc0bb85710ada0c4c2b783cf07d905de03c85710ae6196c172856882d700d44534169856e09720b2c357069903760fa80dc811307dc044412f812e04ba0b1c3a104d104e60fe8222826700b409c8132825f06bc48789030d7221c413b80e5025d04f6361874903fe1bb2083c0f70d26041c050c69301ee0284347410780f61a3a03ac439088601d207bc6910cca04d40ac84ff027a1a541b386930d3a11d4239847f0356215c201841f01ee196448789030636256420688530aa2039404b810681ef04f4349869d08fe107c23a81ab0d2a19941c58409043e0c640c981630d2a19940a5811312e206b40f4837101ee25aa0b1c1350aca05a209ec69306c6017c1b9847508ae04f4337829d0d1d04f634981350a0a0b14347813d0109055e107828e82ab11b444984a6827b0dbc23684a704c2083c124828e826b1a4c30681350d2204f43474135862a1a3a050c23f0d2204d4176815506c60d5c28284ff0a061a5434e847508f611840ab83150c1a1274342805f050a08e411e833f036a06dc1d58291084a0c641c980a10605055e490811902aa0e0c15341558cde1a4409a823b00bd050601488ac827b0a9c49041358d2614141b18135062a0c4c1b9860d0cde11d424e8439132904d609a8692824704842f8411f8b3203ce0908572814f0d6423a40798b06161c07980790b1215d418a80a7024600d425440f3823e03cc0698588823f03cc2c480a70afa0ae4189879311ad03ce079857b03fa11c408f857f0592160208fc0f30af607f425284a1023e22442388221063211d423f82c704ee039420f834f081a15f40ba809706b20f5a079c07b007a03cc2c441238afa0af42c040798b0e224423a84570aea01e42c2411f8b0e25cc2bd4101860a10dc47740fd8ca607f431440e186e225aa06fc50b0b66168c09185c681b7148c3008651023a1a6201ac2ef0069034607e856305d102de142849e814f129c0538587010a160a05ac1310001029e1968193074a23f429085870af607e447940a1859a11e203cc8fb0ad501d6142818480df13dc448811908ea06ac16281f700d6036c171406d828204f40b3405f8e4a19ec390872306c6072c2f1403d840e0f2a01ac5770b0604742b8403186c60daa000c84d107a2124000882900620a54425883304da11e443680e0806320f442680990062213c07282e102020f84036884880032134000881a80070fcc24540018062212400183bf07ca20f404c805f103a034441a80df02020b84000884e806320f440d803d018220a415480a7006200d440e403182ee212c4248479084a0f0c018884c80db108c245884a8003212c14a8001106500f614a82a8805302840b18281014200a401e8217023e113a01ec06d0052070405a815900f2086403a81fb06d206cc0aa856103da01440a680b704560f4409183fb032e25540e4888905be09dc14c803d00dd05560368219005202d40d5841902d6118a03cc029014201b405a811f06ca01e4251840f08a623ec125411f849a08040b28319069e0c3c163814b111e0f8c2b040298052028405a8159087e084401480b503ce047c0fe839503ba091a08fc02900da10ca03cc74905761cba014c11f0052089a034c123051100a61598079014202d40ac8157049a0a3403488f1048a00a40318155052d08d60fe844a844f047c10bc07500da086405a8463045604744c5411f842e0a4c113837d023e0be405080b502b2084421d4217842e0ebc1b1837308ea06ac1fc80b5042e118c113806d08ba229c1d981f905a610a2113c0a1050208aa10bc0a1016a056410b82110455085e10b80b480db01b411a411f816a056408f82a70576016a036c16304c60e9c126822700da217442f830b06221264007426382c60acc03c83a90986217c126822711c612640cf42478cb20aec32a40b5816a058e0b18353087502d605a824704c60acc141807909390996035826484c710f4243846f105e1112123c0b5046b1c9c11a847507f20fa422f88a6816b02d4050423586f21c9a06dc0db029622da050c0a10e4d02d612380b50469091e17a8235051601ac0fb82b311da098c08c83c5048e0d4e1be835484c70df41fa826512a5091e131824700e20a3a17ac23505ea02d219cc193082e07aa05ac163016a0a041af40b5867207dc15980b506a50bd611a806b05ea099410c43558456186423142f5846a076406c82e50d2903660fb889103fa11d423f81ab083e03641aa821e85170a2c17a82e50d1d0d560c980c30a0e1232172c2e509b50bd615d81d906a90a2e39482bb0e8500a61458977005108d611a83db04220bd211ac43d07b60bd4310823503fa124c16384910811124e21e88790c4110f631f82bb0c950a36066828d09c10d560fb82b306aa113c05a867c88671a8c15d86a4872b170c15d85c483cf1af415d86c682db07dc0b6816700ce079a0b2c36904020e5424b81ab0ac2059424943d187b610ec10c822b087e0f4403a420b84160e821c1c06b086503be1c180ee87ff0d741bf8413025604640d3846b0326052c005423389a602b445583f707f2228420c823308d502d60fe806b016a10641fc81ab1156243445440b5881a064c06c83c5018602d2149c69b099222ac1ff843d0e5a16743a382bb12960a4c39f874d10ea1c52264c80b0e59) (ReplayFast.packedGroup 6 0x24440f4803502221e9407d82a6802b0d0c0d48015103e017200ac00d025200541a083470046006c263875b0f521ebc01d82250f3a077c3d8817b052a1ee408f87b68037003400a8129097e095400d875b0f521edc3d7803b065a025411287bb0f3a1ec40be80ae8037003400a802301b6010c00d882b123d006e0218015007e011c00d8000808f003400a8341068e08940ef801b0f3e0a543e484c10f95006e006803506c205140e4801b0b4100fe00684bf04aa00fa021c00d097e095400a8043007f1d743b0803f044a0cb43ac87630ed61dbc04c832302f60132021c00d006a016c1b084bf04aa00541a083470076010c11281df017201ec0238145065a1f043cf87cd0f9205fc057c0e3009901ee00684bf099616f40d0837707aa17ba021c341068e075c00081f9028a10243f183010bf9008e09481e50ec21ebc00084c701be00d40a2807b0bca02bc2de4015801a23540c0813f0276005401180b100861d6c3b0803503a21d5405d87588087003405e805306f211d41fc832d008607440e982950f5e1fac3ef87e90722036a021c42d058e00a40ab812f008602fc060877e817b0034263804f0f5e1e0406080bd03a21e12069c1fd069901de1ad82c9050a1162031c1fd0779014e029801906da0e94190846d073a03e446784a680a7014c19088e105b20502029c01906da0e94190839d041a0de423f841f08ea110c0298155026d014e190811704860b1c0b480d300a500f6195825a80330e9c1058077097e09e403b8063007a0062031c1f510f6018c44a4077879613f40b18077054a0a420b2c01301a9058e0ce8061041100f601e88fd040e07d41d384bf058a23940b14157854e05320a7c3a7073e0944104414d914e041a0a0c3a50a42055c198413d82da0b0c038815f051d04de2e686dd026e1b7c1bc847507f2229c330413782421982097c16b00f101360268482824b01340a7411f809a0492086c04d078d042e026842081e7013445e40d1809a0f22067c04d113d0316026813680db042c036408580a2014e029873b00520a4c19083a505b20b6c253854d051e191c0de85f080a70b74029401980320172029c085018a1a1c06286e5108e04643818733127a1ce41b1837311ae11d423f81890356107c0fb84d500a61b02062c0c50d9e0c4c36888d706c61b9a062c0c5036200141b7820d08da076c0fc814b0672129a062c66d062624dc26e88d6810b031433180850d120dbc44d847f083e0552062c1b1018a1b9437382410242173a062c053010b0214048c6c10e7202442f7405386de11b425381f9096d014639e871f0be61a343a0882f12561652027c59900a2165c027858f057a01e4189812a809f01e408f804f0af205dc03c88a707fa116c14988fb0b31013e2cb804f0b1a0ea403c84b903e6069425982830b2612bc2c888a707ee110442c80c3091a0f1416283ef021901462cc80f300f1013e027805312ce163c03c80510b31014e03c80530b3e0c8406281d90af207742b940c583f2256c1d84053809a07f42cc80790362013c2c984b5046615e42448315115e229c44383fb069204ac14c80c507ee053404b82b510ae0f5c1cc831b0525013e2cc859700f2013c2c782bd00a30c4c079812a809f013c140859e809f15cc03c81fd0362039c2bc804f0466163a027c04f06261662027c07903fa06c40738579009e07f41ff8078809f0af42cb404d80a6033c0d5804d009e014446481ed03de145c27581f90961033e0d5890080a711d409e404d81a2013444d82a2809b04bc23a814103560594026890109e90136068807b035608fc1d4842b09760d141a1804d1202034428b84ad09e10136029804d019d05060a0847482cb24042844141888606ac480804f00a613d428684fa825f04f423a81ab025d04f61bc80d0823b102c20640d18a2204742728559009e014406880ad09a614ec15e81f10626157208ec04f00a21444469811d099d04be48084ee81d303e416b40d191822402067c02904bd00160e58005019e034418981c911362454490847508fe08ec08c81ab083e050432084650d79034606780050396021419382a300520c4c03d80d10d8604f40838357034e0dfc10a8165076a215c09740d186260dd40ea867e819f00140e5807b019e1bc40ea86e0819f00a429b800580f6072c04280050dae1a84369860505ed00160f381cb010a072401480050d6a1c5c44d847507f219dc23385de800b021410180050dfa1aac44d81ff08ea11c40d582c70592080437c4005810a01ec448847508e611f4221885708a2001435885190a36033c356856708620d2c2a08397063a03a40e140cf912211fc20f8485081211c4206808d86320b1c0c98565019d0016365896906321594448847310ae240c16582c708fa114413881ff128a11fc20f840308f61184042841101a2259407d819302ea033c38285310a5e0fc4098808d000a0712067c1f7058605b445980ce840718dc30b889103fe11d423881ab058e0b2431782018586143c2a441e783960214387805f010a1abc0ff85330a6a1c2c44d8471081211fc13b831d083e087c110809701ca0f5c0578106839701ec0428252839300a418b837882a7080c102412d825a009e01382f102a60c3413d8310837b0bb424041af840208da0d6c01311a1065e1ae81a702560dfc0c981190826)) (q (ReplayFast.packedGroup 6 0x19dc1d481a503e60de42398857005e00241dd80a08033115c41282fb05fe0bb41898672802f002c172800b00320de423a80f700960e3c026801700ca0022026c0d9026d012e00c80f700160de423a82650012005c34181d90015006600581f30031005e15a80748017005c00540338752008e0fa82c50045003e1558008801700cc0e4800b00960de4484800f0392184c157822f026900ce019800b809e072400580530c55002e002804f06f211fc20f890900160724026404f8392013c07b8607098a08d4004404f86f224241fc81b1114e20140018110809b0fe430988210b61003e1fc83570362229c410800301ae003c217404b839218941bc80a70c3d010618984bc801f18dc15f8640800f1a5c0d880070012013c4738728800f0b0c00786f3067a1a5c00380410e220134064804b057e1ca2026c0410e22001c038800f0de61a5c19e82c30abe0b4c3a182bd0362013402d888503f202b417983a301de0a92020c007001e1bcc34b833d0586010416983cd00b700a402540418d2e003c3798751019208cc327800f0de61a5c0fe81b101ce17fa003c2870d2e003c003851d0502016c27080c901860102003c00f0de607dc01783a5000e1d4202dc743009a08443a84057805e07dc108851c809706c4432812b00960dfc450840103d60ef40ad81f70c9d01461d48042809b147438882bd0d2e101c09540078e8601340034045870a05440444007808a1c44014833d0e5207f43a1895901a6106420e844308a201440048007050a0a7c12c82e680a306ac0fb855f058601c40af828f0d2e06c41fd846908d501160fe804480831bcc020823307d60574327404d81f61662025c35d0429011e0fa8014808b08cc34b404383ee00ba020c11d1325000600088608077000425d40358002028a019c001022900be0008844805b0004197402b8002218a012c001021d008e000838c803b0b04004401b8642229200cc2c5002b00042aa400f800209aa006c1f703fa065a004c00d0012014c028400b86de0552004c00d0012002c048800b001e1b92005c00d000a0026006837908fe107c239885708f6118423a81ab03820d84007800b002a188c26c83ad081a25cc43780e502ea025c13b801901a20bac1ec80090212031c4c14015801a0de400581c908ea0fe400786450dca1a1c0dc88a70362000a005c00d06f211fc20f847310ae11ec230847503560fe40e0836100360eb4206897310de025c072819302ea09dc00c814b0016046445380148037003400786e5026e1b8c0ea888b0d9d00660fe897103de0cec0db81b5018e0f7c1ee844d018a03cc18f8041060d0056006837908e6215c23a81ab08ae003c34386630cf207f406c8223032a19b2009c89108fe107c239885708ea06ac4c98881075a21bc206897301d605e404b827705d5003e00083a9001a004c00a801706f211d422b8863001e19e414e866c802f000400b4015800207d43448015001f003400c800f00a1005e0fa84bf002b0b142aa40138d0e0004006801900a207d42aa82c5001f007406a400d8d161cec091868b001a1c1c39d831302561c74006c001058a206404286e903fa003432382330d15003634580850dd207f40ee85f0800711fc20f847503562564206801712e100060068381066200b400d80f9001e00ec0068387063209f401a839b031e22fc184821b00e6070410e80030ec21f44000819b0f9d000e10e81c10036003c00681cf000600543ed87d70faa1e643d180230f15000e00787670eaa1dac3b2875700861d64001801311a202ea00ac00f007600543e287c30f921e7c3c48797004702fc0014015828e04cc0cd8177002a1e8200dc01b00760d1c01280e10065006e00d834100760d1c011896b004b00341c483810451008e1c4800d070208a401f401b801a129a007c00f005a003425388f4801f009401d800f0046006c006809300960f0420a802b07020cc418c81590076008c01682c7052a05dc01780150f39003e022802d01ea049c016800d07020cc404f800e804b00b407a805706861d9c3b4827304620c2c0cf808b0ed6009412b8764808b0d0c1884043805a0b1c00683890eb6059c017403f813a0014055403b805a0b1c006838907020cc41678319031a044c0b3802f0eb61edc3d687b510821eac3d7803b04da07440e687870f6203b40b7842709161eca017c4c700a600ba01ac39b031e03a2019c1e10fbd00be1c980da8057003401587d503321f0a015c00d012600ac0cc87c701521f22016c02f0ec200bc01987550ece01043b5876d04de00b43b2848b084e07940e781d1007e1d8a017c00d07020cc4049842d006a003402187e30fc21f44116802f020605240a387af059e0002021c00d03ca073c0e880430fe61f543fb87ed0f8609b40b980f1028e0492021c00d005e010c3fe87d70fde1f1413780f102e6051c0864043805e00ec006826d091608b42138103008600fc3ee81470f95010e00687c1028e1f4a01fc00d01e2042c06781730f7900d6006809310021f9c3fd827503ca1fd40e781d108f21fc43e48427021500ae00687db0ebe00ac3ec4033816610b2016c00d0126026c3af4023804600b43ad81470f5100b60a48044804700343af87ad028a1ef200dc01b0eca00cc3ad401b805e00b43d94015818202fc3bf81ad0f0d003600a800d0252) (q (ReplayFast.packedGroup 6 0xbc00780090086010400c400b83f607dc0028013000e006c00188ed06260134017800100560294163800f0012010c061804107d60a3c08c8044800f00540028013000e01440264007800e0014028808e800f0014003805100f9001e00d81b100060c4c04281fd00d6026a002c0070026026c0138015000a012c037804f066a13a2002c02703ee001c0098015042600fc04d803100da001400e800b0076015401a803d051e0c940a88190800b026c00281b10035001600182ed000a00cc029807700e500160388077000900d602b800b065201a2013c013000e000c04d803105da0c5402e809d008e009c019c1b306f604c41e981c7080a0b1c14d800a800f00cc1b88003030e0c54009809b05da222c02d8067013e01741b3801b03620b1413380ff00ca01dc015805700be001c01a406b86ce0bb403b4069807600f416b40638006048400b809880130ab4004405f8562002202bc24d0011010e12780088083032c004403d85a2002201dc2d5001100be161800880570a1c0044017802a01ec19e8049020e00ac0048017057a00f200bc049067a005403d81070056002401d81fd0006006c048842f042a0edc24b88a1002e04e404a802f05f900ae0fe801b00560cca01ec265011100ee024802b86ce026a00dc02b00f6004c0248003062a0c4c01c808903ee09940838009002e01d4162806b06fa0a14489801a8057005401c83150005006e1508449088e104c24d8336802f0b1c02040138136005c00182ed0052021c0158029007a004c00b820d06de0e9402b832102aa006c004811708320b1c142824307cd00ae00b800300560c54033402b802e026404d800305da00a42474017874a00ac001803b00be01d400b808e80770e94021802b0006004c1b7809b01020224236801b00fe07e40a5846b081e21f4410803a807b0b7404d83a5007a00ac0018085010204da01ec2dd00f6026c031800305da0c540344017830a0012009c01703b2004a00bc36d11c20c84009801b08da03e42538183119e00f40a740138136004c044803b011a062c05a81e1002a022c4a083fd08b623ec00140138136000c19e83130142026400a80290026048403c849500f5004e00a80230026005c0fd83fe8143000c189809b08aa000c189809b05da229c08382bd091d021e04c848e8043008402440618242005a028c3130005005603080a9010e13f40d283a902c2054c0f98015058a0a0c001809b05da0cc418c80a7062602840288095020201e2028c0a10136000c176806101520a0c04384fd034a0ea40b0815303e6005416283310632029c02880090146048421a40a18136000c176806101520a0c04384fd034a0ea40b0815303e6005416283310632029c0508004815313f40d14061834a0182053c08d007606bc02640a38006001409088a707fa116c00183a9000a00ac0478313122e026a050c0030142116c14e809a8143000c18984aa800f033400440038006001a02bc00300ad027e00180fc813b000c0b8409b80060a4a04cc003098d025e0018142812b000c3c7409380061472048c0030a25023e00186fe811b000c359408b800618d2044c0030ce9021600186d480fb000c386407b800619a203cc0030cb901d6001868080e7000c35d4071800617e2037c0030c05019e001863e80cb000c3254063800618a202ec0030ca5016e00184e680a7000c362404f80061bda026c0030e31012e00186cc8093000c34f40478006186a01dc0030bb900e60018610804f000c2d74023800616fa00bc0030ba9004e00185c8800b17a4001c003000a06941d48023007603540b2812d00ce00e2002c0031116000c0fb80170012011c0098005004e014c1bc890703f202ac262866709ee04641dc80e1026e0d4405b401380060564002854f0dd6041c44084f7020a004a023c01700120014029874f0d320d8c39583770b35005e0028053000607dc47680170e9e1a6444d847507f2229c017c11903ee00bc1618046802f000c0fb82c311da00bc00280170cce13dc08c804782be01c400cc28f0089005e161801701ee147c03c40179212000c0fb83f90356018a001c04b058a011c1bc847507f2014c0018005002e012400c404b80a6023a024c37908fe107c23a83f9000600144c3860f09be229c08d801280830b2400540398072037200cc65103721a6200bc0050c4e06e43334003800a005c02980290bca18040df80ad00060b1403785ad03760062001c00500a6180400b84f7023222440d880d50006174a00cc0470ba5005e00285bc801709fc0044005800a0de423a84570092046400c83f9002e012c020800b114e197a005c017009204641bc847508ae012c020805307f2002c4538676801701241bc847502320fe4005814d06f211fc20f84c510f210344b9808d0011012e1bc84750092046400b805f06b20de423a83f9009501260298029002e012445681e300a6106a024c0490016005c03e801906f211d41fc80530626013c026865f10f20b1c09e404f8626016a024c053002e0de423a83f908ee0d5c0048049009e016e33b88210bbd013e1ab837908ee012400c8017009a0284262865e809b00641bc847507f2005c45388050362000c17b4019802e03541bc847507f2046400c804d06b2017a026c0170097229c33540198232002c00b837908ea006411d884700a6) (ReplayFast.packedGroup 3 0xe00540028029000200e400181bd013500060008007002a0262000c029000204aa002c007002a00140114007800e002c00980170072012419e8001005210bc20c80088017002c002c02900020012005c001000e00a400981b103ee0034010819700c6025a004c9870045001e03d833d000200a41bf8401000601844534005813204aa000c005012600540038005001200040288084801307dc02c8011003e22e4041802f00590006003800b005e0024000400b801607dc003800500a200ac08c8013009a02341b880250036221c1a4814b032600da004c02b001200f401d80188013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13683 : (runProg 6 (evenMask 217) (s13683,get4 s13683 0) p13683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h78 h80 h84 h90 h93 h100 h107 h108 h114 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
  have u76 := (R u108 (R u107 (R u100 Z2277 100) 107) 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s13683 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6678 u104 104),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u29 Z1566 29),Z3570,(R (R Z5182 u84 84) u114 114)⟩,⟨(R u71 Z328 71),(R (R Z2055 u36 36) u56 56),Z3866,(R (R (R Z5380 u90 90) u106 106) u124 124)⟩,⟨(R Z780 u14 14),Z2632,(R (R Z4286 u90 90) u112 112),(R Z5716 u106 106)⟩,⟨(R u71 Z1161 71),(R u126 Z3200 126),(R (R (R Z4792 u76 76) u90 90) u112 112),Z6114⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z7043 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3620,(R Z5237 u106 106)⟩,⟨Z387,(R Z2318 u61 61),(R (R Z3985 u76 76) u90 90),Z5432⟩,⟨Z879,(R u120 (R u117 Z2853 117) 120),(R Z4344 u112 112),(R (R (R Z5768 u106 106) u112 112) u114 114)⟩,⟨(R u120 Z1217 120),(R Z3260 u125 125),(R (R Z5057 u84 84) u90 90),(R Z6302 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7517 u104 104),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1788 u36 36),Z3733,(R Z5276 u106 106)⟩,⟨Z557,(R u126 Z2382 126),(R Z4138 u84 84),(R Z5482 u114 114)⟩,⟨(R Z969 u115 115),(R u121 Z2949 121),(R (R Z4571 u106 106) u115 115),(R Z5837 u124 124)⟩,⟨Z1341,Z3359,(R (R Z5087 u84 84) u90 90),Z6414⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z1971 u98 98) u104 104) u118 118),Z3784,(R (R Z5342 u90 90) u106 106)⟩,⟨(R u7 Z710 7),Z2463,(R Z4230 u114 114),(R Z5616 u106 106)⟩,⟨Z1105,(R u57 Z3019 57),(R (R Z4702 u115 115) u124 124),(R (R Z5990 u28 28) u68 68)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z3469,(R (R Z5149 u84 84) u106 106),(R (R Z6538 u28 28) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6745 u68 68),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1588,Z3579,(R Z5197 u90 90)⟩,⟨(R u71 Z333 71),(R u121 (R u107 Z2123 107) 121),Z3875,(R (R Z5392 u90 90) u115 115)⟩,⟨(R u1 Z828 1),(R u117 Z2761 117),(R (R Z4291 u90 90) u114 114),(R (R Z5732 u112 112) u114 114)⟩,⟨(R u71 Z1171 71),(R u126 Z3206 126),(R (R Z4798 u76 76) u90 90),Z6182⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7097 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1656 u80 80),Z3647,(R Z5245 u124 124)⟩,⟨(R u65 Z418 65),Z2336,(R Z3998 u76 76),(R Z5441 u124 124)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R u120 Z2860 120),(R Z4446 u114 114),(R (R (R Z5777 u106 106) u114 114) u124 124)⟩,⟨(R u120 Z1228 120),(R u126 (R u120 Z3305 120) 126),(R (R Z5063 u84 84) u106 106),Z6350⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z7589 u28 28) u98 98),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u117 Z1900 117),Z3741,(R (R Z5292 u112 112) u114 114)⟩,⟨(R u78 Z626 78),Z2404,(R (R Z4166 u84 84) u114 114),(R Z5498 u114 114)⟩,⟨Z982,(R u121 Z2955 121),(R Z4631 u115 115),(R (R Z5846 u112 112) u115 115)⟩,⟨(R Z1364 u28 28),Z3384,(R (R Z5100 u84 84) u124 124),(R Z6430 u104 104)⟩⟩,⟨⟨(R u78 Z291 78),Z1977,Z3824,(R (R Z5350 u90 90) u124 124)⟩,⟨(R u7 Z719 7),(R (R Z2480 u44 44) u64 64),(R Z4254 u90 90),(R Z5630 u124 124)⟩,⟨(R Z1126 u118 118),(R u57 Z3031 57),(R (R Z4751 u76 76) u84 84),(R Z6006 u68 68)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z3498,(R (R (R Z5155 u84 84) u106 106) u124 124),(R Z6558 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6779 u68 68) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1600 u93 93),Z3595,(R (R Z5206 u90 90) u124 124)⟩,⟨(R u7 Z339 7),(R Z2159 u44 44),Z3879,(R (R (R Z5398 u90 90) u112 112) u115 115)⟩,⟨(R u65 Z847 65),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4307 u90 90) u124 124),(R (R Z5741 u114 114) u124 124)⟩,⟨Z1177,Z3231,(R (R (R Z4866 u76 76) u106 106) u124 124),(R Z6206 u99 99)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7199 u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z1672 1),Z3689,(R Z5261 u112 112)⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z2346 u125 125),(R (R Z4026 u76 76) u114 114),(R Z5459 u115 115)⟩,⟨Z926,(R u120 (R (R Z2928 u104 104) u118 118) 120),Z4523,(R (R Z5788 u106 106) u124 124)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z3326,(R Z5072 u84 84),Z6366⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7733 u28 28) u98 98),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u117 Z1914 117),Z3762,(R Z5302 u114 114)⟩,⟨(R u78 Z683 78),(R u107 Z2438 107),(R (R Z4184 u84 84) u124 124),(R Z5601 u112 112)⟩,⟨(R u117 Z1053 117),(R u121 Z2962 121),(R (R Z4650 u112 112) u114 114),(R (R Z5862 u114 114) u124 124)⟩,⟨Z1375,Z3390,(R (R Z5120 u84 84) u112 112),(R Z6494 u28 28)⟩⟩,⟨⟨(R u71 Z319 71),(R u7 Z1987 7),Z3854,(R (R Z5367 u90 90) u114 114)⟩,⟨(R u7 Z725 7),(R u121 (R u117 Z2551 117) 121),(R Z4271 u90 90),(R Z5637 u112 112)⟩,⟨(R u7 Z1135 7),(R u121 (R u107 Z3060 107) 121),(R (R (R Z4762 u76 76) u84 84) u114 114),(R Z6042 u80 80)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z3545,(R (R Z5170 u84 84) u124 124),(R Z6582 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6790 u68 68) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1604,Z3615,(R Z5216 u114 114)⟩,⟨(R u7 Z343 7),Z2299,Z3883,(R (R Z5407 u90 90) u114 114)⟩,⟨Z864,Z2825,Z4325,(R Z5752 u124 124)⟩,⟨(R Z1205 u56 56),(R (R Z3235 u61 61) u64 64),(R (R (R Z4892 u76 76) u114 114) u124 124),Z6250⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7400 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1720,Z3708,(R Z5269 u106 106)⟩,⟨(R u107 Z538 107),(R u62 Z2356 62),(R (R Z4044 u76 76) u124 124),(R (R Z5466 u106 106) u112 112)⟩,⟨(R Z964 u84 84),(R u57 Z2945 57),(R Z4535 u115 115),(R (R Z5823 u114 114) u115 115)⟩,⟨(R u121 Z1276 121),Z3351,(R (R (R Z5078 u84 84) u90 90) u106 106),Z6390⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1927,Z3778,(R (R Z5320 u90 90) u112 112)⟩,⟨(R (R u78 Z702 78) u80 80),(R u107 Z2444 107),Z4221,(R Z5609 u106 106)⟩,⟨Z1076,(R u62 (R u57 Z2970 57) 62),(R (R Z4667 u112 112) u124 124),(R (R Z5970 u68 68) u80 80)⟩,⟨Z1390,Z3443,(R (R Z5141 u84 84) u112 112),Z6510⟩⟩,⟨⟨(R u71 Z324 71),(R u71 Z2018 71),Z3861,(R (R Z5374 u90 90) u106 106)⟩,⟨(R u71 Z751 71),(R Z2582 u52 52),(R Z4282 u90 90),(R Z5709 u106 106)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z4782 u76 76) u124 124),Z6078⟩,⟨Z1553,Z3564,(R (R (R Z5176 u84 84) u112 112) u124 124),(R Z6626 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6706,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1584,Z3572,(R (R Z5192 u84 84) u124 124)⟩,⟨(R u71 Z329 71),Z2083,Z3868,(R (R Z5381 u90 90) u106 106)⟩,⟨(R u1 Z814 1),(R Z2634 u52 52),(R (R Z4287 u90 90) u112 112),(R Z5726 u114 114)⟩,⟨(R u71 Z1163 71),(R u126 Z3202 126),(R (R (R Z4793 u76 76) u90 90) u114 114),(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z7050,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3642,Z5239⟩,⟨(R u1 Z389 1),(R Z2319 u61 61),(R (R Z3986 u76 76) u90 90),(R Z5433 u106 106)⟩,⟨Z882,(R u120 (R u117 Z2854 117) 120),(R Z4348 u114 114),(R (R (R Z5769 u106 106) u112 112) u115 115)⟩,⟨Z1222,(R Z3261 u125 125),(R Z5058 u84 84),(R Z6306 u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7522 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1871,Z3735,(R Z5285 u112 112)⟩,⟨Z599,(R u126 (R u78 Z2384 78) 126),(R (R Z4150 u84 84) u106 106),(R (R Z5489 u112 112) u115 115)⟩,⟨Z971,(R u121 Z2951 121),(R (R Z4582 u106 106) u124 124),(R (R (R Z5841 u112 112) u114 114) u124 124)⟩,⟨Z1358,Z3373,(R (R Z5092 u84 84) u106 106),(R Z6418 u98 98)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1974 u104 104) u118 118),Z3789,(R Z5344 u90 90)⟩,⟨(R u7 Z713 7),(R (R Z2475 u44 44) u64 64),(R Z4235 u115 115),(R Z5625 u112 112)⟩,⟨Z1108,(R u57 Z3020 57),(R (R Z4703 u115 115) u124 124),(R Z5994 u68 68)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z3471,(R (R (R Z5150 u84 84) u106 106) u112 112),(R (R Z6542 u28 28) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6753 u68 68),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1589,Z3589,(R (R Z5198 u90 90) u106 106)⟩,⟨Z334,(R u121 Z2126 121),Z3876,(R (R Z5395 u90 90) u124 124)⟩,⟨(R u65 Z840 65),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4294 u90 90) u115 115),(R (R Z5733 u112 112) u115 115)⟩,⟨(R u71 Z1172 71),(R u126 Z3209 126),(R (R Z4811 u76 76) u124 124),Z6190⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7098,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1658 u80 80),Z3651,Z5246⟩,⟨(R u65 Z424 65),(R Z2342 u125 125),(R Z4006 u76 76),(R Z5454 u106 106)⟩,⟨(R (R Z913 u84 84) u114 114),(R u117 Z2865 117),(R Z4450 u115 115),(R (R Z5778 u106 106) u114 114)⟩,⟨(R Z1229 u84 84),Z3319,(R (R Z5066 u84 84) u112 112),Z6354⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z7590 u28 28) u99 99),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u117 Z1903 117),Z3754,(R (R Z5296 u112 112) u124 124)⟩,⟨(R u78 Z629 78),Z2411,(R (R Z4168 u84 84) u114 114),(R Z5502 u115 115)⟩,⟨Z1023,(R u121 Z2956 121),(R Z4642 u124 124),(R (R Z5852 u112 112) u124 124)⟩,⟨(R Z1366 u28 28),Z3385,(R Z5116 u84 84),Z6438⟩⟩,⟨⟨(R u78 Z293 78),(R u7 Z1981 7),Z3830,(R (R Z5363 u90 90) u106 106)⟩,⟨(R u7 Z720 7),Z2507,(R Z4255 u90 90),(R (R Z5632 u112 112) u114 114)⟩,⟨(R Z1127 u118 118),(R u57 Z3033 57),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z6010 u68 68) u104 104)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z3503,(R (R Z5156 u84 84) u106 106),(R Z6566 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6780 u68 68) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1601 u93 93),Z3596,(R Z5207 u90 90)⟩,⟨(R u7 Z340 7),(R Z2162 u44 44),Z3880,(R (R (R Z5401 u90 90) u112 112) u124 124)⟩,⟨(R u65 Z849 65),(R u62 Z2789 62),(R (R Z4308 u90 90) u124 124),(R Z5742 u114 114)⟩,⟨Z1182,(R (R Z3232 u61 61) u64 64),(R (R Z4881 u76 76) u124 124),(R Z6214 u104 104)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7217 u28 28),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z1703 65),Z3690,(R Z5262 u114 114)⟩,⟨Z493,Z2348,(R (R Z4030 u76 76) u115 115),(R Z5462 u124 124)⟩,⟨Z938,(R u57 Z2939 57),(R Z4525 u112 112),(R (R Z5817 u112 112) u114 114)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z3333,(R (R Z5073 u84 84) u90 90),(R Z6370 u98 98)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1919,Z3763,(R Z5312 u124 124)⟩,⟨(R (R u78 Z699 78) u80 80),(R u107 Z2439 107),(R Z4190 u90 90),(R Z5603 u115 115)⟩,⟨(R u117 Z1056 117),(R u121 Z2963 121),(R (R Z4654 u112 112) u115 115),(R Z5958 u68 68)⟩,⟨Z1384,Z3422,(R (R Z5121 u84 84) u114 114),Z6498⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1990 7),Z3858,(R (R Z5368 u90 90) u115 115)⟩,⟨(R u71 Z745 71),Z2566,(R Z4272 u90 90),(R (R Z5641 u114 114) u124 124)⟩,⟨(R u7 Z1137 7),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z4766 u76 76) u84 84) u124 124),Z6046⟩,⟨(R u126 Z1541 126),Z3546,(R Z5171 u84 84),(R (R Z6602 u98 98) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6808 u28 28) u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1605 u93 93),Z3616,(R Z5220 u124 124)⟩,⟨(R u7 Z344 7),Z2308,Z3885,(R (R (R Z5410 u90 90) u115 115) u124 124)⟩,⟨Z866,Z2842,Z4327,(R (R Z5762 u106 106) u114 114)⟩,⟨(R Z1207 u56 56),Z3257,(R (R Z4893 u76 76) u114 114),(R Z6254 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7412 u80 80),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1729,Z3710,(R (R Z5270 u106 106) u112 112)⟩,⟨Z547,(R u62 Z2360 62),(R Z4046 u76 76),(R (R Z5471 u106 106) u124 124)⟩,⟨(R (R Z966 u84 84) u115 115),(R u57 Z2946 57),(R Z4547 u124 124),(R (R Z5826 u114 114) u124 124)⟩,⟨(R u121 Z1277 121),Z3352,(R (R (R Z5081 u84 84) u90 90) u112 112),Z6398⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1936,Z3780,(R (R Z5321 u90 90) u114 114)⟩,⟨(R u78 Z703 78),(R u107 Z2446 107),Z4224,(R (R Z5610 u106 106) u112 112)⟩,⟨Z1077,(R u62 (R u57 Z2971 57) 62),(R (R Z4675 u114 114) u115 115),(R Z5974 u68 68)⟩,⟨Z1391,Z3445,(R (R Z5142 u84 84) u114 114),(R Z6514 u104 104)⟩⟩,⟨⟨(R u71 Z325 71),(R u71 Z2019 71),Z3862,(R (R (R Z5375 u90 90) u106 106) u112 112)⟩,⟨Z777,(R Z2584 u52 52),(R Z4283 u90 90),(R (R Z5711 u106 106) u114 114)⟩,⟨(R u7 Z1146 7),(R u62 Z3188 62),(R (R Z4786 u76 76) u90 90),(R Z6082 u104 104)⟩,⟨(R u29 Z1554 29),Z3566,(R (R Z5177 u84 84) u112 112),(R (R Z6634 u99 99) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6737 u68 68),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1585,Z3574,(R Z5193 u90 90)⟩,⟨(R u71 Z330 71),(R u57 Z2089 57),Z3873,(R (R Z5390 u90 90) u112 112)⟩,⟨(R u1 Z817 1),(R Z2635 u52 52),(R (R Z4288 u90 90) u112 112),(R Z5727 u115 115)⟩,⟨(R u71 Z1167 71),(R u126 Z3203 126),(R (R (R Z4794 u76 76) u90 90) u115 115),(R Z6174 u80 80)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z7072 u28 28) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1637,Z3644,(R Z5240 u112 112)⟩,⟨(R u1 Z398 1),(R Z2320 u61 61),(R (R Z3987 u76 76) u90 90),(R Z5436 u112 112)⟩,⟨Z887,(R u120 (R u117 Z2855 117) 120),(R Z4362 u124 124),(R (R (R Z5772 u106 106) u112 112) u124 124)⟩,⟨(R u120 Z1223 120),(R u126 (R u120 Z3292 120) 126),(R Z5060 u84 84),(R (R Z6310 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7523 u28 28) u98 98),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1894 u53 53),Z3737,(R Z5286 u114 114)⟩,⟨(R u29 Z615 29),(R u126 (R u78 Z2394 78) 126),(R (R Z4151 u84 84) u106 106),(R (R Z5492 u112 112) u124 124)⟩,⟨Z973,(R u121 Z2952 121),(R (R Z4584 u106 106) u124 124),(R (R Z5842 u112 112) u114 114)⟩,⟨(R Z1362 u28 28),Z3375,(R (R Z5095 u84 84) u112 112),(R Z6422 u99 99)⟩⟩,⟨⟨Z289,(R (R Z1975 u98 98) u118 118),Z3792,(R (R Z5345 u90 90) u112 112)⟩,⟨(R u7 Z714 7),(R (R Z2477 u44 44) u64 64),(R Z4247 u124 124),(R Z5626 u114 114)⟩,⟨Z1114,(R u57 Z3022 57),(R Z4707 u115 115),(R (R Z5998 u68 68) u98 98)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z3472,(R (R (R Z5151 u84 84) u106 106) u114 114),(R Z6546 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6754 u28 28) u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1597,Z3591,(R (R Z5201 u90 90) u112 112)⟩,⟨(R u7 Z335 7),(R u121 Z2128 121),Z3877,(R Z5396 u90 90)⟩,⟨(R u65 Z843 65),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4295 u90 90) u115 115),(R (R Z5736 u112 112) u124 124)⟩,⟨(R u71 Z1174 71),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z4836 u76 76) u124 124),(R Z6194 u28 28)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7138 u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z1663 1),Z3663,(R Z5258 u106 106)⟩,⟨Z440,(R Z2344 u125 125),(R (R Z4010 u76 76) u106 106),Z5456⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R u120 (R u116 Z2911 116) 120),(R Z4462 u124 124),(R (R (R Z5781 u106 106) u115 115) u124 124)⟩,⟨Z1235,Z3322,(R (R Z5067 u84 84) u114 114),Z6358⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7592 u28 28) u104 104),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u117 Z1905 117),Z3756,(R Z5297 u112 112)⟩,⟨(R u78 Z632 78),Z2415,(R (R Z4182 u84 84) u124 124),(R Z5508 u124 124)⟩,⟨(R u29 Z1025 29),(R u121 Z2957 121),(R Z4644 u124 124),(R (R (R Z5855 u114 114) u115 115) u124 124)⟩,⟨Z1372,Z3386,(R (R Z5117 u84 84) u106 106),Z6446⟩⟩,⟨⟨Z296,(R u7 Z1984 7),Z3835,(R Z5365 u90 90)⟩,⟨(R u7 Z722 7),(R u57 Z2509 57),(R Z4262 u90 90),(R (R Z5633 u112 112) u115 115)⟩,⟨(R Z1128 u118 118),(R u121 (R u107 Z3056 107) 121),(R (R Z4757 u76 76) u84 84),(R Z6018 u68 68)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z3505,(R (R Z5165 u84 84) u112 112),(R Z6570 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6782 u68 68) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1602 u93 93),Z3613,Z5209⟩,⟨(R u7 Z341 7),(R u108 (R u107 Z2222 107) 108),Z3881,(R (R Z5402 u90 90) u112 112)⟩,⟨(R u65 Z854 65),(R u62 Z2790 62),(R Z4310 u90 90),(R (R Z5745 u115 115) u124 124)⟩,⟨Z1193,(R (R Z3233 u61 61) u64 64),(R Z4882 u76 76),Z6230⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7322 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1706 u98 98) u99 99),Z3691,(R Z5266 u124 124)⟩,⟨Z514,(R u62 Z2351 62),(R (R Z4041 u76 76) u124 124),Z5463⟩,⟨Z940,(R u57 Z2940 57),(R Z4527 u112 112),(R (R Z5821 u112 112) u124 124)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z3339,(R (R Z5075 u84 84) u90 90),(R Z6374 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1924,Z3775,(R (R Z5317 u90 90) u106 106)⟩,⟨(R (R u78 Z700 78) u80 80),(R u107 Z2440 107),Z4196,(R Z5606 u124 124)⟩,⟨(R u117 Z1062 117),(R (R u121 Z2964 121) u125 125),(R (R Z4655 u112 112) u115 115),(R Z5962 u68 68)⟩,⟨Z1388,Z3425,(R (R Z5125 u84 84) u124 124),(R Z6502 u98 98)⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1995 7),Z3859,(R (R Z5371 u90 90) u124 124)⟩,⟨(R u71 Z746 71),Z2579,(R (R Z4275 u90 90) u106 106),(R Z5642 u114 114)⟩,⟨(R u7 Z1139 7),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4768 u76 76) u90 90),(R Z6062 u28 28)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z3547,(R (R (R Z5172 u84 84) u112 112) u114 114),(R (R Z6610 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6961 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1606,Z3618,Z5221⟩,⟨(R u71 Z363 71),Z2310,Z3886,(R (R Z5411 u90 90) u115 115)⟩,⟨Z875,Z2843,(R Z4332 u106 106),(R (R Z5766 u106 106) u124 124)⟩,⟨Z1210,(R Z3258 u125 125),(R (R (R Z4896 u76 76) u115 115) u124 124),(R Z6294 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7413 u28 28) u80 80),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1732,Z3713,(R (R Z5271 u106 106) u114 114)⟩,⟨Z548,(R u62 Z2362 62),(R (R Z4126 u84 84) u90 90),(R Z5472 u106 106)⟩,⟨(R (R Z967 u84 84) u115 115),(R u57 Z2947 57),(R Z4548 u124 124),(R Z5827 u114 114)⟩,⟨(R (R Z1310 u28 28) u30 30),Z3353,(R (R (R Z5082 u84 84) u90 90) u114 114),Z6406⟩⟩,⟨⟨(R Z268 u14 14),Z1937,Z3782,(R (R Z5325 u90 90) u124 124)⟩,⟨(R (R u78 Z704 78) u80 80),(R Z2451 u112 112),(R Z4228 u112 112),(R (R Z5611 u106 106) u114 114)⟩,⟨Z1089,(R u62 (R u57 Z2972 57) 62),(R (R Z4687 u114 114) u124 124),(R Z5978 u68 68)⟩,⟨Z1392,Z3446,(R (R Z5146 u84 84) u124 124),Z6522⟩⟩,⟨⟨(R u71 Z326 71),(R u71 Z2023 71),Z3863,(R (R (R Z5376 u90 90) u106 106) u114 114)⟩,⟨Z778,Z2585,(R Z4284 u90 90),(R (R Z5712 u106 106) u115 115)⟩,⟨(R u7 Z1148 7),(R u62 Z3191 62),(R (R Z4788 u76 76) u90 90),Z6090⟩,⟨(R u29 Z1557 29),Z3568,(R (R (R Z5178 u84 84) u114 114) u115 115),(R Z6642 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6738 u28 28) u68 68),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1586,Z3575,(R Z5195 u90 90)⟩,⟨(R u71 Z331 71),(R u121 (R u107 Z2121 107) 121),Z3874,(R (R Z5391 u90 90) u114 114)⟩,⟨(R u1 Z823 1),(R Z2637 u52 52),(R (R Z4290 u90 90) u114 114),(R Z5730 u124 124)⟩,⟨(R u71 Z1169 71),(R u126 Z3205 126),(R (R (R Z4797 u76 76) u90 90) u124 124),Z6178⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7079 u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1655 u80 80),Z3645,(R Z5241 u114 114)⟩,⟨(R u65 Z415 65),Z2332,(R Z3990 u76 76),(R Z5437 u114 114)⟩,⟨(R (R Z911 u84 84) u90 90),(R u120 Z2859 120),Z4366,(R (R Z5773 u106 106) u112 112)⟩,⟨(R u120 Z1224 120),(R u126 Z3294 126),(R Z5062 u84 84),(R (R Z6318 u80 80) u98 98)⟩⟩,⟨⟨⟨Z158,(R Z7588 u28 28),Z158,Z158⟩,Z1899,Z3739,(R Z5290 u124 124)⟩,⟨(R Z621 u14 14),Z2401,(R (R Z4162 u84 84) u112 112),(R Z5493 u112 112)⟩,⟨Z976,(R u121 Z2953 121),(R Z4586 u106 106),(R (R (R Z5845 u112 112) u115 115) u124 124)⟩,⟨(R Z1363 u28 28),Z3382,(R (R Z5096 u84 84) u114 114),Z6426⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z1976 u98 98) u104 104) u118 118),Z3823,(R (R Z5346 u90 90) u114 114)⟩,⟨(R u7 Z716 7),(R Z2478 u64 64),(R Z4248 u124 124),(R Z5627 u115 115)⟩,⟨(R Z1124 u118 118),(R u57 Z3029 57),(R Z4730 u124 124),(R (R Z6002 u68 68) u99 99)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z3489,(R (R (R Z5152 u84 84) u106 106) u115 115),(R (R Z6550 u28 28) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6761 u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1598,Z3593,(R (R Z5202 u90 90) u114 114)⟩,⟨(R u7 Z338 7),(R Z2157 u44 44),Z3878,(R (R (R Z5397 u90 90) u112 112) u114 114)⟩,⟨(R u65 Z845 65),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4306 u90 90) u124 124),(R Z5737 u112 112)⟩,⟨(R u71 Z1175 71),Z3211,(R (R Z4857 u76 76) u124 124),(R Z6202 u98 98)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7192 u28 28) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z1666 1),Z3672,Z5260⟩,⟨Z456,(R Z2345 u125 125),(R Z4018 u76 76),(R Z5457 u112 112)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R u120 Z2913 120),Z4521,(R (R Z5782 u106 106) u115 115)⟩,⟨(R u57 Z1239 57),Z3323,(R (R Z5071 u84 84) u124 124),(R Z6362 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7594 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u117 Z1911 117),Z3760,(R (R Z5301 u114 114) u124 124)⟩,⟨(R Z651 u93 93),(R Z2423 u43 43),(R (R Z4183 u84 84) u124 124),Z5600⟩,⟨(R Z1046 u53 53),(R u121 Z2961 121),(R (R Z4649 u112 112) u114 114),(R (R Z5856 u114 114) u115 115)⟩,⟨Z1373,Z3388,(R Z5119 u84 84),(R Z6454 u28 28)⟩⟩,⟨⟨(R u7 Z317 7),(R u7 Z1986 7),Z3837,(R (R Z5366 u90 90) u112 112)⟩,⟨(R u7 Z723 7),(R u121 (R u117 Z2550 117) 121),(R Z4263 u90 90),(R (R Z5636 u112 112) u124 124)⟩,⟨(R u7 Z1132 7),(R u121 Z3057 121),(R (R (R Z4758 u76 76) u84 84) u106 106),(R Z6026 u68 68)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z3519,(R (R Z5166 u84 84) u114 114),(R Z6574 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1603 u93 93),Z3614,Z5211⟩,⟨(R u7 Z342 7),(R u107 (R Z2241 u99 99) 107),Z3882,(R (R (R Z5406 u90 90) u114 114) u124 124)⟩,⟨(R u65 Z856 65),(R u62 Z2792 62),(R Z4311 u90 90),(R Z5746 u115 115)⟩,⟨Z1196,(R (R Z3234 u61 61) u64 64),(R (R (R Z4887 u76 76) u112 112) u124 124),Z6242⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7398 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1718,Z3696,Z5267⟩,⟨(R Z515 u43 43),(R u62 Z2354 62),(R (R Z4042 u76 76) u124 124),(R Z5465 u106 106)⟩,⟨Z943,(R u57 Z2941 57),(R Z4532 u114 114),(R Z5822 u112 112)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z3341,(R (R Z5077 u84 84) u90 90),(R Z6382 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1925,Z3776,(R Z5319 u90 90)⟩,⟨(R (R u78 Z701 78) u80 80),Z2441,(R Z4216 u106 106),Z5607⟩,⟨(R Z1070 u93 93),(R u62 (R u57 Z2966 57) 62),(R (R Z4666 u112 112) u124 124),(R Z5966 u68 68)⟩,⟨Z1389,Z3427,(R (R Z5138 u84 84) u106 106),(R Z6506 u99 99)⟩⟩,⟨⟨(R u71 Z322 71),(R u7 Z1997 7),Z3860,(R Z5372 u90 90)⟩,⟨(R u71 Z748 71),(R Z2581 u52 52),(R (R Z4276 u90 90) u106 106),(R Z5652 u124 124)⟩,⟨(R u7 Z1141 7),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4778 u76 76) u114 114),(R Z6070 u98 98)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z3563,(R (R (R Z5173 u84 84) u112 112) u115 115),(R Z6618 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7042,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3619,Z5236⟩,⟨(R (R (R Z386 u68 68) u80 80) u104 104),(R Z2316 u61 61),(R (R Z3978 u76 76) u84 84),(R (R Z5417 u90 90) u124 124)⟩,⟨Z877,(R (R Z2848 u53 53) u56 56),Z4340,(R Z5767 u106 106)⟩,⟨(R u120 Z1212 120),(R Z3259 u125 125),(R (R Z4903 u76 76) u124 124),(R Z6298 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7444 u28 28) u80 80),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1787 u36 36) u43 43),Z3715,(R (R Z5275 u106 106) u124 124)⟩,⟨Z551,(R u62 Z2365 62),(R Z4130 u84 84),(R Z5481 u112 112)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R u57 Z2948 57) u61 61),(R Z4558 u106 106),(R (R Z5830 u115 115) u124 124)⟩,⟨(R (R Z1311 u28 28) u30 30),Z3355,(R (R (R Z5086 u84 84) u90 90) u124 124),(R Z6410 u28 28)⟩⟩,⟨⟨(R Z269 u14 14),Z1949,Z3783,(R Z5341 u90 90)⟩,⟨(R u7 Z707 7),Z2458,(R Z4229 u114 114),(R (R Z5615 u106 106) u124 124)⟩,⟨Z1103,Z3018,(R (R Z4688 u114 114) u124 124),(R Z5986 u68 68)⟩,⟨Z1393,Z3447,(R Z5147 u84 84),(R Z6534 u28 28)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z2053 u36 36) u56 56),Z3864,(R (R (R Z5377 u90 90) u106 106) u115 115)⟩,⟨(R Z779 u14 14),(R Z2586 u52 52),(R (R Z4285 u90 90) u112 112),(R (R Z5715 u106 106) u124 124)⟩,⟨(R u7 Z1149 7),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z4791 u76 76) u90 90),Z6102⟩,⟨Z1560,Z3569,(R (R (R Z5181 u84 84) u114 114) u124 124),Z6670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13683 ok13683)
