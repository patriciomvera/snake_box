import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s25279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918836587893719098) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 1103496267042521096) (lf 53330676293661) (lf 53330676293661)) (lf 15503794375) (lf 909393)) (node (node (lf 109960827576454) (lf 136355146457194) (lf 109960827576454) (lf 109960827576454)) (node (lf 25841543503907) (lf 828750301493461000) (lf 25841543503907) (lf 25841543503907)) (lf 5302214727) (lf 3178765)) (node (node (lf 5435957257) (lf 1117012564825030684) (lf 5435957257) (lf 5435957257)) (node (lf 3288719405) (lf 936849886958714892) (lf 3288719405) (lf 3288719405)) (lf 2040033) (lf 3473729)) (node (node (lf 85232590831888008332066826) (lf 954873085050912832) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 7674593216869081333786) (lf 12953559197) (lf 12953559197)) (lf 17248821457) (lf 85770966892568))) (node (node (node (lf 1597573) (lf 126456723234880) (lf 1597573) (lf 1597573)) (node (lf 1008911880453062800) (lf 909811795379175450) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 50032947060803) (lf 134155586912434)) (node (node (lf 81000834017446539126980612) (lf 126456319918104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 936849886690279432) (lf 129205167022243) (lf 129205167022243)) (lf 1712209) (lf 3227927)) (node (node (lf 1812111379) (lf 1053952275511066668) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 6493974571253223391252) (lf 1466419) (lf 1466419)) (lf 122610245001371) (lf 3457357)) (node (node (lf 18143888236557) (lf 1117021363334103104) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695649) (lf 828753601907441700) (lf 141300197695649) (lf 141300197695649)) (lf 130307497681061) (lf 119856096296984))) (node (node (node (lf 4630585349) (lf 1053954470104891403) (lf 4630585349) (lf 4630585349)) (node (lf 3020202019) (lf 1103512762401538096) (lf 3020202019) (lf 3020202019)) (lf 8634058124478226456714) (lf 2007229)) (node (node (lf 253969) (lf 1008922871206674456) (lf 253969) (lf 253969)) (node (lf 130304007577771) (lf 7305577262904345001996) (lf 130304007577771) (lf 130304007577771)) (lf 14295916739) (lf 3522845)) (node (node (lf 1946329093) (lf 981894682144096310) (lf 1946329093) (lf 1946329093)) (node (lf 34638307581975) (lf 7453250299084138692628) (lf 34638307581975) (lf 34638307581975)) (lf 14832738461) (lf 3490139)) (node (node (lf 121506840682645) (lf 136354475868256) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 999900283486847014) (lf 15235342531) (lf 15235342531)) (lf 1071983720075411622) (lf 981870490002604060))) (node (node (node (lf 73735) (lf 136354072715354) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 5682263782215928414216) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 130306155323589) (lf 17248821441)) (node (node (lf 1433739) (lf 7822257242551085383708) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488437388) (lf 6272613637970259607564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14295802005) (lf 3522861)) (node (node (lf 10256524826167014998022) (lf 918844287629230138) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16644571321) (lf 7674728322658879438870) (lf 16644571321) (lf 16644571321)) (lf 1826975) (lf 3408241)) (node (node (lf 4228112411) (lf 1117021364676280404) (lf 4228112411) (lf 4228112411)) (lf 125907571875973) (lf 1071985919098699946) (lf 126455381057580)))) (node (node (node (node (lf 548869) (lf 981886982677020730) (lf 548869) (lf 548869)) (node (lf 87046201075363972919820304) (lf 134702523580428) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 13490512069) (lf 202317522141232)) (node (node (lf 352267) (lf 864776894657298456) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 828752500516749320) (lf 58827831894059) (lf 58827831894059)) (lf 7449731143) (lf 3293453)) (node (node (lf 9731940489) (lf 136354878160924) (lf 9731940489) (lf 9731940489)) (node (lf 4362477613) (lf 6051207677487115059220) (lf 4362477613) (lf 4362477613)) (lf 16711950537) (lf 3178821)) (node (node (lf 102814874558611) (lf 136352865189952) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244511) (lf 7305676349792728727578) (lf 35738356244511) (lf 35738356244511)) (lf 9445746397716005126304) (lf 100064618266648))) (node (node (node (lf 1597575) (lf 112163608944716) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 101165808181280) (lf 11208532131) (lf 11208532131)) (lf 99740291233317385788735498) (lf 17249018041)) (node (node (lf 112710479126669) (lf 125357210992664) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695749628042) (lf 7674728314962298044424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 123709085556937) (lf 3490073)) (node (node (lf 12013707411) (lf 1117009267363840044) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 7674566191972782178324) (lf 12550856883) (lf 12550856883)) (lf 999920078253801626) (lf 3211601)) (node (node (lf 1279039888305635340) (lf 981901280421822548) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1153027620096835744) (lf 828759099465662500) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 1099008066820260004) (lf 16644104216))) (node (node (node (lf 4630683653) (lf 981901273039798283) (lf 4630683653) (lf 4630683653)) (node (lf 94569074278532) (lf 134704134553680) (lf 94569074278532) (lf 94569074278532)) (lf 44535388921925) (lf 1153055660864929980)) (node (node (lf 385035) (lf 136354072313880) (lf 385035) (lf 385035)) (node (lf 103915728511141) (lf 8781316788803793485836) (lf 103915728511141) (lf 103915728511141)) (lf 1728659) (lf 3277089)) (node (node (lf 117108525670547) (lf 136352865108022) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 909828289731313684) (lf 100617327796375) (lf 100617327796375)) (lf 12913153249393756454942) (lf 3244383)) (node (node (lf 6936696433977169445004) (lf 1117009269511323724) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 7453277332776530870314) (lf 1613893) (lf 1613893)) (lf 13355992209000575549482) (lf 136349911056395))) (node (node (node (lf 1122439) (lf 136354475016199) (lf 1122439) (lf 1122439)) (node (lf 3288653861) (lf 6272559592575707807752) (lf 3288653861) (lf 3288653861)) (lf 130305886822541) (lf 3260675)) (node (node (lf 1695879) (lf 8633941003393546321948) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 6493992581253686394892) (lf 7449485359) (lf 7449485359)) (lf 1728663) (lf 3473717)) (node (node (lf 12282224791) (lf 136352865140794) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751532957909018) (lf 828750302701420570) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 193520556818464) (lf 3449251)) (node (node (lf 6375858207) (lf 1117021365078933594) (lf 6375858207) (lf 6375858207)) (lf 125908377182341) (lf 15906676941) (lf 837769595577647158)))) (node (node (node (node (lf 286739) (lf 1053944576715079738) (lf 286739) (lf 286739)) (node (lf 106113677893777) (lf 720657312494387220) (lf 106113677893777) (lf 106113677893777)) (lf 13490512009) (lf 811059)) (node (node (lf 1400971) (lf 136349911056408) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 6494019600652427411464) (lf 102816082665643) (lf 102816082665643)) (lf 14966989007) (lf 3244303)) (node (node (lf 10805715081) (lf 1116994973712465964) (lf 10805715081) (lf 10805715081)) (node (lf 532529) (lf 6051225691885624573972) (lf 532529) (lf 532529)) (lf 12765696389844703002698) (lf 3211591)) (node (node (lf 120409073868947) (lf 1035944475413348416) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 999883785980330010) (lf 175926223028272) (lf 175926223028272)) (lf 15369789635) (lf 13422878744))) (node (node (node (lf 1335443) (lf 15436677255) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 1103489671851704356) (lf 11476983971) (lf 11476983971)) (lf 129206375243971) (lf 1007675)) (node (node (lf 112711552835717) (lf 116561655005208) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 5903624713299868942348) (lf 24741897609229) (lf 24741897609229)) (lf 1008921229322190992) (lf 3277083)) (node (node (lf 14161207443) (lf 136354744074284) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 828752501322055700) (lf 12550824083) (lf 12550824083)) (lf 14832853205) (lf 3391829)) (node (node (lf 88521223397517) (lf 1053958874459881556) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 8781442902787499622436) (lf 5033730115) (lf 5033730115)) (lf 131407143526599) (lf 819740903416971292))) (node (node (node (lf 13221568645) (lf 136353670029396) (lf 13221568645) (lf 13221568645)) (node (lf 125355869642884) (lf 6051162634893771505672) (lf 125355869642884) (lf 125355869642884)) (lf 1495239061920104516) (lf 2097374)) (node (node (lf 647215) (lf 16644866072) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 5903651734897633214476) (lf 130304007577741) (lf 130304007577741)) (lf 186922681647172) (lf 3457321)) (node (node (lf 116558702747794) (lf 1117012566569861174) (lf 116558702747794) (lf 116558702747794)) (node (lf 101167352037526) (lf 7674755343157132083220) (lf 101167352037526) (lf 101167352037526)) (lf 15101321435) (lf 3408225)) (node (node (lf 8117414155484147122316) (lf 136354878554188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111478853827) (lf 936849889374634032) (lf 117111478853827) (lf 117111478853827)) (lf 130307900137643) (lf 109962706640940))) (node (node (node (lf 1122313) (lf 128658162139147) (lf 1122313) (lf 1122313)) (node (lf 401447) (lf 6493929528659879837704) (lf 401447) (lf 401447)) (lf 8707854109071898132620) (lf 3482023)) (node (node (lf 7600842271574581133446) (lf 1008916278163537948) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 747674508118507532) (lf 7449600047) (lf 7449600047)) (lf 14967005383) (lf 3391803)) (node (node (lf 18143619768329) (lf 8265123232001670463546) (lf 18143619768329) (lf 18143619768329)) (node (lf 103366643826842) (lf 6493992588950267789338) (lf 103366643826842) (lf 103366643826842)) (lf 123710025212065) (lf 3391869)) (node (node (lf 10671579287) (lf 1117021365481586784) (lf 10671579287) (lf 10671579287)) (lf 8412670170696942895236) (lf 1957999) (lf 954863185889493046)))) (node (node (node (node (lf 1106053) (lf 109964048785472) (lf 1106053) (lf 1106053)) (node (lf 1008894837821505680) (lf 1103472078725873686) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14027399305) (lf 2007219)) (node (node (lf 42333143932933) (lf 109963377033240) (lf 42333143932933) (lf 42333143932933)) (node (lf 129205167038635) (lf 792708305369038856) (lf 129205167038635) (lf 129205167038635)) (lf 16040714443) (lf 3195157)) (node (node (lf 14027071633) (lf 981894681473007660) (lf 14027071633) (lf 14027071633)) (node (lf 105564995961004) (lf 7674539170375017906196) (lf 105564995961004) (lf 105564995961004)) (lf 122610379350219) (lf 3162443)) (node (node (lf 8043618171440365453450) (lf 8634085138372831739968) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557171361) (lf 909828290536620064) (lf 106115557171361) (lf 106115557171361)) (lf 15504007331) (lf 116557292929048))) (node (node (node (lf 1089541) (lf 16644636811) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 101166210834470) (lf 15235113123) (lf 15235113123)) (lf 129207314800843) (lf 2105565)) (node (node (lf 7527046280383705464964) (lf 15436677144) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351104630041640972) (lf 6493920523659648335884) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 6107586627) (lf 3391773)) (node (node (lf 1220629) (lf 1116994974383554614) (lf 1220629) (lf 1220629)) (node (lf 20669939732) (lf 6494001592850987663380) (lf 20669939732) (lf 20669939732)) (lf 15101305037) (lf 3359067)) (node (node (lf 103914386186381) (lf 126458468565082) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 882806693175001126) (lf 14161584323) (lf 14161584323)) (lf 130857387704518) (lf 954848891969896476))) (node (node (node (lf 11074183301) (lf 126458467663883) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 630578718783406088) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 114912724082829) (lf 2105569)) (node (node (lf 1302673) (lf 1116992773615435804) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 828747003226963980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295916741) (lf 3391789)) (node (node (lf 1237015) (lf 136354878373942) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 6493992586751244533782) (lf 136352328261814) (lf 136352328261814)) (lf 14967070927) (lf 3359083)) (node (node (lf 2214846487) (lf 1117012568583127124) (lf 2214846487) (lf 2214846487)) (lf 125908377182403) (lf 129207851638955) (lf 981879286095626284))) (node (node (node (lf 79174032212100) (lf 16644882439) (lf 79174032212100) (lf 79174032212100)) (node (lf 303113) (lf 693629113566707720) (lf 303113) (lf 303113)) (lf 5436465227) (lf 3211529)) (node (node (lf 3288473613) (lf 8265096193911231774748) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 7453250294686092181516) (lf 11745452199) (lf 11745452199)) (lf 1843413) (lf 3350935)) (node (node (lf 32437673631771) (lf 1117015865373229114) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559227) (lf 828753601236353050) (lf 12953559227) (lf 12953559227)) (lf 123710025113761) (lf 3506557)) (node (node (lf 1318945) (lf 1103463281693196296) (lf 1318945) (lf 1318945)) (lf 1468216364241534982) (lf 16040943791) (lf 136351656099851))))) (node (node (node (node (node (lf 90117) (lf 954865381221548043) (lf 90117) (lf 90117)) (node (lf 53330676293657) (lf 1103463281961631756) (lf 53330676293657) (lf 53330676293657)) (lf 15503777987) (lf 909361)) (node (node (lf 1138699) (lf 774704900767711256) (lf 1138699) (lf 1138699)) (node (lf 32438747504683) (lf 6125057697579801018376) (lf 32438747504683) (lf 32438747504683)) (lf 6375989323) (lf 3195149)) (node (node (lf 3288604689) (lf 8634085118581622439964) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622125) (lf 909804095509348364) (lf 35737416622125) (lf 35737416622125)) (lf 2040009) (lf 3506497)) (node (node (lf 85232590957989897410068490) (lf 981894682815184960) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 8781397861293667696666) (lf 12684992669) (lf 12684992669)) (lf 15101206689) (lf 85763786211339))) (node (node (node (lf 1138823) (lf 1053947873035026443) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 936833393143447578) (lf 1335331) (lf 1335331)) (lf 58829979623499) (lf 2040053)) (node (node (lf 81000834017453136398098442) (lf 136351924568088) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 891787497708175368) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6510223439) (lf 3277079)) (node (node (lf 1812127763) (lf 136352865026092) (lf 1812127763) (lf 1812127763)) (node (lf 450611) (lf 828750302298767380) (lf 450611) (lf 450611)) (lf 120410684874907) (lf 3490125)) (node (node (lf 15944730714125) (lf 954875284611039308) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197630113) (lf 7305658340891777351716) (lf 141300197630113) (lf 141300197630113)) (lf 125909316706469) (lf 123151744958475))) (node (node (node (lf 1409392645) (lf 136353133158476) (lf 1409392645) (lf 1409392645)) (node (lf 368677) (lf 16443179070) (lf 368677) (lf 368677)) (lf 8634058123378647646346) (lf 1941725)) (node (node (lf 385041) (lf 126458064961560) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 7453151215494289850380) (lf 95119232770189) (lf 95119232770189)) (lf 14295916691) (lf 3178785)) (node (node (lf 5704491029) (lf 125357748830262) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957927) (lf 828759098391920660) (lf 101717107957927) (lf 101717107957927)) (lf 8265136760400524181660) (lf 3539291)) (node (node (lf 103914654638221) (lf 16644866248) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161633475) (lf 1071957877524906022) (lf 14161633475) (lf 14161633475)) (lf 1925227) (lf 1008892087766876188))) (node (node (node (lf 188423) (lf 125359358738443) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 5903624711100845686792) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 114912724033677) (lf 3195139)) (node (node (lf 1695883) (lf 1116994972638724124) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 828750301761896460) (lf 1433647) (lf 1433647)) (lf 9003002017000365523092) (lf 3375413)) (node (node (lf 10256632915856673923078) (lf 954873084648259642) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1531963) (lf 7674755344256643710998) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 3457393)) (node (node (lf 6375596059) (lf 1117015867520712794) (lf 6375596059) (lf 6375596059)) (lf 125908377247941) (lf 15906726117) (lf 1053936877918584843)))) (node (node (node (node (lf 155659) (lf 125356808290315) (lf 155659) (lf 155659)) (node (lf 87046201075363972919787536) (lf 101164466003980) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 110514274869385) (lf 1007699)) (node (node (lf 614411) (lf 109961631989784) (lf 614411) (lf 614411)) (node (lf 58827831861283) (lf 8781388844198808289288) (lf 58827831861283) (lf 58827831861283)) (lf 7449862223) (lf 3326221)) (node (node (lf 10805715085) (lf 1117021360918183964) (lf 10805715085) (lf 10805715085)) (node (lf 401453) (lf 6493929535256949604372) (lf 401453) (lf 401453)) (lf 136354475966664) (lf 3195205)) (node (node (lf 120407060603027) (lf 1117004870659440704) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 7453250302382673575962) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1859683) (lf 100064886702104))) (node (node (node (lf 1204363) (lf 119860189937675) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 1103478676735262756) (lf 11476967587) (lf 11476967587)) (lf 120410416455883) (lf 140754200461496)) (node (node (lf 112711552868493) (lf 1053947873035026456) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 7674755336560062316552) (lf 1417261) (lf 1417261)) (lf 1008921229322191048) (lf 3162395)) (node (node (lf 14161191059) (lf 1117012565898772524) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 8191075026037589147668) (lf 12282388643) (lf 12282388643)) (lf 990912328639266970) (lf 3244369)) (node (node (lf 1279038238836817932) (lf 1008922878186094676) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602263833815416992) (lf 792723698531827748) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1099004218327990436) (lf 16643194891))) (node (node (node (lf 9463472261) (lf 981901276328181844) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642914) (lf 114361558327376) (lf 125355869642914) (lf 125355869642914)) (lf 44535388921869) (lf 17248936159)) (node (node (lf 647179) (lf 1053965465221333016) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 7231799293808627335180) (lf 97318390243469) (lf 97318390243469)) (lf 14698569923) (lf 3326241)) (node (node (lf 117108525670533) (lf 8043699250522946633782) (lf 117108525670533) (lf 117108525670533)) (node (lf 101167352135846) (lf 936849887495585812) (lf 101167352135846) (lf 101167352135846)) (lf 12913153249393756454942) (lf 3277151)) (node (node (lf 8117288054694580748428) (lf 8634058123372137234508) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412128323) (lf 936849888971980842) (lf 46734412128323) (lf 46734412128323)) (lf 13355992209000575352874) (lf 136349911965724))) (node (node (node (lf 1237127) (lf 136354475335776) (lf 1237127) (lf 1237127)) (node (lf 2617548809) (lf 6493920521460625080328) (lf 2617548809) (lf 2617548809)) (lf 8707854109071898132676) (lf 3350935)) (node (node (lf 1433759) (lf 1116998271173656604) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 6272640659568023879692) (lf 3154468903) (lf 3154468903)) (lf 1827015) (lf 3506485)) (node (node (lf 819742003734659206) (lf 1117004870256787514) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104749883086422042) (lf 7453205266386399789082) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1585320401457250336) (lf 3187075)) (node (node (lf 10805829787) (lf 1053967672163516512) (lf 10805829787) (lf 10805829787)) (lf 8412670172896167502018) (lf 15906676909) (lf 864791188308672523)))) (node (node (node (node (lf 548883) (lf 136351925198906) (lf 548883) (lf 548883)) (node (lf 123708011454621) (lf 1103478675661520916) (lf 123708011454621) (lf 123708011454621)) (lf 14027399365) (lf 679987)) (node (node (lf 1663115) (lf 864785690750451736) (lf 1663115) (lf 1663115)) (node (lf 129204361732267) (lf 765686707604766728) (lf 129204361732267) (lf 129204361732267)) (lf 16040730831) (lf 3260687)) (node (node (lf 11879456905) (lf 900825490133614636) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 6125012668180596998164) (lf 106114751783085) (lf 106114751783085)) (lf 12765696389844703002650) (lf 3227975)) (node (node (lf 6862900449933387776138) (lf 1117009268706017344) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 6494001599448057430048) (lf 175926223028256) (lf 175926223028256)) (lf 15369789603) (lf 13421969419))) (node (node (node (lf 1597587) (lf 15436677259) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 1103490771363348516) (lf 12013854883) (lf 12013854883)) (lf 129207314784459) (lf 3113082)) (node (node (lf 112711552966797) (lf 119860189937688) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 6051198665889813790732) (lf 26941055082509) (lf 26941055082509)) (lf 1008921229322158224) (lf 3293467)) (node (node (lf 12013756563) (lf 136354878292012) (lf 12013756563) (lf 12013756563)) (node (lf 837769598262853778) (lf 738671706910261268) (lf 837769598262853778) (lf 837769598262853778)) (lf 14832853197) (lf 3424597)) (node (node (lf 121506840682651) (lf 136353670561876) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033746499) (lf 828755801064947750) (lf 5033746499) (lf 5033746499)) (lf 131407143526567) (lf 837755301926486044))) (node (node (node (lf 10000375941) (lf 136353669611531) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 6124949611188743929864) (lf 1368103) (lf 1368103)) (lf 1495239061920104460) (lf 17181819102)) (node (node (lf 81605370723245044590002182) (lf 16644882456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 6051225687487578062860) (lf 103915460010125) (lf 103915460010125)) (lf 186922681647124) (lf 3195179)) (node (node (lf 116558232961156) (lf 1026943872557383734) (lf 116558232961156) (lf 116558232961156)) (node (lf 100617260679318) (lf 693636810148102166) (lf 100617260679318) (lf 100617260679318)) (lf 15101321435) (lf 3473761)) (node (node (lf 8117414157133615890572) (lf 1117021364139409484) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907571876035) (lf 909834889216999492) (lf 125907571876035) (lf 125907571876035)) (lf 131407411962059) (lf 954857684640038923))) (node (node (node (lf 1677795333) (lf 128658162409578) (lf 1677795333) (lf 1677795333)) (node (lf 319497) (lf 828744803935240200) (lf 319497) (lf 319497)) (lf 8707854107422429315212) (lf 3514795)) (node (node (lf 1187857) (lf 1053952274437324828) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 7305658327697637818380) (lf 11879702699) (lf 11879702699)) (lf 14967005335) (lf 3440955)) (node (node (lf 18143619751945) (lf 8634058113476532584506) (lf 18143619751945) (lf 18143619751945)) (node (lf 103366643761306) (lf 7453223280784909303834) (lf 103366643761306) (lf 103366643761306)) (lf 15101321425) (lf 3416479)) (node (node (lf 14966579355) (lf 16644882660) (lf 14966579355) (lf 14966579355)) (lf 8412670172895966150788) (lf 16040943847) (lf 981884783653765174)))) (node (node (node (node (lf 1138821) (lf 954868679756480523) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079196) (lf 134702523662358) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 936859236700815496) (lf 1859795)) (node (node (lf 42334217805837) (lf 136351656099864) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082649251) (lf 7674638242969750470664) (lf 102816082649251) (lf 102816082649251)) (lf 14966972615) (lf 3277077)) (node (node (lf 14027202705) (lf 1008916279237279788) (lf 14027202705) (lf 14027202705)) (node (lf 97318457409680) (lf 6051252713483388846100) (lf 97318457409680) (lf 97318457409680)) (lf 122610379350171) (lf 3195211)) (node (node (lf 8043618172539877081226) (lf 1117015865775882304) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557105825) (lf 936849888300892192) (lf 106115557105825) (lf 106115557105825)) (lf 15772442819) (lf 116553869885451))) (node (node (node (lf 872488965) (lf 954875276826345483) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 134702523875376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 129207314768067) (lf 2105533)) (node (node (lf 7527046286980976582794) (lf 128656283090968) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351106279510409228) (lf 828743704692031500) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 6107586579) (lf 3440925)) (node (node (lf 5704425491) (lf 900825490804703286) (lf 5704425491) (lf 5704425491)) (node (lf 169328146415636) (lf 828753600833699860) (lf 169328146415636) (lf 169328146415636)) (lf 15101304989) (lf 3391835)) (node (node (lf 121506572230797) (lf 1053962172994764890) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 891813892429758502) (lf 15235326147) (lf 15235326147)) (lf 130857387704486) (lf 954848888546885643))) (node (node (node (lf 13221666949) (lf 1053962166686400523) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 7231754255613330292744) (lf 127005875298467) (lf 127005875298467)) (lf 112713566560397) (lf 2105537)) (node (node (lf 1433745) (lf 7084387479601361141788) (lf 1433745) (lf 1433745)) (node (lf 8707655931444491223180) (lf 7453178237092054122508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14295916693) (lf 3440941)) (node (node (lf 30238247673875) (lf 1117021362663014454) (lf 30238247673875) (lf 30238247673875)) (node (lf 136352328261814) (lf 828753600967917590) (lf 136352328261814) (lf 136352328261814)) (lf 1827035) (lf 3457387)) (node (node (lf 4228128799) (lf 1117015867118059604) (lf 4228128799) (lf 4228128799)) (lf 125907840344261) (lf 1071986469458690250) (lf 1008900880973791243))) (node (node (node (lf 900799099506311300) (lf 16644882443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 401417) (lf 7305604282303086018568) (lf 401417) (lf 401417)) (lf 5436465223) (lf 3227913)) (node (node (lf 5435957261) (lf 1117009266290098204) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 7453277316283856453644) (lf 16040452267) (lf 16040452267)) (lf 1745097) (lf 3375425)) (node (node (lf 32437539397651) (lf 136354744188986) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685107373) (lf 7231871359099246788634) (lf 12685107373) (lf 12685107373)) (lf 15101305041) (lf 3539325)) (node (node (lf 35736342749213) (lf 1103472077786349576) (lf 35736342749213) (lf 35736342749213)) (lf 179225630400518) (lf 16040911055) (lf 136351656796214))))) (node (node (node (node (node (lf 155653) (lf 954865384912748602) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 693631316683603980) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8486430125394151096454) (lf 7449747505)) (node (node (lf 106507) (lf 819740897712504856) (lf 106507) (lf 106507)) (node (lf 58826892337187) (lf 6272631650169745866760) (lf 58826892337187) (lf 58826892337187)) (lf 7449731147) (lf 3244301)) (node (node (lf 5436088337) (lf 1117015863359963164) (lf 5436088337) (lf 5436088337)) (node (lf 401455) (lf 5682272796012252938260) (lf 401455) (lf 401455)) (lf 15101239497) (lf 3522881)) (node (node (lf 102815008792731) (lf 1008916280579457088) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244535) (lf 6494019610548032061466) (lf 35738356244535) (lf 35738356244535)) (lf 17248821409) (lf 85771235328024))) (node (node (node (lf 1204359) (lf 136352327270411) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 1103472079396962336) (lf 2885984291) (lf 2885984291)) (lf 99739700883462732043010058) (lf 2007269)) (node (node (lf 95117487743109) (lf 109964048203800) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633859947400709554314) (lf 909801896486092808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6510223437) (lf 3293463)) (node (node (lf 10134659219) (lf 8043699245025388494892) (lf 10134659219) (lf 10134659219)) (node (lf 483379) (lf 720657308400746516) (lf 483379) (lf 483379)) (lf 999920078253867210) (lf 3539277)) (node (node (lf 18143888187405) (lf 1053954476413370444) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620096901296) (lf 7453232293481722200100) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 130307497435301) (lf 128649974185995))) (node (node (node (lf 2483134469) (lf 136353132675083) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 134703329247300) (lf 125905692565667) (lf 125905692565667)) (lf 8634058124478159274122) (lf 1941693)) (node (node (lf 647185) (lf 136353669611544) (lf 647185) (lf 647185)) (node (lf 130303739125925) (lf 7674512144379207122956) (lf 130303739125925) (lf 130303739125925)) (lf 1794259) (lf 3211553)) (node (node (lf 5704425477) (lf 126457260458038) (lf 5704425477) (lf 5704425477)) (node (lf 101717107957911) (lf 7453277320681902964756) (lf 101717107957911) (lf 101717107957911)) (lf 1826911) (lf 3162463)) (node (node (lf 121506840682637) (lf 16644882632) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 792726997066711082) (lf 15235375299) (lf 15235375299)) (lf 61030076604459) (lf 1053928081825431563))) (node (node (node (lf 319495) (lf 126458870718560) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 6051198663690790535176) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 130306155323533) (lf 3227907)) (node (node (lf 1302663) (lf 900825489059872796) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 7453205258689818394636) (lf 3288719403) (lf 3288719403)) (lf 1827027) (lf 3391797)) (node (node (lf 10256632915856606773254) (lf 981894682412531770) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 6051252716781923729434) (lf 34638576050203) (lf 34638576050203)) (lf 53332689952801) (lf 3482023)) (node (node (lf 4228112407) (lf 136354744451162) (lf 4228112407) (lf 4228112407)) (lf 117111747289221) (lf 15906726093) (lf 136350984929291)))) (node (node (node (node (lf 286731) (lf 125356808953914) (lf 286731) (lf 286731)) (node (lf 106113677910173) (lf 909804098797781004) (lf 106113677910173) (lf 106113677910173)) (lf 14027399367) (lf 1007667)) (node (node (lf 1155211) (lf 1008892084880637976) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 6494001586253917896712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14027448523) (lf 3162383)) (node (node (lf 11879456909) (lf 1116992774689177644) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 828744804740546580) (lf 35737416605713) (lf 35737416605713)) (lf 1794139) (lf 3342661)) (node (node (lf 120409073885339) (lf 8265096213702441074752) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 7453277323980437848090) (lf 1581121) (lf 1581121)) (lf 15504023779) (lf 102263909990424))) (node (node (node (lf 1335435) (lf 119860190339162) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 792723702625468452) (lf 12013838499) (lf 12013838499)) (lf 129206509478091) (lf 1007723)) (node (node (lf 95118293049477) (lf 136352327270424) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 5534689831825006821388) (lf 26941055131685) (lf 26941055131685)) (lf 8265082710607389065360) (lf 3195163)) (node (node (lf 10403111059) (lf 1026943871886295084) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 6125057704176870785044) (lf 12282388627) (lf 12282388627)) (lf 999919527894007962) (lf 3260753)) (node (node (lf 1279039888305586188) (lf 125358554284116) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 7305703376888051138596) (lf 1597507) (lf 1597507)) (lf 9003074083391570215076) (lf 16644136984))) (node (node (node (lf 10000343173) (lf 1008922874092453972) (lf 10000343173) (lf 10000343173)) (node (lf 125355399856260) (lf 5460866824533992112136) (lf 125355399856260) (lf 125355399856260)) (lf 42336231399437) (lf 17181819102)) (node (node (lf 385055) (lf 136354475016216) (lf 385055) (lf 385055)) (node (lf 130304007577765) (lf 7453160222693544607756) (lf 130304007577765) (lf 130304007577765)) (lf 14698569875) (lf 3227943)) (node (node (lf 85771907383428) (lf 1117004869988352054) (lf 85771907383428) (lf 85771907383428)) (node (lf 101167352135830) (lf 7453367392674450538516) (lf 101167352135830) (lf 101167352135830)) (lf 1576312652513787934) (lf 3318163)) (node (node (lf 8117414157133615939732) (lf 1117015866581188684) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953868503918561476612) (lf 7674755355251759988778) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 13355992207350703931434) (lf 837764098019508268))) (node (node (node (lf 1368199) (lf 136354475016203) (lf 1368199) (lf 1368199)) (node (lf 319525) (lf 828743704423596040) (lf 319525) (lf 319525)) (lf 8117504253868195217548) (lf 3416479)) (node (node (lf 1695903) (lf 954873082634993692) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 6494001588452941152268) (lf 4228243499) (lf 4228243499)) (lf 1826967) (lf 3522869)) (node (node (lf 18143619768341) (lf 1035944475010695226) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816351084699) (lf 7674566195271317061658) (lf 102816351084699) (lf 102816351084699)) (lf 193520556703776) (lf 3219847)) (node (node (lf 10805829783) (lf 136354744500320) (lf 10805829783) (lf 10805829783)) (lf 7822338331541218279556) (lf 15906480301) (lf 109963377729590)))) (node (node (node (node (lf 548899) (lf 136351924568075) (lf 548899) (lf 548899)) (node (lf 123708011454609) (lf 134702523645972) (lf 123708011454609) (lf 123708011454609)) (lf 114912455598217) (lf 2007267)) (node (node (lf 1155085) (lf 109962705862680) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 7305676339897124077576) (lf 102815948431523) (lf 102815948431523)) (lf 13893198023) (lf 3293455)) (node (node (lf 14026940553) (lf 1116998272247398444) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 6272586620770541846548) (lf 106114751766673) (lf 106114751766673)) (lf 12765696389844702937114) (lf 3260743)) (node (node (lf 8043492070650799079562) (lf 1026940574693539904) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 828753601639006240) (lf 175926222913568) (lf 175926222913568)) (lf 15772475619) (lf 13422911512))) (node (node (node (lf 1597603) (lf 128656283090955) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 1103496268921569316) (lf 15235080355) (lf 15235080355)) (lf 120410416439491) (lf 2105589)) (node (node (lf 6346382602072256233604) (lf 123158724870168) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510458404) (lf 6124985642184786214924) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1008921229187940496) (lf 3326235)) (node (node (lf 14161240211) (lf 1117021361991925804) (lf 14161240211) (lf 14161240211)) (node (lf 169328146415636) (lf 7453223277486374420500) (lf 169328146415636) (lf 169328146415636)) (lf 14832853149) (lf 3490133)) (node (node (lf 86322065875085) (lf 1008926176720978010) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 828759099599880230) (lf 13356277955) (lf 13356277955)) (lf 127008828350631) (lf 864776899690758172))) (node (node (node (lf 11074117765) (lf 1008926169741606923) (lf 11074117765) (lf 11074117765)) (node (lf 3691307043) (lf 6272523563778688778248) (lf 3691307043) (lf 3691307043)) (lf 114912724082885) (lf 1949918)) (node (node (lf 1187979) (lf 136355146186776) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 6125012663782550487052) (lf 130303739076749) (lf 130303739076749)) (lf 1531270608053633044) (lf 3309867)) (node (node (lf 954848892909928580) (lf 1117015865104793654) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 8191048005539336503318) (lf 136902151184567) (lf 136902151184567)) (lf 1843423) (lf 3490145)) (node (node (lf 1302559) (lf 8265123246295321624660) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 936856486981271620) (lf 117111747289283) (lf 117111747289283)) (lf 131407411962027) (lf 954857688331354156))) (node (node (node (lf 1677860873) (lf 16644866059) (lf 1677860873) (lf 1677860873)) (node (lf 3288637449) (lf 675614715057192968) (lf 3288637449) (lf 3288637449)) (lf 8707854109071898083468) (lf 3383707)) (node (node (lf 1140957193) (lf 136352864895004) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 7453232280287582666764) (lf 11879702695) (lf 11879702695)) (lf 14966907031) (lf 3522875)) (node (node (lf 1261025489527668744) (lf 1117012566838296634) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 846779546229620890) (lf 6272640667264605274138) (lf 846779546229620890) (lf 846779546229620890)) (lf 15101321377) (lf 3441021)) (node (node (lf 14966579351) (lf 136355147186282) (lf 14966579351) (lf 14966579351)) (lf 8412670172896167501956) (lf 131407411994799) (lf 1008906381418037302)))) (node (node (node (node (lf 1204357) (lf 981890277923356683) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773776) (lf 1103472078994309146) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1663051) (lf 1859763)) (node (node (lf 80999653353768227677749252) (lf 109963645501464) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361715875) (lf 8781442887394336833544) (lf 129204361715875) (lf 129204361715875)) (lf 16040714439) (lf 3162391)) (node (node (lf 1204243) (lf 125357748748332) (lf 1204243) (lf 1204243)) (node (lf 105564995960976) (lf 6125039689778361270292) (lf 105564995960976) (lf 105564995960976)) (lf 122610245066955) (lf 3342667)) (node (node (lf 1286173) (lf 136354744238144) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 6272640672762163413028) (lf 106115288670369) (lf 106115288670369)) (lf 15772442787) (lf 116557561364504))) (node (node (node (lf 1409359877) (lf 125358016397323) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 101166881923120) (lf 1351717) (lf 1351717)) (lf 8043708269824413548682) (lf 2007277)) (node (node (lf 7527046286980775231620) (lf 16644636696) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 666609714825691148) (lf 97318390292645) (lf 97318390292645)) (lf 1745107) (lf 3473693)) (node (node (lf 1946361877) (lf 1026926280371077174) (lf 1946361877) (lf 1946361877)) (node (lf 20669825044) (lf 7305658332095684329492) (lf 20669825044) (lf 20669825044)) (lf 14832804045) (lf 3440987)) (node (node (lf 88521223348365) (lf 136354073215066) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 909828290939273254) (lf 13624729795) (lf 13624729795)) (lf 127008761233574) (lf 954848892238331932))) (node (node (node (lf 13221798021) (lf 136354072682586) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 7453115184498247565320) (lf 127005875364007) (lf 127005875364007)) (lf 121509793849485) (lf 17249018081)) (node (node (lf 1695889) (lf 900822190524940316) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 7674539165976971395084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14832804037) (lf 3457325)) (node (node (lf 30238650343447) (lf 900825491073138746) (lf 30238650343447) (lf 30238650343447)) (node (lf 16644513974) (lf 999881586957074454) (lf 16644513974) (lf 16644513974)) (lf 14967070879) (lf 3506539)) (node (node (lf 6375612447) (lf 136354744402004) (lf 6375612447) (lf 6375612447)) (lf 125908377215173) (lf 1071986469458690218) (lf 125355868651531))) (node (node (node (lf 900799099506311300) (lf 16644882571) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1333091880531165192) (lf 6125039683181291503624) (lf 1333091880531165192) (lf 1333091880531165192)) (lf 6376005711) (lf 3260681)) (node (node (lf 2214731785) (lf 8265123215508996046876) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 882806691430170636) (lf 16040452263) (lf 16040452263)) (lf 2040021) (lf 3408193)) (node (node (lf 50031738724379) (lf 136354878406714) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 7305658335394219212826) (lf 12685107357) (lf 12685107357)) (lf 15101304993) (lf 3383707)) (node (node (lf 35736342732825) (lf 1103478674856214536) (lf 35736342732825) (lf 35736342732825)) (lf 1468216364241534982) (lf 16040911023) (lf 864793392365174842))))) (node (node (node (node (node (lf 286725) (lf 981886979388424203) (lf 286725) (lf 286725)) (node (lf 87046200935750735069642768) (lf 1103472078054785036) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 114912455614661) (lf 663601)) (node (node (lf 221195) (lf 837755296490422296) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 6493992579054663139336) (lf 58827831877675) (lf 58827831877675)) (lf 6375989319) (lf 3260685)) (node (node (lf 5436219409) (lf 136354743943196) (lf 5436219409) (lf 5436219409)) (node (lf 4362477615) (lf 5903633724897170210836) (lf 4362477615) (lf 4362477615)) (lf 16711950549) (lf 3547567)) (node (node (lf 120407194837147) (lf 1053952276853243968) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244527) (lf 828755800259641370) (lf 35738356244527) (lf 35738356244527)) (lf 141302345375905) (lf 94567328481304))) (node (node (node (lf 1335431) (lf 136352327884864) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 134702523744288) (lf 2886000675) (lf 2886000675)) (lf 99740291179273090748661770) (lf 2007253)) (node (node (lf 95118293082253) (lf 954868679756480536) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913991695816810634) (lf 7453367386077380771848) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 12396644407632502292496) (lf 3326231)) (node (node (lf 10403094675) (lf 1117004869317263404) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 7453205263087864905748) (lf 3959873587) (lf 3959873587)) (lf 999920078253867162) (lf 3178833)) (node (node (lf 1279039888305635348) (lf 136353133690956) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1153027620096901280) (lf 6494019616045590200356) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 1099008066820260036) (lf 16643194887))) (node (node (node (lf 4630618117) (lf 136353133191244) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 134703463465030) (lf 125905692565637) (lf 125905692565637)) (lf 1679437) (lf 1810621)) (node (node (lf 253963) (lf 1008926169741606936) (lf 253963) (lf 253963)) (node (lf 130303739125901) (lf 8191020978444014092300) (lf 130303739125901) (lf 130303739125901)) (lf 1728707) (lf 3244321)) (node (node (lf 83418980732527781374738436) (lf 1053952276182155318) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 101165002375188) (lf 101717107859607) (lf 101717107859607)) (lf 53332690034719) (lf 3211615)) (node (node (lf 103914386137229) (lf 136355146956906) (lf 103914386137229) (lf 103914386137229)) (node (lf 8338874188302428700867) (lf 7305703380186586021930) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13355992209000575549514) (lf 136349911932956))) (node (node (node (lf 581639) (lf 1053965465221333003) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 6124985639985762959368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 121509793800333) (lf 3252619)) (node (node (lf 1433735) (lf 7822284264148849655836) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 7674566187574735667212) (lf 4228259887) (lf 4228259887)) (lf 1728711) (lf 3424565)) (node (node (lf 12282159251) (lf 1008916280176803898) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909034) (lf 6272613645666841002010) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 193520556818512) (lf 3252619)) (node (node (lf 6375596055) (lf 136354878668890) (lf 6375596055) (lf 6375596055)) (lf 125907840311429) (lf 15906726061) (lf 136350985707564)))) (node (node (node (node (lf 548875) (lf 1053944574500093963) (lf 548875) (lf 548875)) (node (lf 123708011454623) (lf 1103464382010146836) (lf 123708011454623) (lf 123708011454623)) (lf 114912455614601) (lf 811091)) (node (node (lf 1269899) (lf 1053928081825431576) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 828753600028393480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14027448519) (lf 3211535)) (node (node (lf 14026940557) (lf 900822191598682156) (lf 14026940557) (lf 14026940557)) (node (lf 4362477613) (lf 5903651739295679725588) (lf 4362477613) (lf 4362477613)) (lf 52232909840411) (lf 3162439)) (node (node (lf 120409073901723) (lf 1026937276158607424) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 936849887898239002) (lf 35738356162593) (lf 35738356162593)) (lf 15772459235) (lf 105562444922904))) (node (node (node (lf 1597579) (lf 15302459527) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 134702523777060) (lf 15235063971) (lf 15235063971)) (lf 120410282221763) (lf 1007707)) (node (node (lf 112710479093893) (lf 112163608428568) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 5682263784414951669772) (lf 26941055131661) (lf 26941055131661)) (lf 941365585509941392) (lf 3244315)) (node (node (lf 12013723795) (lf 1117015864433705004) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 6493992585651732906004) (lf 12550824099) (lf 12550824099)) (lf 15101305051) (lf 3342673)) (node (node (lf 88521223397525) (lf 126458065911892) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 7453277329477995986980) (lf 4765294659) (lf 4765294659)) (lf 1099008066820014244) (lf 774704900767711243))) (node (node (node (lf 11074084997) (lf 136353669611527) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 5903588682303826657288) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 44535388872717) (lf 2097390)) (node (node (lf 647199) (lf 15436906520) (lf 647199) (lf 647199)) (node (lf 103915728511117) (lf 7674521151578461880332) (lf 103915728511117) (lf 103915728511117)) (lf 1744981) (lf 3260711)) (node (node (lf 954848892909928580) (lf 1117009268034928694) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 828762948696850582) (lf 7674728321559367811092) (lf 828762948696850582) (lf 828762948696850582)) (lf 1576312102422429726) (lf 3342687)) (node (node (lf 8117414157133615939724) (lf 136354744336460) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459208065340948484) (lf 909828291610361904) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 131407546245291) (lf 864785690750451723))) (node (node (node (lf 1630343) (lf 136354475368544) (lf 1630343) (lf 1630343)) (node (lf 3288653833) (lf 666607515802435592) (lf 3288653833) (lf 3288653833)) (lf 8707800064226900869260) (lf 3449251)) (node (node (lf 1695919) (lf 981894680399265820) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 828753600296828940) (lf 4228243495) (lf 4228243495)) (lf 1630359) (lf 3359035)) (node (node (lf 13745439023113) (lf 1117009268303364154) (lf 13745439023113) (lf 13745439023113)) (node (lf 103366643826858) (lf 6125057707475405668378) (lf 103366643826858) (lf 103366643826858)) (lf 123710025212113) (lf 3375485)) (node (node (lf 14966595743) (lf 136354878718048) (lf 14966595743) (lf 14966595743)) (lf 8412634141899923931268) (lf 1067481769849749676) (lf 954863182198259723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136351925231674) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649745649808) (lf 101165002874900) (lf 864779649745649808) (lf 864779649745649808)) (lf 13490495625) (lf 2007251)) (node (node (lf 42333143965709) (lf 136350984929304) (lf 42333143965709) (lf 42333143965709)) (node (lf 129204227498147) (lf 828759097586614280) (lf 129204227498147) (lf 129204227498147)) (lf 14966972619) (lf 3326223)) (node (node (lf 11879587985) (lf 918844286689706028) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 828747003763834900) (lf 864788446912544912) (lf 864788446912544912)) (lf 12765696388194831515674) (lf 3342663)) (node (node (lf 8043618172539944263818) (lf 1117012567240949824) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557171377) (lf 101165807681568) (lf 106115557171377) (lf 106115557171377)) (lf 15504007363) (lf 112155286503435))) (node (node (node (lf 7158066364012550996100) (lf 16644636807) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 134702523793446) (lf 12013887651) (lf 12013887651)) (lf 129206509461699) (lf 2105581)) (node (node (lf 7526974222789667537028) (lf 15302459416) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510458380) (lf 6272559594774731063308) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6107603027) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 900822192269770806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 20669939748) (lf 6272640663966070390804) (lf 20669939748) (lf 20669939748)) (lf 15101305045) (lf 3539285)) (node (node (lf 121506572230805) (lf 125358956937306) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624713411) (lf 101166210334758) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 109961632899100))) (node (node (node (lf 13221601413) (lf 125358956036107) (lf 13221601413) (lf 13221601413)) (node (lf 3691372583) (lf 6493884492663606050824) (lf 3691372583) (lf 3691372583)) (lf 121510062301387) (lf 2105593)) (node (node (lf 1187975) (lf 1116987276057215004) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 6272586616372495335436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 186922681532436) (lf 3375405)) (node (node (lf 116558702747780) (lf 136354744156214) (lf 116558702747780) (lf 116558702747780)) (node (lf 12886417590) (lf 828750302432985110) (lf 12886417590) (lf 12886417590)) (lf 15101321375) (lf 3514795)) (node (node (lf 2214846491) (lf 8634058127770183745620) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 936859785516154954) (lf 125907840311491) (lf 125907840311491)) (lf 131407411765419) (lf 981879282806915083))) (node (node (node (lf 9739988966106397196292) (lf 16644866187) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 401445) (lf 6272586614173472079880) (lf 401445) (lf 401445)) (lf 1695823) (lf 3178761)) (node (node (lf 2214731789) (lf 1117004868243521564) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 6494019602851450667020) (lf 16040468655) (lf 16040468655)) (lf 122059885166742) (lf 3309887)) (node (node (lf 1269787) (lf 1035951072080560186) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 6494001596149522546714) (lf 102816283967642) (lf 102816283967642)) (lf 141302345490641) (lf 3473789)) (node (node (lf 999887088878043286) (lf 136355147202666) (lf 999887088878043286) (lf 999887088878043286)) (lf 1468216364241534982) (lf 16040943823) (lf 136351656763446)))) (node (node (node (node (lf 1335429) (lf 125357210992651) (lf 1335429) (lf 1335429)) (node (lf 1008911880453079184) (lf 765696607303057434) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 50033081294923) (lf 1728691)) (node (node (lf 81000833945388945089052676) (lf 954865381221548056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167055019) (lf 909828288926007304) (lf 129205167055019) (lf 129205167055019)) (lf 16040845519) (lf 3211543)) (node (node (lf 1543675923) (lf 126457260376108) (lf 1543675923) (lf 1543675923)) (node (lf 105564995944592) (lf 6272613642368306118676) (lf 105564995944592) (lf 105564995944592)) (lf 122610245066907) (lf 3391821)) (node (node (lf 18143888236565) (lf 136354878455872) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 6494001601647080685604) (lf 141300197695665) (lf 141300197695665)) (lf 8634112179769926238370) (lf 119852807421963))) (node (node (node (lf 2483101701) (lf 126457528541260) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 1103496269726875696) (lf 303139) (lf 303139)) (lf 8634004080183119200394) (lf 2007261)) (node (node (lf 139275) (lf 136353132675096) (lf 139275) (lf 139275)) (node (lf 97318390292621) (lf 7231790286609372577804) (lf 97318390292621) (lf 97318390292621)) (lf 14698586323) (lf 3490077)) (node (node (lf 5704458261) (lf 1116998272918487094) (lf 5704458261) (lf 5704458261)) (node (lf 1499191) (lf 7453232284685629177876) (lf 1499191) (lf 1499191)) (lf 14832803997) (lf 3473755)) (node (node (lf 103914654638229) (lf 1053965471529648224) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161600707) (lf 936849888703545382) (lf 14161600707) (lf 14161600707)) (lf 130857387475110) (lf 981870486713761803))) (node (node (node (lf 1105927) (lf 136354072313867) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 7674476113383164837896) (lf 819750800901554310) (lf 819750800901554310)) (lf 130305886871693) (lf 17249018049)) (node (node (lf 1302667) (lf 7527109337371195686940) (lf 1302667) (lf 1302667)) (node (lf 8707709974640019669132) (lf 6051252709085342334988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14832803989) (lf 3506477)) (node (node (lf 84022336846697872777953286) (lf 1116998273186922554) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136352328261814) (lf 7453367393773962166294) (lf 136352328261814) (lf 136352328261814)) (lf 1827023) (lf 3285391)) (node (node (lf 2080595991) (lf 136354878619732) (lf 2080595991) (lf 2080595991)) (lf 117111478853765) (lf 1062978719843958954) (lf 125355869429804))) (node (node (node (lf 109960357789828) (lf 136355146186763) (lf 109960357789828) (lf 109960357789828)) (node (lf 1400875) (lf 6493974564656153624584) (lf 1400875) (lf 1400875)) (lf 7449747535) (lf 3326217)) (node (node (lf 3288473609) (lf 1035947771532361756) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 909828289194442764) (lf 1450033) (lf 1450033)) (lf 1843401) (lf 3440961)) (node (node (lf 85231410240267290920763402) (lf 1117021362931449914) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559213) (lf 7453232287984164061210) (lf 12953559213) (lf 12953559213)) (lf 123709890896033) (lf 16644136967)) (node (node (lf 53328528777241) (lf 134702523547656) (lf 53328528777241) (lf 53328528777241)) (lf 13490512067) (lf 1076488969238724782) (lf 109963646165050))))))
set_option maxRecDepth 524288 in
private def p25279 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be43a7472f8df21cba386c6f90e191d2e3af874a8d931d7c36446638eda198a385c76d0e1518ce3bd86328eef1de431947758eee18ca334c7750c65005e33480168ccb199400b46638cc6005a671c36503c20bb41c54c5f8246018c62f4cdd83ae3372642c06d190930de0488c36986702446194c318c4630c2614c0591851301608c8c04887b024c21e40bd811a02f205cc08d017116a631285a884bf01b412f443f812610fa221c0930885099e036826684c701b4131426180da0982132c06d04c90aa604882a88547024415142a581220a92153c091054d2fa60488be897db02445f6440580de10120b5c06b02d502060348080816f023405b40b5811a02d205dc08d0175169e31285a68b5f18942d745ab8c4a16aa2d6c6250b59138e31384e280fb01a403e462b8c4618aa5eec08f17b9065604781948327023c0c94199811e0662670c6590c91337e2f48648989701ac6254c5180d6314266ec0870242067c0bf4cdb8b3600da36ec6e903971d9436e41c98396191c0e44b27964e06840cf8ac2964f2b940d18b269897012c6254cd98bda11aa66bc04b0212302a66ac1ef0aea0862669c37b06e51d3608c84ae8def1d3437b4cd18c72191c1d2471d8df21c72615c04f1855333e34086ab8ed61aaa666c10d0639332e17a831a8d2708a412640d381a61a4c3af874b0a912fae0488bea999301a4027807c80f701a403d4cc78d26034a662c04f181901ee27f807a9987046c24780f09983046c655c49101e11a8663780a08d371d7c34d469180c2034c03086910ece1a84655815e997f0e3c1024cbd8e1e19da347c0d30d1e1c6e3b6871a8e27024417980f08883024c220468d822e08621fbc0d30d1a1a443b587670cee1c4c03b800907ed11160498444997701b417a80f0996f07840438cb699730374077831a996f048c1a08666996b00ec05043f980c20fe2659c58309651a5e34b80d2996315942a5416180c205c40b04caf81b232b6075831a99570cfc12f4ca98cf61caa645c1711915329e34680d2994b01640a64ca380c2010403b4ca1871a0c720b1c06102e2058a64fc0d901d60c7262cc01701a6316433146d58e9a1b5264ec22b05b91c5e37c871698df31bc0694c9b80aa0b0c64cc22b0491325e34780d298b70d940698c5b02fd3256086831698fb016463e4c9380c203d404e8077192319ec342428d86ca0a323b1c06d0ec5323e044828c991b0c241ca46f18ee61bc2645c06101fa0764102815f18c61b1a644c1170639321e39786f90d151a2636a874d0d1131c6046810d059631c2642c2f504bd1b4637487650da11d8e17a87628e771dcc39d4c8386220e4234ac69501a51cc63b987308ddf0c9419c4675872219d43774c81864a0cda627c10b189d31fe24980f098db04246364c7d84520922366c7670d9931ee363867b8ece19ea63cc06302c131de0b882048ccf018c3334c758efa1bba639c1190b06087a341c76d0d0531c602a80b48da71db43694c6f8d1a1dac3404c6d811a012c05a466b8e2e034c335869698d71a440694c698ece1c4a633c3b307f901e6026807898cb024c24680f098c331840694c638ece1a82630c6931832057a333c0d30d22199c3508164989f02340de8c4e8d3b1dac34e4c5580c63152358c75f0d61317e0ef815e8d5b1db4356470f8ed61c3a62ec0d30d22199c38983f698b71ab462cc76d0d1d315e3618206832f023c0cb4c558246314e06986910cce1a840b04c51824a05aa351c6a30ebe1b3a608c69d0ed619da34cc76d0d3109460498c108497092c00f82508337023c096819a989f014c05a47638452097a03fc06900fd19c63388762989b008401a824897f701445fd476f8ede18ca625c11100f1310e047819a846b310c3774233846608d43104335827208f419a4c4983fe15a2623c0a908e91dc60be81a68dcb1dcc37246e78c6615ac37387708df7304c01b46758cea1bea622c20307251b9e3b987508cdf1b9c1c9866f0dfd310e3be86e298830ce460ac633182a1b9a3b4c3930dfa19b633687710c651cce3b487328e731ce43be86b68d5304cc31046738ce61aa261fc77d0e7130f61b88373065e0a9261dc6bb18731da43734c3784720bec1524c3587021922619c2f9054912d629e85e907c611aa255c4ab01ba12d2618c6570c5530be116822b06e930b627a84f1026d30ae034811300f130a6094814c8aff0ef42bf4c27812612541de8444984b04940a64c2386f60dd2610c65b183f0dfc3244c1d81ba03b410c4c1b8e2a30663af86a2982f038c0748036982b1da43ba4c13845a08bc3104c11892e1112607c11103da0862606c111181701a403c47458ed61d12604c125029d088629c84748437088406c821a980f24541bd895e980b15e4601c4910965300608b8bff873a0c722c3c4a70e1e1dac393457f8126125421e45778b0e15fc324456f8aee15bc324457183de085c10c86610ae219225fcc093076e2fe25fec48f00de101c1da840497f701a408a841500f52fe622a848d08792fde31983910ee21dcc37e4bf58a8219225f9c62f08462fc62888bef8c661ce43be876e97db173c5f5c2fb054d2fa611882a297cf18bc21185ca97cb0ad45f1c6330dba1d943bb4be18a7219225efc62f0846145a5eec1350329130e26084c3006d2f6e3188327070a0d9a5ecc30f0569) (q (ReplayFast.packedGroup 6 0x29840b88b0e9c6b2c1455681a1160d38ce193808f0f420ce40be86e3160a2c4c63a834106d105d60ff817504e62c7239bc6ed0e6d34c6046802b0036023c69881c89c6312fc2954e2f982a0cda716c65b0ca138ae3aa856a9c5318c467d836a9c4f0dfc046801b012200b46108e259ab60b7a711c08d0122023c56b8b67034a2c52710c2dd1c3f038406a831c9c3b16343104e1b803600b41264e199b06172270bc7750ce2182270ac093011e3812709c6310cd9384625984709c1f0c946204e0d898a14aa705c02b01be05aa56ec1a5033e2b72704c0e101aa0c6a6c9cd930cd1381e6d784d09c0b13142ad852c9c070be411882609c03328c6ffcc1102bd37f617a8df89bf7015c05c4239846e08e43104df9845209826fbcdb3070602da6fac11b096137ce2428df187660ff26f7c08b09061c625bdcb7f089a2dea527c0f90206293a6f6c1171bd707bc0784de9891e12ba6f3c22b0545379625b85129bc7112c2248abe9bc30c3c5fb4ddf8bc2179421e4ddd893a19326edc11902162b121e0c4eb078219342d884049bb300ec225809e9baf143c2124689855e1a226eac05902a51a2604e8689191d374e25b8bf29ba31d543bb4dcf97f22b0a6e6c11f02462aba6e5c1331885314e0318c529b93017401b422585ca0894156828e9b8f12241fe4db5892a36d26e2c4f909fe0fb26e1c2d1063f043405c4319863e036c18c46ff98721bfa6e0c3a7038219226dfc2dd038a33fa6dec32906dd36ee2a080b303a536e6093819282a3055c00e81509b6f043c2584db5877a10121fac6c103550fae1f5802107e936ce08780b89b630c8c37683369b5f1cd43bb4dad897e138a6d5c0850112361a6d4c3e309c5369e3b7874f0b9536963ba87590b990ee630d85a90b4e01741dc83ec9b470f8c2d646f38de630e43774da18b1e176a6cfc213074d367629984330a49366e35f87769b33164c01b4d97810e022c6b38d95896e1cf46c9c73309a536460a584e290f7164c2c8803690b3216432b887a9b1f12fc2924d8d831a362e26285269b1318bc3bb4d87861e0ada6c2c1430355360e3ac87749b030a642ee4d7d8ede0c9463a836a90b335f442c8d7f8ab619426bec62f010e022c5f78d7b8a2a35e62a286509aef0a641b74d758efa35b26b9cbef0a2935c6192836a9adf08ac1524d6d811602146b5c4a508a535a60438085035308040d44d67896e145a6b2c7210d79358e046810b01e1358600e8248972314cc2954b5d80ae02da5aac05904992d4e5a981df16b92d4e5aa8b5303ce2e425aac1e503c207a45aa4b5d83c607845ae4d5f8d061c42655c1ef023232aa3b5c0630ed6306c0b24d5d834a02721c5c2e7071e0e2a6adc625049935662ca85da9aaf0b9c1c786950dee0e2a6aac0411aa70ff465e80769aa3012c05b4d4f85ee124c2ff45598ab2353626285249a9707c409681929a9317b42394d478a3e2f72684c09d1a12081a6a2c4c50a5e15442924d0781f6011c22780a08c53178c68345778c521922167cd3f189e06f402982d1059e086c0ab86270aed350e08d831a8eb7304c3ad4cdb8b3a336a6a0c5b10c4134fe08b8c4f037a014c16880b702ae14f43138d369a7b14fc3244d3b822634e620c808098b702241768c5a9a6b071469a8d3787460e6c3244d35838615dc18e831f01de02cc2584d33891e1012698c1530a7e073a232c2d108c934be25b85109a5b104403e4d2b82360c72694c47d0e310cee60a833a9a4f0bdc3274d258af2087a691c3970c91348632c85558aaa194268fc03b089e347603b8c919922027a68dc5e50bbd346600e8c0a98af1a7462b4d178b1e169a68ac2f7062d344e07582169a2303bc2564d0f8cb6193a686c53d0c91342e2ca85de9a131a0c3624d078b1e177a1b3c32506cd3416227809e9a07105c03f4d019826093267fc2d505a6192267ec32706d233ee63a876e99f30ed41f64cf78e32315a617cc2f049133d60ce815499e7009c1244cf1893a0ed42024cef875e0ff2232c465017133b62f382d899d7077c0918c7885b7127407842d785b6191416b4ce987b6169a673c12b0c41339608784630171330e2f382dc87770eec1dc8620996f015416a8469017132d632c85550c99329e34e8c7899270444633c04d1815317e3bb87550acd1df639187768d9f1b3c60c81648ef705c462f477982460592348c06d0d211a8604286a0851b022414647738202129a2a7c48b0a9d1db61778cb68ed7120c6334767810a324a3b2c06f198505860ec816087f311ec1fc475f810a32d23adc059049101de03080768b9718b42e545cd8c5a17322e4c62d0b91171e31685c68a2b18bc28a45118c5e14420bfc08702fd028604280a0851f02241474181810e06020c1c08703050276042809c884f022c21343fd80ce0ff21fdc06707f50966032825882cb018c0b2415f80c6057a212c08b0849027e042809e814702140514757894a1142214c08b08510d9e31883668a2f18bc28b45138c5e144a1b5c63106d50da6318836880f301ac03c471f8ee61c7a36cc7730db11ae63b986b88ccb1d9c33247198ed6329a383c76b0e311c1638387048deb1c1c37a46ed8e0e1bb2370c7070dc11b0638386c08eab1d5c3aa47418eae1d0239ac7570e691c8e3ab87228d7f1d5c35f47598eca1d6a390c7650e411d3e3be87588df3) (ReplayFast.packedGroup 6 0x1c84229483d8c6e022c044883d0bc617a4420862d1b063b6241ec637107a1794438862d1b063b6a76ec55310ad3b6e04580891db31ffc2e543f787ee000c0078d529daf0dc41bb837b186d3b5630e85bc9da7163c2f185a89bbf377c2ee4ed189320bec2eb85fe85d7089c1754ecf8ab6362a766c6590ca13b2e02c81549d9316342dc4ec782260c7228fc1350a3d3b1620c8e3a9aa304246a84ec3897e149a760c599006d3afe1d88449084930ce1188c329d7b0a6416c4ebb85ea098275cc3af08f6341c3428eb798d20ff275ac219183e085a759c53d09c53ac60d880b689a312dc2684eaf873e0d826e8cdd10ad93ab629081949d57185c27b45818af61602754c2490b593a9e3aa87029d4b076463cc11f18f13a8e0f38c789d2b14fc74a4cf3859233ca750c1c30c913a7e2a984b299e7006467945818b02192274ec1a501ee027a74dc0430346051a667c049199d3a6630d84e29d2f14f474ac4bd09c5399e15980a09a47399c1cfc39f1a453a4e1be81949d231bb419e4e8f8c3e13da746c5f30c9d2aae555844d14bd3a2e0c68e8986520dc2743c71518d23064635800b18f13a162c685a89b5312f429e8da89d0710cc2ed4e818bda02cc23a4e7f8766109262ac1df18a939f60d08a609cd70df47354e7b808201dc1e7870b0cf139be03580691cdd39e633b870f07f9357e6af809e905f140c4174acf86aa2b3a73bc24d106317ac324482f906239744174e758dca39ce37e8e7186220e526aac3af1aa939be5ab8e6f14da01ac0348a7382da29ca737c06b16ae01a45404b5796ae05c40b98b0c96af2c8c0b78b568d9f1b3c12c4e6d804a00640a94dbb870636ea735c535031a0732734c11f18a529f653e827114fd399e07380d706392e4e139827b17251ee61bc83a88f031ee43c04e658a6a1922731c7370ddd3986036806b06520d4a72fc26f04d62ea272ec06f00da396e2c685bc9cb30064013824c9caf01b403583509c4b19047124e558cfa1c541fe800900ed17662eb85d90b710e2e0ed838a8477186c30f823a9ca70ca4728c37b06e1333e07d81e30346143c6828ccf1c8938ee0258e3a9a0701446814c17982e1012727c49d080939362ca85e09c9703b406e821e9c93116c723c3b70879391609081a30301147e28f8c428d1308cc12f400786ca0abc003817f000a004434440078d661ac436a8687051a001c04e4bf586fa2fd2721c50f03051a2617286888ef3077c3bc469580c6079c34a4e41898e0f1431042eb85d6096271fc05b09c20fca6dcc1b51b7138f60f281649c77042403e4e3987d201642d64e37824e310a71ac4990ba60f1421f4e318eb21cfa3ccc3791b791e063c081430f311ee609e813f0f7138be1bc86489c5312f43104c1f8cc2307a711c04d00fd162629d85889a8b13142928db509ed342e3228643039e073402980b899d310cc2394bcb8b1a169a5b0c77d0ead2cce1c185ed01660b72592c3d307c200da584c0570179201604980911a151fb62c687bd880216f2193c175159e1ef431887a106fe023404887fb064e21dc2f582df047a38ba3d0c7a10f7b2c1c40b47a19612140458487870fda05d43f387cb100a14e43de87a110c11ef63f387870f960c9c0be8b170f7a2202402c08d011e211c04d8805164a218258bc09301222c5a592c17d15b12c2658387e70c622c243ba8759164a2204143865b0c9e17c42e4858b10ee17a407180d5166633a42594b338126023423783db10712c9604980910bca177c2ca887c9613038c06a84b102ea2c1c3f3886f108e024c04884a51612220458bc62910ed2c261438bca960f05d4567c65f0c552b2e5838acf08922b2a583c44b089a2d82426c02d04bd1fb63f687fa909737442b447ed8a061fb2238c54108e120b6318877690132c8c58b81a11575201629787a08fff17c432747f5811a024416e82d70bd6386a3f9c323027a0ce23f8c32306711e1e1c0808d011e1e1a210cb1b03422aca20fc41f084231621fac3f50c6505d60ba835c8fb3305464047bd850e38a23d0c093011e154c294478b8122388c3c581a103462c7a3c5ce23011a024455b819f15c11e1e29d8213039d05d670580e1005a097c0ba83810f160e04698839d011a023c3c3853f0ce6074409c832306721bb461c87bd101218c43344787811a00ac00d8091005a023c0a981d10c8614d416e82490f0e212c3d087d9027e090c5848b2d06822cca3c3c3230f0e1e3440287e9827e0ce43e0c7371c651e1e19187c10f0d1f5609f8e328f0f1bbc19b87d5027e090c3c347d584861f523e0c6ed0f7b18bc31947b1884614423c5c7e90f160c943d883390dda18c431947b1811a023c09c813f03a214fc3f8417589fa05d2339c093011e14c471841758056006c0a6879d0f821fa43c587b10fe20c9419c86eb0ce61afc39a87bd09a60384016825f012612dc3f98d4502ea1fd23dec7b101be035404981f90432069c0be8d450fe51e763de813d02861e723dec785027e1ef23e0c7c10056006c0a680e1005a097c70580df01aa1ef43ff850104311ffe3ce882d03fe140442647c18ffe1ecc19383390dd61cd426984b71c2a1f02416cb1d160e0d0459247ff905a1ffa719c4b709a51ffe28187fe905b00ac00d814d01c200b412f80d51816382c06f808d011e38547198501043238d4281882d02fa))) (q (q (ReplayFast.packedGroup 6 0x3e3e06a80df043e34c27c6c37d1f1600dc0c483709f170cbc19880369eff023c04681d09e0b3dfc7824f89843e073a782c53f097a138c0a5813909f613f41be86251f0e0c843108371011e20dc7824c3d86e6024461e4efd984e110477e84f69f0f0ce47c18c149f0b07340e8810b043d3e0e317862d13d13c0e78184729f030bcc1524f7f8ab6283261ec65b187a0dcc7bec2fb0c9d3dee1e380369ef30ca479e83529eef0ca432a8f7586de1f743104f718c3e19541b782fb1ee13dce3b78c3f17bd3dc630f865106de18dc7124f6f8c3e0d3262fc4a518bd3d463128f509ae735cc2894f6d84220ea2782c53f0c36164c2c88f0509c53dae0bb8bde9ed33c3c2d54f6782ee09fc3e24f6584860cda776c5e91dd93d8e31285e917e93d8660982489ebf05dc7444f5d92b63d6e1218f169c0f18bc7034f598cda1bf41ca4f5784023d0c0d64f55894a026c2294f538b1a16aa7a8c32f0b2618827a7c2b30679212e0ff884a9e9b0edc2214f4b8cae19327a4c6390ca13d1e10085689e8b07fc0d34f438d761b0461c86330c1a0ce27a0c35d074d3cfe2cc86209e7b30cc1b74f3b87ca11d2550cbbf04de2a8279cc61d06dd3cde1948be89e6b026c0d44f338a6212fc798c05d00b2138a712ce2505493cbe19483769e330bfc78c4c478a82311a796c13f09a538962c98e249e57097c2de4e07896e381a794c17706e53c9e01882a49e4b042c05a4f238c2a16e26ccc5af0b520f9c6cc4f218e0a323278fc23d0b513c7629186209e3704fc4454f1983f20e5278bc323066d3a4674886328c2f185c3244db19b6218ca78ac49901e13c4e1bc8e8885732f8c15c4f1180aa02da787c23d066d3c3626681910a4d3c2e246843e8c171bac37687350c66182c26a4f09877a125421f4f07891a12ca782c149006d3c0e222848d08e9223e100888e9e0300cc2224d918a7a0f946c84eff8cae194277ec0ed02d53bee17982a89ddf03ac0768eee9d4f3a9c1ca4ef9822a01f277bc0330042054a32ec6230cba192277ac6311c1d145e71885168f8b1dbc6c18c3f0f893bce5f78d669de30edc2d34eef855200d42224eed87b62f2a775c1f1025a0652774c61309a53b9e08c84b29dcb126472084449dc708040d64ee19b5e135276ecc3906793b6e1e180330c4613dc720832902d53b5e0b584f69d37050c74d4ebf806e0cc475ec4c90c413ab60b38e9d899204da74dc2011d031fc4733c6ff07293956010824c9c8707ac1d44e2981d6087a11acd71046a3202712c22b0b5937de1f38dab848e16b26d2c1430c66360c3768611067136860f580f09b1b0f9c23a488d827e050c4464d838c5a369239bc2f30639135e26b8737067935f610081a69ae7184c19c4d6d8c6235f21fac14307e9001e17380069a1303dc6844c5b83c2316a6b2c63d1c4935760808e548ed7079c3b54d1f8c3a3b5a685c5e71d7934160908e9a99d301147334ccb83c6390a61bc53319d12fa63138e28949f12241fd4a2381f63412510c0431ab9287e07d8d1e851b0bb4146454f83d2153a3b3c03b0ecd28362988eda940b11e475f486783e63ab242dc0431d3920f62a08e80906b03fc52748238226332a40fc10f1bed203e29a8d8c88cb043c232475f81ea1d7a405c5e31b41147e0f9851e8fc707cc6a347dd8baa30da3ebc6570c9d1d4e17c8be888bf174422f82c70ea61f5c05c47db888210fc25f83b709c51f5e00f8021054a03bc21f47c58c1e145a3d7c087011235c23a9c0db01ba0a9401a843e8e4b127c17d80f0856f218c3d787dd0e421c9436082b7010e022c2a287d70a2a216c40587c51dc21d4c2a282b7107a111c0438085094a15ac3ba81f90fc61f6c5028d0b021e288a405c2b7010e02140d5813d0f49159e25285668fbb0adc043808b0a8a1f5c28a885b1dba20f23ebc2b7107a20d439f47af8bc61f5c317885710c61f5c41185e70f5e20f422386450c6e022c04285210fb6283405d810b021a0ea23edc2b7107a06342a9880b1ada1f6a3ebc8630a8a021c0458d730efa178c43182b7144220f23d7c83d103e203c2f387af0c661ddc3708dab0fad1ebe41e881f0fba203c2f387af0bc618bc6c147af9ada1c9436086e11ad236ac3d7480f8fba207c15b883d0f8a203c317885b0aa63592407c2b70c661b046b4880e8fbb0adc41e87dd0bce1f8c3ba88358e4235b4407c8350fb51f8e2f38087010a0224317863110b6203c0c68a1f058e28123eec81f056e20f43ee87e31b561b7c0e5872310ce3b766b68ee08fbb207c15b8edd1b561f7276ec5e3056e151441e808701161b5c36f8c3f0e461454510cd6d1dba1f6a411c0870116022451085d1143d207e15b88230bc6207a770c5530fb5202e390880a9acb1f6c6b68d651ad120d615b88349dbf18dc326486790b618bc3ba48638c6e1942405c7750c62203c2f1880a906b13fc41a47dd90c61f742f187e290c717ac2f388708fb7219c2f188628faf1514043808b0e461d046b685150fb6154c3eb45898426162276dc18d1d85360e76e8862856f20f415b8637011602246c185cb0b9a17c4307864d1db61514316877517e61c8442b8d6d0aa6218a76dc6370c9a151431685eb0eea2fcc39087d71ada154c3ed4ed989d616e26d3c22904bd360e3168d82856f18b404580891b4e022c042808917c60adc30288418eea) (ReplayFast.packedGroup 6 0x35860188d609fd70edc01b4fe980161c627f3c3c3087919be3378336878f187c30e83c6830f061c2934fe59fba188272fc03d00ed2a5e54b8a891cbe2e827f1c24319013f862c785df193216a27eec32b1fb9339602b8ce49fbf13a43104fd7898a3f1a54bcfd7152d3f7619680369fb712442564fd985fa09827e4cfc91f093f5e13a8269151d3f565928fd389920cb43104fd1816611c254bcbb51cbe2a5a7e7c33307750fde03383f69f9b016c0a9465d8a761972673c12919cd3f2e1ab862a9f833f045da8273152d3f260f781cc9a9315046a44fc78a6a14927e2c4cd0a4d3f0e0b484f69f8309c47dec27b151d3bc61c182991de206341b94ef18b1e179c14c85dd0bbe12647de8ef108793ef67de858f0bce0a642ef80930bba0e0c05985411bee2ccc21882df05ee091418e80d7022e00dc0c481ce9f7f14ec6704d7b82ee35ea7dec5e70c4a3f047e182990b1e179c2ef85dd09323ef41c18093087a00a47df4fc38c4a179c2a08c209f8314d46104fbf8bf203c40c283729f7b0e0c053831505b93eee0c6852a9f73274421189e6878f0f1c7c54fb58be232d27becd2102753dce38d87289dfb0df40c28370865f3df41b7413b82760cbc7da84fb1385268e4d18efc9c63171c71885149d8318b47b945978c42165c7604fb787aa138a7dac32f0276277409d832f13ea18b43bb8735185e27947c0c7d511a13ba664384a69bcb18742dc49eb8a8a19524a9c7070d0125462f88654901f203c371492d9eda03c2197c62312a20cbc09d8953065e04ec49689eb1ba318b44344d9598723d6a4cac1770399263e2528dd0928704fc49ec66918821ccc774491d827e3a42197c62302760df44a8832f187a063428184fd116e26dc4a18f67135922a66ca8de4865f140c09d88a9065e247418789b7116e18bc1018f58865f0df40c68f05065e0dca454c62312a204ec6178995115224f419187e9131d0cbe1978f80988b311437f83389f67195c3eb8fb1893e194216dc06f05b5263e27e898e9f5f108c2284fab827e05127d4c11101013e063eb82fb05493de60e681cf1ee3014c0a94f6985fa1a227b3c3230fd13d8e2d3805d04913c8607684ac9db3163476c4e5d8622244a70bc6fd1919272e26383ff078d26c679086329347125c2204925898e188248cc30f1c2d203e61f8512827739741be813b1ece197c7b18919031a203c1b88535031a0df430f83310a56125c21f802102a63ea248cc13b1ece2b3c72e837d124a30f4716850302ee151448c89bb0c5e1dbc61f8de513612466316876f0c6630fc3a786ed1ed22462268c73d0e66134248cc9411eb62462492ce5d02763d9c32f8f63159e0df461e8e2d0a0605dc2a289250c5e18b44e549258ede18cc61f86ed124a37944d14f6b9f52252e02b81d0924b24947ad894a9ed3108c5ef85150c1e15142e385f11e953d9e09d862512a23d761ab8c309e1f12943044ea9964a169a70ec3211e1d2fce1f085aa93af151477f49518cae0df443cc3291ef236f432887d70fba3872434c3230c661bb47b2430d861a0c0c6634665898a18822a3c497087d04ee617813a89a718b4336429b8b1a3e5209dc29b02763e0c49586691872134c7ad895089a73e0c495877503960df47548dbd132e09fc1218bd888a716e41e5c2fd04bd05161918c408277114c25b8f830eee1cd470384d3027e04ec0a28f5d10d23dc444b8f830eee1d0425b83c913ae19a461c819d06c6226c7b38bdf07962fcc04385450a8e05fc357866510c62f2a332c8790cc93d9e4e8858d1ed1275e19083231e0a3dac4a64869896e39747c1866918721ddc3a0819d06c627344368869125e3eac1e58bf302ee078c782817f06420cdc4eb86ae9ebb114c7c18669187224d47b88f5c88a739747b389db1252272425284529eef08ac7c04f718c5e0df43128e8902ee1ddc7038741079237942a28f711eed3aa61be8ea89f2b10042dc4f879af2144a288cf950a21199633282411e2d275e120866488a727644eb877713922784211872308a602544a783230c661bb46e881f91e2e3e1c15881390f8a05dc0e44fad97de37927d5c9cd1f3e278c5ef89f09f5307340e8810b01713d9e7c1837d13b227844e484231d123d9c6de4fa3896e2f7a7d0c01f006a0fb2754c79906523de47168d0f0abe13cc17d8d8d0bfd387627986209b1b189470e429b853630be2ad880e853717a461783db0a823aa47d38f03011a0a6c2d3837d1e7130be2a08d8d1d9e3e9c1be8fa10bd230bc2d44f9187ae16b26c6c5e90a8238440c68fa71b1a0f5c7d1837d0c3a164c7c8836e9f4706347d3837d0bd23e8c2d449d78c5e18b44eb4d8d831a3e9c2f485a70b5e164c12440af8a8217a40578d8c9f4f15042f48021015e0f9c7814fa586160ad27d1cc9904920cbc1b74fa18c3a0dc21c8c30907213e7e4f184b713b53846046809301aa038c7084f9d9f160dba7c8cf911f1938960478370988f0464623429b9c4a039c14d8f8c9d5300d401085911d513e6e2208f99892e12647a54f9181ce0a92782c37d06e139767c88f0507d20f741ec837d097a3d4472e8f8d011e3e5a72ec0e9103239746874f9786e20dcc0488f8a9f2b15147164f93811e02441b94e5d81ce39742ff4f91871a3c141f483d907c60df429f8f8f097a3d447c680d701ca37ec10f84e103a5)) (q (ReplayFast.packedGroup 6 0x1dfc3fd8881104e21f42df8e0b102e29ec1c28a79152629645528a9914ea0a24143828b01f212041d981df0246323c6638c5908461ac404c81808b7f43140708091011e0dcc2df864519a52a8e11e8db0952b05d4070802d152a16347954a958fae431407180e10bfd29ee048808f152a2a8c53d4cd39b4e3a123d0c08d012221cc3d085eb06fe0b720baca7f02e916fe2df808f1a3e16f2542c08d01222adc55982ad157129fe06a801b1815297e048808f1e5d05d60ba887d0a0620ca52ac1a1040d21ce048808f106905d60ba88768fbf02440478cd282eb02440478c310fbe0d540ba883586f20dca3efcc31211e1f7a406c1e1000f068400347df81c2035400d8091005a023c126831d06ae3cbc3ef8a8504ee2a42083c0df011a203452b8835020e31cc52f480d81f203ec07b8a9b18e629fa3efc08d01220b5c43987df050e2032159ca55150a0acc548508f8b2a423a551c36515450fce017801b108e0fcc211867310c1433e262852c9b3317a46cc50cd806a00cc19950cb8bd2169a2e0c58d0b813a6629e83e31d32368a79dc0ab06f617b416f82e1052a046c79d8036925b0e0c49650c986f6432414a8f9ca19300dc0c88f96a18f163c0198299066236043148c230932064421e50c58122024c3144dab8bd60fa46d54d0b85320dec68590c385be430608680b6a17f164c1228da2a17b0db431050bb8ab6193285cc8cd094a22fa85bc19d1abd359630c8641005a024400d808d1c4a35943d04cbd997a0fea85ac18d1e2524b680c892ca16732f482050b188b2043c24684aea15f0a643cc458788f6161c82050ad88c62d726afc0fb2082112c6af50ab83ca31e2854c11705c1429e0808ca2a14b24140a189daa14704fc47d50a1827e234a84fc4011c63189431189f28a2f38c42118be70c1e145a718c4231c61427627b84fb1c9d0dae192828706d5426e71690091a1d42660f78e2ca12f0db43f18f74a12b16542f985dca127189c1c18d3c8b8308c42e05091852a308a847c5f30b7142362f88d0ea1134224466508b8be6343a844c5031169421e3178668a10b17ac2d450838222086276cced91e95400e8018036a013127c80450818ac2194283fc1f306e141f62f985baa0f7189475084690bd637ea104c565041141e603080ff05ca331a838c035005a009c00f837d1f393ec61148b549e3b190c32382dc9b6701546d943759e3a0dd2433c5e705320dcc1b7861d0266219c2ef4ad99f6241c456c50778bd216ba095c1270256149a83ac5531c5941ce29f84e29f63069456c4bdb9f6217fa58ec2fb05512c4e13f817706ca0dcc4b7467597b60e1433a47c58c5a1f12571cab51626068458e4ad995c6067c56c507183462da2426c84d01e141be01f8076a0db08cc130506b99ce05322fac12303010a762fa829d0bb941a61c081cea0cf08e415150658a1a125c72350638a1a0652830c03b00ed417e04d8896a0bb064c00e905c94e32c2c5388a6a95af02240438ad6a0bb00cc1f74fcf806a00cc7e7470d8e1a1a2a69cc1151a71416e027824d049241662f585a6878f0f1c1b7423184620be412f50579f0a07b40e65055809a054a829c3b70a8d40de2f19036972310cc5c8426585fa0992828c5311d9d0f1630d85270a560f142a3504f8a9206043568746a09b10ec292504b80ba3faa6dbc4591b6d41262ad8fd6a08f01c47e05045853e0a4409d4ea1838a3a82647c3b30902019c04581df0d2e325c38e86d30d061094647817d01453ffe01e8121033e03f40c08fff00ed410e0f38c78a08312046f8503f825a219a81ec1e702c940ee20c81150ae63f6a81cc10f091a116405b802108792c2e0b98171161540de2c785dca06b129437346f18de21bf2761c5311d8540ce6bc8568a06304e4735502f87ba17ac5e5502d8b2a3602815cc3b034d40a62eb843e8de31bc41b4502782861fc21b4c32506d1409607e820518f731ec03b50238a7e30d2810c06f00d6407e262855b09ed21ae417886a9aef0dec6bb501d9b020a6479c4d818bce3602803c3dd17953ff62db8fd89abb11ec6ae4ea582da3a927e2c65b200d35260598d489f7714d47dd45898cc216226fbc5ed1bed368e2f48da29a170dec6854ce981f233a261bc5e5186d288607b8a209d0f14d47e24dc18bd63ff220fc08b083d31860318c609aaf0e046e04d5383b6355a69ac10f1a6911be0318e8688db11bc321846c82c305c46ae8c1902c2004c0028d52a037021c62a4e679cce1bba7a7c66d0cd21bf461c8f4f0729406618a831301e1405e026807ca02b17f4327501382861bba808c11918fd403e3b8900d98761bba805c64f05f60cbc1b981330329402617b8deca00f0de41d34f89811e02347c45005811a024c2394d339b6a34cc235434f82ce0d3a73fc4830a1e39fa801cfdd1d7940062c883d90b4d156629a855894e305cc0b68a709fff1ab433c4fc7896e13522accfc70a5615640f980f09ffb164c12285a89c53036c7144ffb83d6310a6eac1d3039e049c6ea4b57865a310a540c287056929ce5ab8a8114e629b27fcc3d90982138a1b3c27f06cd3fde31d81d29f13035406f8f889fd7024c7f54ff586c20d2a7f9cfdd0cc93f160c58fc49fe30bcc17b85dc9e4303647904fe18b1e16a47f08fef80ba169a511c04714453d8e30e822d1ec53fb60f8812d02d5) (ReplayFast.packedGroup 6 0x25ca235c54108d51fd66f18b4e8fcf1f9c5a8844d15891f9e227844915851f461d78dc68d27189434947c38c460d84504415580a605523dbc05b02a91ed6311836114291ece311836113fd1e86629846f0f3b004c1fe478f8f1e09cc1368a888f1f2e8413c8a8e8f1b1e3452b827114a51e36139827b15d91e2e5c98a7c8da33d8c125456d8266064a13ec6d104fa15b4368827d150d1e1608a90168da309dc13c826d151915b61388a828a5b080c75385688a1304f4740433b80a201f2164c2010ee10ace1bc8c3c850b14d47064175894a15b2083c1431881008e2f4853d07c64012003c175000e008c4308093011e139c275852c8047001c16481070046205c3e5886f0c5e1eb4046808f064a0acc0e48d310da204e41c087e7104e080c6228f4f05090ace00381070046205c317850905660bfc19d87e70eea072c1218a808677001c317887d10ee1f642c685eb1e3d0ace00381070f96037c06a82c9043e0e040118817064a18bc046809105663c7416b8f7f047a04e419d42b3800e037c06a82c9043e05d400d802d0fce343c6068ffd049209f41594509800e14221f9c08d0122330a011c7cb004600bc00d808f06fa3e5a083c0070f5a0b2443781ff01be03540ce821902ea041c0ce87ad0056006c047814d027a2c3a083c7ad10de07fc06f80d5033a0864083802b0036143c0a6813d09d62caa083c19d01260234015801b011e2dac0a68b26800f05d4017802b003600b40038503182d001e16480d5000e006c06f83f3043e023404781c9005613f40a9400789fa006c015814f07e60354164878f01c20234048802d0f3a1e14003862b0c6e18ec18e87a10f15001e1f980d501c20c741f983570592006c015814f0f3a1e143c780d500fa037c10e8175011a00b4047878b049a13bc27384eb1b1a0d0c5a9878d14c2298c535810714de001c526478d84e609ec59c478b811a024416b87d10f1a2a123c2c0df01aa0874048878b163e1e143da82030f851e3e20081748f1b0ac41578b2e8593140416445bf86f23892284cb1711010b2643e8175080220e2142c08d0122023c568836515c105e604980911c9905d60ba80e101aa05e41f9828505920c743fa42c98b7e0fcc06a80e1062e09e413d806101260234041801b012200b404782490a122ea45d78b71175a2ba45d3834709020ecc07a8b5917560ff40ef82ed0cd50a1613c827b0b7e0fcc07080d500360244016808f0c7618ac14282c9062e09245b88ba706ca2eaa164c63b0c5609ec13980df01aa0e0c10b878d05921e3c13d87b7003600ac0a687b303fa04f4590478f81be035410b801b00560534046808f0f6a1e3c09e8ae316420d1c585478d81be035410b801b0056053413c808d011e1e343da878f027a10862108b108f9b2b7c5b281a316351e3613c878d0f6f140c3db478d803600ac0a6878d0f67140c3ca478d83fa04f458d42858c8a09e413d80df01aa00ac00d828509b20e0c3fe878d029a085c3d981fd027a2c841648b1a850b09e413d806101c20354049808d0106006c048802d011e0c5c124850916e22eb45748ba7175e09841a38481076603d401d880516b23cbc5d5881103be048c3e682ed050a31623f0c24d05ad1e1e09c8c408b7f30c41f983568a13038406a801b005a0c5c124827c87e72b3c4398b0684fb09cc13d8279173d05e607180e101be008c06a8091011e2c5c0bc827d0f0e0e041f9881702761fec611884d1daa21f21f9cb17110218b40ba82790fb109f60ba827d104e05e458b888102ea09ec03080e101aa024c04680830122023c797881707e60c5c3f3828717922f1c57b8bc509020ecc07a8389070e31721f9c0e101aa0c741c1808d01220b742f5887682f302440478179102e3cbc0ba8179102e21cc13ec0e301c2037c01180d5109a0d6418e904682f32c5c440817504f209ec13980e1005a05e413088771d92348443785f10c6220e43ba8eed0ce23c3c423417b8c6208047ac41798f9605ec13e8179011a00ac048808f16ea2bac5ce81a3194a2cda13ec093011a00ac0478ba515ea2dfc0d18ca5167d05ee046802b011e2bcc5be8ba30346329459e417982ea0234047817915aa0d945784179876612042e2828b050e0a240308083011e03d401d817917062ddc5b7817b01421a14129cc69208105ee2e18093011e111c2258b7b17020fcc2d185bd1a9d05e60bc817b18b105d6129827d0b7e05d443e87e10a1220ca3f0ca7f159e00b4046801b012220844068f1d04920acc3f0480d8bd22032410c0e301aa12c44108865107e0c442528a9a901b38441ed90048ff70ca4712427d84a609f42df46d1870634c226cc091011e0ca4611427d81c2035418e8acf10f9094e2df817501c20354047858d0b7a094c26c82ff06360c742f58acf1e263a1440b823d04fa1b4464044d994fe43140488a5f09b21fec44088170fce0c2c1438a908ff730c432b83430ca213946c644d994be1634862862501be0354046802b0122023c2f58f1d05ae0b742d38e27047a0e0c3fd8c31068632940838eb51b1a13643ce8a6f14d629345348a63101a29823fdc881102e18b43ec47a185ba09222dfc5bf1c121e843ef83268f43387c2df477f9cfa298a159c08d01220acc3bf8a51055a295a3bfc2af05622a1a2dfc175218a024c04680830122023c3d08a7f152a)))) (q (q (ReplayFast.packedGroup 6 0x2ab408e854f05ea0bcc55a8abd156e38f4175c6a305d5153e0328aad14fa0474012802b007203c453a80f3022e2934558817103b2057c6308c19000619f403b4429890a2b242db8260851b00c42ec426d867e098a113c32d1d3904c635986f70daa089c1a0828d0612338a032c06502622ae417a8ab504da09c61398a4c82632a1403280db1a31019655e8ae9156a01940968aaf010e04bc53e811d006207842a78a4f02621ac41388477093a127c24c869715822b1c561871d0a1e332c1d98365151210a2138cae9156a00ac01c827104e62ae453a8a4c8263153c527812d155e07845748ab500ca021c098812f14fa00cc6638a7b158e2bd423d84f515812bd6019812f0262153c0968aaf03c2021c53e8ae9156a01945278cc70056009401c847701e229ec5638ac51982045455c8af384de2932578c5d30c4129ee501847d090e2b046a08a7b1c9d293e012802b007203cc34880f109262b122a7c12d155e009401580391592293c079869101e22b142478491091a2b045638ac30a1e153a544c5c315da2ada2a7cdf31512153a527cac9025a2abc0f08ae9156a01940438a7d15e231ac63484ef149e2b02578c12f025a122c2448ac7185a2b02576c2a91ca20a92574ca0915d12bae562811b022a2a1a53ecaeb157a0cb453e8a0305e20bb45648ab70baa3af2575c25905c62ba6018825e94fb2ba453e8ac895d30b8c0188ae905522adc1768abc95d300ac171802504b200cc00e803114063e2c264826115c316cc3104adf9ca230cc1bb448588fe12242428ac515822b0c049876495b30bdc078831d093e38b20b1c27b157100160f28171000a058c56ac69100ed00160f280630d22000c0048005007e057c55986a718c637f438b83f9158216dc5648aa588fe0bc46354a99894e111c548857e952b127401c82f7000e29d2548c50d0a911d2e17b8c7e8c072ae43018ac888df11bc1fe40399522293401c8ac108222a62348c101020a1a4212cca95156900e601c8ab504b22ab455e82ef03aa07c45578087154a2b140f68ab1020a07d4563806508f6331c3a58ad18aca153212ccabd154a2b1412c8ab108f6041401c8ab505de004212ccaa5158a11ec01c8ab504b207ac5268aaf157a04043b64aa5954a2ae45488d3b14992a9601c8a9b84e22ad254cc0d901012a561778abc952708e41544a9180722a361398ab494b30d0455e470b820603fc348cab1146229320fbcd390d9900e601c8aad01b203ac0fb8a4d1816007c504825e83ef00e455680eb15761c2c1a38da68073296419f8039149a07dc348817115922ac438581eb03de08a46e68ac71ffa2b0481e84871519296606c80eb04be007c1148c0b0e16293201cca5904b6056401c8ab904ee2acc027824d0b1a416c5fd86cc94b303640758a5904c107de52680d901d609e413d8ab315762ae46d38347155a07dc5ff8ab0951b1a9c38b83fa95131d2c38a469195121a445584a89951205c455684ef158203f40ea8061157a0bc40f88aaf010e31ac6348a4e8d2307b43488aac951312242458ac1150713ac563469182e22ac455d80d901d6180c5ff8ab883ef293407e8abd03aa03ac07280df140607dc5648a8704f22acc55d82291b4e37f45418343067e16cc56086210d222b1c0f98aaf1b9a1dec70086a718322afc38b867d077601dc266800907f20ff456284811b9d2a1e55c8a8584f629320fbc6cf149a03f40fb8aaf03e62b1c2458a7d157a075407580e501be0184501827915662aec1148da70d2237f419f8343158216d4310813507762afc6518e011fd219da541c0eb0b6e37e2348c0fd03aa0364075848707ee0b9c1768ab9156e13c615e831a83ef29f452681f715821224348827904522aca0fbc1f902b205dc0fb8a0309e2048c53e8a4d0d2211fc2428ac515861c2c1de81d501d603940038a4d1406369c19f8e01157e01745fe8feb1fba16d475e46918246021c0ea80eb0d2129f61788abc8e1709e455945d9867e097a2a3c2e705e22ae4564811b092632ea01cc11305ea09846058aad14622ac453e80210072014455e8d39157e2b145188ab1020a018c089808108222b0423d83af07fa1c4438a8c690e161d2c53483cf156e111c3f385d90a8e110c563850d1961109e23c83b1084d28c66628ab31462294e69c8ac48d9f180c55c4259956a0964564860304da2ae212ccab504b209c455c46cd8c0e2b1212cc2f70222294c18e401183ca018c1a0800d18d6199c366801104b10036005800d0d9d29fe17182f5156a2af4113834104b21a8c3bc4551959203bc06d847f0912122c2428ac515822b1c5618403080215442ca8e9f1bbd15462008c270aa2300a53ec1db157929465288ac482c730440b14a7b881a2b1253cc5b50c4129d6034811301e129be1b1819d032529a604482ed18d5298e55d834715690eee1dd8dc894c32aec1a38aac94b3007c6054a579942082a529c39d157528c613c8277149a28c455c4a518c0e2ae2518cabb14620bdc0888bfe946318045644a09868e2aea4b9c40b067521be13a8ab284db09b46158ab28de71bcc1b4486585963392426c383014e074a3fec62d0ff920fe25e909c90132b6440444e789ce1882278c4f1046520ce51a8a31089e281a413c0fd18ed20861bd836e9023264c0a188ea900b3f741a641878a6a061a3fec62f0c62) (q (ReplayFast.packedGroup 6 0x13c60fe813d1ccd12a6749836e892b155c7664485806600840a64477925e12944934457812601b417e8f148853024c24b8dea844312a4110442583d6420a1c5c32916ad0cfe33083811b3d0cd62cd892485d707ac10c42b981360ae216dc6dd066d09ce308858b07c6368c19a8eb284e317ac2d642598bce0a642ef4233806e167415081f78866346a0c1c37d0c4e34f20b1c62f1f59057e2f68fd081a311f40f4871881830544539403f87020ea201cc04d1a59004623e80fb0896143c0c086b50d621c7434384250012027a006c6391fed002e0828d28800b015c7f54003800609640058ab10006034406080d503ee293401c8abd05ce151c55c8ac5000a0032005c0030182045c55c82e71579000e0088ab903ee29341378ab500222ae400181f7149a002c43740118006030408d8ac500222b0423e8a82802307dc23d8489090e2b145648011158d002e11480c101b607dc526826102c6030406d8039023612145628ac908f616dc560400383ee2934546800b1572000c55e800d83ee29343b18ab3007e03041198aad022e2ac40b8811b158a0794079806104622adc534867b15a9002e00181f7149a09d4137800b156608a455a400b8182036c0fb8a4d04de097c55a4003957a09c455a82730016000c19f8233155a079406080f303ee29340068ab9022e2ac40b88dff00ed00361398087155e002c19f8233155a079406081f7149a003401c86071bb62ac40b8838f02be322c352819d0dee060a139c33f04662ab40f280c101e607dc52680610e3231ac3618c6305b609cc0b142db84662ab40f280c101e607dc5268061001a00e45628ddb02362ac455c877b071e354c5578a6f104d09ce06081f7149a045c13942cd8a060d82119c2cd140609c455a84e904663214531827183ee09c2166cab91536003401c8a0902d5030606081f7150903060608ab8851b08c43b182de84e70014558416585ee0b6a060c1f7149a03040368a8c8183001c0fb8a4d001a00e4501828d04e609e455a8ab3157632ec17a8763045211dc1a180c107762afc1668ac11aaa05946008ab0859b126c32a428d800e00e417b80f10bf607dc526827304f22ad46fe8ab283ef0bac0fb8ab9059a2b041468ac9000e28c455880690072019417b8227158a03c4561869108f6127c1d98ac707fa1594634872b094e378c17cc05118150bae089811514a10b361468ac9152a2ae416681150d990b361468ac9152a2ae424e800700d200e407882fd15350a363008a5284db0bcc27841838306064a113c49905ee29d20c1c363071505960b88a60800b2aec19f8347155a001455e41318b1e16b2060c0fd15621c2c55c8691158a00e455d839d18e501be0ee8dee80cb046c3a54011949a01940088ab900de2b042408ac300da2ad455d80e701ae11dc501826b15660c6c67982cd1a4615bc22b84b080cb001c01c8a8705ee3302008c06d04de2ad2006ca03006600345608131155e04cc09a801108ee1224243848115922b1c561852115e21112008c0c103062b1c0328aad04da2ad41138a7d002103061368ab500ca2ab453e801101de09b455a8065155a047406086910e162b1455c849505e605941758ab684db0194556806304da0bd455c870b14fa0be455b8089157a07946358c69001a0fec560426d801a2b040328aad023a00c41fd87151832097c19f8e3d1579099e2b184a6844f0094015803901e61a4407884911589060e032800d0a8a04c4557813509ed00460088abc826f175c58e41318262089c5648065155a021c0068ac114fa0094015803905ee293c09b80f114ea045c08d8a4d15622b140b8847b18a904de1138ac900ca2ab40ef8087001a2b040318a7d08ee126434b8ac30e2e37c2098cab9157a04c43858137156a0194556876d001a2b04012802b007211dc23d80f1158a045457941318e16089c5648137156a019455681df001a2b0408e803301de0bec55e8ab706820d94098828d030612042868ac30bf21112113c6cf044e019455682f314fe2ada113c137156a0194556826714b2089a133c065155a04dc55a8a59001a10a45604227801a2b040328aad023a0094015803901e61a440788ac509221234563876b158504de0188137044e1c2c75d8ab8844f05dc09b8227006209b41464227801a2b04032803109122b2417e822704cd10a6244828d80ca2ab404381df023a29f4333413782ee00345608065004a00ac01c813705fa0a3423b847b15d603c2146c065001a05dc09b82fd149e2ab40ef808700c629f46638c19051a1de209bcde50b72186c09b400d88522ad40328aad14b20032214c429001a0cfc01885b7190a180a24ac065155a00ac01c811b157a32ec1a08ab48853003419f8065155a10a401882628853296455a400d80ca2ab453e811d001a11dc24d8495091e2b1c5618ac503ce022c3488666801b0074214800d158a153c77c8a4c8a9f153c55c800d158a00cc21484c9080a019455684eb158e15440b88ab11bb632ca2a8c70b00ca2ab453e8a0304de2ad453c85b702662b24557848b2035153e0068ac5006610a42028025005600e42a7811b0eca1d2c3898550801b2a0c3488033085210142648065155a29f408e8a0303ce11f43338087001a2abc55a813314f110a62088a4d0bb22ad40b180310072153c17a84288bb31044138454f80ca) (ReplayFast.packedGroup 6 0xdec0a081fb09f625a20fdc1a909ae232c0fd88c9062213c20fdc4d702fa08042aa8383119606a41bd837f0c7642040cb821b1205050626b8201119606a41bd863b05562764427896f02fa0e4c1c48387028106a626b817b06f613f40fd84d50a260b242a688c2828319442a28af1028206a22a6c20115ee2284164c62f0592250c4b642c9827a0b22289c4d507060dec27e85130a9a1fa41928b0a8a9b140c47645138a06222a26ac8cb070605ec47f84fd1196135428189a889ab07ec26b88cb06f618ec2818965116623bc80941fb919615541c1837b02f613f426b82ab03f625c447e89d520261b9437e88c703fa39c20fdc4fd12ee07ec47c888d15d507ee0be81fb09aa04f446044d595ae23020fdc17d096e050c57b901303f61b8c3758c3f0d7e1cd46b385131b0a1354241844d008e23842a687450d01135e26b88cb06fe239c4cb44d786fe221c45484d7132522a6443817b09fa0dfc4c8488787060dfc3178daf0faa221c71948a78332065c7758135006603b420284f685df07cc0cb417b8706232c17788db06fe18ec155817b180e265c0be88a71022264c6bc88a8914f0dfc177817b09af13ec4c4417b8aaa0bbc1bd863b02f6229c4bc84d712721fc447788a289af0bbc1bd88a709ae228c25e8641152a232c4ba862f11b615544bc820102f618ec32288ef067a0ce411e832117d216543368f430dfa06b41ca864f012a0bfc51848a782f6155446582ef11b62c6c3b842c9a01a0b223b8c96313c5135e0bd855511960bbc46d837b09ae25e44ba896f040239cc3988e3289af18ec37786e30dd630fc35f84d702fa2c6c4f144d79afa278c7cf8f8682f7236c09e88cb05de23241bd88a302fa15540bd88cc85df0bbc46d84d70aaa0dfc4788771028604f445347718ee213f4575898c8ee32bac37786eb0d7e1dc40ff88a789fa229a478c4d711b60bbc0be855511e2258c8068d7c92c71bbc37586bf0ee207f484448f189fa236c09e81430a0622c2177c4d707060dec317850309fa0bbc4b148e78a06260a26bc8db1196239c09e84d691df1b9459544d78a0619144db8e85179613f411e83c909ae26a2473c8cb0a0622ca46dc8cb0706236c480850311dd236e2aa838311b6241428188f091b70e0c47388db0a061f2c3e38b27120d236e1c1863b06fe0dec46d862f0cda2cac44548e78706239c46c88911ece23ec27d88f491cf18ec1bf8fca91b7236c475832511121fa427e88e696371bbc37587550c762c6a59ec5f31ab12c860888cc88b17162c59047d98c621f620d4c1a91ce12cde1008e7096571d441019032964f19043228dc1179616347ea4af38b1a09c20d4c2010dfa1c0c35c873b0eaa06a428a856b0de303ec57943938de20e4a0bdc63102f61f643198d6d05fe08f4360827f05ae02540d44b21879209c258fc7310ea22c6e6bc8f46962f0f2411e827096231a747524b0b8a06237257bc17d113f050c44f4af59b823aa2407c17d101e1bba402c0e110092bce22584790d412bc60d386bb0d6e30e461f8d7295d7398c71945558c761552574c1431e86296256bc6ef03fa40aa4ccc999027a428a4ccc8c502862242481c36116d1238607b80a085df0bbc49e48cb8c7635fa44fd00d14b1221e0a1888885df0bbc470813f110d0bbe0a1813d113d0bb617782ed1765223e4478999120607f44654ad591162396472820311e12b266a28ac789da352c6c54ac5898a156c85d9051155e352c27b8d450be63c22561c6190c3e2a4a53ec55f1bb929560eb8a548bc316542f047d18fa229f22a8c32d0aa11dae0eb876a90cf0dec4334ac187023db255fc08920f12af60f78d24951b103454644278892109a528c11b14a12aee23d8cee844f024c1134ab983da31ca55bc53d1f6d2ad62ca907c853b166414e4ab381ea4182558c48d1b6d2abe2988d8e8d2306f4348478588321e12556c5e31a2d2aa60428ad6833707c40cd4aa7821e42b22acc4c50ab12a6e1de8eda952b0cac79f43bf876a0efc2714a8d891e1d32544c3791f2d2a1e0858b5c950b042c75846fb80b21bea52ac0f714a923a602b83b708b60fba455c2fb0bae35ba2a5c54b0e8a1b0a447c88f03fe080c474488f911e22aa53eca7d02752a0e2ad8efe94ff14cc7674a7d8bda2fd253dcec91cb63a1453cc2fd1b4d29d60e582ba94df14e46704a63896e38cc289899582722652530c3c9179520c6312883094b3050c0d34a538a6617a421783d708e5294624984b2949f0d2c0b544398ab210e407881878aba061a526c09b17c60aea2f0c5f31ab217842f3875294630b8416b837b1639282608b821e940717cc3eb486f972a2d6c0b88a8e904f2ecc1b28bb68fa317945fa474b8e9638b2098c5e302611dee2ad8e2c8e1b156c2628d9c879b011c1e6870d013d180e03386028ef3052c2708f7a82c311ec0b0476d83b2081a3b5c1731ffd1d962fd864c8ec70f6c83b474b8cb60e9c1d290090c9d1c760c9819903e61492385caa908962a9a37bcacb16bd1b3e06d8d128d9b042c05d46b58cc238ba062c7110cf20ff406280768d67123421e46a58906375a10ec0d501be0872351c12703291a460858053016d19ae2ef82df09323922333c5e51d05180e3e884890cd51766027807e8aaf179c14c837b05bd15467898799025a380c1a9454f87ca3aca2a3c58d17e5))) (q (q (ReplayFast.packedGroup 6 0x2bd221cc01908711de600c87788853006421445978032165a477c01918c9001600c8004877700641dd48e18032412a032c01900c922de00c8ad890f70064496486b8032432242ec0191fc9214600c887a9087006479d483780323afa417c0192135204e00c8f9c878f00641e347f7803240623e3c01920211ea600c90088ab300642ac479180323e323c4c0191fd51e0600c8ff28eff00647ee474b80323e2a39bc0191f2d1c4e00c8d988e170064592467380321c4a326c0191bd9178600c8d628b77006465540f1803203c201bc019006d130e00c84c283f705dc0fd45b1935a22dc0368942884307f41ca43978402263a1b5c39706d5107e2d884f6873f17b4610439782ee3b3a1adcb1d0c9d0b362f680b305bd0aa600c874a853f423c55a857f0bc1092614c8f3904b108ce1f48e3909c5064605e8b0900aa04c20aecff1192901b60368a8302b903961be8e6480db0394036850a81cb05ec0ae40758032221c826803680db13f40ae84bf0a6201b4271819107d201d402b80e5049213e4617855b04362abc119835b142e282c51481a515a908ce79b85d30ca906460ae806d01ca064415480758c5a22ec0ae806d0a62092407284f9059a195c03a813d11e60df40c68fc91419064600c815d097e14c403686730c4e03940c8858f1ff20a7a0c8c0e502ba12fc339853100da138c0c883b70ab62aba0c8c01907de2e440c88232831f063c31042cd8c5a27d2154c019097e14c427186730c4e36a47fc83e91ea23e2c01b862103220f1214fcf8b0c4101d6124862d0c1a261c45d8075137d09ae198814c80db13f40364257840222d20c7c01919b501b60ae8531097e189c072855b20a22abc0c7825700b2014c13582a90aae01b42ca829f11c10aa631689c684d7156c6a28c510ca2195431d8ed11b79095e298855b1e1a30bc0a642558be640b20aec62f02b90926317877b02bb26f4317862d1376280c4dc415b8a66179471740e98be61932072c63101ca25a2073c53115890396318862f1506259206bc55b21762b1c2f98d4480eb23bc19c40738bce1922036c5950be63b7c2ee406b9ff6074a034c62f17e1017e0f581af042d00a608b8736804f096c2dd40258e16296a00cc82f106e1ea400c835d2042398427d8851027e204c575885c803313fc01380e901ca035c036806b00d2017c014802500321ea427d81531cde08642a08535087a395c3fb88511086217409f8a6d16762c345a4807500e6095c12a815b02ba107a013c4fb004d030660c8d5c804f092427f82cd01ce039406b806d00d6009400c80c10432053c3c08e570cb63984013819306a609ac30c839f072e0c6c47e85e70f8e0aa421040c1849213fc07280d70432009400c814f00da01ac034835d0f0203045868b3b0f122d1a124c4ff10d6214416682490f52196c0fc90210ca221742a285690ea21cc43ea4249859a0e0407280250f223de41ae90211f8a310a013c019004e1dfc12448198cb619223c8c019004a054c3c882cd0702074c40c803f11fb01b403582d10c9223e630c83529033196c1664791859a0e0407380d70636196c1d4426b80da01a43c8826b14ce09a4535426b84d609d459c477f859a0dfc00c80271ab639da154c019059a00940ce814d0006039c0368069004e3c4c15482d7073a2b8c135877e8f2301b40348b2d14ca09bc597478b8c4e14dc670465d99aa38b218bc5311b590b360138019059a01b403480d701ce0c5c124827c859b01b403480e701ae0c7416688f9103201ac188879106c219743c588fd14e1197607280d7043e197410b479180da01a407380d7063a396413e42cd91f20b343c8496386fa3a2a4a5c47b07f924962f590928393073440f81c892070e0c05985ed05c119761c185eb0cb91e26036806b06820d443c448ff89c23f3247ec4fd1cd9206640c88f981ce035c0368069063a3f0240cc2cd103123c602d894a91cf0a641b948e18c420db483348db86f23e4c3a548cb8c3a187c2de8f691bc9231e2ed85df05f6419a461c5f31db1182e30583390c1a184c77048c18c4a3d4475f45d98b2608a42d444218bb210823e6c7cd0346068459447cd8006067c57345399aa231b429c8cd88f43023c6d045d98f9a06940cf8ad28b6b026c001446f8b6a1762007c7a1001e11ba1bbc52106ed22a6042808b15b51476310838b8a3a125c7f3437787160ddc62144278b8a109a050c4790896129c64380a09143130c271488d924a400a244c06709123172443c4cd099600da37bcacb0dee223456645b5809e302c06d8df9082e08a42da85b320b516d62da804f1816036c4438df8911b113c5b145b5809e302c06d8df9082e08a42da905a844317b4110488784523b241264567894a18242f88f4b0a8a159a3dbcecb0f6e16b2427c46716b91dc612c84991b011c9602a824c82e305c40b98b048aab179c2ce82970bb9154e1bd8299198512a60a18e9086ef12a41bb454d893240a2289c0910e4913c606c80ed0965135e3138d0c89ab0de41b743938c9e4024328438986322f421c3c08905ca31aa164c65b007d07ee6cd8d7c83531264723417b8aa63b320a0c1a9070605040bd89088283155446581a909ae0dec0a089790ee204f44664141919606a426b837b040205041648e7503f50b2626b8141028618ec58f8e3283f7404c4ba41418352) (ReplayFast.packedGroup 6 0x34b667387b69a531dec6794d2589da0d42201c4c7006e187c20184f69407280c7894d2387c20f4c3c84d1f8a6a346e2f58625184134661c186251f7d345e1ee8f5293ab196c4ea4d138bd63a12686c11305c129d653a86e8983b196c1d48c1d21321782335c37b053219aa685cb6b00ae155a679ca0b1ca133c6701836e901740dc40582a301de391a671cd4109e532c67208d4889e7106c2d8400d801a32c42798f748a4734ac291815e99b70a5c3354cd98c9e19442728ae089e713cc1a94ccba18a3292662ccd718560b72660cafd1a5532ee4648423117d32c6006864e883f186c20f8654990f0c446434cad939e279421189f49957262c4d08423132d32962fc85f701e12d4e824855b16a532864c78e2c992b1ffc5ba431f80aa0c7a647c23906b5322e32d9014990f0c2c48a4b8184fe10743144667886614cc5c885290c36192c33340199702006205cc06b01723daa642c01f01690fbe30d859b07de138a63fc5df0bb617e46f34b299652177a5a9cf0916a531de49489c9013623ea639c6310c5a25fa632cbeb0c9d317662e88ac89e713cc3284c61832e07cc3284c5d91460e1444d4c5596d6014c2ab442f9c2a10ba05cc057017131162ad8990986b14c427d89b68feb30d43fa820312091fd64568c3511d51bde4e389a7084626f2012c7f5004a05bc37b4c2d9b6a33c42ed4ac5985a2242239cf0708e51f6e7a69053158a1f6a05cc06b0172036462144cb831a14d4265843b0a552f164f08bc512dd30f686182d8986b07fc0fe899a985b233410088ac84af095c4524c1f8c5e18c44ba4c178862346a21acad3086a1562608c2d705c2179c5494829812602344bb88289197100c46549a3934600cc2214b4d81360aea273c4e70b79131e75e84c7006d1fd63f387f51699301e2ca8be887e300cc1f84c01891e12ca5ffc9a7094a2702457c8af094a22d221ac43501e12ff602e83ee97eb0bec15142b197422bbc1588bb297e7036c075821897e30af47bb4bd5995a08625e9c03d0076000a5e4c0fd04152f1e2f68eb4978b0a1c4944baf823212c25d6c2f70bfd2b9e29a88308047214457340199d32008c1f1853d0bd23fe47818055003242fc05a80dd021e111425a4bab92060b341798a92885f2c74767842f031600da5d3c091011a38825d2c52f19c12e8e31285eb1f7d2e7e29a818d07892e76048808d05bd2e4e71d8a8e9707036c5764b8187c60c5a5bec58d17d12dee481802905992cbe16f8efb05c129f60a5814910a1263e2b0898e8d9f1b3c2f043c194fa0f02568c47d15a10826082820882c303f40b04713956e1c4a013c599004d09261bd8248957b046455e4ab78b222cba454c087115113062608ab696ef070426f81508ef3136c3bc4b758c5a3862335c66b0bb9210e06a8842878f3e4c1e34b7181d6402a5b7c1e3209d10e62628438801707740054ad183ba2b42008c1e300212dae2f38d0a96d3042c83d420983ba08225b2c5e31fc121ae3ef886a90273e4c4094b63804202c402d8f02958b03b45624b5fa0fe19421e5c7ed07960a6a5acc6370c760b6218fc2cb063d1626209858888a710046e0858d08a61fb25abc189006d232e30c88ca8f6312dc3d84b5395a613147438ed6969f016401b4a6787c6299a575caeb05b12d263138537183d2d1e08582dc963f0d7446d44d78bda135a450c3790cc20acc83a8e2d0c9e07cc4504aab8b1a2c7a2aec4bd0a6214942958aab0aba15b259fc6250bd229ba59cc15100052cbe1eb90ca965b40dc3148b298bee10f2584ce0316110b4e673814e844317ac31283db14de0b4c1104b27937e193c17e8352964b156c2988d4495bf17a456f4a9587b22a5258fc3e321952c762ad8d4c94cf14fc2f48da920ee05245334b1b8a76198461a4b0d910e1492585c5eb183d23ce2f588f29613098417a82d8960b0bd46a14afd81b603bc2584a958b1a0fa454a4af5896204646fa83a895c72b8c533d0010c4a001c2d3861b14cd2bc6312858f1fa5102e205846f1cb52bae78882dc95cf1dfc5f44ae3800e16bc2d483e910a12b6e30e8ada95bf001c2d783d70e252b6e7b185a895b3050c6c94ad78a5e192256ac4bd09ed2b4e2628186959700d41514ac9841a0e9a562c31720ba3b0a557cfd71a96433a555c627097e188254ac62709862172544ce3f083529c60a082de94d704f40fe8b228e4b0b6439282dc94cf1bec2714a659c5a127c687487b84b616f22fec49f10f517ee2fe85fb01e1165e1bd901c898f131c2cb4a5d8706296e0598541039d28c63308213007d283619481f503e62b7c1a94a0b9dd60d4a501c3791c5a343c84b879893ab189c81149bf97b6193a2d8c5b1137713f44e149b78ab62b224d6c63b0c9d26462f98654931b0374076821685930b24439898d20d206160c287f6931f157c078498d85a20b1c16481b1106925de4bb898d0896112457e498d97a6113c57f4025804a2aac224844f14b925de5808bd7089a2f523b2c55f0ec901ae03581d08dff1bfc646496d9e2e1fc411e813912d925c67e783ee92db36ec78c8902859b0e0c16649659fda415a496c1431e3522863f1819506623dd200cc0191141144e00c85128f4300643d048878032221a46dc01911b5223600c888c9183006446046fb80321bea1c9c019072523f600c8a88900b006440248f38032)) (q (ReplayFast.packedGroup 6 0x18b438082cd047a34f46d889588e0334844e889c512fa185c09d89f70c5a27bc1be836f06e61874194818d0eee18cc4ac89e70e461bb478b8423162e1d5a30bc15b1a4227bc4e2897d06fa267c77885e30b1e24cc18787010c5240dc20e85f10c2e274425286090ec21b9438f8757079216b470e836e8c2f1c0481b85f1138a25f4778893306fa056c4cf86170b36279c317891910261284057470184fe27144be8ef11266056c4cf858f0bc61fcc37487010eea3234317860d03f2279c81883388fe7072c5b646e78ca2193c2a285f10dce0e3c30442818c7218dc1c180a7215221320adc15b182a1fcc48482811a8625620adc7f316de25f40ad862d13ee30ee32d886696df1fcc484828112b218c46ed47f382b627cc2f5828112b2196c4ea8ae713be279c7b388d283ff04f43f981ff1875056e5b7890912660a044ac815b13a229d604d830b1eb6090c53a415b99e2189c5b78909050225646ed862f0c6218b44f3897d13ee196c0ad4ddb8cd230e46a1c7f311a533c667889f70c5a2dbc1408d931a8533c64f9862516de364c48489330bc6163c67889d10322026c696800299e333c41408d43828a2562678c62f0e1a279a5bac62d0cd12dbe499828112b22dbc6e889f696df24cc140895913e618942f18f5b1872421c6a189e685030a044be89c58c62383c85089df0daf13ec4e2468784861f622e4c13d11a50c361218fa4856b18b45ba861118810a062a883291e260de4678835303e20a043bd819485030a04194887d0bf90a0600689f70f3209fc499830b04860ad436d86d718721d3c7b28611211a1722120c8d90286253a102c6870906022c07b8a21198e08141208281061a2f924a9c3b1089a1a944a9809e9033003409d466b8a1e2dba006d08b159e003431289f28b9f0f9c335400d8f32003431b85cf0c9d00361bc800d10312f6e1858dda801b18fc857800d216a280a006cbdb215e422c78981b706f206cc0dd863f065233c40064bdb86f23c4c85786391c3218fc19485bf032a2f7400e803317b6154270cccaf1c8538561218930919700bc46584c69a170e04312865b19bd2cfe1be8b3f1d1236f44b1818907ce19ac150829502750f9e1f381311f4d19ae2f488511f221e420fbc5eb0b1e3bc414c81310cd607dc6854e119f6638b432b86230bd615c453dc4eb14f515c61bc8e010bd6193c7168dff175a036c17d83a905ba3a842b84dff9c0226fa595c13f16561b943988dfe9c1704f40ff900e9c033bc44334dff8672184c7964dfd861237ba284c1fd0a1137e610081431ccd37ce11e8ed2906b265441a4df1861637be1218a810dba3f8a4d6c9ad1b7937b61238245006d2f4e5e980768f031e040b54deb8c42304c09988e09bcf042c7884de580ce022c2408c6a9bc7074c0e7812720a9102e2058bca9bbf017402b8b2e9bbb04ec1534ddb8c5e2f920c2c65b030a219a6a1c65b1a8517162e2860896db3c7c5ec48c1897a0f641f488c09043163c14c8df70b361d2c410481f8cc2207a502cf1f17c9207e3128b6c850f225c14388a2870f373c7b98a0485ab015440f8db305aa15ba07cc0f9070d375e11e87d89b9f11e422487728f3b1a7438784870f3a3a8a449c30b0622224a6e6c1ef1dfd0a4e14982de9b5b074c6d681d09b9328240758c8887e300741f84d119c963b9a5f0c0db1a212db62f48be0930b09943eb48e591ca07fc0fe898494d7262447a8a6b11792c665dd848717812b766fe82dc900b0f841e988050e151f363e68b6d0f9a2b7458c4d8b8bd604c459743a79b160e9a6dbc5911a751c4e6e08037048e1c4a69dc77f1a7600da402c167069e20141304daf8bd6091c1f485ae968f17ac2c982450b59130e30d8dab09852bae5a38aea987b304c61e4dad83d628226d3c32d1d5902ee05d88969b430f2411e8130817722fc0a88999017616d44484d619ac21c2a6cfc5a70b5201744464cdf8a82337a6cec07d0f1d366e0bb8e529b3310742ef4c3b987606b26c9c9df028624226c7c9290286235a6c5c68d074911ce23984aa869f0cb41a744f782d207bc7b784f69b0312142604d7d8a7e052c478907295930e0456444318862352261ec239187935ce1948d769adf024404682dc9aa70a548384667852e0b3230bc5e50a820df433386171aa5199e0c6866680eb14d4743807488d71794216849308d5358e7808c428bfb196c1c08efd065e38b42fe864e9ab3265437d4185830a154a6a9c4331f75265601a8e5486d31bbc4ca8368983b30743c84d459fda05ac1988f049a530dec14c85570162166c4094c1d8542204a124c4330491305e019819497b7165442e4435805e10d22cdc59b182d29961bf82a88ef305243bc42c98c860b22421c53d108501d66a28074941b152c10444d994ca38b4687837f0cb642bc26c879906523c4c50682910fc61fdc60e8bdb05c218f45708d2890cf219c3284c55861629325b5c29916d6342c62a8021062e20d430e8820906b09643b8843c830b0a6412488350b2e12640c24d4f87020d741d24d4da19a39026a2c08f012614a26a1c3811cc935061948f6f1b192b9e1c18ae69a7b0df46de4b0d8f122c3269dc1670699028607d80a095e343140988af100450e2e2ed838b0ca929f630d8a7d20e534c632d89be997332e45d68d0e80470fa41ec802280d714fc00e814b00d5) (ReplayFast.packedGroup 6 0x88c5478111172a069459d804d04d5088e2188bbf02562f0423e80a10c3a187c0798a3700e2018401d86f10d422a5c5de844f1bd62ee200ac0150256088a066c4ef16b500562a58b95022210fc577812b1782152406680d3101a2eec00a8bbc8a9303cc2188bbf02562f0423e843f15de152c5ca8111151e045c5da854900761d1c341830b0139152e2a58bb68b93113c7748a228a9704ac5e081dd08622efc2b281f9087e2bbc079854b040e08241c78bb502262a3c43784ef0e922eea2a5c12b178207742188bbf0aca11f42a5443f88622efc0958bc108fa04340858bb5172a15940ee8bb7071e2832116c4171c4504ae2188bbf045a2ee421f812b151e429c33b870f157611e221fc12b09da08b45dc8431177e2a3c2758bbb15761c4434180dd01b2036c43785e115de113c21f422d88622efc116847b08f313ac5dd422d976e035406e80db0b922e543268bb505ce11e45778111151e018404280a101e613ac2768bbb16b60794007869702de1c5c54b8b3b208208b409488e1177917262e486959a062a3a2e4c431051e2efa23cc431177e04240858a8f172a0a3e275828f17750d2e23c8bbc85d31a8c5bc42e58696129a050c0a10257044c17440a182562eec05080dd01b603541728b950c9a0ba2180c3010d0910fe06a80dd01b619345da830b0ebd0d2e395830198d22aea172ca8f08622efc147c4ed02c22d6a112c70f157504ae27580a188622efc5e0812b0141088e5e08431177e04ae2b28b9501f304445478117069502862188bbf178204ac5dd83bd15de1fcc5ca8111022e2a3c5da803b002a2ef44068301014100560888a8f022e2ed42e48431177e11f40798015094e1ca454b86830ebe0aac15786a8802b045c5da8111010a019c2188bbf08fa03cc06e80d901aa28dc223844f109a38d45dc8bb3076e391c172843f0b86005436986d5192e1a5454b81e316b601745bc812d0f01005615782e500ce0a3c1128223002a2e844708eb701f2078c0f38b79025a2d6a3f9c08500ce10c45df847d01e6077443e8c6b0e8a1fca43ec749151e044c4438bb4909b111c227854d076e2ee23a4c1dd08622efc23e80f301ba1d143958749094e111c225844f177a2ee45488e468e8b01c40fc8431177e31a433d8ab310de05cc59d81251576181647f8bb88b932f0c2188601177d0ef608682e9976a10c43038bbe82572f0443e884d177a0ef40958aef021204345da82e905ca2f0c5d9854d015622ac54b412b978221f44268bbd08622efc23e812b0d0a1a2c33d872f0c0a2ed408b811311a504ae5e0887d109a2ef41de80d50b922a3c0898111176a2e5417482e517862ecc2a685d7088e309c674885b0a662e8459d812b04562d3a2e4c84d177a1d145da81170b911d161de82e905ca2f0c5d9854d088e0c043af45c9909a2ef40668431177e11f407985c90cee19fc3a2872f1531172603885c8909b10c45df847d109a1cac33d8887176a043408b811315de234e54785c98b922aca443c2e7176d21362188bbf01e6129c225884c90fb10c45df80d3109b2bbc086871e8c0b10c45df80f3094e111c2bf8431177e28dc3028bc31c6a1992069c431177e2f0423e80f3010a13bc5ad806303ce034a406ca8f00c202142188bbf08fa03cc22584a70e4e1c4e0688bb681a71c6406987270a1a129c223844b0e251fce54781130e3f181c5da47138afe2ef2380c1a518ae3a9236bcfbd17691aa64558bb28c2f13b443745cd89d62f022e4c4ef10dd162e1fd8bba8aa72f04291c4ed16b510c608a8a8f02360d2e13d8bb486132e54547886f02e6314459d42cd8c46195c3e842718c4a337a0c5c18b099a2e420e8c92d116204f447641358efe0d2a057c0af1b760e0c52d8127011e04d41668ab71bd904d60578dbb0706296c09381d1011e02cc31281351bda0f5c5298d491c820db47778dca826b02bc6dd838314b6049c0e8808f0612240c2188fa710a209c41eb8037052a04d2218c90305e60e0c0578a5b1b76049c0e883090c4a06342918a92826b327c62140af815e04d40e886250b1e339a0e8c1d10b1e37dc8628ded0cce00da0e8c3d7086104d655b83830a8202cc0e880af218a18942c7858b026a1aa21edc9a112b60e144bf40af8bd6346418480b30a820e0c4068e4b07b62adc2228553015e370438988870316061c0e88a09043e04a45c18b328aa70c242a0880d157a3a1c2a943db82be04641ed458b8612154e6f68b7a87b7057c6a483db09650c262a08625073d056e0ad899f138a25f42c5890906121b5c4ef85c913de08046c98f4315d23b8c0bb80951ca6256474d814505fe18b42a989f68b930c244f985eb0c4a162c48486d713be27144be837b1b2629bc5d289d113ce18bc210876f028a27dc61f89591b363e8a210c60b1b4212a2184c9330b1624240ad899f0612172421088d28b9324cc121858b12121bf437285c90679162e4f98d2113de1c7c4e884a50b9a27144be861702761c0413f89f70b1630bc4f3458b8c5a1ddc39184231f5e162c6c1471f8b9a27144be8d210c2e04ec4fb862d02b6267c43e866d0c662cfc37e86ed12da25622e6c15b133e27144be8d210c2e04ec188823d0e0209fc4fb862d0cda18cc3b786fd0dda1d3c1ca8f17067a0cdc0fc8959027218444b18dbb1f721732380c9c512fa348430b813b13ee))))) (q (q (q (ReplayFast.packedGroup 6 0x440f58b7900be00cc5ad804517722a3c0b78b3b09c2048c5db871f01be005403180fb02a206741068c5b00522eca02fc0451772000417c4011808a2ee438f803316b6018c57780fb00162e540008a371a062a3c0b78b3b00b62edc04e82171412017c0ce81bf038215d42c28b790c922f04091847d0022316c5de8bb3076e174417982c10e6e0a9a04ec045177200cc5ad8d03151e05bc59d84e100b6027419f8156813b1c7c0058b95074600cc5ad8a37000201145dc8d03151e05bc59d8bb703ca018c57780fb043206740d78d5716f2048c04e8bc108fa004462d8bbd1766174417982c11bb9027607d8085000213ac5dd847b18b62ecc179851308522f0c5de82f118de3762019c4ef15de002c5ca81ed0216314459d80431fda2de40d1871f02d600ac00a80fb1776019c0198d5f177900ce0058b9503da314459d80431fda2de40d1816b023a00cc00e803100022edc0f08c5b17660bcc04e8d4511fa085a085caef008a2ee438f810b0256067459d8043069e002c5ca81ed149e0cac2778bbb1abe2ef43c488e100a21e3a095cb3b00162e540f6868d0a0204a627c899882272a3c01d805b076e0ed45de8bbb216e3092085c0451772042609288fe808b2bbc22783c90942002c5ca80450212044c070810b1911044e0058b95002a2a3c030844f01f6021451b8bb702260aac683868b0d061cbc3b985631b920e8c1cd81290d1a07540f68c9716b60bb40b782c116762ddc32441298626002c5ca839b07460aac6838681176e005451b820d0fee04a417682f105822f0c3248d570f5212640d98b3b17822ef46678b7882532edc07d808500162e54000871901a207940f08bc116b62de424b812d1fda156452783291ff5044e0058b95176e0054547806101f602140008113033a288c3408707063632bc17182f305ee1c640688bb3178607940f08bc1084e2d6c5bc8bbd025a0ddc7f6411380162e545db8015151e018422780fb010a000408987290e4e1c6c18d82e305e60bdc38c80d117662f0c0f281e11782109c5ad8b79207e2ef2089c7730ac62f52085cbb7011e0244049887316f22ecc23683651001042636b804595de01140848411177504262278047075e0f3c1128708802b11fc23e8bc30f522f02005c00100162a3c00a8b5b02da319c59d40d38002302a00ac01500162a3c06980f99a722efa069c10503e213bc68184ed17762ee45e08b1915761594634872b0c0e129c5da860108922f0c1138bbc802b002c54780151a062ee45bc8b3b033e13b45e08045083210445df8b19020a15942e480a399ae2bba022c001010100560058a8f000201e2005c1f900e221bc277800b00e207e430b8bc102e62cec437812501fa2eec0698b79014600540a884cf09c23b0c5dc8041075e0534242805315de06844a983cd089e2ef422386b3177d00560ce80eb01be2f040ee812501fa23fc5dc8bb716f22c645dd812500c228dc274804515de014c00a818f04722bb2051c0d300e207e430b800b02e62cec4378125000228dc2748fdf01462bbc046805310a23dc427d8d591b39028e5bc8b1917762f040ee80fd034200ec092808700c2000447f8bb919de254c3888c6901462ef2069c07103f2002c0b98b3b10de04940f88a4e81471a0c6358a2305c623bc5df400b80e207e430b8bc103ba05cc59d886f024a03f40308001146e187c0058aef010a00ec069832906562edc47f8bb909de2eec58c80f901462de4047819b1a9607c47eb819d086a23bc04e86fb177e0ac475c40a39782077407e80a281f30b8c63580f398d233ba04ec085054604dc1558bc3013a0bc463740d380162bbc03881f90c2e2f040ee8173167621bc09280fd06123fb427780eb16f22eec58c80a383421814022cbb700760214030800119de1c44634868318d6027417382ab06362ed2005c61d00e207e430b8bc103ba05cc59d886f024a03f40308001146e014c00581f116f213bc02280b718520b4c6d180a189f616c2022cb191776021c5db8053011a00040ce8015046e00dc1d683fd18d231ac17382f1176a2f0c15f8e2d1a2900565dd8bb318b629a40098eb68017014c046861d0c2e21bc092830906520cac09a84ef176e36e40a68153075a2eec58c8b790ef2021c1fe8c6914d231ac5d982f1026e2f0a000c001077a2bba000c12b178203e45ca8431177e159423e80f3010a028425387290e4e1cb434186c9002a082404f8001008a00ec0058ba1151e30ac5da8303014500560698b3b01f22e5400a80d9033a068417440a188622efc22780a11771034e2188bbf02562f0407c8b950aca11f40798043034a17245dc80a11dd2027a050c01508622efc06e84470896391c5de40158a1a00540698b7902122bbc0d081a3172a2cec08881170142016454b40a18142143400a80d316f2042457781a3167604a40958ec319e9042609580a10a1a034c7618b79002a06740858b95033e2cec094815481a700540ce8431177e04ac5e0847d014203640998193176e0db419481e91766034c5778109021a042c5478bb5172a2afc2b2838f0d920c245e440d3814200540ce8bb7026603640c9836d05da2ecc0958bc103d210c45df847d01e6088c5da811702262e54547856500c2034c53487451775088e0508015033a04cc06c819306da2ecc5db82ed02562f040f482ff055e) (q (ReplayFast.packedGroup 6 0x6f45ca81b516f2075c0148563001606745df8105040e1b2c39786c70cf601c48378ba100720c7c7e04039888e116c1a584a6806700cc5dc803916f2049c47f403b880e37a201cc03b172a00e454780290ac6002c0238a54807700e4547803b00662ee402d819d0052002c0d78b7900f22d6c2c18bbf0226037c2238dc480f3002c0ef80790af22f04675869f0d5a17d4286850f17f22ef203cc12303be002c6538bbf151e00ec07a86811bb2027c5de8447076e371201cc033045a2ee2019c03901ea03dc0198a8e807306740148563000201e45ad80c10f0a00e45df8bbb08f61722060c19d0ac6002c5478a1f177e160c5ca876d0d8e19ec6514079805206742b1800b000213b45e08079151e287c5df8583172a0774103804782aa1b1a014c0c10016055c0ce80cd088e00a422c8aef02122ee402380df0f0a2a3a06fcab301ea3242066c0c101be00a607c8001019a049403c8029029e01643c7402982122ee400080cd00f22a3c0208bbd001606740148aef156603d42268c90805303345de80c1005210345dd8481000201e454781091772002c0de8b9501fa3552066cb5b177a0304014800b0f0a10345478bbb0022410457787151f821e3c60c80cd18e104260608413005103360da80cc80132a3c0058c690cf601dc00483f881832efc00080c10216055c00581091772429c33e86c9172a04140ce8a1f15de06d45bc81d7040e15941478bc082132e5408e810916b5047601484091776105c0b08a8e81832efc01480f9001600040958bb900b6105c2048a8f1776054c66a814f18122f0408e8b5b01823a8a0a9cbbf151e04045dd800b033a06f40d78aef16f200ec55986770cf21aac341809f1bb2111c5de88ff021204745ad81df0f3a06048328bc0825704ac6498a8e825703e40a8800b033a06f40c74029801600040958bb9202e2a3c0a98b9500522efc85386770e1e1a7455d8bbb09de2d6c6758b79035e0baa014c153172a04ac5dc8001202e2a3c0208c01177600a433b870f19de301458c4029801600a20c9c2571115054e0a9815781f205420a9c001202e2a3c0958bb9001606740a98bbf02ae063e50f8aee82af06740008053036a2de404381d700fa04140058001151e018402090a7204a19dc33e838d0d92081c251871905c60c1c18e8bb482a700043c28a8f01fa055c5bc8153031e19dc3838c03095612cc5588bc1091e2ef45dd84471cfd063e0958bb90f0a2a3c020816b801601da0a9c12b17721e145478041033a002c0a9415782562ee43c28a8f0082067400581b502a72bbc0a98d1c82ab19ec55941538002111c2268f2117c223bc5de4137963233ba095c0f902563f3209ac8af177d04ae07c83f1000228dc80b8ce70b461e3a07cc4fb01f1042e6338a8e81f313f400588bc81e741045dd40df8002123425840cd99d62de2014cab300ee2bbc07f82cf176900461d984811cf22aca005c02915de033454780f500c202140088bbf00162e54000858301be086466a81d5176e03cc206841317762c645dc83af07fa31a463582e705da2ed4136878e81e7002c5ca800100222efc2c180df09e2086206fc00b172a00445df858300522bbc0668a8f007603d4000819d01be12cc255848f091a124c2238bbb177a2f0c04f83b30d0a31a46e340df80222efc2098bb9081a2eec1d7800700162e542c1802915de033454780f5010a000413d8bb50f1e372406f826d041a2edc5bc82ed00ca06bc5e18b3b0c0605bc0f4855281bf001c5dd802915de033454780f5010a00445df800b172a37241068bb700ca07845e182f10911033600880f8808b3a54285403399262e52014c00b172a00a40de8b3b00662a3c0b78b5b00222efc55c84ed03da023402280650746194a022cfc1006700447628bbe805300445df800b172a00040148583043100a666b8a8f00c200445df8aa71772002c5ca81d503d607bc0f68b7917822edc5ad808702de2cec1678691176a111c22c80ff05ce2ef41d884830d1e1a92008c0110052335c5474029805200cc0058b95000201142be8218808b00a4019801100162e540f680cd16b6086c0b78cd11a7e2cea014c0010066002c5ca8045019a00a410b40cd8022335c0058b9503da2d6c0198a8f02de2cec04ec4f902a100a60228563006600a45dd847b0022002c5ca8001146e083c02f8a8f020202743668f25088e015c2538bb901e61caa04eca370002002c5ca801100660114107805f0cc233fc75a82d1152d017e6a88bc718d901160088cd700162e540008033043207b45ad821b002228dc547816f16761a441cf8c4e806700a45dd847b00ce00440058b95000206740de81b1038a2cec5bc812100662a3c080816f16b607b4022821f013a017c5dc83af09da2f045db83fd010e1c4463486ad18d62a940c082e31786143c2f08499177902760f184ed1781017e51b805f1a6e3f0202fc0570002017a022c01100162e5401981c3038a000451b85850c9201145dc805700bf32dc2348dc3152d0116008800b172a06c45bc8033151e15d45e085850ac601145de850f070d01160058b950022071451b81c30c9200cc5478101037a2cec0d88b79024206740148bbb08f6019c22f8bb318b62eda019ccd7002100a60088cd70022002c5ca8029167606f438f8c710f1d00a6547816f01990046577800b172a) (ReplayFast.packedGroup 6 0x2ef400980291676002c0008061007a03f403b86770e1e01bc17180f1091e03ca028c0291676002c5ad8051151e00f407e8077162219da028c413001e2ef4000805101022bbc231807b095502de009800f177a00a459d850f0ed601e201cc19d00722d72009c0131781028e0148b3b034a010a025c0f701fa2e4c577401389d62eec0078bbd00522cec276904101a62d6a007c00f016e1732007c00f15de028c5ca802916760694021801317720124005804b088e34e406f8a8e816f028c5ca81dd001e2bbc0148b3b034a010c24680f70016000420684ef00e22d6c34f87010d06158c06084ac801f02dc22c8bbf01462e540678bc1001e2eec03886a70df22b42067c479001f028c5ca80b708b22efc22380291676004c5dc800f16f2021c0eb80cf01a200041718bb705e20bb41738bc3176a175c15f8c85054903460148b3b01462e540078b7903ae021c05b8459177e11742238013177220f40e6837d019e2edc17882ed1786175c5f540cf88f60ebc033810500921c6438483ce801f034406780b708b22efc23d80a3172a0414049800b000207cc07882e309da2d6c0ec800e81a302dc22c8bbf00262ee423d80a3172a04142238bc10aca0b92067c0b708b22efc23d80a3172a041422380291676002c24b842b178203440ee8565040e129c0ce819f0e4e2de43ce8eeb16b502de05b8bbf01462e540098bb900522cec06784eb09da2eec5ad847b19de034e60d8ea4819f028c5ca80b7177e04140098bb900162f040ee856501a2081c0ce8d51151e429c067867681a3033c36140b781462e54025840d2161028e00080b715de028c24684590b0612c2051c0a3177d00560758bbf151e04040308001176e079406880150ce629a45d940d18e3e2efa051c0131772002c0678677214e028c54740cf80262ee4387869d157603445dd40a3814602de0098bb900522cec05b80cf177634e45df804301f6113c55d847b033a068c6348b790e56099c21240cf816e00ee000803a816f02540098bb900162a3c07a80b709d62f040388c190cfa328a05bca8f00262ee40148b3b00162eec5e986770e1e1a7467780cf163231e429140759d461a9c38b8cee802701d40098aee813f42cc03b4043977e00a459d8043001602dc547809f177a112c06f40d189d601c45e0409f8026027a05bcd03013f2efc5dc800b143e2a3c05b809f177502de1808a22813f03ec0148b3b0086002c20884eb09de2f045ad8071023e1a7c34186991446027c0a38bb9088e133c0288cf880e300a459d800b09de01c203ac0930002116c6fd8b5d00ae02dc2048db509d615fc78485e700ea0a7421c40b788b6015c1db800b1b8a02dc8588134816f2eec0148b3b0016105c2098a8f177e00f4080847b00ee19dc387858a8027002c0098409082e104c5dd8a8f177e2acc23d8cbc802700a459d800b002613ac2778bc116b6079c63c8c190cfa2acc34a401380262efc246845500961d345ca4013802602dc547401381f62eec23d80291676010c0058d5d00ee1a6c35886770cf21c3c34183fd0026034c5ad84ed178203445bc81e303463414722809f0ece05fc267850d088e0aac1b18f4d1f420fac0d4880a81a32eec07d800b00522cec02180770cee034c5ad81f109da2f04033808501260004068849901e20b8c38940d19776002c0148b3b008603ec03b867700ce02145e18bb705e20342069c00b1aba30640148b3b019b42ac5db40b780020cea04ec08500522cec0058001023e079c6298c7905c61a7c3d0868310b62e52040cb5b002f07640148b3b023e018c0d280f70086022c005800114723a94380869f18c630642b186830d321b1c42d8147088e11342678bb900a210541f68fdb075a2f04102801680971234000804b151e1064257404b80962eec0148b3b01fa020433b867d0e1e1b2404e819d034a2bbc81c8aa70a4204dc5dc409d891a0004258800b0ac615cc10381dd1781020607e8029167600f40b5404b977607e40148b3b0016012c547803d01fa31ec0fc8bbb00962a3c07e8029167600f45bc81d7033e12340058001040e158c256841300ee2ee433b867b0e1e1a7404e8ceb19de2d6c0fa8b1880972de424680290002106481d84ad178215ec0408aef0096072405b40c180522cec223845910b62bba04ec001091a00a459d86af19ba02745da8673104d02760eb800b176e040c65f408180522cec0218085090e019c2b1800b0242078c0d18583172a03dc52a8d0919ee1b1415582e30d5a060466e850d06c60a0c3598acb176501c68218b5a808f143c7224041800e00043038601176a05945e1403b88220202019d0a71952373a014c029013a00a42b1800b033a00cc5778053037a06d45ca8b7903ae00ec5dc8041177e041410386c70cf6429c0698a8e808300ec5dc803315de06f45ca81b516f2075c014819d0ac6002c3c28a8f008203f463d8206807700cc57781bd172a06d45bc81d7038e014c0ce80290002011c231803b00e201e65fd8a8e80e3158c0058a3701fa081c3648071174209d45da84650b0101c66728463146e219416182d5176a2ecc58c8abe808f00cc57781bd172a06d45bc81d7010e0674014856300162efc08282070d8e1b2c33d872f008e2eec033847b19ee08b4547906f00720c145d0831f1769011e000804712e62a3a023c03315de))) (q (q (ReplayFast.packedGroup 6 0x433419a40a38fc642f2022c0450435027e4628e07119102764bc850312cd02062d4801080f726944b08df1122d01e60d886ce80ef05144aa40758cb61ee2038cc37097e0c5c0208b9080df050c30540679216240421188f680c732ec46a40619fde16a202fc32919e5014645f905f1121012e70a8a2e8093266459c40478c4a2c2a021c74b0cc901060298127036a053201ec66d0ec21d442b3403b8c36168c2714039805a024400d8093049e179c2ef4017802e276a019cd231795005e28189aa802324c418c8c87049638545d48359145a18cc5f287d9133a1c1437086ed04fe25ec64682bb067a0ca40d2836f06fa241a007c65b002d002e00780070c4a002c2c6801504520f2c0088fd31dda0a6c200870b11e62ab45e584ff083600cc6268c7d09f618dc32186450942124c6d98f0b1a822bd45d78b1d14e637543fe81990cda422440486fd0ec2220c44486e7072100ce1a48fde802b001c312801505363d4c2a3858d0fda0bf41e98039098a00543f68e850a8e18942c685030ec6001c14d82fd1ea60f4c01c861f098e096c2648ed3006630cc32286430c6e345c0088f4d09fe00ec01e811b022e0c6426a84e911fe0d7405c8a731332235445f90b91192108c5a8403d899223fc1ae803d133204ec05c403d96622d0c13a8a6c8077263c328403990ba1a2200ac033007217c400a8d0f0631005601c85f1002209f43278503000e18dc32d85af0bb20d8400a40399da6004401d827d00720bf47ec85ff0bb2127c431403b9da600cc65c8318807300e413d8277151500e654e8279176100ce2818029a10a16340ad40179a4e0c6a00ac80504c50046008800f082e16ac2d78f530b2618dc7ec864e802311bc007c7ed0017140c0ad40098fb2237a000c001002e2a3c008800f177a002c2068409177e2ee40808449076239ea000c029178200545dc8017151e00440048b95001600040388c190cfa429c5df848f196500a62758010802b005c547801100122e540078bbd00522cec0008015177e123c0198b5b00722bbc07a84eb151a2f04223848303ce01c404e869f16f21ab4023403988c637a2019c011000e005c0048b9503da13d432a80651f8100560088009172a00545ad81ed008100560058017151e00a459d803d020201dc33b869d0cf61284003801100122e540008c7919d6079c5bc8bc1093600543d040178076004600b8d39151e00a459d803d002e00cc0078bbd17760ecc0338009172a022c0058a37002241040628aef0e2e06c433f8b791cbe048407f8663176a08fc69a8ba100aa119200bc03300122e540ce804315de2efc00b8049020200e2024c00f177a2eec82087170cfe00cc0048b95033a010c577801700522cec0058e5f0073312c5474033802e2eec0048b95001e2ef40148b3b001600e45df8033181e2a3c01e8101013d00ce01c8bbf00122e5400b81ed1776003c5de8001146e158c019804915de03ec22585868093354402f84670a7100ce01c8bbf001e2ef45dd848100662a3a01cc009172a160c0048b95002e07b40008218806700245ca800f177a00a459d800b007a04040198077177219fc39784a7088e112c5438aee802f2d6c0078bbd177641040148b3b00161c5460c80cc802715e47ed4009802e028c5778009002601845c940138026005c5df8565020a003c5de848303ba022c0148b3b001601246358cf7033a067c5bc8051002e00e45dc8bbf020a003c5de80130906077404580291676002c1da804b1cd22d6a025c001002e028c57780391772015c05a8eeb10d6352a024c04916b6012c27780519776003c5de83b318d2005c4a58bbe8097005c0518aef00722ee402b808d00262efc2b2810503ba151400780291676002c00086c7040e082c0ce819f060e02d44278b79176a0afc165812d1dd62c3411d852480930b8c00b8013177e159408281dd001600040248bb50096318c3638a56809700a47528b3a809300a459d811f0026005c5df8565020a0774005830704161b1c6318ea28073002400b80a315de004c5df8565001e2ef40058033172500260098017177e15940078bbd001600245dd8039177200cc2088a8e807300242048bba801300e40048bb88073003c5de83b30026005c5df8565020a120c22484a70e5631a44a54009802e028c5778013177e159408281dd0016000420b80090d8e1cac01c8206802f004c0ee800f177a00a459d800b00a22ee40248017009610642068a8f177603f403b867b1bc9012e0288bb90026003c5de80291676012c577844d10b61a143418c6300ea01c45dd404b80c6012c5dd4063802e003c5de80130906077404584ef00e22d6c60c806300de331a025c017002607740078bbd0096094c6f24075802e003c5de80130906077404580670096325a037c0fd1725005e0618029167601445dc8049001e2ef4005801716b601bc54784ef013e2eea037c419002e2d6c0148b3b00de04845bc81f100f101be03782ed176d01be00b8b5b110e2ed4048806f001e2ef4009848300522cec0328a5103e2158c5bc819f0cd5005e0078bbd00a22ee40148b3b00263a9403d8a8f002e2bbc71d80291676047c0078bbd0906002c2078075177501ee60c867d018600a459d8051177201240b54079811e000417180f1092601be5e182f1176d014605b8b79011e01440f88079001e) (ReplayFast.packedGroup 6 0x11a050c5e7049a08bc023c297030100ee01b874b2121001627d80048047059c1a94005800a26ea004c53d16c5001600285eb02822e740048167004616ba004c1410bd600245f480050b2612f46c68b0906a500160048be90b46011c01d8591097a363427e800502820d8405280a109c60c5c31c80eb1bda03844df40eb8aa203d46d340a58b4617ac313853f14fa3abc6b740a1807613f41b084df1a35011e2828014807713ec0048be90b22164c0a0803b0a6e14f40238daf1a75011e2f580d501c62e7425685a3105100ee00484bd069a059c5f485eb0282011c271803b173a008a023c14100122fa42c985910bd636bc0508d3b008e2e9a050c009069a059c5f485930b2217ac0a08daf1a76389c0c74057963a018c5eb40458cae1922004c61d0012416405040398342019a004c32d0656015c004808d006e008c1e889ba801313e4195832d00ae1e2401c83290c3a00140a084bd09f613f427084dd03a6157438e80a5001236a42608e1b0efd0026195832d00ae1e24194861d0072050427084dd03a6157427d84fd000a12f438e80a5047a0f24255832917fe1f3400487fd008902963fe83c9165e17b408f80a480af0f2401c832d06560ca430e8005028212f46d584f90122016c1ef80571bbe190c27e811f03a61f6c2ae871d18e602965ff87cd11ee0116482806716c100e61958329000a050401c801b008a017402b8ddf0c6e0d6c1c982d6808b00e427e84fb09f203ac02980a5015a197402240eb865200e427c801b028212f431380eb00b2052c10d8bf3105e3042075c03909fa13ec27c861d1b56006c25e804509c6196c417864301d502460a084bd0bda02c42a78059165d00e627c80911c5200e432880fd0bd60cac1948005158602440038e4b03de178432687e081fb024401c9093043502460038a6501220cac1968007006e0d0c1ce8c0d132a09f2075c32b065200140a084bd0c4e424c3928bf31525024600381410072135c19683290c3a00142f58925004616b46f38091073a2fcc0b24091800e299203cc643049a2e7201cc4f90c6e050401c877f1ade0e8c04840398c4e18e431b8c21065600bc01c8637065a0ca430e80050282189c10d8079033206f407e80eb02d207bc561835108062b720ccc639043600e431b8329000a050425e84c1077e067c27b8a8501fb087c50480db02c901e631c832b043618dc1948005028212f43138b2f17561a4403c83bf033d02467c7821c80730e8427e8360800b179c0cc832b065a001401c80910f12053427d853f15c616c2048c00509c200e40cc832b065a179c30e85df012200dc4e585b10c3a179c2d3403989fa06641948005029600e460f83210f0d00e629884fb188a26da002c199065a0cac194861d0bce12f401c80210a9e01ac07e81a30aba0c5c799800509d629c42a68654834703f42f381990c3a12f401c854f0afe176c24e8329004213ec14f840483032ca42ee40fd80720664194806b01fa13f427c84fb030103f60cc8329007201ac2988ac7203d01ae00d85e70282424c056806b1e660a0407e8438833f3f247e18f84807300e427d8af1137501f671d8d0d00f900e60cc861d033e431401c419f833218742f3819f0b4e068a0d4ca730209068e195824c833f0664195832d004609320cdc19317d106665f484fb09fa064e2c789c2831f00dc7c7814c830326f408289691382382c47a417f93322c8a04cc0990c9d05f63fa8ac482d7156c557901e82cb2b0c16e4015800e00520abc63318821bb4192833d0486244200ac015001713ec005858f0b1a187428181570cb638b42768b2682af163c11e816502ae04ec10d815113320cf437686330c5a223c508415798e6055c3ec891d114505962c9824706c236da005c00b1c5a1dec281862509ca18841908329047a0cdc3768c1f0c65055e3ec896e8017140c1b0800a82ab354c09d415387c20f4c3bf86250802163407d84c6829f04ec4cc8144828f0d7415441379c5a343c2fc898e826b18bc3bd89d8807f083401f412d942a1922095c7d90225048e0a88cd71926378a090c12f1d79047e23084aa823b0c2c5a641198616397208bcc81013901e603c81b11319044e4518503020b22f408288bb0b62230c45c410b97ee1f6431982ff047a1bd41b382d8820b22f40858f5d0226041444a410b917a044c44a830b00da2b3c45282431bfa2f9444e866904fe0ca40858c3906de22d419e837d0a0e0742089c1130b6222f432f86230f2a045c44e80d11f6615c208bc5b10bd61f6411e8e851171044e45c85b1117a1e5403685eb1b82344c5e5823d0792044c1ab8657152a22c42548e0711162b9c4594113986222f2085c8a5112a170c2b1813b032604262698e16820b22f40368acf10d22262081c7c10fe1040632d8e0080f307ac03c40ff88163a1207ec5e70525004e08c801281f7166443d40f98bce336a07bc58f07dd03d617788a681e714cc21740df828612dc6bc880e81a704f47a240d18b1a18942f58dc100c220dc26383291195033e09f806d028903365518ed2818b0df47128b5706e1030e4c4830f124503061be836e817319a41218edc81330ca47ba8d471d11025e211817d201e1bcc37781db0dd21b8c3758759187e31d435f8bdf0a2a35c40d5860f097212ec144828b0132025c2e3848b18b102de313883f016b)) (q (ReplayFast.packedGroup 6 0x3bc421b8059014100d62208557006a3bc45aa4073870600de3118657006d019e1c186230cae00dc03c865700ce02cc1c18623010e022c044807d0a7e424c03982c71f362e2a03ec087011201f403f8d6d100d01fe043808b0c5e3bca03ec087011235b440140798cae019c05983830c46021c045808911ce01e47cd8b8b058601f4689885880fb188c033865700f20e0c47380870116022442b87c510e101e61c180e5058e0dca033c65700cd01ae54d844280cf06ec1c1862300b70adc3244057810a02245f18d8680a7072c6c3404d89f2214a023cd670e723612020cd210ef6010402387ab0ef60104023885f0072214c020877b008e217c15b80850c4e275400d87c903fe382c3fc8a031029011e023804d00a613f43cd4053809a022c043805313ae1452029c65f0c46021c04580850e7e1d0c39086c10dea034c3d784fd0f76200c3e88d6b1075013604580871ace1cf439987d50a061e4a023c503105501063bd886d10aa13f400b87a3007304fc6cb4037856e3992016c33d0fb2228c09f896e804323dc4c582011399001627d80050282189c27c80210bce00ac05a80390a7e275401680371fda01046d6806b01660afc07b9095164a0602020c037028200e427c853f0042179c4ea8f890c4e001401580b5097a052c0a48041031e1bec14b8a70806f050401c84f90a7e00842f389d51f12189c002802b016a12f46be9051006e05240c786fb0cce011a01bc53f09f2014a016c141007213e429f80210bce27547c48627000a00ac05a84bd009a00b46be9051006a00dc0a4805392ca3f244c880b70ca900b601085e7007227543138005005602d427c8141097a00b40299072805b052c0a48041005a063a029c04d028200e427c853f0042179c4ea8f890c4e001401580b509f601ac07b897117d204cc1998ded052e33b2026c0390c4e12f448180af1b22340201cc0210072423c2758990807300ac61a8141004201341f98039000a189c00d80b509fa13e427d835f0436064c5f4906b00a600dc097807f0351014e3138005004200ac05a8141097a011c02b8e96809b001401580210c4e13f42f384fb028212f40268053186a015c26e864903262fa419980210bce13ec5f48c2d025e3a3c32585dd0b620af476940579826167407c405385fe00e400d8627000a008401580b509fa179c27c84fb028217cc84a8179180e16542aa827f057a0afc01b81210266339c1af821b00fa29cc4048113111219d4442404d8072001401580210c4e006c05a84fd0bce13e427d814103262fa402685f3212a05e42aa82bd057e00dc03e81210266339c1af821b14e62024448404d800a13ec27c802109fa00ac31380b50036064c5f480390bce050425e8c3506be086c8358e97187a060419982bd025e01f40d4403989f613f401080050056007c00e83330335006e01081410c4e179c610801b09fa00140a3401b803601e2015c0210532050425e802b0a7a34a42cd8f31102500ae010802b09f613f477889c2805700845b58d770c4e12f460980210c3a0cc4614825911c2138c31c8866804313f4004c005097a189c004802116a630bc6c88bab182603ca010c00909f213ec00284bd00560d7c0108e4b1a2200e45ff89a30dee2f5a01cc5ed016611c441e83d508890086010800909f213ec02684ab00a602bc01c404d80120014015835f0a7e13e427d84bd009a2ffc4d180a500ae2f5c655820313e2278c21189cc80a713e427d84bd0c4e13c42558dbb14ba2ccc48181490df6310c1ea836d196100e6004853f09f213ec01c84ab023617b40598dbb09c211ca01cc009005613e427d8005097a01345ff8038809b36ec270883c80730d7c4d18cad17ad00ae004853f09f6346c4e1402189f620e2004c4f909f60504004865b09ae12ac00284bd0282002432d84d709f600e407389a30056007c00e83330c4e13e4010835d17fe2f5c5a58067027a018a010c6210042007c0a0805b00b2014c0268d8b0b3e338c68740398012001458f402b800a0d74015402f9026305c1b9402b8282002432d84d709f213ec00284bd0c4e236c64780e718c2268c017802b006317ac2d8402f97fe12ac1d590c1171e2f5c0528039160100ae0a090810d1a2baa004c4f909f600141af821b02fa0294002835f09f2086c0be80090056023c27d84bd0c4e14f42f68d81005e00c40a680370e3a36a474b8c13047223a453840319b023fb425e86270062049c0998da90c42167c048855b083d0246177841e805f360404784f904361d2c017812714d500be31384bd0c4221444e1402b89f213ec25e801f003a0084052853d0bda0f9404880b108ea3cc44218472801313e40be821b000a0d7c828802b005e13e427d80a50bda0022017c02b09f205f410d800506be13ec25e854f014900ae27c817d043600141af84fb0282189c01580ab0c3a41ac017874b1b020292017c4f9000a0d7c0be821b164600bc09e8c5d115a28a43b4402f86be236447588e3070a2e5a015c21b005e023401588090f9502ae31384bd0c42414427c800509f603ac07a8d81138614f42f684f909f6006442883e3024a3c0c6998ad5015609442af84b3096903d60be821b06be268c37b8b9881d713ec5be85b0814b12ac5ff8b9a805b3274170402b805a00ac0c74035806a011a03cc02d218a01e2023c5e70b3a) (ReplayFast.packedGroup 6 0x19e11e802d115a225c03388a306f2207c035853b042601cc04a84f91ba901ce01688ad04261b6c15d807185fe01d2035c8bf112e1b6c35d802d115a22440288b4d035a0bfc0fc807480cf225c36d804711aa08f41858a80808f056c016908b115901061c0865b030a0a643288597014e0dcc0f98ca480733204089402d91a201042f58039119218bc3d690871872056c45e8e85200e2f2c11e8245005a3a4469189988083010446a8897008e37c40894047912e0c3c01c88c90c5e090c3198e9117ca1c1437086ed04fe323415d8337034a019a020c039119218bc02088bf008e228c843863318721b8403588cf1da608f419b83211aee225c1878bd9149a09fc060889080d700e402080471146232431786330dc22344035908718721eb47698aad047a0cdc78b8321113622f46bb80fb1ac101ae2ca857f1da618a412c823d04fe2f6444b40679122016e19080c080a713ec082404191a20104089803900a61f6411e81310792027a029c58f0087375c6d1404180820df42f280391192010c46280530c5e1ddc3a0837306de05dc30e8d991acd014e01c88c900820df431787ad04fe0a6444b830f17ca08f4468813107ce0f5c60e40438082299c468404182b601044628aab11a1010644888d1028600e4464862f084100e6021870d008600e446280531146235431686330e0a1bb4020889100b3041c3098ad88073014c451804311a205ec1f1807111aa30bc002862d0072225a021c0531146234431287ad0086235431686330d82016402d86650642310409c88c1062d016e5cf88910a6222fc0bd88cd078a05dc0028f35112d0166021817b00a6228c1c6805b00b22e7c1b0803680b705ec02188d50c5a18cc3768053114623441c6861f06420ca46208337113604e44cc823d029e39ac57381870502087a021c17b00a6228c468838d0b1e010c02c832906be30bc01b405991a21894332404380a6228c46885e30b1e18943d68531097e08cc02185311ff2132c242405391a2014c02c81391de9014e0298ef480b30c5c1ee810480a723444cc8053015e225c02c8dfd11a9016605785e906c6163c219818b18fe2b7a029c53502f618c446888cd117e011c46a8e130ea21d8402988970bd60e0c08590b900af05d462f838f0a8a254430440538c6218cc37a836a808f2344022cdf30fb101060bd8963027625b444d4039871a05f44d8403782a2086c0be817e806b1794216846b0bb5000e01a84fd00a600d432b803700060104043808b0072086c0a880451092005c40d879b1ad2080409e86b7161e30fc6bd4045808e2154022881c808f021c0458085008d00e601b80030f7e1eec01c878280a7140401a404d9d12146c3284037950600d601a8041104a000c3e48085011200dc3f28d87009a1b7a01bc05310fe00d40458085006e1af435b872118ea1ebc40a824902f621146b5886c806f00d40208825000600dc3e44053806a010441280030f9218b43bb804d8d7e00de6b4817b10d900d600187c90082209442f80351ad221b402680030f92021c0428d85006b010441280870116021404486bd0d6e072c61f8d871ace014c3f24003800600d442f8041104a00dc3f2862f00ad00d60bd8034806f000c0a08035174621d201ac003006a217c31780370fca2fbc043808b1ace014e0028852806b000c01a87f900a6258c40a40538c6233ec3d74037800600dc42f862f0082015c41240378006021c0448037102a090c11a4037800600d44b187f8806b000c43680350fca000c01b887f0c5a21d40578d75108900de0018037102a3bc443a40378006010441280870c620e1467e403580060104412808501123d6c02986e880070104280803500b200dc32b800310aa0adc0c18849008b2cac3cf4003806a195c0228087011618bc15b818300063bcc3f74003806a195c00182b7030618bc03f88690fa5011600180350276019c02d803500e60adc02c800306fa188c0458085008a2bfc581806b15ca06cc2bb406b811602140354045806a01cc15b837d0c4606ec0224073806a0ca4782406b871e0c6457d40679a7a00d201bc03506fa00da02cc0350c46016440e82b70cae039202cc0590fd6000c3e78035010e022c15b80671036359c6ca873c80cf195c0c1405980061f3c01a80890486258c5ed881c806b3bfc3eb8059000600d40338aa91f32195c3118083010e0224541908109fa0adc7508b6700d601cc77290cd04a101ce65280b5015210f2035c089010e2aa454187d70c46335c53b806b0ba605747e98b851ee2224c0b98b1480d702240438b87017e032c06380c91dca309c128834517123bdc0b883f680cf195c632805b8bae1f5a02cc0351f32188c77f852103e6147c6e58d630c42174c3eb4035800600d432b8087011602243eb805917161d4c6328bf517da1f745bf822b02ba2dcc1348b8c80b3000c01a86570c4606e40dd805a806b195c311808b010a022457c88a918ca3bfc3eb851f17da1f74463400380e6000c27e807c80070b34039806700063e6c2ab8ef10b2e38d441a400380ce021401a800300e6022c0448af9053222a41c18623010e022c04280890cae3bfc3eb85450be20adc32481b315ca01643cf87970a2e1e9202cc08b010a05b42768acc806b00d403388a9036e0e0c31182b7008900d60398067006a03b424b806b0aae)))) (q (q (q (ReplayFast.packedGroup 6 0x4c5b4827d0c4616942d184fd07720b74368862080273bfc2ba865b0082021402389bf17e61f5c17d835509da26147d98399073a004c311810504fa35fc272802d004a17ac6df40258c461d6c03d8f6100aa0092042c5030b61011e0238efe80c32a845e840479916011c567862309ca1a22023c04706aa3492023c5751b9a1f5c7d98baf160e17ec281811109d6396c04284f28083196c7468041008e27ca020c0470cb637340308acf10e62614327882f194a0104088824b04f9018632d806106aa18aa030c7d70bf23734023832704ca20bc65287c70222018413e408589fa0faa030c5030111011e0ad87d7218a056c4178dcd0142027c2c785e30bee17e466585e10422021404b8ed300c232640234097813e02840ad8dcd218a20bc2fc85f70bc2332c10880850bc6189432d80a50c920e6477f858f0bc6189406b84e509da41b483388c706a2025a052c4fd01550216312865b06fe346c0808cc31da213f404285428143028410880d9013e196c052837f074e140c00a835c81571dec2a140a58b1e178c312815b1dfe2b6c28e8b648143431409b409fa18a085409b40979a9a2cb2048c1cf1c6e074a047c651093e193a045c65b074a38241544089964226547278bfd09e502168248e0502d615b41e086648107264c281898080ff054c5e5406b80d6020c03f80830c661bb40428775039634f4043c27f0619020e317863112de30bc4ec406b80d6348400b899311f6080404189e1010e01ac4c98de10c1a19bc11e8ed313b9021e03589931a42005c47d82010556007c646862f0dfa276435c86d90e1a35fc4e48c770c763cd45898d86810701ac4c98d21002e0804084406b9a4204d41558775039601ac04180198cb60de471682b30ef604ec5b88561032a3c9c00c408385562f14186406b80d6020c042cfe312dd020e09a800d00ff21a44a7406b8dda04d431940678c4a34b2031c8d711c637bc48540598c3a421201cc4a50071011e1bc86d106dd00ce121811c805f011c01789bd00b2019c4ba8d2100c601ac0aa865b10c238b4327849f00fe20bc5d682c90066279203fc65b10c201e603c8d4e80e31d443b0856b03f201c43044079865217f2035cd2113c6018c7c189010cda1d4471685451892000a033c02f0fb208f40ad8d1313c9018e03189e48083010461d40638b1e42140808dd712e9016601789bd008e016427d899713ca163c031823d0622179c4ec80670fb225d41bd82991de2431c6de89010f6e0d642548143142d019e4308821015e08844ba89011bf2278a031ced313c9016601789bd008e27940ad85eb1f0621848178e85179637044ec823d09521f644808d2312e9011e017804700b2265c031806b00f232d4033407992560c3c81b827f00f23b4c11e8be480fb0c3c502406b80d6056a03cc60d048601ce16d8bd880d7265c2f98d2100cf3e0c49589e30276007c4804063805e004202cc02f12561a1c4ba4047805e2794312892b008e01444ba8df113d2014e845815a80a3348440c8a02808f24ac185815b211627a46f78b1f12e900be281802f09fa26a44598657165634844da402f93062b3c27e89a9116601b47d58940805b353421e401f840226c200cc197032a00740174003805a22b43bd8003119a006485c88bf008e235400f862d005a22b4031865b0eea1c846b5815b191600243b28051088204ec27d8ddd050e12ac5e64019803e14f4313804711aa18b401688ad0cb60e7c46885e91a16006471784db050e19a461c8273192901261e48fc6803f007c44888c5008e23543168058803f012402388d5000604ec1438113005a22b41c0801f083a23144168d6d0e6a1d040bb80530a823834464850f00ce07e453140678006011c46a80490276044c14388cd1ada007c20e817700a6150470688c90a1e20b43aa856880a7000c02388d5009204ec08982871ada05dc00f841d050a018a024c02d115a007c02388d1015e347c03140398fb2384c3b082770c11007e01c827f003e231402388d50c5a01246d2889080932344057804711aa09fc00188cd117e056c02485cb0eba1c8c46887570bd62982024c02d211a22b201cc8d10006233401688ad003e00e411e804711aa0dfc31685eb05be025402480af117e1df46b54049918a011c46a862d1122266408383f51dea0c840bb8c23114500e601688ad0fb2228c3cc8b1e803f225c121812b008e2354001862d027626647484003808e00e4033807302f6018c001889700a213e44cc81510176012406d80dd017a0434220801f168a2cd415282ad1681000e029800302f6232403388bf00e6224401c804711aa00b445687a7118a26644688097114601ac61c8733204e0ce47e3889b06420f24789879915e6380c505407382f6234401c80731ea6056a039c8c909f223140238067005a22b445f88d5079204142c4854509a21ec2033c8d1005a22b403383810cc209c2033c02d115a019c4518379103e2342033c1291de900e646880391872011c5ba88d4807308f401c807300ce189411e8047005a22b41bc881f00f216942d083371e2e0c8444d87991e7a2fc41158a3120b6326c028878c80f300b445686b5163614dc4cc407380ce189401688ad0bd62c6c5a4899880cf08f476e806700d700b4456837f0c4a19842f58ad711921cf4023881f1692018c46284b70a21) (ReplayFast.packedGroup 6 0x18f420c841719ae0b8423a8e15106600f2003ce310066189431189f3001e00fc4fe8007147e006c3008a410b6e106c007804304f228aa01fc27b007d010e02e8692807f001c3038a00800f189431189c3000e18d43284007881a189430a8623000e16e44f94007881a00fc17e8006807f189430a86230085001e24880070c6a16ec8408623001e190431a83a9000e00fc30a863d01e2043c1708080807f012c312861500ae00fc0268e310b7a3ec402a8a0e809b012c02b803f0c4a185402d806313f100fe003800f0c4a185431a86230c4e27cc4cc8f230b7a0134249825d06c22b0401f80f080c73ec42de8e3080b7188c1ae81590c46000c0b7805b001e09ec509405b8c4a18647d8835280af427c0184055801e1894320863d04520d1c11887250495013630a8f2314f216f2025c9ff001e09ec51d40438b7a27ca01ec6250c46273a007c00f007a38c430a84ef0b79003e01e88f9001d00f6311803d001e010c0018347073a38c431286150c4e270c4ee84011f2a04fc755849f0096092c4118b051c2a28944fd8a19146a0584519404b8c461894003803d0c3219043fb907f008f3bd44bd40439c6200f431f86250c2a190431a86230c4e18f40038043062a270c4ee84011f2a000c09f812d02a23bdc564845700ca057c0918a88808718943118042801f00f46b2800f06260c54650400f807a1894311824b1c2a28bc1ce86250496188c70a8a25195e00f471882ff0c7e190431a8d211a1e35fc00785f3021a0064503809118c2018c0d08a1c807b00f4312862312ae00f4023863d0c82188c1ac8e310c6a290c3289015199a0a34000834109da286a023c62306b21894021c24b009500f630c8623007a0bd47fa403d991238c43128623002234ac6668ec70556270c311862708020d843d987c3144e2924523847b1d7205841fd8a4514361c440b386831f9a28843da40338c2a1ef4018c6230c4a270a00dc03109fa006a018c5b1006600c44d789b9020a1f5439a8d888063006c018858d0c46195c01e8cd909cd00f661883431dfe13ac72d40339506006a018c01b09fa04140188945019e26ba018c01b0b62195c0188a7b0ca100c601886450c8618dc2d885e3106200f44898987006637c44ae4033806200f400d85b10bc6191431b86431062010c019893a8087191431b862310f100ce0198912807b006c036803d061e19a43198c390e0a323477f85451a42010c29681048087191431b86430b6220c42f18031020a090c472813b022d00f632286370c8616c44188031003604642f4891700da00f4280891a806701b44344031806200cc021806d0b62178c4a38869124100ce01983630b86190c2d88d1b0bd201ec00d80471be2140401c891a808f16c400d85f11db237c448f40338b86010c32286430c6e006c31185b1106217a4019804711420062023c937121e258453a88dc8067191431b86431062170c021806d006604ec49b8869121d010e018864500360d5404540338a02006e2d88043134e00cc47a801b131201b43128047070617ac3ba87770ce21d54026896902163efc4e08bff00ad013601988f500da011c2f583830c4a010c4d38ef1009a1bdc0ad858d00aa3efc4e0405596c20f2482c404d806630bc47a40478036030c4918243006623d403686330fb22f94376896904fe016c19b4043806623d400d8989107201b402189690c661c1437085b1015e248c0618c8d03f2011c09c80b8808f0df42a081d3039a39ac04a81891b0e0aec13f823d20e2173a021c03311ea16c40578046806700cc192806d1882010609e80028067056c0ce89690b6200cc4a480411246394c1bd8dbd1ae6271c021829504fe0ca441c8d8d098626cc0a182b4808718942f8865502b616340514041806625240ce801b131201b4155801f138216c431280410cb2194424a809880831914020801b131201b42d8830f048616bc2548a4d13660f8c4d34041847a01b400d84a91366262400f84f9138100ce00d89890066030c2848002806716c41bd832300da041c4d985eb00661e2c4e0403380362624036866d00571bf459b401b80aa23d400d89b3028601b477a8775028a25a40e5802b1291006e2d8804d0b1e01044b48043008225a400d892300aa23d44d38fe30dba00ca026c04112d2006c4918df1138d010600d892300da1dd40e5802b10d22522015c01b1246021c3cc401b80aa23d403686330dda00ac4b49013003626ca015c05500da18cc376837f0b62196c68d8625005625241948f131a1e38b402680410fc62b8402f402b80aa23d4813802b136501562d8805512d201b403889c7001a03344a4407180aa25a469089c10b8604ec05785eb17fe1dec03a873b0cb6194432785450be201c203ac5c3137a1bdc4ea8511096e26ca02acd211382011c2d880af134e423401c40478d0e248a020c37b065e37fa01ac5e30b1e189469e82a106fa3a240c483291dfa297c2a08b3f077600d407880a9188e3752016c01300e900967e280139a42010400980050031004e0098003008207e432d8d7f1c5a3e0c2a28025133200bc0168905002e3e7c56c402d8ad21d443988e33109623ea012c0410cb621cc417801900f2004e28180131c5a15d40208acf003238442d840138a063ea461880851dfe15d402380410cb60e741cc83550fae26fc4c282fb17e6)) (q (ReplayFast.packedGroup 6 0x1dbc61f803b0c8634bc3d8841d0012013659e815a809714ec058862f0a7e1dbc61f803b001e012c69784491c0d012e2528016801f190c007854112d61f6411e8029006d00ee31c8d78805b00b4000803b009a04ea01dc00106fa012c01d80970022013684589f2809701b4016403b800217947be40358002028401a82130cc20df47a04035806e000409d802f8bc6003e007815a805b0004008400b896e002a007c00106fa01c409d908b002200041be807102764254822800f19a62ad2007c02d06fa1fec19484fb17d2003c4e1402d86fa01c400087fb027634f41508329005a19542ea8075006d00b61be8071000200b40268d3d208a04ec325802f006a00da017c0810096163c2ca89f2805b00041be8e89016a05dc31c853f0ca215140b1800a8003000401b4013884618b43bb876f0e821d3c2e38be70c1e09fc7948bde800317ac00980550162000471640299d0a056a009c029005e0df42f58071015e3bc4004801301de41146de80c50075004e123824506fa00bc00080130bd601c47788009015e00b406e80c502b6163401d832900c900ee11e862d06b236c44a6893f12aa1294211831117ae37d45e7402d848a0df40178001002617ac057815b06fa01c401683290caa3bf42fd402d863a0d6412f802d01fe3f02016c4ab17fe332403040138bd603540708d6f1c5a0c72000c37d0bd601c40098f8f06fa17ac00083c90a8a01c47788009015e00b401d8e07139100ee31684231ba62d8400b402d86fa17ac0388ef107d20f640aa879080270df40578ef10cb600b400987df011e1fdc04380d100b100060578ef106fa000432d802d00261f7c047864f0fee2eb40688af28003000407180ef01ba263a000cef10012018c21180af019e0df42f580710c5a000404a808d015a029c01d8bff108100ee1be8071131e41141e383ff102500060318ef1015e033c1be85eb00e200241b08423168e17ac4bb8afd1bea12c45e58261179e0454000826f153d00be77880af06fa02d40588e53106200bc325837306e2187c0608f090b82056a017c0b1016a0df40618089005e024c30d83c30075018e057884700c500ee2f5803b1bda23c42d640c3816a02c406140d183e61ee45f88372819f125c06240cb80321942064c0a3003200ba063c50d0a8503162868440805f149c01740c38a5200ba060c52b005d02fe219802e817b10ec01740bb8a3600ba05bc519005d02d60c6802e8167133401740b18a6a00ba055c531005d0296297802e8147131401740439ae6010a050c00d1ef9024669084d8810f16fc2fe40818c360e2a03fc201206901de2f5807f08a5018e068815a80671c34017402791ae24642f887750396170c0ad803315fa009c43488d8804f009c15289ac8067235c48c85f10066021c4d6403391ae0c3c019405fa14a01da020c041131500fe0a2894c8043273447b898b0042027c306803e8083273447b81fb1ca500e6017870d001100662ad802e801701ac494400980122684690804112fe006401b8009134201044bf88db1a4200e4440835d09b2002c00d4041800600e469089f1001226844858e0b00571dec017402586ba0092004c09100560ca40208e5102ee00e44858d2113e2080400489e114b21afc3818b368083348402089f0808732d424a865902f60ca4728808100be2f7403189be805700e4485895b001227848138c39005627c40bd8f830cd100ae01c890b0012256c4f090270dca00aa004c4f913e20024020c9350072242c100838d014601040214091814202444f840a192fe00e448582010142278457b889f005e05dc767855b1e91028663980a1014700e400f890a812325fc27c817b005e196401c890b01be278201cc0391342029404883db014627d201ccd2113e202ac4e9865b014a25fc3ff80388157342c01b40a59a420292054c6e719050296617802f027600dc051895b064600144f087e90005028e6908015802a006a050c009126902664a18002812325fc6398de10ed21dbc319893503f231d437683830216190c1b440899d0e00ba025c3290095015e025877104b23f9c1bd82590532015a023c525005d00de01b80030132241c09e8089133a07f4048821b008e3d0c05081a70c5e28440bb802f20a20542023c0990006241c09e8046812300dc0018099120e04f4044899d03fa05ec017900f0c5e02844bd403781120d7c0018099120e04f44ce81fd1a4227b410d80371452027c04840998132022400840998132028a04fcf4f1ead0226052809f011202963bd80a3805e421c39980051f022772050cf43034e06b40bb8f4f1ca624c204ccad30a6a21dc617855b1d9e25ec0bb8631064a026462087d91ada04e411e827f1afe195414088b716b1027e4bd80999c2a1f6204bc5ef00e102460028930811729fc017408990ee0de40038146810b05dc13f87c481030dec5b8407b82f600ba028c62d1279001e003805080f3001c0514075800e367a038c0071f7d01b60038b1a80cb001c4464063800e2b8202ec00710b9016e0038ce080af001c1ba4055800e3082027c0070add013600386488097001c31040438c1a18b449a89a1007f1bfc19c403d8a6600ba019c359071100c6281801a801f29f42c8859307d20312003c0070c7a190400786250496013c6ad822b1989003e0188007001e18fc31286410c46) (ReplayFast.packedGroup 5 0x761bd8e53010a36f200ac5f10b8e2f9c307827f1e523b02009c00113d618b43bb87411a5e017c041807f11f5002e00585eb006d0046027803e80170004021837b0012016c005837b196a17c4009400b80162532006c00d0c5e004412a86330dda012c4f94011801a00b44b790870e661f54001400d806e179c00680bd009900362f3804d001a01ec04e896b094a43142c78011003a02cc02e8939002a257c1ac80cd0622292c6608a3c802b179c32d8055016e03a40ad4011a18a37b4769400da18a163c01d400786f60ca456780351e261e64003800d058a01547168d0f0cb62d7c05d807920c616cc011400d959e00d404840078f320a440068d30800b00140148f7c800b00140038d21002a0042003c007000b00ac6908005004e243446c8955127e0084306801e804f00ac690802d004e235c494892f122a321c74d4027804e21a4317862d0071009e0158d21000a0c8c010890511d623dc252803d1b62009c11e802f006d00f6317862d003200244c8815a80433484016806b0286041c7a1862f0c5a028c00c80c9008e00240bb80bf1b0a026c0104005800a18e4016803d1b1e1fc461c8651210e006201ec8690c720122002c02b008a18bc316803d001200144ab4045805a00ac49f8d2112aa2364100890d0482027a015c045005a014c01580b91252040c48640538c5e00aa022c04500a60022027c9c9028623da022c02d048237446c7402f9da60022016c4fb003500a6017802c8017029401b862f1b6208f43218028800b003c005800511d6262c4cd804f0c663b4c02286ed122a012c6eb895e809f18bc31880ab009d01163ba8ed30e4208f47aa8b8105710016005858f001e191c31c804500ae018400288e300b22362030c09d12aa01663288e8900f236f2002c057001e002c00280450c8e080402c862f015601840318929122224347af8ae880c718e464686510e061514715406188ee12944e481430041016610080050c661c14643839480af18e406680498c5e032a01dd0c703ee096405e8dec800b003c0058005018e18e4065400b8a6e0294022804f00760124005404f8c86163c007806711d620444c5895f009e06442da8914809f09540ad403b808a14dc052803b009318bc00786330dda012402588e3028625ba025c58f00ae38740fb40498c5e19a439986330dda163c620833d064208f402b8131009225ba01dc00f0a6e190c2c780670c7219440078191014a18bc29b858f0c8e190c2a2804f00d21074314827f0076249c46b89291b1e1f9c037403b8c8601f2007c53b016218bc29f86330e0a1dd433886390096003c04180a9002d003e058862f001e))) (q (q (ReplayFast.packedGroup 3 0x18cc0ab800b11c6072c382813912be003c15d8c8d0b4e02540fc864503a5002e18587750ce24234304400798e600243bb877517ca1c8c33885c508a100060ad800d0002205c4bd8077003500060008007004900060168001001218b4005807b0eea19c40088013214a013c40884a5003219542f883110c11004e1bd8dbd04fe0ad42f880190ca9004600080090c5a002c03d86330dda004402f8013083a005400e8145072e24fa00ec7f111b10056000862d04822d846d883c902b608f47a980368027028c00c8f49008d002e00080090c5a002c0098423009e01040084013800218b43ba875906f6007400880150025) (ReplayFast.packedGroup 2 0x262003c0370002056c2f58dd71d09001612187d900030004002800112d6056c48882430616001c2f9897b206e422c13f895f00e618345f24007806e244463986330dda3d94308830b0eea090c0e582bb0eb200242c68007089612942e38fb50139001e639891104860c2c00383c91222090c1858c550eea)) (q (ReplayFast.packedGroup 1 0xc00b806b125200144cc88fb00d624a40a080011dea3d0c4b780d302ee3a244a781450c5e022a002c001015e00da000c007000200b400289290c62) (ReplayFast.packedGroup 0 0x6200b46908003000a04fc0008051127a00243178032800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25279 : (runProg 6 (evenMask 217) (s25279,get4 s25279 0) p25279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h46 h52 h54 h56 h64 h76 h84 h90 h95 h107 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4380,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,Z6010,Z774,Z774⟩,(R u107 Z1799 107),(R u56 (R u52 Z2884 52) 56)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4716 u60 60),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1024,(R Z6783 u28 28),Z1024,Z1024⟩,(R u7 Z1990 7),Z3372⟩,⟨⟨(R u7 Z341 7),(R Z5034 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u20 Z1183 20),(R Z6996 u28 28),(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R u108 (R u107 Z2274 107) 108),Z3617⟩,⟨⟨Z621,(R Z5588 u36 36),Z621,Z621⟩,⟨(R u126 Z1542 126),Z7327,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u108 Z2497 108),(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4452 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z810 u76 76),Z6271,(R Z810 u76 76),(R Z810 u76 76)⟩,Z1876,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨Z270,(R (R Z4821 u51 51) u76 76),Z270,Z270⟩,⟨Z1067,(R Z6843 u28 28),Z1067,Z1067⟩,Z2030,Z3425⟩,⟨⟨(R u1 Z392 1),(R Z5254 u36 36),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z7071,Z1235,Z1235⟩,Z2336,Z3675⟩,⟨⟨Z654,(R Z5648 u60 60),Z654,Z654⟩,⟨Z1651,(R Z7491 u28 28),Z1651,Z1651⟩,Z2593,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4539,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z869 26),Z6530,(R u26 Z869 26),(R u26 Z869 26)⟩,Z1921,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z304 7),(R Z4861 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1106,Z6894,Z1106,Z1106⟩,(R u121 Z2117 121),Z3458⟩,⟨⟨(R u26 Z457 26),(R Z5446 u36 36),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1358,Z7112,Z1358,Z1358⟩,(R u126 Z2394 126),Z3739⟩,⟨⟨Z691,(R (R Z5691 u36 36) u60 60),Z691,Z691⟩,⟨(R u65 Z1701 65),(R Z7594 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2665 u123 123),Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4644 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),Z6732,(R Z966 u84 84),(R Z966 u84 84)⟩,Z1962,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z325 71),Z4969,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1128,Z6934,Z1128,Z1128⟩,(R u108 Z2177 108),Z3534⟩,⟨⟨(R Z515 u43 43),(R Z5521 u36 36),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7267,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u127 (R u107 Z2446 107) 127),Z3827⟩,⟨⟨(R u7 Z719 7),(R Z5784 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1754,(R Z2771 u125 125),(R Z4236 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4392,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z782,(R Z6062 u28 28),Z782,Z782⟩,(R u108 Z1846 108),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4738 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z6796 u28 28),Z1038,Z1038⟩,(R u7 Z1996 7),Z3378⟩,⟨⟨(R u71 Z361 71),(R (R Z5049 u51 51) u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u20 Z1193 20),Z7039,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u108 Z2285 108),Z3632⟩,⟨⟨Z631,(R (R Z5596 u36 36) u60 60),Z631,Z631⟩,⟨Z1556,Z7336,Z1556,Z1556⟩,Z2504,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4472 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z6311 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1897,(R u108 Z3116 108)⟩,⟨⟨Z288,(R (R Z4832 u50 50) u76 76),Z288,Z288⟩,⟨Z1075,Z6858,Z1075,Z1075⟩,Z2067,Z3437⟩,⟨⟨(R u65 Z421 65),(R Z5275 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),Z7077,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2345 u125 125),Z3690⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5664 u36 36),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1656 u95 95),(R Z7512 u28 28),(R Z1656 u95 95),(R Z1656 u95 95)⟩,(R Z2608 u116 116),(R (R Z4042 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4559,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z6550 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z1925,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u7 Z309 7),(R (R Z4881 u60 60) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1113,Z6900,Z1113,Z1113⟩,(R u121 (R u107 Z2125 107) 121),Z3472⟩,⟨⟨Z473,(R (R Z5452 u36 36) u60 60),Z473,Z473⟩,⟨Z1381,(R Z7131 u28 28),Z1381,Z1381⟩,(R Z2423 u43 43),Z3753⟩,⟨⟨Z699,(R Z5715 u60 60),Z699,Z699⟩,⟨Z1712,Z7637,Z1712,Z1712⟩,(R Z2741 u54 54),(R Z4115 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4665 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z971 20),Z6736,(R u20 Z971 20),(R u20 Z971 20)⟩,Z1969,Z3323⟩,⟨⟨(R u71 Z329 71),Z4987,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z6948,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 (R u107 Z2219 107) 108),Z3568⟩,⟨⟨(R u107 Z538 107),(R (R Z5530 u36 36) u60 60),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1470 u30 30),(R Z7297 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3861⟩,⟨⟨(R u7 Z725 7),(R Z5833 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1758,(R u126 Z2815 126),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4408,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z798,Z6111,Z798,Z798⟩,(R u108 Z1853 108),(R u57 Z2946 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4749 u60 60) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,Z6818,Z1051,Z1051⟩,(R u71 Z2012 71),Z3385⟩,⟨⟨(R u71 Z365 71),(R Z5233 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z7054,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,(R Z2316 u46 46),Z3644⟩,⟨⟨Z644,(R Z5612 u51 51),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7367 u95 95),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2541 121),(R (R Z4002 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4494 u36 36) u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z6370,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1903,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z292,(R (R Z4839 u36 36) u76 76),Z292,Z292⟩,⟨Z1082,Z6886,Z1082,Z1082⟩,(R Z2080 u120 120),Z3446⟩,⟨⟨(R u65 Z428 65),(R (R Z5301 u50 50) u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z7085 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2380 126),Z3708⟩,⟨⟨Z680,(R Z5668 u36 36),Z680,Z680⟩,⟨(R u1 Z1666 1),Z7521,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2651,Z4064⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4582 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z6717,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R Z1945 u46 46) u54 54),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4892 u50 50) u60 60) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,Z6917,Z1118,Z1118⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3512⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5486 u60 60),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1392 u95 95) u123 123),Z7158,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u107 Z2428 107),Z3759⟩,⟨⟨Z703,(R (R Z5745 u51 51) u60 60),Z703,Z703⟩,⟨Z1740,(R Z7692 u28 28),Z1740,Z1740⟩,Z2755,(R Z4208 u36 36)⟩⟩,⟨⟨⟨Z141,(R Z4679 u50 50),Z141,Z141⟩,⟨(R u52 (R u20 Z977 20) 52),Z6753,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,Z1974,Z3335⟩,⟨⟨(R u71 Z333 71),(R Z4995 u36 36),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R Z6962 u95 95),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2226 107),Z3591⟩,⟨⟨Z551,Z5559,Z551,Z551⟩,⟨(R (R Z1496 u95 95) u125 125),Z7309,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2484,Z3874⟩,⟨⟨(R u71 Z742 71),(R Z5848 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1762,Z2825,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4422 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z806 u76 76),Z6178,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u108 Z1862 108),(R u121 Z2953 121)⟩,⟨⟨Z265,(R (R Z4801 u36 36) u76 76),Z265,Z265⟩,⟨Z1058,(R Z6830 u95 95),Z1058,Z1058⟩,(R u71 Z2019 71),Z3413⟩,⟨⟨(R u71 Z369 71),(R Z5250 u36 36),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7063,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2323,Z3661⟩,⟨⟨Z650,Z5634,Z650,Z650⟩,⟨Z1644,(R Z7447 u28 28),Z1644,Z1644⟩,(R u121 Z2548 121),(R Z4010 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4508 u36 36) u60 60),Z35,Z35⟩,⟨(R u65 Z856 65),(R Z6411 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1911,(R u126 Z3202 126)⟩,⟨⟨Z296,(R (R (R Z4844 u36 36) u51 51) u76 76),Z296,Z296⟩,⟨(R (R Z1101 u30 30) u54 54),Z6890,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u57 Z2100 57),Z3452⟩,⟨⟨Z440,(R Z5429 u60 60),Z440,Z440⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z7096,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u126 Z2388 126),Z3733⟩,⟨⟨Z686,(R (R Z5682 u36 36) u51 51),Z686,Z686⟩,⟨(R u65 Z1694 65),(R Z7589 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2660 u116 116) u123 123),Z4082⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4631 u51 51),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z943 u51 51),(R Z6722 u95 95),(R Z943 u51 51),(R Z943 u51 51)⟩,Z1954,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u71 Z320 71),(R Z4964 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1124,(R Z6922 u28 28),Z1124,Z1124⟩,(R u108 Z2164 108),Z3528⟩,⟨⟨Z493,(R (R Z5501 u51 51) u60 60),Z493,Z493⟩,⟨(R (R Z1442 u84 84) u90 90),Z7204,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u107 Z2438 107),Z3801⟩,⟨⟨(R u7 Z710 7),(R Z5766 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1746,Z2764,Z4224⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4701 u51 51) u60 60),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z6770 u95 95),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,(R u7 Z1981 7),Z3352⟩,⟨⟨(R u7 Z337 7),Z5014,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z6976,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 (R u107 Z2269 107) 108),Z3613⟩,⟨⟨Z602,(R Z5570 u60 60),Z602,Z602⟩,⟨(R u126 Z1530 126),(R Z7322 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2489,Z3878⟩,⟨⟨Z758,Z5958,Z758,Z758⟩,(R (R Z1788 u36 36) u51 51),(R u127 Z2866 127),(R Z4363 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4383,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z777,Z6030,Z777,Z777⟩,(R u107 Z1805 107),(R u56 (R u52 Z2885 52) 56)⟩,⟨⟨Z194,(R Z4734 u76 76),Z194,Z194⟩,⟨Z1025,Z6793,Z1025,Z1025⟩,(R u7 Z1992 7),Z3373⟩,⟨⟨(R u7 Z342 7),Z5038,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1184,(R Z7003 u95 95),Z1184,Z1184⟩,(R u108 (R u107 Z2276 107) 108),Z3618⟩,⟨⟨Z625,(R Z5590 u36 36),Z625,Z625⟩,⟨(R u126 Z1546 126),Z7331,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u108 Z2498 108),(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4455,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,Z6275,Z811,Z811⟩,Z1879,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z271,(R (R Z4824 u60 60) u76 76),Z271,Z271⟩,⟨Z1070,(R Z6849 u95 95),Z1070,Z1070⟩,(R u56 Z2038 56),Z3427⟩,⟨⟨(R u1 Z398 1),(R (R Z5256 u36 36) u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z7072 u28 28),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2339,Z3677⟩,⟨⟨Z657,(R Z5653 u36 36),Z657,Z657⟩,⟨Z1652,Z7494,Z1652,Z1652⟩,Z2596,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4546 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R Z6534 u28 28) u95 95),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,Z1922,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z305 7),(R (R Z4863 u51 51) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,Z6895,Z1108,Z1108⟩,(R u121 Z2119 121),Z3469⟩,⟨⟨(R u26 Z459 26),(R (R Z5448 u36 36) u50 50),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1369,(R Z7118 u28 28),Z1369,Z1369⟩,Z2396,Z3741⟩,⟨⟨Z692,(R (R (R Z5696 u36 36) u50 50) u60 60),Z692,Z692⟩,⟨(R u65 Z1703 65),(R Z7596 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2719,Z4096⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4651 u50 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),Z6733,(R Z967 u84 84),(R Z967 u84 84)⟩,Z1963,Z3319⟩,⟨⟨(R u71 Z326 71),(R Z4977 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R Z6936 u28 28),Z1129,Z1129⟩,Z2187,Z3563⟩,⟨⟨(R Z518 u43 43),(R Z5522 u36 36),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1447,Z7278,Z1447,Z1447⟩,Z2454,Z3829⟩,⟨⟨(R u7 Z720 7),(R Z5821 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1755,(R u126 Z2803 126),Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4399 u50 50),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z783,(R Z6063 u28 28),Z783,Z783⟩,Z1848,(R u57 Z2943 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4739 u36 36) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1041,Z6805,Z1041,Z1041⟩,(R u7 Z1997 7),Z3380⟩,⟨⟨(R u71 Z362 71),(R Z5052 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z7042,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,(R u108 (R Z2294 u76 76) 108),Z3633⟩,⟨⟨Z632,(R Z5606 u60 60),Z632,Z632⟩,⟨Z1574,Z7337,Z1574,Z1574⟩,Z2507,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4483 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z6358,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1899,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨Z289,(R Z4834 u76 76),Z289,Z289⟩,⟨Z1076,Z6869,Z1076,Z1076⟩,(R Z2077 u120 120),Z3441⟩,⟨⟨(R u65 Z422 65),(R Z5290 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z7079,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2346 u125 125),Z3691⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5665 u36 36),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1658,(R Z7513 u95 95),Z1658,Z1658⟩,(R Z2610 u116 116),(R (R Z4043 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4560,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z6551 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z1928,(R u127 Z3245 127)⟩,⟨⟨(R u7 Z310 7),(R Z4885 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,Z6909,Z1114,Z1114⟩,(R u121 Z2126 121),Z3475⟩,⟨⟨Z484,Z5456,Z484,Z484⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z7132 u28 28),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R Z2425 u63 63),Z3754⟩,⟨⟨Z700,Z5728,Z700,Z700⟩,⟨Z1717,(R Z7647 u28 28),Z1717,Z1717⟩,(R Z2743 u54 54),(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4666 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z973 20),Z6737,(R u20 Z973 20),(R u20 Z973 20)⟩,Z1971,Z3328⟩,⟨⟨(R u71 Z330 71),(R Z4989 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z6959,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u108 (R u107 Z2220 107) 108),Z3569⟩,⟨⟨(R Z540 u76 76),(R Z5540 u60 60),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1472 u30 30),Z7301,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R Z2478 u46 46) u64 64),Z3866⟩,⟨⟨(R u71 Z733 71),(R Z5839 u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1759,(R u126 Z2816 126),Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4414 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z800,Z6126,Z800,Z800⟩,(R u108 Z1855 108),(R u57 Z2947 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4771 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,(R Z6820 u95 95),Z1053,Z1053⟩,(R u71 Z2013 71),Z3386⟩,⟨⟨(R u71 Z366 71),(R Z5235 u36 36),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,Z7055,Z1210,Z1210⟩,(R Z2318 u46 46),Z3645⟩,⟨⟨Z646,(R Z5615 u60 60),Z646,Z646⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7412,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2542 121),(R (R Z4003 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4496 u36 36) u51 51),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z6374,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1905,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨Z293,(R (R Z4841 u36 36) u76 76),Z293,Z293⟩,⟨Z1088,Z6887,Z1088,Z1088⟩,(R Z2081 u120 120),Z3447⟩,⟨⟨(R u65 Z430 65),(R (R Z5305 u51 51) u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1282 u90 90),(R Z7086 u95 95),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u126 Z2382 126),Z3710⟩,⟨⟨Z682,(R (R Z5670 u36 36) u60 60),Z682,Z682⟩,⟨(R u1 Z1672 1),(R Z7568 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2652,Z4068⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4583 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,Z6718,Z917,Z917⟩,(R (R Z1948 u46 46) u54 54),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4896 u51 51) u60 60) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,Z6918,Z1119,Z1119⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3519⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5488 u50 50),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z7179 u95 95),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u127 Z2430 127),Z3761⟩,⟨⟨Z704,(R Z5748 u60 60),Z704,Z704⟩,⟨Z1741,(R Z7742 u28 28),Z1741,Z1741⟩,Z2757,Z4215⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4680 u50 50),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z6754 u28 28),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,Z1975,Z3337⟩,⟨⟨Z334,(R Z4998 u36 36),Z334,Z334⟩,⟨(R u71 Z1158 71),Z6964,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2228 107),Z3593⟩,⟨⟨Z557,Z5562,Z557,Z557⟩,⟨(R (R Z1497 u95 95) u125 125),Z7314,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u108 Z2485 108),Z3875⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5855 u50 50) u51 51) u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1763,(R u127 Z2862 127),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4431,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z807 u76 76),(R Z6194 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,(R Z1867 u116 116),(R u121 Z2961 121)⟩,⟨⟨Z267,(R (R Z4811 u60 60) u76 76),Z267,Z267⟩,⟨Z1060,Z6834,Z1060,Z1060⟩,(R u71 Z2021 71),Z3417⟩,⟨⟨(R u71 Z370 71),(R Z5251 u36 36),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7068,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2325,Z3663⟩,⟨⟨Z651,(R Z5636 u60 60),Z651,Z651⟩,⟨Z1646,(R Z7448 u28 28),Z1646,Z1646⟩,(R u121 Z2550 121),(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4515,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R Z6494 u28 28),Z859,Z859⟩,Z1914,(R u126 Z3203 126)⟩,⟨⟨Z297,(R (R Z4845 u36 36) u76 76),Z297,Z297⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6891 u28 28),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u57 Z2102 57),Z3454⟩,⟨⟨(R u26 Z450 26),(R Z5431 u36 36),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z7097 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u126 Z2390 126),Z3735⟩,⟨⟨Z687,(R Z5683 u36 36),Z687,Z687⟩,⟨(R u65 Z1695 65),(R Z7590 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2661 u116 116) u123 123),Z4083⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z6723,Z958,Z958⟩,Z1957,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 Z321 71),Z4966,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1125,Z6926,Z1125,Z1125⟩,(R u108 Z2166 108),Z3530⟩,⟨⟨Z496,(R Z5504 u60 60),Z496,Z496⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z7217 u28 28),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u127 (R u107 Z2439 107) 127),Z3806⟩,⟨⟨(R u7 Z713 7),(R Z5772 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1750,(R Z2766 u125 125),Z4227⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4703 u51 51) u60 60),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u52 (R u20 Z989 20) 52),Z6772,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,(R u7 Z1984 7),Z3353⟩,⟨⟨(R u7 Z338 7),(R Z5019 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z6986,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 (R u107 Z2270 107) 108),Z3614⟩,⟨⟨Z605,(R (R Z5575 u50 50) u60 60),Z605,Z605⟩,⟨(R u126 Z1535 126),Z7324,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u108 Z2491 108),Z3879⟩,⟨⟨Z761,Z5974,Z761,Z761⟩,(R (R (R Z1790 u36 36) u43 43) u51 51),(R u127 Z2868 127),(R Z4364 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4384,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,Z6039,Z779,Z779⟩,Z1814,(R u56 Z2888 56)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4736 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1030,Z6794,Z1030,Z1030⟩,(R u7 Z1993 7),Z3375⟩,⟨⟨(R u7 Z343 7),(R Z5040 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z7037,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,(R u108 Z2279 108),Z3619⟩,⟨⟨Z628,(R Z5591 u36 36),Z628,Z628⟩,⟨Z1554,Z7332,Z1554,Z1554⟩,(R u108 Z2499 108),(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4463 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z6294,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1893,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z285,(R (R Z4826 u36 36) u76 76),Z285,Z285⟩,⟨Z1072,(R Z6850 u95 95),Z1072,Z1072⟩,(R u56 Z2044 56),Z3428⟩,⟨⟨(R u65 Z415 65),Z5260,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7073 u95 95),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R Z2342 u125 125),Z3679⟩,⟨⟨Z663,(R Z5659 u36 36),Z663,Z663⟩,⟨(R Z1654 u95 95),Z7495,(R Z1654 u95 95),(R Z1654 u95 95)⟩,Z2605,(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4547 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,(R Z6538 u28 28),Z897,Z897⟩,Z1923,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z306 7),(R (R Z4866 u60 60) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1109,Z6896,Z1109,Z1109⟩,(R u121 (R u107 Z2121 107) 121),Z3470⟩,⟨⟨(R u26 Z460 26),(R (R Z5449 u36 36) u51 51),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1370,Z7122,Z1370,Z1370⟩,Z2401,Z3750⟩,⟨⟨Z693,(R (R (R Z5700 u36 36) u51 51) u60 60),Z693,Z693⟩,⟨(R u65 Z1704 65),(R Z7634 u95 95),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2735,Z4107⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4656 u51 51),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),Z6734,(R Z968 u84 84),(R Z968 u84 84)⟩,Z1966,Z3321⟩,⟨⟨(R u71 Z327 71),(R Z4979 u36 36),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z6940,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u108 (R u107 Z2216 107) 108),Z3564⟩,⟨⟨(R Z519 u43 43),(R Z5524 u36 36),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1461,Z7293,Z1461,Z1461⟩,Z2463,Z3830⟩,⟨⟨(R u7 Z722 7),(R (R Z5826 u50 50) u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1756,(R u126 Z2806 126),(R Z4247 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4400 u50 50),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z787,Z6079,Z787,Z787⟩,(R u108 Z1849 108),(R u57 Z2944 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4744 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,Z6807,Z1044,Z1044⟩,(R u71 Z2007 71),Z3382⟩,⟨⟨(R u71 Z363 71),(R Z5220 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1196,(R Z7043 u28 28),Z1196,Z1196⟩,Z2295,Z3641⟩,⟨⟨Z635,Z5610,Z635,Z635⟩,⟨Z1606,Z7347,Z1606,Z1606⟩,(R u121 Z2535 121),(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4484 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z6359,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1900,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z290,(R (R Z4836 u60 60) u76 76),Z290,Z290⟩,⟨Z1077,Z6884,Z1077,Z1077⟩,Z2078,Z3443⟩,⟨⟨(R u65 Z424 65),(R Z5292 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z7082,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2347 u125 125),Z3692⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5666 u36 36) u50 50),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,Z7515,Z1659,Z1659⟩,Z2611,(R (R Z4044 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4564,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z6713,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z1931,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z314 7),(R (R Z4887 u60 60) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1115,Z6911,Z1115,Z1115⟩,(R u121 Z2128 121),Z3501⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5462 u60 60),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1390 u95 95) u123 123),Z7146,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R (R Z2426 u43 43) u63 63),Z3756⟩,⟨⟨Z701,(R Z5736 u60 60),Z701,Z701⟩,⟨(R Z1734 u36 36),Z7673,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2744 u54 54),Z4200⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4667 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z6738 u28 28),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,Z1972,Z3331⟩,⟨⟨(R u71 Z331 71),(R Z4992 u36 36),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z6960,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u108 (R u107 Z2222 107) 108),Z3570⟩,⟨⟨Z547,(R Z5546 u51 51),Z547,Z547⟩,⟨Z1490,Z7302,Z1490,Z1490⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3868⟩,⟨⟨(R u71 Z736 71),(R (R Z5841 u50 50) u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1760,(R u126 Z2818 126),(R Z4324 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4415 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z804,(R Z6130 u28 28),Z804,Z804⟩,Z1857,(R u121 Z2951 121)⟩,⟨⟨Z247,(R (R Z4772 u36 36) u76 76),Z247,Z247⟩,⟨Z1054,Z6822,Z1054,Z1054⟩,(R u71 Z2016 71),Z3388⟩,⟨⟨(R u71 Z367 71),(R Z5245 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,Z7056,Z1222,Z1222⟩,(R Z2319 u46 46),Z3647⟩,⟨⟨Z647,(R Z5626 u50 50),Z647,Z647⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7413 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2544 121),(R (R Z4004 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4499 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z6382,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1908,(R u126 Z3200 126)⟩,⟨⟨Z294,(R (R Z4842 u36 36) u76 76),Z294,Z294⟩,⟨(R (R Z1098 u30 30) u54 54),Z6888,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R Z2082 u120 120),Z3449⟩,⟨⟨(R u65 Z431 65),(R Z5308 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z7089,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,(R u126 Z2384 126),Z3713⟩,⟨⟨Z683,(R Z5680 u36 36),Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z7578 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2655,Z4072⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4623,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z919 20),Z6719,(R u20 Z919 20),(R u20 Z919 20)⟩,Z1951,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z318 71),(R (R Z4899 u60 60) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,Z6919,Z1121,Z1121⟩,(R (R Z2161 u46 46) u58 58),Z3524⟩,⟨⟨(R Z491 u90 90),(R Z5492 u60 60),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1427,Z7185,Z1427,Z1427⟩,(R u127 (R u107 Z2433 107) 127),Z3762⟩,⟨⟨Z705,Z5761,Z705,Z705⟩,⟨Z1743,(R Z7743 u28 28),Z1743,Z1743⟩,Z2758,Z4216⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4687 u50 50) u60 60),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z982 20),(R Z6755 u95 95),(R u20 Z982 20),(R u20 Z982 20)⟩,Z1976,Z3341⟩,⟨⟨(R u7 Z335 7),(R (R Z5000 u36 36) u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z6965,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u107 Z2233 107),Z3596⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5564 u60 60),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1498 u125 125),Z7320,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u108 Z2487 108),Z3876⟩,⟨⟨(R u71 Z749 71),(R (R Z5858 u50 50) u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1764,Z2864,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z808,Z6238,Z808,Z808⟩,Z1871,(R u121 Z2962 121)⟩,⟨⟨Z268,(R (R Z4814 u36 36) u76 76),Z268,Z268⟩,⟨Z1062,Z6838,Z1062,Z1062⟩,(R u71 Z2022 71),Z3422⟩,⟨⟨Z387,(R (R Z5252 u36 36) u50 50),Z387,Z387⟩,⟨(R (R Z1233 u84 84) u120 120),Z7069,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2332,Z3670⟩,⟨⟨Z652,(R (R Z5641 u50 50) u60 60),Z652,Z652⟩,⟨Z1649,Z7489,Z1649,Z1649⟩,(R u121 Z2551 121),(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4531 u50 50),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z6495 u28 28),Z864,Z864⟩,Z1919,(R u126 Z3204 126)⟩,⟨⟨Z298,(R (R (R Z4847 u36 36) u60 60) u76 76),Z298,Z298⟩,⟨Z1103,(R Z6892 u95 95),Z1103,Z1103⟩,(R u121 (R u107 Z2112 107) 121),Z3455⟩,⟨⟨(R u26 Z452 26),(R Z5437 u50 50),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z7100,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u126 Z2391 126),Z3737⟩,⟨⟨Z689,(R (R Z5685 u36 36) u60 60),Z689,Z689⟩,⟨(R u65 Z1698 65),(R Z7591 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2663 u116 116) u123 123),Z4084⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4642 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,Z6725,Z961,Z961⟩,Z1959,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z322 71),(R Z4967 u36 36),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,Z6927,Z1126,Z1126⟩,(R u108 Z2173 108),Z3531⟩,⟨⟨Z499,(R Z5509 u36 36),Z499,Z499⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7262 u95 95),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u107 Z2440 107),Z3808⟩,⟨⟨(R u7 Z714 7),(R (R Z5777 u50 50) u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1752,(R Z2767 u125 125),(R Z4231 u50 50)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4704 u51 51) u60 60),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u20 Z991 20) u28 28),Z6780,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,(R u7 Z1986 7),Z3355⟩,⟨⟨(R u7 Z339 7),Z5029,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z6993 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 (R u107 Z2271 107) 108),Z3615⟩,⟨⟨Z609,(R (R Z5579 u51 51) u60 60),Z609,Z609⟩,⟨(R u126 Z1536 126),Z7325,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u108 Z2493 108),Z3881⟩,⟨⟨Z770,Z5986,Z770,Z770⟩,(R (R Z1791 u43 43) u51 51),(R u127 Z2869 127),Z4372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4391,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z780,Z6046,Z780,Z780⟩,Z1845,(R u56 (R u52 Z2897 52) 56)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4737 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z6795,Z1032,Z1032⟩,(R u7 Z1995 7),Z3376⟩,⟨⟨(R u7 Z344 7),(R (R Z5045 u50 50) u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1191 56),Z7038,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u108 Z2280 108),Z3620⟩,⟨⟨Z629,(R Z5594 u36 36),Z629,Z629⟩,⟨Z1555,(R Z7333 u28 28),Z1555,Z1555⟩,Z2500,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4464 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z6310 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1894,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z287,(R Z4828 u76 76),Z287,Z287⟩,⟨Z1073,Z6857,Z1073,Z1073⟩,(R Z2052 u36 36),Z3430⟩,⟨⟨(R u65 Z418 65),(R Z5266 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z7076,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2344 u125 125),Z3689⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5661 u36 36) u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1655 u95 95),Z7501,(R Z1655 u95 95),(R Z1655 u95 95)⟩,(R Z2607 u116 116),(R (R Z4041 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4548 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R Z6542 u28 28),Z909,Z909⟩,Z1924,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z308 7),(R Z4876 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1112,Z6898,Z1112,Z1112⟩,(R u121 (R u107 Z2123 107) 121),Z3471⟩,⟨⟨Z462,(R Z5450 u36 36),Z462,Z462⟩,⟨Z1375,(R (R Z7128 u28 28) u95 95),Z1375,Z1375⟩,Z2405,Z3752⟩,⟨⟨Z695,(R (R Z5703 u36 36) u60 60),Z695,Z695⟩,⟨Z1706,Z7636,Z1706,Z1706⟩,(R Z2740 u54 54),(R Z4114 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4659,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z6735,Z969,Z969⟩,Z1968,Z3322⟩,⟨⟨(R u71 Z328 71),Z4981,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),Z6941,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 (R u107 Z2217 107) 108),Z3566⟩,⟨⟨(R u107 Z535 107),(R Z5525 u36 36),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1469 u30 30),Z7295,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3854⟩,⟨⟨(R u7 Z723 7),(R (R Z5830 u51 51) u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1757,(R u126 Z2807 126),(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4407,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z794,Z6102,Z794,Z794⟩,Z1851,(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4747 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R Z6808 u28 28),Z1046,Z1046⟩,(R u71 Z2010 71),Z3384⟩,⟨⟨(R u71 Z364 71),(R Z5223 u36 36),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1197 56),Z7053,(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2310,Z3642⟩,⟨⟨Z641,(R Z5611 u50 50),Z641,Z641⟩,⟨Z1614,(R Z7357 u28 28),Z1614,Z1614⟩,(R u121 Z2538 121),(R Z4000 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4490 u36 36) u50 50),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z6362 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1902,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z291,(R (R Z4838 u36 36) u76 76),Z291,Z291⟩,⟨Z1079,Z6885,Z1079,Z1079⟩,(R Z2079 u120 120),Z3445⟩,⟨⟨(R u65 Z427 65),(R Z5296 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z7084,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2377 126),Z3696⟩,⟨⟨Z679,(R (R Z5667 u36 36) u51 51),Z679,Z679⟩,⟨(R u1 Z1663 1),Z7516,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2612 u116 116),Z4055⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4581 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z915 u90 90),Z6716,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1937,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4889 u50 50) u51 51) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1116,Z6912,Z1116,Z1116⟩,Z2136,Z3503⟩,⟨⟨(R Z488 u76 76),(R Z5471 u60 60),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1391 u123 123),Z7147,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R (R Z2427 u43 43) u63 63),Z3757⟩,⟨⟨Z702,(R (R Z5741 u50 50) u60 60),Z702,Z702⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z7691 u28 28),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,Z2749,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4668 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z976 20),(R Z6739 u95 95),(R u20 Z976 20),(R u20 Z976 20)⟩,Z1973,Z3333⟩,⟨⟨(R u71 Z332 71),(R Z4994 u36 36),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R Z6961 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u108 (R u107 Z2224 107) 108),Z3589⟩,⟨⟨Z548,(R Z5549 u60 60),Z548,Z548⟩,⟨(R (R Z1495 u95 95) u125 125),Z7307,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2482,Z3873⟩,⟨⟨(R u71 Z740 71),(R (R Z5845 u51 51) u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1761,(R Z2821 u120 120),Z4331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4416 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z805 u76 76),(R Z6131 u28 28),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u108 Z1859 108),(R u121 Z2952 121)⟩,⟨⟨Z262,(R (R Z4782 u60 60) u76 76),Z262,Z262⟩,⟨Z1056,(R Z6829 u28 28),Z1056,Z1056⟩,(R u71 Z2018 71),Z3390⟩,⟨⟨(R u71 Z368 71),(R Z5247 u36 36),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1229 u84 84),(R Z7058 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2320 u46 46),Z3651⟩,⟨⟨Z649,(R Z5630 u60 60),Z649,Z649⟩,⟨Z1643,(R (R Z7444 u28 28) u95 95),Z1643,Z1643⟩,(R u121 Z2547 121),(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4506 u36 36) u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z6410 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1909,(R u126 Z3201 126)⟩,⟨⟨Z295,(R (R (R Z4843 u36 36) u50 50) u76 76),Z295,Z295⟩,⟨(R (R Z1100 u30 30) u54 54),Z6889,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u57 Z2089 57),Z3451⟩,⟨⟨Z436,(R Z5419 u36 36),Z436,Z436⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z7095,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u126 Z2386 126),Z3715⟩,⟨⟨Z685,(R (R Z5681 u36 36) u50 50),Z685,Z685⟩,⟨(R u65 Z1692 65),(R (R Z7588 u28 28) u95 95),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,(R Z4076 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4627 u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z922 20),Z6720,(R u20 Z922 20),(R u20 Z922 20)⟩,Z1952,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 Z319 71),(R Z4935 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1123,Z6920,Z1123,Z1123⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3527⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5497 u50 50) u60 60),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7192 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u127 Z2437 127),Z3763⟩,⟨⟨(R u7 Z707 7),Z5764,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R Z7754 u28 28),Z1744,Z1744⟩,Z2761,Z4223⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4688 u50 50) u60 60),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u52 (R u20 Z983 20) 52),Z6767,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,Z1977,Z3351⟩,⟨⟨(R u7 Z336 7),(R Z5010 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z6971,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R u107 Z2241 107) u123 123),Z3611⟩,⟨⟨Z599,(R Z5567 u51 51),Z599,Z599⟩,⟨(R (R Z1499 u95 95) u125 125),Z7321,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2488,Z3877⟩,⟨⟨(R Z754 u95 95),(R (R Z5864 u51 51) u60 60),(R Z754 u95 95),(R Z754 u95 95)⟩,(R (R Z1787 u36 36) u43 43),(R u127 Z2865 127),(R Z4362 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4447 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z809 u76 76),Z6247,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1873,(R u121 Z2963 121)⟩,⟨⟨Z269,(R Z4816 u76 76),Z269,Z269⟩,⟨Z1064,(R Z6842 u28 28),Z1064,Z1064⟩,(R u71 Z2023 71),Z3424⟩,⟨⟨(R u1 Z389 1),(R (R Z5253 u36 36) u51 51),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7070,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2334,Z3672⟩,⟨⟨Z653,(R (R Z5645 u51 51) u60 60),Z653,Z653⟩,⟨Z1650,Z7490,Z1650,Z1650⟩,Z2556,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4536 u51 51),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 (R u20 Z866 20) 26),Z6514,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,Z1920,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z302 7),(R (R Z4857 u60 60) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1105,Z6893,Z1105,Z1105⟩,(R u121 Z2115 121),Z3456⟩,⟨⟨(R u26 Z456 26),(R Z5441 u60 60),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1341,Z7101,Z1341,Z1341⟩,(R u126 Z2393 126),Z3738⟩,⟨⟨Z690,(R Z5689 u36 36),Z690,Z690⟩,⟨(R u65 Z1700 65),(R Z7592 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2664 u116 116) u123 123),Z4091⟩⟩,⟨⟨⟨Z88,(R Z4643 u60 60),Z88,Z88⟩,⟨(R Z964 u84 84),Z6726,(R Z964 u84 84),(R Z964 u84 84)⟩,Z1960,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z324 71),Z4968,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1127,Z6932,Z1127,Z1127⟩,(R u108 Z2175 108),Z3533⟩,⟨⟨Z514,(R Z5519 u60 60),Z514,Z514⟩,⟨(R (R Z1445 u76 76) u84 84),Z7266,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u127 (R u107 Z2444 107) 127),Z3823⟩,⟨⟨(R u7 Z716 7),(R (R Z5781 u51 51) u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1753,(R Z2770 u125 125),(R Z4232 u50 50)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4715 u60 60),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1023,Z6782,Z1023,Z1023⟩,(R u7 Z1987 7),Z3359⟩,⟨⟨(R u7 Z340 7),(R Z5031 u51 51),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R Z6995 u28 28),Z1182,Z1182⟩,(R u108 (R u107 Z2273 107) 108),Z3616⟩,⟨⟨Z620,(R Z5582 u60 60),Z620,Z620⟩,⟨(R u126 Z1541 126),Z7326,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2495,(R Z3966 u60 60)⟩,⟨⟨Z771,(R Z5990 u28 28),Z771,Z771⟩,(R u107 Z1793 107),(R Z2874 u120 120),(R Z4376 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25279 ok25279)
