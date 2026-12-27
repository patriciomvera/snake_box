import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s36942 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83567178874891) (lf 90166933454884) (lf 57349)) (node (lf 125355399856260) (lf 1008889886529028120) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928820162635) (lf 1026932871938129996) (lf 59928820162635) (lf 59928820162635)) (node (lf 2056419) (lf 138001863278660) (lf 2056419) (lf 2056419))) (node (node (lf 110510650499205) (lf 102260621656075) (lf 909834883848290372) (lf 110510650499205)) (node (lf 8707709976289488437388) (lf 7114276904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827027) (lf 1144050653250650218) (lf 1827027) (lf 1827027)) (node (lf 2105593) (lf 828752500516749320) (lf 2105593) (lf 2105593))) (node (node (lf 1812127763) (lf 116557561413716) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 1144008871808679980) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357382577569822) (lf 1103475377126588436) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440941) (lf 7231799293808627335180) (lf 3440941) (lf 3440941))) (node (node (lf 837756402512576650) (lf 83569997578264) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840311491) (lf 1144030862041055296) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500509225) (lf 1130514568150859812) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162463) (lf 7305793440084505690132) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335429) (lf 1026904287253135384) (lf 7305793449980110340134) (lf 1335429)) (node (lf 26940786663433) (lf 954857684640038952) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 1035944469373599828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 25233924214) (lf 138003608223824) (lf 25233924214) (lf 25233924214))) (node (node (lf 5167521805) (lf 116553870213131) (lf 5167521805) (lf 5167521805)) (node (lf 11745452199) (lf 8264979109117012951084) (lf 11745452199) (lf 11745452199)) (node (lf 2040033) (lf 134702523547656) (lf 2040033) (lf 2040033)) (node (lf 3227913) (lf 747672311913824264) (lf 3227913) (lf 3227913))) (node (node (lf 172037) (lf 126452897726554) (lf 172037) (lf 172037)) (node (lf 12685107373) (lf 918836584605384762) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 1130488178931875862) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 828755799320117260) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 7822257240352062128152) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167501956) (lf 1117019159478976576) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315742821) (lf 137999850012710) (lf 7315742821) (lf 7315742821)) (node (lf 3309929) (lf 747680008495218710) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630585349) (lf 116557561364520) (lf 882798990822244394) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 6040322088) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 1144030862041235540) (lf 14966972615) (lf 14966972615)) (node (lf 2056429) (lf 7305541231908302716936) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723245044590002182) (lf 136348770959424) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 8412616112101741101100) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 1103463281961631756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 1071957875511640072) (lf 3227927) (lf 3227927))) (node (node (lf 10268893331) (lf 1117015860944044039) (lf 10268893331) (lf 10268893331)) (node (lf 1144019321196232862) (lf 8412724206189379584058) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 125909316706469) (lf 134700241387542) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 5682272796012252938260) (lf 3547567) (lf 3547567))) (node (node (lf 532497) (lf 1116976278525181976) (lf 532497) (lf 532497)) (node (lf 57729259987013) (lf 8486457146985404858440) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324271) (lf 1130534359763107882) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408249) (lf 6493992588950267789338) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1105927) (lf 900814492534374444) (lf 107764488208452) (lf 1105927)) (node (lf 11068262641749675245580) (lf 954875276826345512) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1745107) (lf 1144050653250650202) (lf 1745107) (lf 1745107)) (node (lf 69826975227967) (lf 6272568599774962565128) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1187857) (lf 1144024265575612488) (lf 1187857) (lf 1187857)) (node (lf 12819308711) (lf 9371900847131911159852) (lf 12819308711) (lf 12819308711)) (node (lf 761941) (lf 1103492968776024076) (lf 761941) (lf 761941)) (node (lf 3162407) (lf 5682263784414951669772) (lf 3162407) (lf 3162407))) (node (node (lf 101715094462601) (lf 1117019160754192486) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235342531) (lf 1026930672914726976) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 1130512368456482842) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211601) (lf 6125057704176870785044) (lf 3211601) (lf 3211601))) (node (node (lf 12013854883) (lf 9150503878454858579992) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 1026930673317609544) (lf 50032947060803) (lf 50032947060803)) (node (lf 17181802672) (lf 16443179088) (lf 17181802672) (lf 17181802672)) (node (lf 3383707) (lf 8191102056431446442020) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548869) (lf 918817895927611416) (lf 7453250308979743342630) (lf 548869)) (node (lf 56628003282983) (lf 1026904285038542872) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132727140421) (lf 8412724216084984234060) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859763) (lf 1130514570432561222) (lf 1859763) (lf 1859763))) (node (node (lf 900803497552822404) (lf 1026922976333217803) (lf 8781650085962545086532) (lf 900803497552822404)) (node (lf 4228259887) (lf 1035951066443415592) (lf 4228259887) (lf 4228259887)) (node (lf 1826967) (lf 1130484879457419272) (lf 1826967) (lf 1826967)) (node (lf 3187075) (lf 8191093033839028895752) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 1026937269984591883) (lf 10403094675) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 1008908577555349562) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862863) (lf 1130507970007253012) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178801) (lf 6051225687487578062860) (lf 3178801) (lf 3178801))) (node (node (lf 1812111373) (lf 774702703086764056) (lf 1812111373) (lf 1812111373)) (node (lf 112713432342661) (lf 7114276928) (lf 112713432342661) (lf 112713432342661)) (node (lf 61030211084363) (lf 1130525563267301412) (lf 61030211084363) (lf 61030211084363)) (node (lf 3318163) (lf 882786897804951572) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 1116976279532273688) (lf 891803992664358950) (lf 1597575)) (node (lf 57727649128485) (lf 1116987273641295912) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465223) (lf 8412724220483030745172) (lf 5436465223) (lf 5436465223)) (node (lf 2056315) (lf 134705073422430) (lf 2056315) (lf 2056315))) (node (node (lf 112711552868493) (lf 123151745286155) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 918828887084367916) (lf 16040452263) (lf 16040452263)) (node (lf 2039961) (lf 1103489669972656136) (lf 2039961) (lf 2039961)) (node (lf 3178765) (lf 7453250292487068925960) (lf 3178765) (lf 3178765))) (node (node (lf 83572884127876) (lf 9329000538) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823350956063) (lf 954865381624414266) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789635) (lf 1130494776001740822) (lf 15369789635) (lf 15369789635)) (node (lf 3162431) (lf 792710507210866700) (lf 3162431) (lf 3162431))) (node (node (lf 12819095707) (lf 8486340027006813945880) (lf 12819095707) (lf 12819095707)) (node (lf 12027736542807803314182) (lf 1144050653250650176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693613) (lf 1130500274902138922) (lf 7315693613) (lf 7315693613)) (node (lf 3441003) (lf 101165136936982) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 125353654517800) (lf 909820590197129258) (lf 4630683653)) (node (lf 102816082665643) (lf 7114063912) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750412365) (lf 123152416637018) (lf 53331750412365) (lf 53331750412365)) (node (lf 2105581) (lf 6124985639985762959368) (lf 2105581) (lf 2105581))) (node (node (lf 1433745) (lf 954873081225707592) (lf 1433745) (lf 1433745)) (node (lf 417811) (lf 918828888023990316) (lf 417811) (lf 417811)) (node (lf 104576584825608357357895706) (lf 1130485979237498892) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490073) (lf 882780299124572168) (lf 3490073) (lf 3490073))) (node (node (lf 1253527) (lf 1144037459715145824) (lf 1253527) (lf 1253527)) (node (lf 4765294659) (lf 9371954898024021098554) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 134700241584150) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162439) (lf 8191029990041315360788) (lf 3162439) (lf 3162439))) (node (node (lf 10625756967207314849808) (lf 900803494398197784) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 57729259986953) (lf 1008916274136957000) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718439) (lf 138000521101360) (lf 17114718439) (lf 17114718439)) (node (lf 3506553) (lf 8191120065332397817882) (lf 3506553) (lf 3506553)))) (node (node (node (lf 581639) (lf 1026915279751708683) (lf 108863999836230) (lf 581639)) (node (lf 97318390292645) (lf 1117004865827602472) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 9371972933313251541088) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529086) (lf 7453160220494521352200) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5435957261) (lf 112159514902604) (lf 5435957261) (lf 5435957261)) (node (lf 12013854871) (lf 94565114265644) (lf 12013854871) (lf 12013854871)) (node (lf 14832804045) (lf 1103503963892465676) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 6493920523659648335884) (lf 3309863) (lf 3309863))) (node (node (lf 10268876937) (lf 139647305891946) (lf 10268876937) (lf 10268876937)) (node (lf 1613893) (lf 1144024264971190336) (lf 1613893) (lf 1613893)) (node (lf 127008761233574) (lf 137999044902938) (lf 127008761233574) (lf 127008761233574)) (node (lf 3375445) (lf 6494001592850987663380) (lf 3375445) (lf 3375445))) (node (node (lf 8338730055520019054755) (lf 8412670144302153367576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 9371981927318366765128) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 16443179112) (lf 974899) (lf 974899)) (node (lf 3539327) (lf 828755800930730020) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548875) (lf 83568923705355) (lf 855785095410728998) (lf 548875)) (node (lf 10847144907794660253702) (lf 9150620972045170425880) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100344827939109294114947084) (lf 9371954907919625748556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007269) (lf 134703462809670) (lf 2007269) (lf 2007269))) (node (node (lf 221195) (lf 102261695397899) (lf 108858631127110) (lf 221195)) (node (lf 7449468971) (lf 1035953265466703912) (lf 7449468971) (lf 7449468971)) (node (lf 14161600663) (lf 1130488177992351752) (lf 14161600663) (lf 14161600663)) (node (lf 3293443) (lf 6494001586253917896712) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 1117009263874179083) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 7527172404258653405242) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621381278) (lf 1130514567077117972) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326257) (lf 7010456379322219577356) (lf 3326257) (lf 3326257))) (node (node (lf 1302559) (lf 774702704831594520) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 1035951066443415616) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076604459) (lf 1130496976098770982) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440993) (lf 909808495569223700) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335443) (lf 94567328481320) (lf 999890383721447462) (lf 1335443)) (node (lf 10920940892388331929636) (lf 954865381221548072) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989323) (lf 9371954912317672259668) (lf 6375989323) (lf 6375989323)) (node (lf 1007675) (lf 5460866824533992112136) (lf 1007675) (lf 1007675))) (node (node (lf 7527046280383705464964) (lf 126452897726528) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622121) (lf 1026915279751872556) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711852233) (lf 1130514566271811592) (lf 16711852233) (lf 16711852233)) (node (lf 3162383) (lf 7305703361494888349704) (lf 3162383) (lf 3162383))) (node (node (lf 116558232961156) (lf 139646433181707) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732696719620923834398) (lf 9150539925943575281722) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1035953273856082082) (lf 138001058545686) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309887) (lf 101164465651724) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 900803493190172696) (lf 14966841503) (lf 14966841503)) (node (lf 13893181639) (lf 8412634141893413404744) (lf 13893181639) (lf 13893181639)) (node (lf 1941677) (lf 1130511270018580522) (lf 1941677) (lf 1941677)) (node (lf 3285391) (lf 882787995705966614) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 7113867275) (lf 891809488611885104) (lf 11074084997)) (node (lf 837765199746654346) (lf 954873077803057192) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 101553310987325458780586000) (lf 125351439925338) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007261) (lf 7231790284410349322248) (lf 2007261) (lf 2007261))) (node (node (lf 1695883) (lf 1026930675263766600) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 918828889097732140) (lf 12550824099) (lf 12550824099)) (node (lf 6510321755) (lf 1130493675819008012) (lf 6510321755) (lf 6510321755)) (node (lf 3326235) (lf 891787499989942280) (lf 3326235) (lf 3326235))) (node (node (lf 1677910037) (lf 125351439925259) (lf 1677910037) (lf 1677910037)) (node (lf 5570650179) (lf 1035930175990972474) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616135) (lf 1130493676758532122) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 6272586620770541846548) (lf 3293511) (lf 3293511))) (node (node (lf 2886000675) (lf 900803495471939608) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 1117002666804461640) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718383) (lf 134702926594110) (lf 17114718383) (lf 17114718383)) (node (lf 3375485) (lf 8191210137324945391642) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1630343) (lf 94565113888779) (lf 111063023288394) (lf 1630343)) (node (lf 103915728511141) (lf 1026937269984591912) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531274456545771540) (lf 1117015860944126048) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 140203773386943) (lf 6051225685288554807304) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 401425) (lf 1035940071326973963) (lf 401425) (lf 401425)) (node (lf 101167016493206) (lf 8486511174787770613804) (lf 101167016493206) (lf 101167016493206)) (node (lf 69825498701915) (lf 1103512759985618956) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522857) (lf 7305577262904345001996) (lf 3522857) (lf 3522857))) (node (node (lf 1269787) (lf 83567179005976) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 112157300195392) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 1130496975964553252) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490133) (lf 8191120062033862934548) (lf 3490133) (lf 3490133))) (node (node (lf 6778331173) (lf 9371900836136794882072) (lf 6778331173) (lf 6778331173)) (node (lf 113813212455107) (lf 954875277229064268) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 1130512370872401982) (lf 811091) (lf 811091)) (node (lf 136348770959367) (lf 7305703376888051138596) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857349643) (lf 101166210482214) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 837764092583575592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464516) (lf 1144026463994724428) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523800679) (lf 138002265931850) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 109960223064128) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 1144040757645852712) (lf 11879702699) (lf 11879702699)) (node (lf 1745097) (lf 1130494775062216712) (lf 1745097) (lf 1745097)) (node (lf 3514795) (lf 7305658325498614562824) (lf 3514795) (lf 3514795))) (node (node (lf 172051) (lf 123151745499147) (lf 172051) (lf 172051)) (node (lf 9224227824150620029082) (lf 8412616119798322495546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457348688) (lf 1130525562193559572) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473717) (lf 6493992581253686394892) (lf 3473717) (lf 3473717))) (node (node (lf 778271) (lf 9150359763266782461976) (lf 778271) (lf 778271)) (node (lf 7822338331541218279556) (lf 1035953265466703936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 109412288176133265261412394) (lf 1130507971215212582) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457381) (lf 7453178242589612261398) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 9328656424) (lf 792726999885283370) (lf 1089541)) (node (lf 58826892337187) (lf 102261695397928) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449862223) (lf 1035944469642133588) (lf 7449862223) (lf 7449862223)) (node (lf 1007709) (lf 6272523563778688778248) (lf 1007709) (lf 1007709))) (node (node (lf 385035) (lf 9329000512) (lf 385035) (lf 385035)) (node (lf 11215908654132681342992) (lf 7527172396562072010796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950489) (lf 1130525561388253192) (lf 16711950489) (lf 16711950489)) (node (lf 3293455) (lf 909828288926007304) (lf 3293455) (lf 3293455))) (node (node (lf 10256524826167014998022) (lf 1035951068658057312) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114325179) (lf 1035930175722438714) (lf 17114325179) (lf 17114325179)) (node (lf 13134568226422340206660) (lf 1130511268676403222) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3440961) (lf 891789699013197836) (lf 3440961) (lf 3440961))) (node (node (lf 794655) (lf 1008889885857677336) (lf 794655) (lf 794655)) (node (lf 15503843527) (lf 9371864833728054919240) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 1103503965905731626) (lf 1957999) (lf 1957999)) (node (lf 3359091) (lf 891795196571336726) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221601413) (lf 139646432772107) (lf 891817192172601406) (lf 13221601413)) (node (lf 26941055131685) (lf 1035937872303685672) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632368042000) (lf 1117019159478976602) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1810621) (lf 8191020976244990836744) (lf 1810621) (lf 1810621))) (node (node (lf 1433759) (lf 109960223342664) (lf 1433759) (lf 1433759)) (node (lf 169328146415636) (lf 8412670155297269645356) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510321749) (lf 134702523580428) (lf 6510321749) (lf 6510321749)) (node (lf 3178785) (lf 74773770665992) (lf 3178785) (lf 3178785))) (node (node (lf 1261021641035644936) (lf 1144039659006836836) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14161584323) (lf 918844280247222336) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 134702523695130) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244363) (lf 7453178241490100633620) (lf 3244363) (lf 3244363))) (node (node (lf 11476967587) (lf 918817892907712536) (lf 11476967587) (lf 11476967587)) (node (lf 13490512009) (lf 1008916274808094792) (lf 13490512009) (lf 13490512009)) (node (lf 140753462198448) (lf 134703463465030) (lf 140753462198448) (lf 140753462198448)) (node (lf 3473789) (lf 8191264180520473935898) (lf 3473789) (lf 3473789)))) (node (node (node (lf 79791760533807327459983364) (lf 900822189115768890) (lf 7305793463174249873470) (lf 79791760533807327459983364)) (node (lf 8707709976289488486564) (lf 1144030862041055272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832804037) (lf 1117018059967381604) (lf 14832804037) (lf 14832804037)) (node (lf 1148555359906676926) (lf 693629116385280008) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11879456909) (lf 1117004865827602439) (lf 11879456909) (lf 11879456909)) (node (lf 16644513944) (lf 1026915280154820652) (lf 16644513944) (lf 16644513944)) (node (lf 69825364451359) (lf 1103472078591655956) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260715) (lf 666609717644263436) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897410068490) (lf 83568923836440) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681115943860034904068) (lf 1026937269984591936) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273269289) (lf 1103489671851704356) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440987) (lf 909828289731313684) (lf 3440987) (lf 3440987))) (node (node (lf 125905692565667) (lf 1116976278525394968) (lf 125905692565667) (lf 125905692565667)) (node (lf 112163810721930) (lf 954875278302806092) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056437) (lf 138001460822078) (lf 2056437) (lf 2056437)) (node (lf 774702708119928856) (lf 101166076461092) (lf 774702708119928856) (lf 774702708119928856)))))) (node (node (node (node (node (lf 90117) (lf 83572212367384) (lf 999889284209819684) (lf 90117)) (node (lf 1026915284114751620) (lf 9150593950447406153752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 112157300310092) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 1130525565414785092) (lf 2056403) (lf 2056403))) (node (node (lf 684626317392527492) (lf 102263910252602) (lf 107759119499332) (lf 684626317392527492)) (node (lf 1433647) (lf 136347495645224) (lf 1433647) (lf 1433647)) (node (lf 1728711) (lf 1103458883646619656) (lf 1728711) (lf 1728711)) (node (lf 17249018081) (lf 7010501413119470108680) (lf 17249018081) (lf 17249018081))) (node (node (lf 3422773267) (lf 1008922873824018516) (lf 3422773267) (lf 3422773267)) (node (lf 11585104751532957909034) (lf 9372062976718496792620) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321423) (lf 1130496974890811412) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 7453160222693544607756) (lf 3457325) (lf 3457325))) (node (node (lf 221205) (lf 1116976278524985368) (lf 221205) (lf 221205)) (node (lf 125908377182403) (lf 123151745499200) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282128667113555558440) (lf 134701180911652) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211615) (lf 7453367392674450538516) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597573) (lf 1035911486507892760) (lf 882796793409601574) (lf 1597573)) (node (lf 57727649128487) (lf 94564040146984) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062970472097415308) (lf 116555346821204) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 25233924200) (lf 16442523728) (lf 25233924200) (lf 25233924200))) (node (node (lf 5167751181) (lf 116557561364544) (lf 5167751181) (lf 5167751181)) (node (lf 12819226795) (lf 837764095804915756) (lf 12819226795) (lf 12819226795)) (node (lf 1843353) (lf 138001058430984) (lf 1843353) (lf 1843353)) (node (lf 3260681) (lf 8781397851398063046664) (lf 3260681) (lf 3260681))) (node (node (lf 696341) (lf 126450683035659) (lf 696341) (lf 696341)) (node (lf 12685099180) (lf 8265060181606887161914) (lf 12685099180) (lf 12685099180)) (node (lf 7181475939) (lf 1103472078725873686) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 765688907835981836) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 837753099614896152) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 1144040757645852736) (lf 1630279) (lf 1630279)) (node (lf 7315742797) (lf 1130525563401519142) (lf 7315742797) (lf 7315742797)) (node (lf 3342697) (lf 765694405394120726) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409392645) (lf 9328869416) (lf 8191237167718802685994) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 123151745286184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 9372062998708729348180) (lf 16040714439) (lf 16040714439)) (node (lf 2056413) (lf 630578719991365640) (lf 2056413) (lf 2056413))) (node (node (lf 1187979) (lf 139647037456448) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 900814490588217388) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 666609718919331852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 7305766411889671651336) (lf 3277079) (lf 3277079))) (node (node (lf 10268893331) (lf 1117015861950873696) (lf 10268893331) (lf 10268893331)) (node (lf 4362592305) (lf 8486511182484352008250) (lf 4362592305) (lf 4362592305)) (node (lf 130307497435301) (lf 137998776270870) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178821) (lf 6493929535256949604372) (lf 3178821) (lf 3178821))) (node (node (lf 794641) (lf 1143997876692058136) (lf 794641) (lf 794641)) (node (lf 40136939708425) (lf 954873079279550536) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291503) (lf 1130507971886301232) (lf 69826438291503) (lf 69826438291503)) (node (lf 3424633) (lf 828753601236353050) (lf 3424633) (lf 3424633)))) (node (node (node (lf 73735) (lf 900814492802809900) (lf 999906881764573252) (lf 73735)) (node (lf 11068532859376786292772) (lf 1008918473160097832) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 8486529217773582450784) (lf 14295916739) (lf 14295916739)) (node (lf 69826975096895) (lf 828744803935240200) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1140957193) (lf 1144024265844047944) (lf 1140957193) (lf 1140957193)) (node (lf 12819308695) (lf 1008900880974168108) (lf 12819308695) (lf 12819308695)) (node (lf 761933) (lf 1130514566540247052) (lf 761933) (lf 761933)) (node (lf 3211559) (lf 6051198665889813790732) (lf 3211559) (lf 3211559))) (node (node (lf 10268893321) (lf 1144040757645852683) (lf 10268893321) (lf 10268893321)) (node (lf 14161633475) (lf 1035937872303685696) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 1130514567479771162) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 6493992585651732906004) (lf 3244369) (lf 3244369))) (node (node (lf 15235080355) (lf 9371864807339775852568) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 9150611991234194735176) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007735) (lf 16845832272) (lf 1007735) (lf 1007735)) (node (lf 3408255) (lf 747687705076613156) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548871) (lf 918817896196046872) (lf 765703203097755686) (lf 548871)) (node (lf 10846892702916925472774) (lf 9150611964845915668504) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 59928820162629) (lf 8486511192379956658252) (lf 59928820162629) (lf 59928820162629)) (node (lf 1728691) (lf 134703462613062) (lf 1728691) (lf 1728691))) (node (node (lf 900803498022609030) (lf 1026922978950807610) (lf 1071964470836527172) (lf 900803498022609030)) (node (lf 7449485359) (lf 123152416636968) (lf 7449485359) (lf 7449485359)) (node (lf 1630359) (lf 1103464381204840456) (lf 1630359) (lf 1630359)) (node (lf 3195139) (lf 738665112659066888) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 1035944469373550603) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559987) (lf 1026922976333267002) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202833862815) (lf 1103489670777962516) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211569) (lf 6125012663782550487052) (lf 3211569) (lf 3211569))) (node (node (lf 6241345549) (lf 7379472332187444281368) (lf 6241345549) (lf 6241345549)) (node (lf 125908377215173) (lf 136347495645248) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030211084331) (lf 134701181108260) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342687) (lf 891794095449096212) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1204363) (lf 1116976278524854283) (lf 909818391173873702) (lf 1204363)) (node (lf 57727112224777) (lf 1144008871808172072) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 8486511196778003169364) (lf 6376005711) (lf 6376005711)) (node (lf 1040507) (lf 138003608305758) (lf 1040507) (lf 1040507))) (node (node (lf 112711552835717) (lf 123154631229504) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 954857684640202796) (lf 16040583343) (lf 16040583343)) (node (lf 15101239497) (lf 1130511267736879112) (lf 15101239497) (lf 15101239497)) (node (lf 3195149) (lf 8191120055436793167880) (lf 3195149) (lf 3195149))) (node (node (lf 954846693886673028) (lf 136347495645195) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705583) (lf 8265096210403906191418) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789603) (lf 1103475377260806166) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 882806691430170636) (lf 3211583) (lf 3211583))) (node (node (lf 14966579355) (lf 837753100688637976) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106405347334) (lf 7822338331533634011208) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315497005) (lf 134702523826218) (lf 7315497005) (lf 7315497005)) (node (lf 3457387) (lf 8191210135125922136086) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630814725) (lf 126452897726504) (lf 93465468338218) (lf 4630814725)) (node (lf 102815948431523) (lf 136347495432232) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750412361) (lf 1117015860944044122) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105565) (lf 6272559592575707807752) (lf 2105565) (lf 2105565))) (node (node (lf 1695889) (lf 109960491647048) (lf 1695889) (lf 1695889)) (node (lf 1532083) (lf 8265060173910305767468) (lf 1532083) (lf 1532083)) (node (lf 104576584816600607743361050) (lf 1103466580496564236) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522841) (lf 882780300735184904) (lf 3522841) (lf 3522841))) (node (node (lf 1237139) (lf 1144037459110920203) (lf 1237139) (lf 1237139)) (node (lf 5033730115) (lf 1026922976736215098) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 137998776467478) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 675621314945531924) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 8265042148516679974936) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 1026930672914874440) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911055) (lf 1130525564072607792) (lf 16040911055) (lf 16040911055)) (node (lf 3539321) (lf 891813891624452122) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122439) (lf 1026915282369413164) (lf 108864000032838) (lf 1122439)) (node (lf 97318390292621) (lf 1144026463994478632) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1035951066711900256) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902398014) (lf 675614716265152520) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 139273) (lf 1008918473160097803) (lf 139273) (lf 139273)) (node (lf 12819161239) (lf 1116987273641672748) (lf 12819161239) (lf 12819161239)) (node (lf 123160135106764) (lf 1130525561656688652) (lf 123160135106764) (lf 123160135106764)) (node (lf 3326247) (lf 828743704692031500) (lf 3326247) (lf 3326247))) (node (node (lf 12416393365) (lf 1144050654123114616) (lf 12416393365) (lf 12416393365)) (node (lf 46734412161093) (lf 954875276826345536) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857387475110) (lf 1130534358689366042) (lf 130857387475110) (lf 130857387475110)) (node (lf 3391829) (lf 828753600833699860) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 8486457120597125791768) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 1117002666804592712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007715) (lf 16845832296) (lf 1007715) (lf 1007715)) (node (lf 83571943604235) (lf 765702103586127908) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 286739) (lf 83572212580376) (lf 882806693175001126) (lf 286739)) (node (lf 10847144907794593103878) (lf 1116976278525526040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939107644646129676) (lf 1026932872340865100) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007253) (lf 138001997692998) (lf 2007253) (lf 2007253))) (node (node (lf 352267) (lf 102263910383674) (lf 999907975907491910) (lf 352267)) (node (lf 4228243495) (lf 1117018059967332392) (lf 4228243495) (lf 4228243495)) (node (lf 14966907031) (lf 1103472077786349576) (lf 14966907031) (lf 14966907031)) (node (lf 3318163) (lf 828753600028393480) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 7822320309438543102010) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 134700107169812) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 7305604284502109274124) (lf 3375413) (lf 3375413))) (node (node (lf 253979) (lf 8264916047727113371672) (lf 253979) (lf 253979)) (node (lf 125907840311429) (lf 123152416636992) (lf 125907840311429) (lf 125907840311429)) (node (lf 58830516477995) (lf 1130500274633703462) (lf 58830516477995) (lf 58830516477995)) (node (lf 3514795) (lf 81370840432660) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 102263909990440) (lf 1071947978162110502) (lf 1597587)) (node (lf 10920940888539839889416) (lf 102260621656104) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731147) (lf 1026937270387376212) (lf 7449731147) (lf 7449731147)) (node (lf 2089211) (lf 5534653800828964536328) (lf 2089211) (lf 2089211))) (node (node (lf 918828891648401546) (lf 126450682822667) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737416605737) (lf 94565114052652) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711852185) (lf 134699301863432) (lf 16711852185) (lf 16711852185)) (node (lf 3211535) (lf 792708308187611144) (lf 3211535) (lf 3211535))) (node (node (lf 116558434312324) (lf 139647305891930) (lf 116558434312324) (lf 116558434312324)) (node (lf 11732696719070832476190) (lf 9371900854828492554298) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1876069) (lf 1103486372377247766) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 101164465848332) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552459926) (lf 918817891968090136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127007486189767) (lf 8486421118188385828936) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676941) (lf 1130512369530224682) (lf 15906676941) (lf 15906676941)) (node (lf 3309935) (lf 8191237156723686408214) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221568645) (lf 9329000488) (lf 891809490222497840) (lf 13221568645)) (node (lf 837764100167843978) (lf 109957203165224) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396576851988690042896) (lf 1117018059967332442) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007229) (lf 7305577260705321746440) (lf 2007229) (lf 2007229))) (node (node (lf 1302663) (lf 1026930672914726923) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 9150503889449974857772) (lf 12550824083) (lf 12550824083)) (node (lf 6241869909) (lf 1130494775330652172) (lf 6241869909) (lf 6241869909)) (node (lf 3391773) (lf 8781541966586139164680) (lf 3391773) (lf 3391773))) (node (node (lf 13745439023113) (lf 125353654567012) (lf 13745439023113) (lf 13745439023113)) (node (lf 6644392003) (lf 1116994970223198266) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616103) (lf 1130494776270176282) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 828747003763834900) (lf 3342663) (lf 3342663))) (node (node (lf 3422904355) (lf 9150485864056349065240) (lf 3422904355) (lf 3422904355)) (node (lf 12101532526851584983048) (lf 1144024264971337800) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1144045712428351662) (lf 138001461477438) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3391869) (lf 882790196339834906) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122313) (lf 94567328989228) (lf 12348883024) (lf 1122313)) (node (lf 97318390243469) (lf 1035944469373550632) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544200348022960848916) (lf 1144037459111002208) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153061709118554334) (lf 6125012661583527231496) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 663569) (lf 1035940073810214988) (lf 663569) (lf 663569)) (node (lf 104465954029718) (lf 1008900881645305900) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825498701903) (lf 1130534357749841932) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 7453151215494289850380) (lf 3162411) (lf 3162411))) (node (node (lf 6107160603) (lf 900803493189976088) (lf 6107160603) (lf 6107160603)) (node (lf 97926090784102505085681668) (lf 1117004865827602496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498665) (lf 1130500274499485732) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539285) (lf 765693307493105684) (lf 3539285) (lf 3539285))) (node (node (lf 3020201989) (lf 1008889885857890328) (lf 3020201989) (lf 3020201989)) (node (lf 927853687049044106) (lf 8265096220299510841420) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 1130514569895690302) (lf 811059) (lf 811059)) (node (lf 83571943735320) (lf 7453277329477995986980) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 1106053) (lf 1008889888743620632) (lf 999900283486847014) (lf 1106053)) (node (lf 26940786663461) (lf 94562295316520) (lf 26940786663461) (lf 26940786663461)) (node (lf 990904631520952460) (lf 9372062994310682837068) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2039929) (lf 1130525565817438282) (lf 2039929) (lf 2039929))) (node (node (lf 1400971) (lf 109960491499584) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 136347495776296) (lf 11879702695) (lf 11879702695)) (node (lf 2040021) (lf 1103475376321282056) (lf 2040021) (lf 2040021)) (node (lf 3383707) (lf 7453232278088559411208) (lf 3383707) (lf 3383707))) (node (node (lf 204821) (lf 123154631229530) (lf 204821) (lf 204821)) (node (lf 9224227824150619963546) (lf 900822187169611834) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101321437) (lf 134700107366420) (lf 15101321437) (lf 15101321437)) (node (lf 3506485) (lf 7010501415318493364236) (lf 3506485) (lf 3506485))) (node (node (lf 2080595991) (lf 837753097870065688) (lf 2080595991) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 125351439925312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288167125515646877738) (lf 1130511269750145062) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506533) (lf 8191048005539336503318) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 109960223064104) (lf 891813892698193962) (lf 872488965)) (node (lf 58827831877675) (lf 1116994970222805032) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 9150621005030519259220) (lf 13893198023) (lf 13893198023)) (node (lf 893021) (lf 828739306377019400) (lf 893021) (lf 893021))) (node (node (lf 385031) (lf 136347495432199) (lf 385031) (lf 385031)) (node (lf 11215908654132681310224) (lf 7822320301741961707564) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711753881) (lf 134699302060040) (lf 16711753881) (lf 16711753881)) (node (lf 3326223) (lf 101164197216264) (lf 3326223) (lf 3326223))) (node (node (lf 1252017190694215686) (lf 1035951066443415563) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 140200551866527) (lf 102261695660090) (lf 140200551866527) (lf 140200551866527)) (node (lf 13134568226422340206628) (lf 1130512368188047382) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3473729) (lf 909804097522712588) (lf 3473729) (lf 3473729))) (node (node (lf 204817) (lf 1026904284635594776) (lf 204817) (lf 204817)) (node (lf 8486430125394151096454) (lf 954873078205808712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324327) (lf 1130525563669954602) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424627) (lf 909809593470238742) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074183301) (lf 139647305891880) (lf 104465953521726) (lf 11074183301)) (node (lf 26941055131661) (lf 109958276907048) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1144040757645852762) (lf 1728595) (lf 1728595)) (node (lf 9445858999802391134396) (lf 666607518621007880) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1695903) (lf 109960491778120) (lf 1695903) (lf 1695903)) (node (lf 20669825044) (lf 8486457131592242069548) (lf 20669825044) (lf 20669825044)) (node (lf 6510321741) (lf 1130507969470382092) (lf 6510321741) (lf 6510321741)) (node (lf 3244321) (lf 999873891047030792) (lf 3244321) (lf 3244321))) (node (node (lf 84122774184073) (lf 126450951569419) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235326147) (lf 954873077803057216) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 138001058578458) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 693635711844433940) (lf 3457357) (lf 3457357))) (node (node (lf 12013838499) (lf 8265060162915189489688) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 9150593976835685220424) (lf 13490495625) (lf 13490495625)) (node (lf 15973843120) (lf 138001998348358) (lf 15973843120) (lf 15973843120)) (node (lf 3506557) (lf 6494001601647080685604) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79791760605864921497911300) (lf 900822189384204346) (lf 891820483728162884) (lf 79791760605864921497911300)) (node (lf 8707655931444491223180) (lf 123151745499176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832803989) (lf 1144039658134257764) (lf 14832803989) (lf 14832803989)) (node (lf 17249067257) (lf 6125057697579801018376) (lf 17249067257) (lf 17249067257))) (node (node (lf 11879456905) (lf 1117004865827602443) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 9150611975841031946284) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756454942) (lf 1130493676355878932) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326251) (lf 8781316788803793485836) (lf 3326251) (lf 3326251))) (node (node (lf 86871821664394) (lf 1008889885857480728) (lf 86871821664394) (lf 86871821664394)) (node (lf 112713432342723) (lf 1035944469373550656) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500738633) (lf 1103490771363348516) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 999900282278887444) (lf 3473755) (lf 3473755))) (node (node (lf 125905692565637) (lf 1143997876692271128) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263322349706) (lf 9150539935839179931724) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007267) (lf 1130534361105285182) (lf 2007267) (lf 2007267)) (node (lf 837753102903230488) (lf 1071957877390688292) (lf 837753102903230488) (lf 837753102903230488)))))) (node (node (node (node (node (lf 155653) (lf 900803497418096664) (lf 1071946878650482724) (lf 155653)) (node (lf 125355869642884) (lf 9371954879332323426328) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 1117004865827717196) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 134703328591940) (lf 2056371) (lf 2056371))) (node (node (lf 7379382255801213173892) (lf 1008908577555300359) (lf 1071964470836330564) (lf 7379382255801213173892)) (node (lf 3288719403) (lf 139646433181736) (lf 3288719403) (lf 3288719403)) (node (lf 1728663) (lf 1130480481410842632) (lf 1728663) (lf 1728663)) (node (lf 2105569) (lf 7305649318299359805448) (lf 2105569) (lf 2105569))) (node (node (lf 5570256915) (lf 1008922871206674443) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909018) (lf 900822184887844922) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114603743) (lf 134702523645972) (lf 17114603743) (lf 17114603743)) (node (lf 3506477) (lf 675616915288408076) (lf 3506477) (lf 3506477))) (node (node (lf 221197) (lf 1143997876691861528) (lf 221197) (lf 221197)) (node (lf 117111747322053) (lf 125351037190208) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196222757367775272) (lf 137999715794980) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3244383) (lf 882786896194338836) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1204359) (lf 83569997447179) (lf 7453376409769309945894) (lf 1204359)) (node (lf 57727112241161) (lf 1008900880973791272) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1117009263874228308) (lf 1695823) (lf 1695823)) (node (lf 17249018041) (lf 16845176912) (lf 17249018041) (lf 17249018041))) (node (node (lf 81000834017446539126980612) (lf 6040322059) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 9150422824656682041388) (lf 16040452267) (lf 16040452267)) (node (lf 2040009) (lf 1103486371437723656) (lf 2040009) (lf 2040009)) (node (lf 3293449) (lf 828755799051681800) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235091) (lf 126453166162010) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564735) (lf 9150503897146556252218) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1130493676490096662) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 8191120057635816423436) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 8264979098121896673304) (lf 6375858207) (lf 6375858207)) (node (lf 12027628456416746422278) (lf 136347495776320) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315742765) (lf 137999850209318) (lf 7315742765) (lf 7315742765)) (node (lf 3359083) (lf 8191120063133374562326) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483134469) (lf 123154362794024) (lf 882798992432857130) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 125351036977192) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1026943867054456922) (lf 16040845519) (lf 16040845519)) (node (lf 2056381) (lf 630578721601978376) (lf 2056381) (lf 2056381))) (node (node (lf 1187975) (lf 139646432968715) (lf 1187975) (lf 1187975)) (node (lf 483379) (lf 9150485875051465343020) (lf 483379) (lf 483379)) (node (lf 104576584825608357357961290) (lf 1130484879725854732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293463) (lf 855758702970912776) (lf 3293463) (lf 3293463))) (node (node (lf 10671562903) (lf 1117015860944044043) (lf 10671562903) (lf 10671562903)) (node (lf 175926223028272) (lf 1008908578226700346) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820260036) (lf 1103503964563554326) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195205) (lf 828744804740546580) (lf 3195205) (lf 3195205))) (node (node (lf 794689) (lf 7527172385566955733016) (lf 794689) (lf 794689)) (node (lf 57729796874311) (lf 9150539933640156676168) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503516619794991923246) (lf 1130512369932877872) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3449251) (lf 7453232287984164061210) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 918828891312324652) (lf 107764488405060) (lf 188423)) (node (lf 11068532857727317475340) (lf 1026932871938015272) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 1026943867457142880) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 7231799291609604079624) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 139277) (lf 954875276826345483) (lf 139277) (lf 139277)) (node (lf 12416508055) (lf 1026915279752085548) (lf 12416508055) (lf 12416508055)) (node (lf 15101305045) (lf 134699570298892) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 6124985642184786214924) (lf 3227943) (lf 3227943))) (node (node (lf 12416393367) (lf 1144040758518464614) (lf 12416393367) (lf 12416393367)) (node (lf 15235375299) (lf 109958276907072) (lf 15235375299) (lf 15235375299)) (node (lf 130857387704518) (lf 137999044706330) (lf 130857387704518) (lf 130857387704518)) (node (lf 3293521) (lf 8191093040436098662420) (lf 3293521) (lf 3293521))) (node (node (lf 12013887651) (lf 954846689926742040) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 9371972920119112007752) (lf 58829979639883) (lf 58829979639883)) (node (lf 974947) (lf 134705074077790) (lf 974947) (lf 974947)) (node (lf 3441023) (lf 8781397866791225835556) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155659) (lf 954846692946640920) (lf 828759099599880230) (lf 155659)) (node (lf 88859811084653856798556166) (lf 9371972893730832941080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 1008918473831350348) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126034062429536434) (lf 138001997496390) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1138699) (lf 1035930175722176523) (lf 909835983359918150) (lf 1138699)) (node (lf 3154468903) (lf 1117015860944044072) (lf 3154468903) (lf 3154468903)) (node (lf 14967005383) (lf 1130485978969063432) (lf 14967005383) (lf 14967005383)) (node (lf 3227907) (lf 8781388844198808289288) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 116555346771979) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559979) (lf 102261695447098) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114587343) (lf 1130512368053829652) (lf 17114587343) (lf 17114587343)) (node (lf 3244337) (lf 6272586616372495335436) (lf 3244337) (lf 3244337))) (node (node (lf 172045) (lf 7527046284777389129752) (lf 172045) (lf 172045)) (node (lf 125907571875973) (lf 139646433181760) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930565173323) (lf 137999715991588) (lf 59930565173323) (lf 59930565173323)) (node (lf 3375457) (lf 891794097059708948) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335435) (lf 1116976279800709144) (lf 8781559997477323096102) (lf 1335435)) (node (lf 57727649128457) (lf 102258876825640) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 1008922871877861460) (lf 7449747535) (lf 7449747535)) (node (lf 1007723) (lf 1130534363252768862) (lf 1007723) (lf 1007723))) (node (node (lf 774698310208405636) (lf 125351036977163) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 94564040310828) (lf 1450033) (lf 1450033)) (node (lf 16711950549) (lf 1103490769484300296) (lf 16711950549) (lf 16711950549)) (node (lf 3244301) (lf 765686710423339016) (lf 3244301) (lf 3244301))) (node (node (lf 116558434312338) (lf 136348770959450) (lf 116558434312338) (lf 116558434312338)) (node (lf 11732417495893935505438) (lf 8412670162993851039802) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007363) (lf 1130496975025029142) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 891813890684928012) (lf 3244351) (lf 3244351))) (node (node (lf 12819095703) (lf 9150422813661565763608) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 918844281186779208) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941733) (lf 138001058709546) (lf 1941733) (lf 1941733)) (node (lf 3506539) (lf 7305793441184017317910) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9463472261) (lf 126453166161960) (lf 101166881767472) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 139646432968744) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750395977) (lf 1144037459110920282) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105533) (lf 828743704423596040) (lf 2105533) (lf 2105533))) (node (node (lf 1302667) (lf 1008916276754251848) (lf 1302667) (lf 1302667)) (node (lf 1466531) (lf 8412634126500250615852) (lf 1466531) (lf 1466531)) (node (lf 104576584825607806998102042) (lf 1130488178260787212) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195163) (lf 891787498379329544) (lf 3195163) (lf 3195163))) (node (node (lf 1302679) (lf 1035953265466703883) (lf 1302679) (lf 1302679)) (node (lf 5033746499) (lf 9150611983537613340730) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820014244) (lf 1130534358420930582) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227975) (lf 6051225691885624573972) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 8412616101106624823320) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1035937872303833160) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 138000521297968) (lf 16040911023) (lf 16040911023)) (node (lf 3187075) (lf 101165405372442) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 1035922479140667403) (lf 1071965575314260038) (lf 1237127)) (node (lf 103915460059301) (lf 116554273030184) (lf 103915460059301) (lf 103915460059301)) (node (lf 46734814781461) (lf 9150621011627589025888) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544365527102) (lf 8191029983444245594120) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288473609) (lf 1008918476045942860) (lf 3288473609) (lf 3288473609)) (node (lf 104465954128038) (lf 1144008871808548908) (lf 104465954128038) (lf 104465954128038)) (node (lf 1826911) (lf 134699570495500) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 7010429357724455305228) (lf 3408169) (lf 3408169))) (node (node (lf 12416393353) (lf 774702701744554008) (lf 12416393353) (lf 12416393353)) (node (lf 55530505183301) (lf 1008918473160097856) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071983720075411622) (lf 1103473179177041956) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424597) (lf 8191102047635353419796) (lf 3424597) (lf 3424597))) (node (node (lf 3020234789) (lf 954846691000483864) (lf 3020234789) (lf 3020234789)) (node (lf 99740291233317385855918090) (lf 1144024264971468872) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007699) (lf 134706147819630) (lf 1007699) (lf 1007699)) (node (lf 102263909990407) (lf 828759099465662500) (lf 102263909990407) (lf 102263909990407))))) (node (node (node (node (lf 548883) (lf 1008889885857349639) (lf 891813892429758502) (lf 548883)) (node (lf 15503515811) (lf 1143997876692402200) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 9150611993433217990732) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 1130534361642156102) (lf 8523817079) (lf 8523817079))) (node (node (lf 614411) (lf 1116994971498381370) (lf 1071967769371410506) (lf 614411)) (node (lf 7449468967) (lf 1144039658134208552) (lf 7449468967) (lf 7449468967)) (node (lf 122059885166742) (lf 1130493675550572552) (lf 122059885166742) (lf 122059885166742)) (node (lf 3350935) (lf 7010510420318724866056) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 1144030862041055243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 900822186095870010) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338129) (lf 137998642053140) (lf 6510338129) (lf 6510338129)) (node (lf 3391797) (lf 7453178237092054122508) (lf 3391797) (lf 3391797))) (node (node (lf 253975) (lf 8412490000317058220056) (lf 253975) (lf 253975)) (node (lf 125908377182341) (lf 1117015860944044096) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288176133265261609034) (lf 134702523793446) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391845) (lf 1071938082557460500) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 9060220968) (lf 7305703380186586021930) (lf 1597603)) (node (lf 10920940892388331913224) (lf 1008908577555300392) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6375989319) (lf 9150611997831264501844) (lf 6375989319) (lf 6375989319)) (node (lf 2056379) (lf 5682227753418909384712) (lf 2056379) (lf 2056379))) (node (node (lf 385041) (lf 126453166161984) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 1116987273641459756) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711950537) (lf 137997836746760) (lf 16711950537) (lf 16711950537)) (node (lf 3244303) (lf 882806691161735176) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 1026943869403299936) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 1008908577555562554) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 1130507970141470742) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 882782498147827724) (lf 3375425) (lf 3375425))) (node (node (lf 253977) (lf 954846689523925016) (lf 253977) (lf 253977)) (node (lf 15503794375) (lf 918844282260521032) (lf 15503794375) (lf 15503794375)) (node (lf 15906676909) (lf 1130514568553513002) (lf 15906676909) (lf 15906676909)) (node (lf 3342703) (lf 882787997316579350) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000375941) (lf 136348770959400) (lf 96764003221552) (lf 10000375941)) (node (lf 837765199679471754) (lf 1008916274136809512) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396644407632502292496) (lf 1144039658134208602) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1941725) (lf 7453151213295266594824) (lf 1941725) (lf 1941725))) (node (node (lf 1433735) (lf 1035937874518523976) (lf 1433735) (lf 1433735)) (node (lf 20669939748) (lf 954857685043019820) (lf 20669939748) (lf 20669939748)) (node (lf 6241869901) (lf 1130496974353940492) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 909801896888844296) (lf 3490077) (lf 3490077))) (node (node (lf 1677910025) (lf 1117018061242564708) (lf 1677910025) (lf 1677910025)) (node (lf 13356277955) (lf 1144016568390074426) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 1130496975293464602) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 7010456383720266088468) (lf 3457353) (lf 3457353))) (node (node (lf 6644129827) (lf 9371846792941266337816) (lf 6644129827) (lf 6644129827)) (node (lf 13490512069) (lf 8412724213885960978504) (lf 13490512069) (lf 13490512069)) (node (lf 17248936113) (lf 134703329247300) (lf 17248936113) (lf 17248936113)) (node (lf 3416479) (lf 891797393983979546) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926082057) (lf 1116987274916986924) (lf 122058139566174) (lf 40134926082057)) (node (lf 103915728511117) (lf 116555346772008) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531274456545656852) (lf 9372063005305799114848) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1153061709118554302) (lf 6272586614173472079880) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 5436219409) (lf 112157300195339) (lf 5436219409) (lf 5436219409)) (node (lf 104465551376534) (lf 9150593961442522431532) (lf 104465551376534) (lf 104465551376534)) (node (lf 69825498701855) (lf 1130485979774369812) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 666609716033650700) (lf 3195179) (lf 3195179))) (node (node (lf 6107127827) (lf 918817891967893528) (lf 6107127827) (lf 6107127827)) (node (lf 97926681079912863791333380) (lf 116554273030208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 134702523777060) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 855785094202769428) (lf 3359067) (lf 3359067))) (node (node (lf 6778363941) (lf 1026904284635807768) (lf 6778363941) (lf 6778363941)) (node (lf 927853687049044106) (lf 8412670172889455689804) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 138001460625470) (lf 679987) (lf 679987)) (node (lf 83572212170776) (lf 792723701350400036) (lf 83572212170776) (lf 83572212170776))))) (node (node (node (node (lf 1138821) (lf 1026904286984699928) (lf 101166210678822) (lf 1138821)) (node (lf 22542605918217) (lf 900814488306286632) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062962225558880396) (lf 1008922871206723668) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 206716307161192) (lf 138002266128458) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1663115) (lf 112159514787904) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 139646433312808) (lf 12819243183) (lf 12819243183)) (node (lf 1745049) (lf 1130496974085505032) (lf 1745049) (lf 1745049)) (node (lf 3178761) (lf 747672310303211528) (lf 3178761) (lf 3178761))) (node (node (lf 5704458261) (lf 125351037190155) (lf 5704458261) (lf 5704458261)) (node (lf 9224218816401005428890) (lf 9150485882748046737466) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140752589668572) (lf 1130534358286712852) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522869) (lf 738667311682322444) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 7379535382582227583000) (lf 4228112411) (lf 4228112411)) (node (lf 8412670170696942895236) (lf 1117018059967332416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176132714901618730) (lf 1130512369261789222) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539301) (lf 6493992586751244533782) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 109960491499560) (lf 101166479114282) (lf 1409359877)) (node (lf 58827831894059) (lf 109955995140136) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 9371981933915436531796) (lf 14966972619) (lf 14966972619)) (node (lf 208915397443676) (lf 7010393326728413020168) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 385055) (lf 136348502523968) (lf 385055) (lf 385055)) (node (lf 11879702701) (lf 900814489514475564) (lf 11879702701) (lf 11879702701)) (node (lf 1117015867118911640) (lf 137997836943368) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3162391) (lf 999900281473581064) (lf 3162391) (lf 3162391))) (node (node (lf 1252017190627065862) (lf 123152416636939) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 17114325167) (lf 1116994970223067194) (lf 17114325167) (lf 17114325167)) (node (lf 13134550210374361710628) (lf 1103492969447112726) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3506497) (lf 76972793921548) (lf 3506497) (lf 3506497))) (node (node (lf 532505) (lf 1035911484024553496) (lf 532505) (lf 532505)) (node (lf 1646665) (lf 8265096218100487585864) (lf 1646665) (lf 1646665)) (node (lf 61030076833871) (lf 134701583761450) (lf 61030076833871) (lf 61030076833871)) (node (lf 3252619) (lf 82470352060438) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 837764098019508268) (lf 891820490707484740) (lf 13221666949)) (node (lf 24741897609229) (lf 1117002666804314152) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 136347495776346) (lf 6107603027) (lf 6107603027)) (node (lf 2089087) (lf 5682272789415183171592) (lf 2089087) (lf 2089087))) (node (node (lf 1695919) (lf 1117002667811340360) (lf 1695919) (lf 1695919)) (node (lf 12416606375) (lf 954857686116761644) (lf 12416606375) (lf 12416606375)) (node (lf 794717) (lf 1103489670241091596) (lf 794717) (lf 794717)) (node (lf 3178789) (lf 1071931485487693832) (lf 3178789) (lf 3178789))) (node (node (lf 101715094462613) (lf 126453166194790) (lf 101715094462613) (lf 101715094462613)) (node (lf 13624729795) (lf 109957203165248) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 1130507970409906202) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490125) (lf 693635713455046676) (lf 3490125) (lf 3490125))) (node (node (lf 15235063971) (lf 8412634115505134338072) (lf 15235063971) (lf 15235063971)) (node (lf 110514207752328) (lf 9371954905720602493000) (lf 110514207752328) (lf 110514207752328)) (node (lf 140753462198448) (lf 134703731900490) (lf 140753462198448) (lf 140753462198448)) (node (lf 3539325) (lf 828753601907441700) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760605869319544422404) (lf 918836587893719098) (lf 8191246189211708604484) (lf 79791760605869319544422404)) (node (lf 8707709976289488486540) (lf 125351037190184) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295802005) (lf 9372063007504822370404) (lf 14295802005) (lf 14295802005)) (node (lf 2105599) (lf 6272631650169745866760) (lf 2105599) (lf 2105599))) (node (node (lf 1204243) (lf 1117004867103031372) (lf 1204243) (lf 1204243)) (node (lf 34638576115755) (lf 9371972904725949218860) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658228184424664121374) (lf 1103473178103300116) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375405) (lf 5682272791614206427148) (lf 3375405) (lf 3375405))) (node (node (lf 102265185853578) (lf 1026904284635398168) (lf 102265185853578) (lf 102265185853578)) (node (lf 125907571876035) (lf 116555346772032) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500738601) (lf 1130512369127571492) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490139) (lf 101165002719252) (lf 3490139) (lf 3490139))) (node (node (lf 94569074278532) (lf 8412724187497681911832) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 9371900864724097204300) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 1130512371275055172) (lf 2007251) (lf 2007251)) (node (lf 83567178874887) (lf 891802891542118436) (lf 83567178874887) (lf 83567178874887)))))) (node (node (node (node (node (lf 286725) (lf 900803497686532120) (lf 828755801064947750) (lf 286725)) (node (lf 1368103) (lf 8486529178191163850776) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 1144026463994593356) (lf 59928551710733) (lf 59928551710733)) (node (lf 1859795) (lf 1130534361507938372) (lf 1859795) (lf 1859795))) (node (node (lf 900799099506311300) (lf 1008908580441292858) (lf 999906876395864132) (lf 900799099506311300)) (node (lf 3288719399) (lf 1026943867054456872) (lf 3288719399) (lf 3288719399)) (node (lf 1827015) (lf 1103463281693196296) (lf 1827015) (lf 1827015)) (node (lf 3162371) (lf 738665111048454152) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 1008922874092453972) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 954865381221597242) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101321375) (lf 138001058529300) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 675616916899020812) (lf 3522861) (lf 3522861))) (node (node (lf 761883) (lf 6862963498122637312024) (lf 761883) (lf 761883)) (node (lf 125907840344261) (lf 126450683035712) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282196222757233557544) (lf 1103503965503078436) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3277151) (lf 8191237155624174780436) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335431) (lf 83572212711448) (lf 891803991053746214) (lf 1335431)) (node (lf 26940786647049) (lf 94565113888808) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 1144030862041104468) (lf 5436465227) (lf 5436465227)) (node (lf 140754200461496) (lf 138004682096720) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 95117487743109) (lf 123154362794048) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226791) (lf 900814488306450476) (lf 12819226791) (lf 12819226791)) (node (lf 1646745) (lf 1130507969201946632) (lf 1646745) (lf 1646745)) (node (lf 3326217) (lf 7305676339897124077576) (lf 3326217) (lf 3326217))) (node (node (lf 117108257235077) (lf 7114276875) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956091) (lf 9371864826031473524794) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 1103473178237517846) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 765688909446594572) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 8412553050711841521688) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 139646433312832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 1130534359494672422) (lf 7315693645) (lf 7315693645)) (node (lf 3391851) (lf 882806692101259286) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630618117) (lf 123154631229480) (lf 891806190077001770) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 126450682822696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978770998051014) (lf 1035951066443415642) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105589) (lf 5682263782215928414216) (lf 2105589) (lf 2105589))) (node (node (lf 1302673) (lf 918844284475113544) (lf 1302673) (lf 1302673)) (node (lf 417827) (lf 7822338316140471222316) (lf 417827) (lf 417827)) (node (lf 104576584825608357357961242) (lf 1103464381473275916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326231) (lf 7305793433487435923464) (lf 3326231) (lf 3326231))) (node (node (lf 10671562903) (lf 1117015862219309152) (lf 10671562903) (lf 10671562903)) (node (lf 1597507) (lf 9150593969139103825978) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 1130525562327777302) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227973) (lf 7305586274501646270484) (lf 3227973) (lf 3227973))) (node (node (lf 6510092313) (lf 7822320290746845429784) (lf 6510092313) (lf 6510092313)) (node (lf 44535120453641) (lf 9371900862525073948744) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538181550126) (lf 1130514568956166192) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3473785) (lf 7010528444612839030810) (lf 3473785) (lf 3473785)))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 1071964475802632260) (lf 319495)) (node (lf 11068532859376786243596) (lf 1035940071326973992) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728707) (lf 9150612004428334268512) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529118) (lf 7305586267904576503816) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3288473613) (lf 112156226453515) (lf 3288473613) (lf 3288473613)) (node (lf 12819259559) (lf 1035922479141044268) (lf 12819259559) (lf 12819259559)) (node (lf 15101305037) (lf 137998105182220) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 6272559594774731063308) (lf 3260711) (lf 3260711))) (node (node (lf 101715094446217) (lf 136348770959466) (lf 101715094446217) (lf 101715094446217)) (node (lf 8338874188302428700867) (lf 1117002666804314176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130857387704486) (lf 1130525562596212762) (lf 130857387704486) (lf 130857387704486)) (node (lf 3342673) (lf 738671709728833556) (lf 3342673) (lf 3342673))) (node (node (lf 15235113123) (lf 8265096191712208519192) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 9150620998433449492552) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 138003608961118) (lf 974931) (lf 974931)) (node (lf 3506559) (lf 6494019616045590200356) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286731) (lf 954846693215076376) (lf 792724800862027814) (lf 286731)) (node (lf 10847144904496058220550) (lf 1035911484293300248) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947140) (lf 9150593979034708475980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2040053) (lf 1130525565549002822) (lf 2040053) (lf 2040053))) (node (node (lf 106507) (lf 1035930178205564986) (lf 8781560015069509140550) (lf 106507)) (node (lf 4228243499) (lf 1144037459110920232) (lf 4228243499) (lf 4228243499)) (node (lf 14967005335) (lf 1103466580228128776) (lf 14967005335) (lf 14967005335)) (node (lf 3252619) (lf 6272640657369000624136) (lf 3252619) (lf 3252619))) (node (node (lf 10403111059) (lf 116557561544788) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276715) (lf 1116994970222854202) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587295) (lf 1103492969312894996) (lf 17114587295) (lf 17114587295)) (node (lf 3309873) (lf 828747003226963980) (lf 3309873) (lf 3309873))) (node (node (lf 1279072873453092876) (lf 7822194189957278826520) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125908377247941) (lf 1026943867054456896) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930564976683) (lf 1130534359360454692) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408225) (lf 909808493958610964) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 1143997877296545816) (lf 91266445082662) (lf 1597579)) (node (lf 10920688686960707141640) (lf 900822184887795752) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5302214727) (lf 9150593983432754987092) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 138004682096744) (lf 1007707) (lf 1007707))) (node (node (lf 918813498284261508) (lf 125353654517824) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416622125) (lf 1008900880973955116) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101239449) (lf 1130512367248523272) (lf 15101239449) (lf 15101239449)) (node (lf 3326221) (lf 828759097586614280) (lf 3326221) (lf 3326221))) (node (node (lf 954846693886673028) (lf 139647037456474) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 96114251527134608856825886) (lf 954865382698156090) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007331) (lf 134702523662358) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 909828289194442764) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 9371783742546483036184) (lf 14966579351) (lf 14966579351)) (node (lf 113812943986883) (lf 8265060189303468556360) (lf 113812943986883) (lf 113812943986883)) (node (lf 1941709) (lf 1130507971483648042) (lf 1941709) (lf 1941709)) (node (lf 3539307) (lf 7453367393773962166294) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000343173) (lf 7113867271) (lf 7305766433879904206896) (lf 10000343173)) (node (lf 783720904639398026) (lf 918844280247222312) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750363153) (lf 1035953265466703962) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007277) (lf 7010429355525432049672) (lf 2007277) (lf 2007277))) (node (node (lf 1433739) (lf 1026930672914726919) (lf 1433739) (lf 1433739)) (node (lf 1466515) (lf 8486421102795223040044) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 1103472078054785036) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 8191246156226359771144) (lf 3244315) (lf 3244315))) (node (node (lf 1253401) (lf 1035953267949748324) (lf 1253401) (lf 1253401)) (node (lf 5570617411) (lf 9371972912422530613306) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 1103472078994309146) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 6125012668180596998164) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 8486403077401597247512) (lf 2885984291) (lf 2885984291)) (node (lf 57729259970569) (lf 109958277054536) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718415) (lf 1130534360165761072) (lf 17114718415) (lf 17114718415)) (node (lf 3219847) (lf 7453340374375221149722) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1368199) (lf 1035922481624170540) (lf 111063023091786) (lf 1368199)) (node (lf 95119232770189) (lf 1008922871206674472) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531274456545771588) (lf 9371981940512506298464) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 141304358887647) (lf 675614717875765256) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 5435957257) (lf 1026932871938015243) (lf 5435957257) (lf 5435957257)) (node (lf 104465954128022) (lf 8412724198492798189612) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332690034767) (lf 137998105378828) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457321) (lf 7231790286609372577804) (lf 3457321) (lf 3457321))) (node (node (lf 828746454143238280) (lf 837753097467265048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042054213) (lf 1026932871938015296) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 1130494776941264932) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473749) (lf 747678908983590932) (lf 3473749) (lf 3473749))) (node (node (lf 55528357437477) (lf 9150539907251877609496) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 9372062992111659581512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007667) (lf 1130511271360757822) (lf 1007667) (lf 1007667)) (node (lf 123154362793995) (lf 7010555471708161441828) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548899) (lf 1008889888475185176) (lf 909828290939273254) (lf 548899)) (node (lf 15503581351) (lf 9372062965723380514840) (lf 15503581351) (lf 15503581351)) (node (lf 121509793800333) (lf 1117004865827848268) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147495) (lf 134703731048522) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155211) (lf 1144016569262653498) (lf 122052770775120) (lf 1155211)) (node (lf 7449600047) (lf 1117019159478976552) (lf 7449600047) (lf 7449600047)) (node (lf 1843413) (lf 1103473177297993736) (lf 1843413) (lf 1843413)) (node (lf 3449251) (lf 7231871349203642138632) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 123154362794074) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 8265042167208377647162) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321745) (lf 1103503964429336596) (lf 6510321745) (lf 6510321745)) (node (lf 3424565) (lf 693631313797922828) (lf 3424565) (lf 3424565))) (node (node (lf 516127) (lf 774702705905336344) (lf 516127) (lf 516127)) (node (lf 8412670172896167502018) (lf 1144037459110920256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 109412288176133265261609002) (lf 138001058676774) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424613) (lf 7010456384819777716246) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 4295294987) (lf 7453277332776530870314) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1026922976333217832) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 9371972926716181774420) (lf 7449731143) (lf 7449731143)) (node (lf 1007725) (lf 6124949611188743929864) (lf 1007725) (lf 1007725))) (node (node (lf 647185) (lf 7114063883) (lf 647185) (lf 647185)) (node (lf 11215841098488869093392) (lf 1144008871808335916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101141145) (lf 1103503963624030216) (lf 15101141145) (lf 15101141145)) (node (lf 3260687) (lf 891813890416492552) (lf 3260687) (lf 3260687))) (node (node (lf 10256524826167014998022) (lf 1026943867054456843) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819325087) (lf 1026922976333479994) (lf 12819325087) (lf 12819325087)) (node (lf 59930162274341) (lf 1103489670912180246) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408193) (lf 891789697402585100) (lf 3408193) (lf 3408193))) (node (node (lf 532511) (lf 83568924033048) (lf 532511) (lf 532511)) (node (lf 15503777987) (lf 9150503904843137646664) (lf 15503777987) (lf 15503777987)) (node (lf 15906480301) (lf 138000118448170) (lf 15906480301) (lf 15906480301)) (node (lf 3482023) (lf 891795194960723990) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 139646432772103) (lf 882809992917844030) (lf 11074117765)) (node (lf 1417261) (lf 1026930672914726952) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 126450951569498) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941693) (lf 666607517010395144) (lf 1941693) (lf 1941693))) (node (node (lf 1695879) (lf 1035937874786959432) (lf 1695879) (lf 1695879)) (node (lf 20669939732) (lf 8265096202707324796972) (lf 20669939732) (lf 20669939732)) (node (lf 761947) (lf 1130500272888872972) (lf 761947) (lf 761947)) (node (lf 3522845) (lf 909801898499457032) (lf 3522845) (lf 3522845))) (node (node (lf 1677893641) (lf 1144039658134208523) (lf 1677893641) (lf 1677893641)) (node (lf 13624713411) (lf 9372062984415078187066) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 1130500273828397082) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 7305604288900155785236) (lf 3195211) (lf 3195211))) (node (node (lf 11208532131) (lf 7822338305145354944536) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 8486511190180933402696) (lf 110514274869385) (lf 110514274869385)) (node (lf 17181819116) (lf 138001864130628) (lf 17181819116) (lf 17181819116)) (node (lf 3441021) (lf 891797395594592282) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79790579942186610048679940) (lf 102263910039610) (lf 130854232637544) (lf 79790579942186610048679940)) (node (lf 6936768500368374268044) (lf 1117009263874179112) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916741) (lf 9150621013826612281444) (lf 14295916741) (lf 14295916741)) (node (lf 1153061709118423230) (lf 7305604282303086018568) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 9731940489) (lf 112159515033676) (lf 9731940489) (lf 9731940489)) (node (lf 16711622809) (lf 9371954890327439704108) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451407) (lf 1130488178797658132) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 8191020978444014092300) (lf 3244331) (lf 3244331))) (node (node (lf 6107389979) (lf 954846689523728408) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115943859833552900) (lf 1008922871206674496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500754985) (lf 1130507971080994852) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391835) (lf 891813891221798932) (lf 3391835) (lf 3391835))) (node (node (lf 88255274378863047984037892) (lf 83569997987864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113263389532298) (lf 8486457149184428113996) (lf 113263389532298) (lf 113263389532298)) (node (lf 13651140118577370775602) (lf 1130525565012131902) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 774702701744422923) (lf 909828290805055524) (lf 774702701744422923) (lf 774702701744422923))))) (node (node (node (node (lf 1204357) (lf 1026904284635267083) (lf 1071957877524906022) (lf 1204357)) (node (lf 57727112241189) (lf 918828887084204072) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097464460) (lf 1026937269984641108) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 206716307161192) (lf 1130534361910591562) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1155085) (lf 116553870213127) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 7822257251347178405932) (lf 16040468655) (lf 16040468655)) (node (lf 1843401) (lf 1130500272620437512) (lf 1843401) (lf 1843401)) (node (lf 3211529) (lf 8191102041038283653128) (lf 3211529) (lf 3211529))) (node (node (lf 5704458261) (lf 125353654517850) (lf 5704458261) (lf 5704458261)) (node (lf 9224227823600260169882) (lf 7822338323837052616762) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859683) (lf 1103466581167652886) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 828753600296828940) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 7527109335172172431384) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 1144039658134208576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 1130514568285077542) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 828753600967917590) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483101701) (lf 112159514787880) (lf 7453340383171314171946) (lf 2483101701)) (node (lf 58827831861283) (lf 116553870213160) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 1117009263874359380) (lf 16040714443) (lf 16040714443)) (node (lf 2105595) (lf 7231754255613330292744) (lf 2105595) (lf 2105595))) (node (node (lf 647215) (lf 136347495432203) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 8265042159511796252716) (lf 11879686289) (lf 11879686289)) (node (lf 51133398212635) (lf 1130534357481406472) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211543) (lf 101164197412872) (lf 3211543) (lf 3211543))) (node (node (lf 87421443301523) (lf 123154631311456) (lf 87421443301523) (lf 87421443301523)) (node (lf 17114325151) (lf 1144016568389943354) (lf 17114325151) (lf 17114325151)) (node (lf 13134568224772871192612) (lf 1130514567211335702) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522881) (lf 1071933684510949388) (lf 3522881) (lf 3522881))) (node (node (lf 794649) (lf 83569997774872) (lf 794649) (lf 794649)) (node (lf 44535120453701) (lf 8412670170690432434248) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324303) (lf 138000118644778) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375481) (lf 999881587628425238) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 94562295316491) (lf 909834889216999492) (lf 13221798021)) (node (lf 26941055082509) (lf 1144024264971190312) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 139646433312858) (lf 6107586627) (lf 6107586627)) (node (lf 69826975227999) (lf 6124994647185017716744) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7600842271574581133446) (lf 1117002668079775816) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606359) (lf 9150539918246993887276) (lf 12416606359) (lf 12416606359)) (node (lf 6241820749) (lf 1130512367516958732) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 5534689831825006821388) (lf 3195173) (lf 3195173))) (node (node (lf 10268893333) (lf 1117019159478976523) (lf 10268893333) (lf 10268893333)) (node (lf 14161600707) (lf 1008916274136809536) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 1130511268944838682) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178833) (lf 8781343814799604269076) (lf 3178833) (lf 3178833))) (node (node (lf 11476983971) (lf 8486421091800106762264) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8486529204579442917448) (lf 1663051) (lf 1663051)) (node (lf 17181819056) (lf 138002266783818) (lf 17181819056) (lf 17181819056)) (node (lf 3359103) (lf 747687703466000420) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760605869320014209030) (lf 954865384912748602) (lf 891820485338775620) (lf 79791760605869320014209030)) (node (lf 8707709974640019669132) (lf 126450683035688) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002017000365523092) (lf 1117019159479009382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067233) (lf 6493992579054663139336) (lf 17249067233) (lf 17249067233))) (node (node (lf 1543675923) (lf 1144026464867303500) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 1116987273641803820) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932668928030) (lf 1130494775867523092) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391789) (lf 6124994649384040972300) (lf 3391789) (lf 3391789))) (node (node (lf 102264984453258) (lf 1035911484024356888) (lf 102264984453258) (lf 102264984453258)) (node (lf 117111747289283) (lf 1117009263874179136) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139051561) (lf 1103492970386636836) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539291) (lf 1071957876316946452) (lf 3539291) (lf 3539291))) (node (node (lf 125355869642914) (lf 8486511163792654336024) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921925) (lf 1008918473160212556) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 134703328395332) (lf 2007219) (lf 2007219)) (node (lf 83571943931928) (lf 891802893152731172) (lf 83571943931928) (lf 83571943931928)))))))
set_option maxRecDepth 524288 in
private def p36942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19b65408633153a06a40d88d6709e2128c54544cd858a0b5a157c2af055a292431a8a390c52445c90b42af9aba081469a8195150218cc54e88510c52370c52480f1099a0abc90c8d0901fe48a439387410fd219b42dc91de899b370c0788d5d040a34d40ca8a810c662a744288629109e36bc14292191a1203fc9148727099a1d043f4866ca45318d451c8629242d19b633684f789ee46a2427cd5d040a18d451c88530c0a18a411b8307099a37ec152919d05e9133639387410fd21dfc5408633153a18a44278439086619ac2f384cc909f0a2c428884f229d489e1fd8df2a44b09546d74aa38c6618d45518b01064e2aca911c60505e9445e1a291170e3d488616282d4a43f37cc2198dfaa43b026431a825304a200c406c9130a43715bc85a4205834e081290cc0990c6a04240bf5217858a0c123efc7e10fbe448290acd550b22358a861d0c31921484e14282871b2148462228510a3d710d421891eaa41f158c24a520d821245aa905c1d703f9452e06380cd229548269048cc503063332904c18d030a33da903c2ad240b18fc901c6410bc1480631a8340a3d30b148f451ff832a064c69051fd826e040407f8cf68de71f3437951fb855a477a8fcc0f7010547de6da90ef1b6547d63de86e4a3e7058404151f18f7a1a828f7ccb121de32ba8eec067044247728f6c065027147ae6cf90ef1b3946a603291a8a3d30b548888304a3cf1f8438f51e5a1de38328f1c2d523c3447c30f470b8dea1c2c15b51df8c8218fc2ec51dd807a01da8edc71505a947666cf85571c111aae3e786aaa29f453c15b51d79aa6358c2ab90ef1ac142e62fb863d21721ee234dc69b2241475670684931c411b8e37191d38f9e1bd28d5d1ab0dc9474603391c0a39f1ac43e686a8a39b0164058519f812e467a34ac433086e3822349c75301821a5435d46898dc21ba434486930d3a1d448d351cb8d6a0302347c0c10d621ad4344868f0d3a1d348d3d1a700f5472606083a70d6a471e3de874ca38b019c0348d9ca387072c12a51c183a208328dfc557237b0d341d651bb806209528dcc433086e371c8778dc4840b026410251b7a1de383a8dacd6121de358a8d9c077000a04da385c7cf0e1546c6027808299ab33540c28d54a35b46b406051af8f7a1b028d6c6c123571ef435a51a981821ad434786c102791c3e349870ea34f00241d351a58122024c6aa51a3812e452a8d0c7cd0d79467e02680aca2e701948b9514d80ca00fc075815500ee03048a6869ca33b18d40ef8254a3370a8c1a05161a2c21b828ccc19b026d465e15382f0a32b1a2435e8138a3271f34370519180d6020a8c7c635231b18cc1a0518b8f9e1b328c4c6350c6644f28c3c281230b076412a51838f9a1d228c0c42900d2067c8bfc0c10d6a1a3c3a683a4a2fb1f3c359517b8c6a18cc8bcc29d068145de8a686d89a3b34740c2809719e545d6302806d00de0bc28b9c10122e303048b7c6b50d1e45b63608138a2d706a4898516980ae02b28b3c6c30f621b9a8b2c13700ee458e35e91618f9a1a7286bc09d21ad457e34986e8a2bb43bc24a515b809a020a8acc7e30f4f1f543d351518dd2030434986b8840b18d48a841ff83fe008410251578c6a455604c817ca2a707441055151821e06028a7c0c10e1245363e686b09a3b060c0c28d1d19e6452e02a80aca29310d421891479c2a43bc70f513f80d644fa8a2c06b0111450e23e812ea28301bc15381d7043144fe31a8633010e44f606380c9068144ee852861ca273190431f85d6a26f008c89ac03503f944ce334869b8fbe1a6c3e8c7d10c7944c631a912f81320602853c615214d44b631a86330556174c895c0db068144a633e85c90ce94446888871ea24f07840f1860ca24b052417851238c2e15d430e51218c2a444a885d10b0e3d447e3e0911d8faa1c5234bc7c30d2e1ce41a2511b855a0d1239ec73d0689446686c8036a22f1a6c39a51158a321dac3ea878ea22718ac33551118fc21c4a86dc2d70e2f18f486d87168f7716bc32d476d8f7617da364c7c50ed91a6634c86c8a21f1df43c98724a21b1da43bac7e10ee9442e3f087bea2131f1438b5107806200cc298510583ce0a94127510385460932880c2a1049d43fe27485b3071e10623c8c5190f861f143c850fd8cf6189a87dc01f00660e6287cc1db03b243a287bc31921d243d604d81d90546093a136c1d904da0932879c06b01f6020a878c10b02510fce1ae83f2a1df027421d835d07f543b60948031040143ae15b86e10f9a1c2218ec63506420c72874c63506391ca63e68728a1cf04e4872c74f21c71ec436150e181360c7443f50df81a2035c01b50dd8c7a1e5c86dc7c50fad43660ed81dd0c19435e21e83faa1ab175c2f0829f21a7111406f50d189ce107a867c42708a91e063e68780a19b139c21150cb956a0c8458750c980d603ec04350c78e9243163e6875e87e7027421d83f2a18732c42608cb8a18318f41a287d30faa1cda85fc4d50c5e0f8c2d190bd898a42ee31e877521731f843e850b78c5e168c1f18598a16b187c29d90b38f821e563ea8794a16318f438187b70fb142be273865aa15b18bc27b84cd0866199a855c62f09aa0f8c26550a989a2131a853c61f0cd242963df90a38fc21f7a850c11302f5427e2c08622a13b118c2328036a137188484cc5e905a9) (ReplayFast.packedGroup 6 0x24c06086b90f121ecc35a87bd0e9a1ac43e6869d02e208c406d80d901a6033492d91a71a9a164469f83fb006a497c931c54f0431469e06d80d900c618cc2e985630a9e34ec6a583c9234d496e10281ab1a8e49340d48d35238634a467d8d2d051e03ac0c880630126030435c87890f661ac43e6875f01b2034c92d8d2503ae08642a7925f1a9a158c6a58d3b1a860f24930c51508ad497e33285c6a4b7081492d525d87f600cc0bf525b8456352a8e1c2050352181410382f4a2cb018c35287890dd2082c009800722c946ce8e18dba8d4b018c35286c5236546ae21c9148842346ac108525980c6055409d52579b1a49564fb8dbea4a71ec43974cf783220334031863502aa33dc09b5251844a37e28bbc0c122ee0722927c0c10d621f3438482baa49b10c421a8d3f21de34ea17ec2fd04a9490614681d1012618cc35b86e70182084c2a785bd0ba64524716517d803203048be868a9ae718d46b98da9230b026c8c2523d853e174a4fbc1d913ed1d1e3de8746a473076413e52298e661d4a8e7c0970c6a09ac128518fa39e03028b5c05704de445e0ec81fca18b030422b90c50d6135de14f85d699f7026c91b4aa381f20b024fbc635013609a412947c3830a334a3b5d1f10d591c5608081368ddf0bfc120466b8c6618d40d4917885fb00c40bf42af81260902118c6050112081411882f5035227da118c2af247a48a404482fd22d6445c039866b24722a8c91782010bf2190430085450c2a081c11885810c421f043e187d50f8a1c543b587390dde0d141b48635064e2cec58d82d5071617d49208b2e846348ac11892310f8d2a8e11682211b4a48ac17087c11bf21f541a187150ddf18d49108b0c85fb48f404482051a4a0bf49148099055e018c32286050c8219ac88b814f0c2a03ac0ca8aa305ea081c91b827924320ab467d803d01fe188409b87c70d7a1edc3e686ef0d3a08c42c080789547191432081a9231e0a8c14e827885fb48a491e8089055e01cc92691170cd648e417e82e10352463c6b7829d044235ca17ed21d1ae20814302863505ea35dc551817d1ae608b4159922b161a1f0417e91db8faa476a0bec0990c6a0a6c16080c702f94936044922f03fa45ae10286050062075c8b582f4a45f026431a922ea47b48f488b524b864e0d12924c6450c8218d4140827f248f0a6412a5117a45219ac044807324720bdc15786290c6a2e945a98327222d48f6157822b245248ac3e187c50e7207c411381eb0bf218043208635247a0d141938547169548de31a9236a47b17e430086410a8e2e6a914c629055e0224039866b247218cc31a8b55174e0bdc6409117040a181491e82f5040e0b1462f85f90c0219041a1922905aa1c7438c87410f6e1dcc37782310b0215f45f68c7b0a8a0da41c58c41248b1174920c4d308dd48a615786330bf218043209228a22f0b148f48305044e445a91ec629064a0b840d491e9231e089c10e829d1b2548e6102860502de4834177520fa41e174a67bc0fd02fd27de8ab80888e431f54390466b81120abc67b9239137e19ac1a28227247919ae31a89ab0c66285431487370e721cfc3ea87c50e821c843e187e9060a17a433589f70c42284a67bc20502ae055490c8cf4811348140448cf7248201ac02780fb02d2020a920cc91055e491492082e51ab54916923924502aa3482357c7330d5d491e92380630c6618d414e8341247603ac0c881ad1a42055403c869d0f9a1af409d5247811233dc15786330c6a01d4922829d068206c46b38d5b02d627dc17c5245811233dc3028d5d247205ac0af82eea47318cc31a9238a487016c094523b807600fc66691fd9aa2467607c8273058102266ad8089032e47fc1718d5c811348ec6ab81171ab6022490491691aa203e404b814f248a357492382e5053634848ce82c100ca47f46aa91a504ae1b0c14781cf0f62490a923c0891ab60abc6a99223043a05846485245a476355c08b8d5b011248248b48d5101f2053c17082e3053a354c69082c100ce07348fe825704d61b0c6aa91a50f620a34921c6f9048548ee08b920901e202246ad814f055e05940b68d2123fe324403291fd044e088435e8d511aa61f3402b82e103ae1c246ae81fd05120d0c12b82b8a2d3025c07c827322d102266ad82f924760224648523ba4760abc91e81531a420b94920cd53247f08946b4523d8c5218cc31a8a15135626fc19391e8a4770abc31986351ab60be40448c91043a354c17082e51aba34840a99239942a26ac19389be8113045c32185f90c0601ac91a847f0962014c044523783be0a8412a52358236048c4f646918f121a4230fc61f246718f43e087d50fa548c63db86eea45f007c0bf522d8f621ada8d8c0c701a646c2915c6150c3d1dde3ea8776a45307ac0f8854718f527de3198a1513ee13c42508a00a42f0ab42dc85d890a31f143e1484f8d72030227bcd5d040a34d2157c635147218cc54e82af064e2922157c4f7055e214c31a884f05c634840d4817c909f34c41028d5a89ef2a043198a9d149213dc4c081c702a22a2c2508497153629d430a87358c421174269871f8f8211c4336c7d50ed513de15786350c66292451c8a9d032a04d454088510c0a18a4336834105060a9c17882f724522a6c38f87270c2a0b143f087410e261cd43f482d7068a19ac07f80f109ed)) (q (ReplayFast.packedGroup 6 0x2440c880db01b2034c06680630c6a095401a81cb03b20fec6c48e1b043a00fc21983530182153c2ab86b11c1e1f3436c418781d60d440d6819100c618cc21c8d39030e354404880c10d6a1ef43a6865f1abe36646cf8d930cca475a6afc0d9241e357c110821d1ae5483e0d680d9019a18cc31a81cb039a46e412a8d730cca36d48ebc34309822e326afc4390322018c0488d5781821ad43de86e5041535461a881ad08720bf40c886331aa635746ab866504420d0c462920e830f0d440d68d3908720bf40c88093030e354c6ae8d5704420d0c9074d39887203ac17e819101b603340318d390462354c6a891a51aaa4854060859121de0fec35a91d71ac20d1c1ab87bd1abe1d3492d4d5185fa064406d80d901a60334031863504aa473c4fb8035039633346a8808f0076087406083530d62153c2ab87cd1ac21b6634e86d89a7310e4075819100c6024406086b50f7a1d340c3865f0d6e1ec43c38351035a036490986651a7213046da91cf030a338a909c0d91b5e45468e7818519b534e60c885008cbf036c06c80cd00c618d41ef83fb006a0d1c1ab82551b62364432f91f6830f03ac0c3465f8aae496a0c3d22506a218fc321851d019a036c0d684390322018c04880c10d661f3c37a87570d6e1ec4397818707ee0ff487786b10f9a1d7c31986350cbe199417f832f038a2d2232fcdf51be214541e38450830f024421c81910c5218cc31a8d391b3246e46f984c10b222cec1218c5f07da0fbc180865f030d34e63328d2985fe0cca35cc59116750d4615882fd1a4248946a380cd01b618d406c83511a5a095401a83fb1a7e130469481d91a4a0874321863f1a86147428a8a7a86a745441064351856248946a3924d1a52484c17e8d210122064406d80d900c618cc14683511a9a174c2a7923f041a1ba43c486b9018203bc6a14351856234a414692251a8e493490982fd1a4202440c880630c5218cc31a8d391a7e13042c88c5f1676197c18080eb01821acc3e786f50eae090c1f683ef030f16ac1a88353030e42e269cc2fd1a4202440c880db019a018c87783fb1a760d1c1ab85571a720f0c1d3874d0f7a1ad4935523f844a352a912c1af0362488a909c0d9019a18d40e581d104aa34b2907c29500c603b492746d987760ef403d46bd844a38aa2dec1d105fe0ad612b824085630ac415a85bd0362368c17e8d5302aa03ac0c880630e2a1af43e686d9039214546d051fd80b605ac0944cff80c6087401f8076856b16f417e82b102aa03ac0c880d900c6354c6cc871523fa1b0466981830f7a33fc396914b056a36441478d6f85fe0cb215ac25700c6473c1378d931ade0a24113803f056a01dc8f8870ca3fb0bf40c28d52a3870bf46ae810102aa03ac0c8919580c601e48ca869ca373036406686350396074491251a7826a0bf40d98df5078e335e2438df085630554075813505fa064403185bd1aa6024438a86bd0d861f343d8869d0d6e335c06082b11ade00fc03b822b1b490ac607580c7019a018c1588077007200ec6699169015a364c137921285630bf46a982b11b2645a43e14cd78c0a47ac6d181b105e916f60aa80eb05fa06448e185bd1aae335c6a889f71aaa0a3491f916499af055407582fd0322036c06c80630c6608740e691650d4a0a543c48d6b0dd247f22dec1912386469c0aa80eb00c6024438a86bd0d861f343d8869d0d6e1b9c2de8cd7237200ec10e8076a38705540758221050e45922dec06302aa064438a86c30f621b9c35e87cd0d3a03ac06d80d90c6616f48e1916500ee0a54003803f0df247f6107854f0ba5470e10e822524ad1be66e089f71b1d16f6031815503221c5436187b10df21b9c35b809101d6036c06380d90c66074414680c10426153c16085d304ae090c12092410b7a0bfc0d88dfaa34f0554075819101b2018c8d380910e2a1af436187cd0f621a7435b86e72386088410e8225237246746c651b98322036c06c86331ae6074414680c1042646e42a785d31b9d470e0aa80eb0322036c06c80630c66459403b8287051a0a54003803f1ae6083c8e7854f0ba637028d3c15501d60bf40c880d9234e4594143828d1aae473c6aa51a785fa0364110821d19ef47f46ab42fd81b2033431a81ab238633dc17e8da299ef06ac10280db01b218cc67d925d234e33dc21c842b086a45242e985631c19469e3018093012a45746da4cf799f606ac0d482050322018c93b8daf01d6469c67b80c0a34f33ec06d80d90c66180c14b920f1b8133de67b91a6a4ef469c0aa80eb234e06a40c880db01b2034c06680630c6a05fc018803301fa0fec09b86c30f621adc3a780c1051e0a4410c8df31bf6153c2b191bd1be149d614782851b85497667d91a7035606a40c880631bee36ec0758093051e49740608cf78d6a1ef43608cf6a4bb06ac06d80cd0c6a49cc92e8e1aa4e7036c06c8633085e10cc7078e2d24e3158c2e942fda4e20bf46c85271a38649c48f591a702aa06a46cc80eb0322018c049828f01821ac43e6869d1b4a01e41e88da0a4e300f490c8cfea4df018c02083cf00f149b614b8dc0a4d703ac060526999f618fc32085d90ac636cc6e28df1051e03b4933c343057535c66b8914d045636fa932c5631afa08ac709525b87860e9a8d3c2050356351c92681a91a6a470c6948cfb1a5a0a3c075819100c6) (q (ReplayFast.packedGroup 6 0x34d469f83e71c5d0ad66f882ff0569335668c80d901b6061c2fc8211036233240d78cfb1a4a335268cc0d901b6061c2fc8211036233240d78cfb1b1e36cc6f882ff1a31084610891389a3b37ec68e82ff04ae05e400982409a0f18cc6d78dbb1b82199427e81c5171908460c385f91a0e0bf467d91a50322036c06c8063042246e43b381ad0e66332435dc6bb0181364e6a384c11a7d3326664828f052237c46c78dfa999333ec6d78db31b1e364a0afc15f035e05dc66480bf1a32061c67d85f91a4a02fc0ba8177240a0bf48d28191030606146b8842d0866479469f8d1119c645a48a58d8104ae073c12086f70f7a1b048d94d71a28e109c7134d25a3ee10cc6e04d198bf2481417e818719f6469406d80d900c618cc2e98d8f1c2634ec6d98e0d07a206140aa82b519be1bdc8b487bd24ca3462664c15f035e06c40c38cfb23ae332467acd93236d33260af82fd030e33ec8d2819100c6030435986b50f9e1ef437a86c102ea05dc0d7920505fa061c67d91a50322060c0c291b319ea33248b48d24856b060c0c28d0d19be45a48a582b51af9335617e818719f646940c892051a5a33548b48d70a3af17e490282fd030e33ec8d2819101b6036431985d31b1e34ec6d98df1030a0a3c66f916924ca45346be415f82be44e48dcc18705fa06cc17085f901b603646c78dda9a331a8403f415f830e17e40af8d0781b6036419791ab1c1e49cc6a8432f9b1e383c2158e0c82bf061c67d85f9237206b48e1828f05fe0bf48d2819100c6030435886b30d6e1f343e787b10ebe1bd4397821102be383c71690ef0306061470d8d1919d616448a582570489057e8e1828f05fe13048a38665065e18cc31a8183037a26bc0b2815f1a0d08462fc818701b603646c78e0f1c26084470651c39be237dc87784c11be546e68fb84c11b7517e62fc9138a36f36bc1488dfaa36b1994280413982a604e2692cd2d199234948a582b5839e0ad28d9c06302aa04e28a8c0c701b20b028a4c18719f60bf411890e7a42a35aa717c59107dd33560c38cfb05fa33526c9c28f24d91b6621b84291c4d17e61d19205030e33ec17e80db019a01cc32185f90c02190431a86d9086a10bc2148e211b6e35947128e1903620f241fb83fb1bea0d5c17f83dd0a8a38042118b190a6a45a46c246d981b618cc06c85d30a9e061c17e8cfb234a064406680630db238bc6df8e25051e0f1c0608d930d6a114c3de83fd0e9a0fdc1d3834d1c3938be03180db0322061c67d82fd234a036431985d30a9e1b641e48e2f21ce1d343a787bd0f621ad436180c1051e35546dd81af0e2a34b2873c063075538be03180cd01b606440c38cfb05fa469406c86330ba6153c36c83c91b260c9427681b324c20b946f14d938ec61d9c3de87330e9a1aec1d380c1068e0d3414783fb1b69356e8d28d551aca352e1478d318a2a431236cc18705fa1b646ae82e11ab51b6606d863301b2174c2a781910db237e471281ad078e364c6a546d98792036c31980d90ba6153c0c880631a6213b40d886d902aa040471790e7074d38be00491c29a63061c6988df705c2379a698c3c901b618cc06c85d30a9e06440318e2f035a34c46c9c1011b2538be06d80cd1bea145422b87630f7a1d341d38347069a489a698c18705fa06cc1708d309b9b47c43b14d9380c6055409c90e50755363e319927087cf0a3c17f8015002e05e41f382468d1f018c3474d738d260eaa6a8d0ef1c351c560aa87148d2b1a5470a842f1c3d1b666fb81af1a691af635880c0856349d41448dae830f061c07582fd1aa6024436c819100c648946d191eb01821ac43e6875f1b4a3684108c51507a2115a0c3c6d901b6036431981870ba6153c91282fd00c608446b3809101d61af415880db0c6603642e986010ad2388487784271c351af610892250d790ac60c880c10d6a1ef437280d9019a18d41a991c12365084636c80db01b218cc0c385d30a9e0bf40c880cd00c618d4158821101d635446af8255006a072c1fd8353012a358a6afd1a51aaa07441a94d51886210d48da421181220ac436c80db01b218cc0c385d30a9e064406680630c0218d40758569074643bc6a881cb03a209548fb8431042203026a8c35308561b762188e1885630ac40c3922505fa088410e82251ad21b746e647c3878e115a36ec0db0c6603642e986430c0218fc31a85691b1a147471290ef13ee145470e8dbf09820d4617f8b3485631b6406d80d90c66061c2e9854f06a206b491282b10322018c27b91b91bee024407586dd24a20d4a36ec431086a37cc8778df08db303641a881ad05621b641498287051a13dc6d791511b851b6606c8351035a0bf46a98d99051e0a246c88d93239e1f0a0c3c351035a061c32fc65f052a0a5c6cc465f9b4e0a4c6fd418781d60d440d6922505fa064406c80cd00c618d40c38da71ad637ec71691490122030435887cd0d3a1b7432f8dc104aa09440e581d904ae363c10e803f06a601ec0fb85711c5d197e17e8d6b01220644031914901821acc3e786f5018e0bfc0e8824104ae34720c3c0eb06a206b491282fd030e368c6fb8d670cbe36ec17f86d9086610dc69cd1b71c351b6632f8dbb03a20bf46b380910322036c066806301821acc35a87cf0f7a1bd43a682470b22386c87783fb1c1e0d1c1ab855724b6380a32fc2fd1ace) (ReplayFast.packedGroup 6 0x18c060848719a3026c35a87bd0dca1ac43e68709052e018c31a8dc50442334412b82530396082a668c297056d0f8614b8091033a018c06086b50f7a1b943a683a307c2367c8ec8dc70442083400b83ac87c3024403180c10d6a1ef43a6834d07c20e941e38da087c30d3403180c10d6a1ef43a691b882eb026c0488063018202cc31a829913ee4704128825504ae072c0ba84871c121acc3e7868b0d621f34354809100c635f466f803f07c105d6048806301821acc3e7868b19a200fc8eb8d9f069a05d28ebc0630aae08741a94cd18d661f3c345809100c63604668834d007605d28dfc2970122067403180c10d6a1ef43a68db51b2246fc6d9849323ad46fe03191be9a9b02cc8e783250c0a370470f809b246e353490ac69523bf124c17a4d4d9b82026c91b83250cbe0674048806301821ad43de874d23be38542498dcb1a99477e1a691df078e389a8efc06307491be635a87bd0dca370404d92371b4e0c9432f80630df208740e6820aa39f0674048815f0c661114288851323be33ec1548d8f1b66484c8e78dbf0e920f243e6875f08ae36da909d1eb1c12483e2138e0ca3d710bc2148e18a3bf473490251d79b9634b28e7c633088a018c66a834d075a0e942a783c70ba60a946db51cd8c66111430091c3853e174c24385689b9704048d443339b9602440ce82ff0665372e0778e208667477c87791c31c5a383c21b829100c6030435887cd0d6a1ef43a691cd00de1adc3d8872f0d661f3c37a875f053638846e58d890a9e08640e582470b760cca6e5c09d068e372a8e6ce2d1c1e10dc0318da30aae0eaa8e1d0ef1c1e0f1c71051c18532473a8dcc55707590f862fc83e102e9469e6fa918d85c2378a863c5571b41380e1a08df09b9f018c6d38e151b9e381c1108041078601ea6e5c3f907fa114a2fcc03b014905ce70c86430c6618fc31a851d0a2a2d22059d139016605cc04e90ef087e0fdc1fd8e0f07fa0d1c1ab8e0300820f0c2fc8e209a3347c437b45f98122018c07784290bf20a0c14f82a90556372c6d18df70442067417e45f9885203bc31985d30a9e114c8638d8882e702cc70d809100c63884077842702e60a0c14f82a905560a946e58da31bee36ec110819d01821ad43de86e522a505ce0598e1b1c42109c0af86330c6a17e40b98dbb1a3206741a08df69a3318cc2e9854f0166386c21380ef0122018c6c98df71a3235c47078d8f1b4638ac14681d11bbf08941a94d71884e018c1a68d709b2718cc2e9854f084e03bc0488063051e030435986b50f9e1ef436686f50e9a1b941f38d891c1e363c6d191b91c5536260318d71878e0e9a0b9c0b31c4203bc048815f00c618d404d923704a209546d18257004e076406f8d89057e08746e5828702e6453a2fcc0b31c3638842fc8df70c6a057c8c64d199c36109c077809100c61d343a787bd0f621ad436180c1051a368c17587151b2505d60ba80188bf302cc2218e0f078e032c068842701de05dc0488063033a17e46dd828f01821ac435987cd0f9e1d7c37a845307fa0f8c1ff8403048a380c6758257239917e60318635246e09546d181d9052617e46c440b381660aac14180dd019e130468c91c31be637d41fd83471ae1346605982a9053e0a0c06e80cf0982067c04880631a32377c87783f707f60ff41a38357234e36846e48e0d1c020884076843500820f0c17ec2fd0181469e0cf809100c603bc2158d71018237f435883cd22931f343af84529bbf018c70c8dc71b3e03bc21581d10442355a68cc0b3054a0354260819f1a3102ce0af86430c7e19046ef80b3013a4522059c633016613040af8635068237ca6efc0b30982180c221843f1bbe1252059c15f0c8618fc32080b3013a10fc8a4c3f707f600a48eb40b3a2920a3c260819f02ee024403186331c3203bc21580c10d621acc35a87cd0f9e1ef43af86f50e9a1b948e08e19085603bc06880d701654526260819f012245248d3809d087e00a41fd51d781be0d5c21180f90bc147062e9854f236e38246c78d9f1c3a46e611291c0a36f10ac593c063078e0eaa059c0cb088638241e38b2701660902671c01507492c9e03181cb002e07441d392631b3d02ce321864104ae2c9c05680b300b21062593ce190856190c31986410c6a107c67180a3164e13c422851a78982067c04891492302346668c91f6a29318d470c8db50856026c91b825519aa072c0ec91489bbf37cc1718ddea30318d48a5c09b054a095401a843f07f5452603186331c1238646cf8d81088603bc2158293043a174c2a783529bf715a42e94d19886a1304048815f0c86190431a8cd5013a10fc1fb83fb006a0d1c1ab84231a3235c46db82a504a935c604880ef078e460268cc63505060a2406f825501f236a266ac0630c6a36d470c80eb013648dc1528255078e367c0ec82931b0217e6060821d007e0bf635a91f100f5061e6c78e0c82bf03ac0c382fd01b603642fc815f1ac243bc6c79148856b35346fd810104230bfc0bc415f9a3208440d8815f0bf218cc31a8cd5056a3494877921f05fe2cfc59d85bf1ae1349670a86951a3b10b48f242b599aa346406c80db030e17e410881b1199206bc0af920505fa33ec8d28191018e018c06086b10d661f343e7869d0d9a1bd43ab8d1d056a43bc692810102f20bfc6f991a702aa38bc00480789a4b)))) (q (q (ReplayFast.packedGroup 6 0x368c6d283d11a963642701c63501360944700c2bf01bd37f600b819d0122018c14980c106a61acc112821d0f9e38746c686cd0dea0f9c92a4cdb8d5e336c6f88443227133ce3328e1a99d7190c319864119be199427e844d07d2301c8fb91c1083d337e70d8dbb07d247042018cea99b71abc03180b319b61094048819d0cbe03046798cdf0d6e1ec43c3819d084a35348da848b1a8d33ce35987cf0dea1b340ce8091228e1be41f386b30f9e1d5c21280cb01a202cc048914707d20ff41ff84031c0e33cc02c80ae9afb06fc22b4cdf816618cc31a8e0f1b3a38543328b3f05fe36cc4fb8d7d043a2a1266dc19d084a037406880910c6a10fc2218e091b3a0a4c06086b10d661f343e786a90d9a1bd43ab85bd07d200241f38cd59b6647041288cdf04ae02922dec2930196034404883fd07fe100c6fe8cdf238201646d985bd0161334e0ce809100c600241f3807b1b6608744fb8d7c8d5f024403183a308520f1c35781d30cbe33546fb819f19a533561d186af03a6197c1e384290122018c0ce8cd381821ad43de874d0ea50d4631f86430a3a02cc31a8e2d0df214541a8475387460e941d58347069a431c8ec8e1e8d5f1abc6fb8d99033e44e421480b30122018c21f8df3069a1d4c6b885551bf11d4e3a5874d0f9e1ef43ab86b507d20304201828d19b647046d746af88520e8c0488063033a1abc32f844701821ad43de874d0d621f343af869d01a20f1c2148063074a0d1c00483f900f20ff40df84508d5f10fc0ce80dd01a20f1c214809100c618d46e280c1051e0a4c66a8d91069a470412883a519a6095c3a984030d5e17e26e2c0630d661ad43e787bd0d9a1d341d2819d0166024400a834d02f20bfc66a40b381d602ca0bad1390c660aac0af9200816705d46e28e01016644e40af86330c6a0aa46c78e028167057c31f8641237202cc8bd85dca387122417840b39c0202cc0ba8cd6a37302cc6e28247240938067009204a34f0d1c1a690c71c31384e1548e129c0305d470091a71c020a6c0af80b30c663714288851300c60f1c89c8e13885218cc2e9854f1c2542f621b83a300c642f41a3834d218e476426183aaa18f02741fd50bd886e018c86383ac9c2737ec1d54e01874637140e991389bf71d243e6875f08ad37261e38063069a0e926e2c0b31a3b111489c417581d605d2370c4411c191a86037829b01bd0d3e67391c11b6d074e30086331a3905d6059815f0c66074c21e8511069e05d435083e124091a8604e80b3087a0fec1ab90ef1bfa18cc0af85110a260fdc1fe8d9d0dc2091c6e291e50442010403183cd00f61a843de876308b11b8687783df228e10b47064175869e02cc319815f03a610f428881750c7e190421b84291c4e1b841f085e08dc3027421e83fb06ae091c14780631b423724700822100820f0c03d869d0f9a1b848a9434f816618cc0af81d3087a1444289809d07f60d5c1a383f707fa43bc0ba828f033a024403180c10d621ad43e687bd0ebe1d341a78dfd23ca377e1e6845087c302741fd835700520fdc320829b01be03e4866434f80c60f841d283c31c01074e05981d323d60d3c6e74d8f8552363a1a7c0b302ea074c8f5842505fe10cc21383e5069e389c1548186869f10941928605069e091c90a434f864a18148ef86351b8a0d0c58642478c0218cc8e141d382ea0a3c0ce80b30122018c06086b30f9e1b3437a8757069e091c0e98dcf890e3822123c34f02ea0a3c048819d00c6030435887cd0ebe1c2419280b30cc233446e582471a9a38242498d3e9b9718cc0af85110a260aa46c785d31b8e3714709822d24d1371e14d81871b1e115c1e88e12848f02cc319815f0cc214442898175051e02440ce806301821acc3e786f50d621f343af82ff09da46e40e8824707c635348678d9ba3aa350a6a6c19d0122372a668c4871c291f0e03186330ba6153c6ef8e248cc311042228e14869f05d41478091033a018c06086b50f7a1d3435987cf0eae1bd436682ff016613b431487c303a6130c1a783a489870f1c70c434f8dea024400b834f048e135c2c590bc83ab032c06e82c083a70bfc147819d012218a43198635098612fc1f3859107d6091c1228b550b5607540e9866121711f0e31f86410bc205d41478091033a018c06086b10f9a1d7c059815f0c66334414d8d4d1c3e11142888e190a261f0a6a6c175051e02440ce806301821ad43de874d0d661f3c37a86cd01660f9c1f086d899a30e8c05986010c66334470f84451a3b0a7c6fd4cd182ea0a3c048819d00c6030435a87bd0e9a1acc3e786f50d9a02cc1f383e10db20a7c71346d980c618cc34a83ad0a9e174c7134695888a389a1f0c06307c105d60ce80b3012205d41ef869519a2460436c8d1d228d33461ef91f7085236da34ac43d013a0fec1ab8347006a43bc19280630c6a1a5491b918104aa197c14c80c10d621ad43e687bd0d3a1d346e78d4d19a236726a6c063074a0eb41e185571b351a56319815f087a1444289809d07f60d5c1a383f707fa0f7c8fb8db11b8e0f0c3a487cd0ebe11446db41758166473c0ba84870d2905d66a68297033a02cc048806301821ad43de874d02ea33ec6da91d7243f121c6d951d799f60d346e3c0631b6e0f861e383a482eb353414b819d016646fc0ba83e1016606740488dc72373121c6ce4dc7852e) (ReplayFast.packedGroup 6 0xf9c082829b19f6040c05982eb04220cce0c39138842302440318db706660a4406086b50f7a1b0403187151a8502ce08183e7020a0a6c67d80b30422061c6fa8cd11b6e130c71342118dc208446db83331bea1ae4261c6330c6a0bfc3328b3e8667389c108c4431c19040e1f38105231a0f9c082829b19f602cc048815f00c618cc081866319ea030435986b50f9e1ef43ab874d1bea164c10883330a220f8437c84c3069a335436c45938122018c0828cfb05360f9c081866319ea164c060466380c618cc2e98db70a9e37d48d38e25051e0f248e4410387ce041467d809100c6040c3148cf5018237d435987cf0eae0f9c314810519f602cc04887c3066610f434a8cd51c3118a62228e2082070f9c0828cfb0166018c0818cf51bea024403180c107ce164e05986330c6a1abc17f8b3f0cca389a081c0910c5218cc31a843f1c3237d46db834d051e0bfc0608b3b167e1acc2c785930cc61f3c3668757020605e21f3c19307ce04140af8633053648021fdc51512350f9e1f381050536024403183fb1992030435887cd0e121d7c5c38ceb19a2335c6fb4cd199f602cc0af86330c6a1ae42888cd107c2487c17f8b3b0b22373a35cc6351c1e36ec71690ef05fe1ae470d4ceb9b1e372c7074b878122018c1f3810505360fec66480c10d621f343af913907ce041428a8dc687f70f9c5c383fb2271084635a87bd0e9a1acc3e787570d9a041467d80b30122057c0318633066614441f083a50df200541084333816602447168dbb0666335470d43fb878e0e8c082829b19f6338c1fd8df699c70f1c0af80630c6614442898e1287f702cc03986351b76364c17f83fb1c352e1e1e3810519f602cc0488063170d336e20188e8970f13b432f8d3087f7220c58a83f707f60dec1ee43e7820a0f9c1708b872272110c6ed4b87970e44e266ac34d1c5d2e1e30183e7020a0bac1d1844509290f9e1f391388f8733ec6dd843d0df31ad43de874d19f6475c6da46af8d6e1ec43c380b3236a1be21f3c10519f602cc04880630c5218cc31a8445087e110c36e86af1be236cc7078e0905fe0a3c59d8b3f0182163c2c986630d661f3c36686f50eae05e41f3810382060fa236ec19d033e37da357c09100c61b7406086af0f860a3c6e947c3820a33ec3578dac8cbf190c31f85150a3a197a36ec6af087e0f1c6e28dd28d5f110c22281050cc3180c17284948cbf18cc31a8b35189a312411e832b1b5d04160af86330c6a45e408242b5851a454a082c2b51bea0ad4059815f020a109432f82470cc2121c6924661886e389a32fc4250cbe46ac7168437086635446d2465f884a074c87786dd1c41041608282b50cc206740488063048e197c06086b50f7a1d3471390bd09da35346cd46618166180431986350882111434a86e11b4215b42ab8b3918b60c9c5c34105833a024403182b5020a198432f80c10d6e1ec43c38e271c42067405991b48cc3057c0e9829f00e2380c6d08db7052607443e14105833a0ad4059809100c618cc31a80d101ba198432f80c10d621f3434e8e211b42389c3328b3f05fe36dc4fb82551b0a00840188cff029e046c0948d148207138c0828103217119860ce82b50122018c21f84431c323684706834d0526030435a87bd0e9a0eb42dec5551c490ad615a86af0b7a0ad40af86331a3a1444123851319ae0f1c6fd866099a71f3c3ab45bd856a16f4357c425085210b42138247228d16f615a85bd048e197c24386ae8ea7026c14c80de8d5f091c048819d00c6030435a87bd0e9a19846a684891a751a3e04e83f68cc3018c1e387528b7b067415a809100c61104222843d0cbe030435a87bd0e9a16f46ce8dc91b3d16f6048819d00c6030435987cf0eae1bd435887cd0d5210f422080dd01a202cc31a868f078e198470485bd07da0fa42c8800919a91a3e048819d00c6030435987cf0eae1bd436686b10f9a1a742228441087a02cc3478e090b7a334c1f4468f8122067403180c10d6a1ef43a686b30f9e1b34059868f05fe338c0bc468f8122067403180c10d6a1ef43a686f9237e155c4fb868f1ae208746c042b581221abc66d8cdf056a37dc6cc8df1033e01c4877913902be18cc14f85d31c06153c6fc8daf07a20a346c64cdf8856109c69c42b5833a336c35780b30122057c0318cef0cbe030435b87b10f0e369415a8da31b4e19941a8c51509f90ad68778091033a018c06086b30f9e1d5c05986330c6a0d4466f8ceb05fe2cfc679819d012202cc35987cf0d9a122c15a4ceb8d6e1ec43c386b30f9e1d5c0ce80b3012233ac37c4cdf877a01c4048819d00c6030435a87bd0dca0d1c00b83bb0a9e084a1a8d0ef0d661f3c3ab80b3012218cc31a8d7d19be0bfc59f835119e738bc6794cdfa1de01c435987cf0eae02cc048815f0c661be466f866517a6352c8fb83e907aa0ffc6d84d7d8d621f343af869d00c600246be80789b4b18cc31a8e0f1c2a199459f892f05fe36cc6a5c2991c0533be059815f0c6618d40e9829f0ba601c4877854f1c06352c6778da51b220f4417f83b5162933be0ce80b30122057c03186350526030435987cf0eae36341e88e1d1b7e0fa420182ff19de220c07c80de9b1b018c06086b10f9a1d7c2298dfd044a087470e8d8d080646746774dfd80c6030435887cd0d3a01ec00383529a97067404880631bfa)) (q (ReplayFast.packedGroup 6 0x1acc3e786f50d9a1ac43e6875f1bce130437c8db3069e36fa37cc2ff0dde004c0bc46e1851e36ec6db84c10cbd0cbe14d8425085e0cba36cc63f0c86147431a80691b66383c70682ff0a2a2212361c4431b1d05d60598c9d05fe05d2360c2a50ba51ae60358051010d1abe04d86450c8218d48c3825089fb13f4060922d0f0d04e631f81392405130e35b80c087ef013406380d3019a190c32083f68273181409c82f487ef130c0574241830a32120bac63f0c8614740598635218632e41208cb48273053489c86350272026c14c82550166180c1fb80cb088a110c0ba86af192105d609c83f708861114065863501360a6412a80b30c0605d465386af8d7212521fbc63501360a6412a80271c0505d604881750272026c14c863504a2095c12a91c113ee47140e9921301961abc35c83f68d5f02cc3578cb08d7318141768027004247ca357c0b3193232d464a8c850526011420180e907cf463c0524139827244e40bac6af1aba06841f381751a411abe0ce819b0dba34d40bac49302e918a6027804d2411130e20c83d7010d04e6302813905e90fde301817509290f868738088827304e489c41738cca05ca120c515166904e614f806d07ee02cc321863f0c8204e40448d631922359407d80f30482074c06f8493012e0f8428e8d67083e0f8c28a88ec827304e424581d2827304e41fb84450482164c33184c301e618a2331c0f31c31130e31f86430a3a130a2c9c0f31be9130e260863505fe070c59a43fb816603cc65a41399b6a0fec6e084331b22019c6aa83f7234a04e4261415b82b6020a09ccdc10866364403386b50f7a1d342c984931b660d3409c83ac8b271adc3d887871b8210cc6dd84c11a0d130e06080f31b6d0fee6db829f0166327407d8d551b6a01b41fb86430c7e03cc12091cd01be14746dd84c107f50fde1fb828f051a36621fbc6b91b5d090622191c5088a10948d280c104820fda1a7c3c524c109062128443238a030435a87bd0dca09046a98d6103a20d3c1094241884a110c8e280c10d6a1ef437286b30f9e1bd43668443238a1114065829f0582095c12082ff1b3237c46fc81d10aaa084a120c241002607440bc8d9f0982368a1fbc6b70f621e1c2128db51aaa36dc6dd84c10a2a13ea0bac44503a502ce0ba80b2848f018c12380c0856310942178d8f1be1091e031916e816702cc9024231a4ea0ac46d44211888612520afc093235102ce0599138827337042ab8d90816702cc0af82470166057c3608139046202cc1f082110986074c1fb848719bd130e059815f1b1e1a846b082bf02f90fde319829f0272174c2a786d90166057c031860503a601c42438e0307ce0bd41028d531ad20a4c1128d5e84231b641d18429078e074c671821087c3190c3208099012e0274666841f19b6358a108c0b307ce33ec36c815f00c61a8415f817d1ab6359a09cc0b30c06111422183e1027208446b243e1816611141f38443084a034436c829f02be018c31a85931ac2024c14782050302030469d80fd02121ad468687bd02a645b209cc0b3088a110c21f86030272358c108c205092904e61fb8cfb016611141f3842501ae034436c829f02be018c31a83e1040a060401880fd021208642a78d7104221d3c14787b11a5a340c361813887c302541fb8cfb078e02cc22283e7084a1b6414f82ad00c6355414783e10182100c3588ccd0f9a1a746b4923b19ee08ac03d43f7816611141f3843f084a034436c829f02be18d41fb8d9f0cc6358c14980930d5d0fde059844507ce1094068829f02be18d41fb818100620954261828f0d730a4c6c844c3869a02541e386d900c645fa1fbc0b3088a0f9c21286d91aa60a4c108834f8aaa35a2118c0b302be08c4123d1571ab908c6059815f0d821b6435c80b302be0fdc1188d8f22ae3582118c6d90d72074c87783f70c660a7c2e9854f069e0a3c04980b300c6091c1f38cdf01821ac43e6875f0462367c70e83d11b1908c636c80b304620f8c867845307a2145471543f78c660a7c36c86b90ba6153c1a7828f012602cc03183a308520f1c0e98ce307ce030426186b10d6a1f343de875f0e9a46dc2298d671c360ff404c83f68db302cc0af80ef0d83455c6b246b9816611141f38443087e1094068834f051e024c0af80630c6a030435a87bd0d821b6435c8d65040a06046a180fd021204e468a46d98166057c03186351ac208140c08d3b01fa042409c8d0c8d7302cc0af80630c6a130c6b18205030234fc07e810902723442357c205030234fc34ac0fd23510d3e059815f069e33ec8ab8d548b7b460c34e434f869e0a7c059815f0c6616f40e985d300e20e8c877854f1c0647dc6db8d911b7e0254213829307a2121c1f38d8c8b7b0d3c14f80b301a210fc22284430d2a164c33183e7052616f21a7c0e301de0d3a2dec095084a018c06086b50f7a1d3426185bd2379164e059815f0c6a35842c98db28d2b02cc0af86351aa6164c6c846638166057c31a8d631b6a164e8dd8180898702cc11883e307c10f9e0d081a51a8e08146b343e1812a0f1c031833381824524358421180c602543498d70816703ac059410585560d02081c05d228502ce902815f020a0a6c059842502060ccc0818425085e10d43198e211c320f842884103884a18cc214842d084e337c8a385111b1e0f8470440b38326) (q (ReplayFast.packedGroup 6 0x1c72383c7410e0d1bc63a086f08daf1d0436b46cb8e821b2a3bec7930ef91dc63c987708ebb1e4c3ae46d58f261b523c5c7b70f551e263db879e8eb71edc3ad47558f6e1d523c3c7b70f3117de3f085f68ecf1f843d247338e661ed23abc7330f451d36399878a8e931ccc3b347458f121eca398c7890f411a2e3e7868a8e5f1f3c3a246df8f9e1b7a31ec7dd0c791c563ed863c8e071f4c31e46fb8fb218f2346c7d70c7917de3dc85f680331a3400c468b8d160062343c68700310ad603382b48df3040403291988deb03dc02691908dd318cc89446e581364412370c09b22011b7604d91028db3183c87e46cd80b643c2136c09b04d902c604b80b08a8f18442a343f5813a0fd21fcc09d07f10866037821884ab026c12a424d81360932127c09b049d094604d825084a7026c12946798c6619e233ac6330ce90c6631a83188ce718cc33946778c6619da1ddc071077502160358084811701ac04540af812e02ba056c0970159151630885448a9b18442a645498c2215222a5c6110a9511fe309847e810f01ac04346278c1e189a18fc635063d0c6e31a831a862f18d418b46c3813242820bdc09902f505fe04c817e81070f7c0414629813618a235bc0b323dd1ad602890c88d6702cc65c46b1816632c2348c0b3195519ae0598c9e8cc702cc64e46618166326232fc0b3192913ee0598c8c89ef02cc64443fb816632421fbc0b319790ebe33f865a86f71c641b3c7b70e050cbe07691dc848316dc13c4231830a060c77942058b6e106209cc75f08a9022635287890e61020e060866b0c0a02248ba82f1027203ec102809b0c5200840a48082840b04e4302808905e208c407d8204846303ec30282f122ea467c06081ad053a03ec04b80df009a1814300860304e647e404381e9028200dc05783af06f60d9a102d17502b648220b9c05121e5056e027815a8273164c044c0c1053a18cc31a8341019a034c06381730c6a030414e86330682031c06980cd05c6190c30286010c82180c0448139009a456c8ce808702ce07a408a8037015e0dec20c41398c6a030414e86330682031c11882c0811304e40608635053a18cc1a081b101663264861808901662a048ce8c95043e32f2044c0b30482022209cc0c10c6a0a743198341018e034c066813902e747043148021040a05cc04142058166090464841398c6a030414e86330682031c17191ff019a04e416080db0c8a190489c81d3040a18d4060829d0c660fdc1a042318c8a1904102c27f00a243cc0b9c167241104e60598c99193a0a342c88173197d030609c80c10c0a0814177418180321a4437440c1818204e40b880b309f633ec118832f09ee329c6f98dc300ca06540c0809501e2342407f81510cc206ac3319170865f04e405983fb018213ec67d823102720cbc32f4663886249ca330d1570271197e04a82050166327c0788c8d00ca068490c8c8901fe05448ab81ab197210c48b843fb99620cbe0b6922f00d6020c0639156830304240b391b1226104de07f8151026d030627d81390182374c0598ca7245e01bc07d8180818304e4102860505de13ec06080fb027248bc037818182da020a0bec033073d030627d8139016632c40c08cbf016633ec64e859108660a3c1028c8d00ca065c04a829b196a0fec06086b30f9e1bd43ab817d04ae090c00b81cf07d63254201919d190906060cb8095053633ec03780990c6618d4361832f0a9e174c10c80db00620602314c635248d164e0598ca289f704e4102922287c307c485a434f82da43ca0b9c09500ce02cc31a829f196a0fec21380c10d6a1ef437281730426072c0e88255193905ce14f80b30c66153c2e98443197a1554657413982e6358c09c8cfb07c21b0c6b0834d085e0aa46ae8d55051e46946b28d69078a01a4319819701e6030435886b50f9a1ef43af874d074e153c2e9844524c2359a158c035073d09160eb8200830f050408a4173a40a44e40b98139053601bc0598633088a1b0c2e9854f030e329c6f982b11bea164c6f88df901f601a41a683c5074e1d243e6875f08a60ffc32f8dee830f04e414d863302e611142e9854f0d8633ec8d2819d030e36d470c86631c123874147806908520f146b94187833a04e414d863302e611142e9854f0d8633ec8d2832f01f60b0433082ff0d6e091414782570d8613ec07d829b0c66174c2a7806f01e6039431481870db201341a681cf010e1bbc1de86fb24520e9a122c2ff051e095c27d819d01821acc3e786cd0dea09143778013000e073c0bc83e307ce0d3c36ccd8504e6339a35bc6c3088a18d403280690fda34ec0d786a0869f0bfc14784fb033a0d3c06086b10d661f343e7875f0d9a1bd412286ef002605e41f181c5219d198627d8cfb00de36dc6df8db301e60f14034834d074e1d243e6875f08a60ffc6d8865f80a60f6c043462981e6039467344fb885e483a1a7c28f033a030435b87b10e5e35ba197c0b3193a0fec65a8caf197a0a3c2138069069a05d61e291c882e704e467d91a50dba05cc6f98df7098244e46fb843119f61b0c6fa85931be2197c28a806901821adc3d8878709f505ce09c8cfb02ea386c6da82ff065e05cc70f432f816632c407d806f0c061b0c24a81630c52020a0bad1390dba04e414d8cfb234a05d407d86c30db20cbc37082c104ae19846f180f30182) (ReplayFast.packedGroup 6 0x38b60f281e70c1938ae0498285109d389e0eb82189c4b08b480e4e21852606948e54e1f83520c4c8974e1d8c3219a270dc29904d207641264e199e66010c7be4e1580a202123efc7df0f7d384e859861c9c1f148c29f4e0d88060ffc7774d4b9a960e92704c4430ce516f62de83aa8e1716443854e0780b604ba701c09b0546037a700c0ff02023b826fcc06522e1346668c82ae9bef017c01b4df58a5a18326f9c4370aa20e9a6ddc0dd0196086401080869b0310ec6c04db79e92121c7a34da5832a46b409d4da386261b726c2c497093e0e62058c0f90161257e88487389277148429d48b389ca196a099c6810c4d04b6099801f025921b6436895f1166128449d4d8186ba0eea4b1c7410f51256e2d685e0874316b432d4397872e008c1d0494d8d02196a491c3570731242e3b8871490db21b43e08db690db21b44a687a712b623c62d08d8490db37cc49d86851b7636dc3e087771be624ec6d28df511e2242c2d6861110da196a485c091012a37dc491838f121521b66db87c10e4237e443689630c5636046d187029bf3135c4914307864e0c1a6fac4e31b6e214443689630c5637d43464df781220254301847f1246242e6be890a9beb168c4ad4df39b6e1f043bb886d12c6024404a8df31b8e248a6f9c4d1124537c61c7847e8b331f443b385989bdf052424a4de78df61e2c2cd43598c0e151c2a2805f06b20e6237ec7670df936ee6dd89229bc70e3c2a54dbb89ae36ea6efc723221213326edc14905dd37166e284709ba71b243914dcf864a0c626e5c52b006d372632b864d0bad371e27884c89b8b1dc43e486209b8735f46e0c45d0ef236fe36484709b77045c048808f1b6e1f04369818e9b6f21b44b18db58c2a18826d7c387084536763e0862090db19f44364d898a5614a401b486d90da248a6c0c09101260c846ce486d916624ec282886c911b0af4700486d9b5e1dec3c588b3127621b427388f10ce6024c2dc90b712b521b6339895b1b5e1dec3c58d890efe1c9c3198091012a024c2dc8d810b3a16942d085f310da25341848611111a36ce190865a9afb134c6be4db18ba2037a6d7c8b3127636946d6c5050a3936262cf8d889b53048c0c74da78f161bea6d2c091012a133c27289231afa242a6d1c86d0b4a256a459c1c51165368631e85e30c41367e3e882c523ce0c226cec88d1b370b141844d9983b2093a6c2c095012636126c9c8510f51364691986209b1f1c8c6c6c8510c41360604a80930b7236026c4c095012616b44a6895b1b0b148c2cd4d818b32256a6bec45d099535ce0338751238e457c8e5800f041935be04a84330d7935a600f81fc9acf01640574d658d1e431c1ab90cc9abf016c1004d5d9abe066c6ae4d5f9abe3e5c0d18fd09abf06840ce81a51f3535760cf819d1f55356e1d385bd8b7a01ea3d8c0650f62439409e4d578c2208026a8c04101da08b41e7807a9a9b01041e183a71a9716f403c4d47809a02ba6a1c02502f534fe2a885c49a7706848f64d3981d2011c20680a48e1709643854d358aba1832696c5310c190d7e1b0835f0c1934968b0820c9a430d6c1cc4d1d8b9e19ca68ac45d098934460e68cff22c2082a686c3d90109342621586bc9a0f03e48d14d0380da06b406f4cf7853a0b0267ac67f0a0a19da679c18d1e2933be07d8167809e059a675c28d03a2024c0338d5699cf13443464ce3853e0b0266fc2912395336e274865a99af0b2c8744cbd836232f266ac3490749334602f8398999b0d6c1ce4cc9841a005c1d34cbf850e154c2e24cbd8556434a65cc2c5060532d63f6807699630f6c8a24cafa23a32ae39b83448fdb1fb434e4ca786aa0e62651c0350735327e32b864d0bc13276143855321d608320b3c1672321326638782ba86030c0485c4c95a2c20ad2648d1f100f532362218c8986aa0eea642c19b0fb12e1e2aa8a8186920e9a13dc44301bd09de13d865704ed27de86e853e910b0ad48b386f88fdb46843d047e186aa0e72385c285039e1c2c121435b86b60d6430647dd80ee458c37c47db8cfe141433947d98d3a1f5e8d091ec8fab013c8c847d38eba1c52373c6e721c604f23e7c1550df11cae8e9872a8f9b46bc09e47c5820204f23e1c43924bd0f9e04783e686a7019c1a9468980d21a223dec19522991bbe04986ee8f7303bc6ef47b7885649823dac28924cd1ece1498d4c8f6310c48de469b8c561a6a3d5c09921c11e9602d90ec8f4718d487b4137832a04da3d0c19523651e7e2148d888bf3023c2fc47998c6247a23cbc62b214d01ee031807a80ef018c03b407d80c601f203cc06300f101fe031807e8b3b18b42ce45998c5a16622cdc62d0b35165e31685968b2b18b42ca44c98c5e1322262c62f0989082e033820a814b023c05242438126090a0bcc09102f10ea603483a8874f01a41d343eb812a0faa1d2c06907490eb603483ac875701a41d5420f80ce083a109c06704250836033820c827b019409e413b80ca04ea1f4c09507d10fb604a83ec87df02541f746678c56199a181c6310605132e31784ca898f18bc26347938c5e42a2184c63106110c1e3188306860b18c418246698c5619a20adc06d02b51db63e2876c8e831f143cb47038faa1c0a37fc7d50dfd1b4e3ea86d280331ef400c46bd8f9a1af2343c7cd0d0d1cfe3a0873e8e4f1d04393471d8e82))))) (q (q (q (ReplayFast.packedGroup 6 0xb6a3ffc07100d61ffc23e882f1c991ffe0358f770ffe3aec1e490728fff3ddc03583c70ffe39327bbc0710ffe3dda935c61d223e0b5a934c1d106a5474614691d09a230874688524d8fbe48aa916c04507cd47de10d91f6a2e300a400d86130c220e72358c0830d6143f626990fca10745c4266507d88fa05ac916507988fa05ac09550539d7e0f0475a50298bd20b5a7c5c06b1ca63e2c1e88f8ca0433d5c0c28ef0926b480c49a4fff8e9e471c87191cb001a47b2764c3c11d913ee68e383ac9f5b148c2d0853a9e73149c2a34eb39d663a82789c16b05f13b4e0b592669d9f148429c4ec58786420a73cc3c91f2537c688e82da9b6f065476f482f9eee0f247be481d903a0f3c1e1906a903b41741e4906490130f0c83047ff804a006c098451780e201ac73c85171d6e0f4483545f9831a060c7894517903a0f3473c83bd0ffe01c403685170bf249a40aa8fac874318441d045f98a2e207473c806d02ae05546db4517903a39e4226844f0a2e0f44038806f00da006c01390291f723e3407f87a10d7e438c35586a319fe0cbc7ff905303fa095c13985f91e711fae23084e91be11ace30a86668a2f20741e683d11cf2112c226844f0d661ffc0b588291012493431187c10f7e19b485187eb022e0354062807100de01b4030851708ea203430984e908fa41f47d6842320423b0c83c9121105e19f4338865b0bba09d41604ec38526369240ece7900d601c47678ec50896113c40e814f02d6394c035807100da399c0ca80ff00de3a6406a80d31bf20a5414682931da63a9c761867106820c4c849c1831ced3b1603580710122350c73b481d877a1ffc0388e7900d612f40368e67089a3b441e58ec724d2394c0a88829101215ec1c7881c9cf30efc1e383c50896113c1de80d701a601bc035909324ae3a84765926b0a2219f42eb8d430ce239e43d98ec4a4d700a400d85af0b5a0e6a934c16b08fa12f2933c025003604a28b9c19b22e5350e0698d428d67035c069806b0c6614443595265a3b61f02931c1f1244145ee8bd8622a4c338d492fce31030a391a71ac18d030638d292ed2471d6d496e038806b1d6e0f1475f52278db2489a6adc017000e356a92bc07100da01ac73783c51ccd49561fe839ea4a316b42a2524f86ea1cbc34f524d902e11342d788089ca301c472883c7079a3e02728c07100d6394c1df8e50a45f01b4035922ea48f0f1c1e6905ca4831a748c183a4a12701c4035924121260f447675241878e0f1476d523f8b6a196a91dc11f08e935361a48d4ca46f455c16a522f9e8a3934036806b1cc705447314f4582aa055c7a246e78dce084a916c025003604ba913c0d501a601bc03682f305e20b2c1a05225868a1cfc3f44eb384363aca911c8cd100a071c44c521f80e201bc2e4856a9c930f247de48a78aaa39223ffc4a90ffe06f40e288168fff229c0df87fe9cff088c73f51b9823646e290ad0ed0999484e037806d06720b2c17a4fdf80de01ac90992151d0f3f7c1128e86a42b01bc035821f04563a72909c06f00d63b64817821d2001483e110821d1fd9482610e8ed8a40701c403792018a4e15a2870c65321c147fe351874f078e0e940048078a3f3458c09d51f7850e0d4a344c689041947ce12a824f23df0b2c8f5c321063147a60e68295041932466488762a3cb013407b80849963014c65851df8e8e1d6286fd0df0775477622183ba9a3b19f468e51d986ae0fd28ebc4c102f11f160cd87c4909f01940d1884ea3ab119c1b2860ca39f0a3410945df80ba11f41cf45db8bb619242ef51cd834204f28e4c0f7010d471621f836507e9470637d878b0b291dee3c5877aa37f359486851bd8ece1c4a8ddc11b024627a28dcc123101946de2e48672a36b185c30e51b388c218328d8c5230a7146b62f385e921ed11b62f8846d0a7d46ae29385449247151c2a2805f1245469e26884f1098946961be838d006d05f600f817ca347401c80b8591203d467e29383b50ad14666346910905a93496692807aa31f18b44494fb18b92175a782c3250ce93c067d88f0507fe3c027d8c403080a3ec28c6c28d0d7944c62739130a30f1dc423751058b5644127a9cf53030a3baa8bdc7c1223a1332898c5af226145d616b91718e3a1f2c310516f8b4621ca8b6c4e309ae23a28b0c097003a026c016820104fd456e04b809b04fa09dc2da90b6a2af1e1c38c5153830a3b8a8a6c1671e1945268a488490ade21328a4c5770afa253a8a3c7172441450e3e0911d24413c4678682ff1e2144e60f681f5109144c604e8097083d44a6291853a9e1b3c340c28f0d012e026c0c18ee6a20b169447b51038b6a0802880c3e30b2943f622e8470901f046c091880ea1ef11c4878c2d721db1c743b950eb803a00b40fe50e7812e02647a7818d1e1543866ab827e9ea31bec3c385389e1b025c04d80991e1a06347a850d38f16165a864c4890ced430e293860ca17b09fc85bc01d005a08026d3cda70b2d3eae31887029c5f18c47174f11812e02647d58f10a167117427890bea1530b1486d50a789e2131a3b5c03b00f21dac2fc4f17831a060c78b50a188ba36fe6df868c9fa3242c2374f119eaa06347884fab830606147764f9b8542077c10c4f97879e08ac29a8a569e931f649374f478536389a78aca7114c20db45284e2f8b4a08ec3e891e70605) (ReplayFast.packedGroup 6 0x8dc04e83df006e05ec1c9805d0bae191c94a8249061e4aac6e183251f1615ac2b282eb1eed3e2e2988f8b0c19370e6e192b2a52b4adc124832525760d1439b911d0cda4b142fa9294a58b048c2394f8b88b611bc7c58772a58711a40a58494a583181c0a58114a56f4adc5be52bf88d2045295cc4f12499457604e90c70052457495c888d066e092295ec5b90bad370e93a8b85173e370c09184f1030a3bda124c24b049247ca95cd0c706ae0d942a2824b218e008c10090c7005245741908281013a092405480df25720cdc0d952bb988230fc6118c2d186629d4278857d24994ae61258249035a47ca95ac6810bc14aae95a927525550f862be83e0a56f2e9c5c98b9b17122924278812303e23d9295acb7d24ea2de2959d297256316845c74dc3824649d46e18b84a55f192c2f0478d8eea1e324a6c60f12991cd608e8734a55b008c100515da18e00cc0bd81a706c64572955c1c518514aa6342851ca54f19f433b52a59b36444491047df8fbe1882951c5250b761672950c1d90a954a7e29b8472a53b0e4c7bfc1fb0a953dee1c383dc9eeb3dd47bf86651ef54a6e2f982d6a533442416b52978c5a49d43468de7185244242f9929582460b5a949c6151b1d36960328da49bcf18b46f35291864e1e62947c62b0e061f04915528d8c2a42d2945c12305b54a260df89baa50f0f6c0b7528582464a0e23a9281a1da0b6a464c061119149fe0ef82a104a949f60848130a4f70a642f052758c5a168493a527988e249de2fa82d69b3f18c46cf52758a46379a939c62b24e318546c85233a466188a933c25523ff0a942ed45998c5a16628ebc1a70929438632790e0a36703bc8ff518181ea0aea710c0671c411ec60d187b09a530a3c6944d3f886e34fa64ec223193941e63049078a04f16848134f81808a3e02728c3c91ca144ee0cf91d69da7184c8d94dc789a2371a724c6850bc1383e2d785e08ddf0a3c37747b781e61eda3dac0f10f6935ae2138ed29ac706ac7244d61835605ea6aac5a11c1d04de03281369aa7024404a8d6321de35840498d5519f6354c8c08d6b0c0244ea92dc63502fe00cc8aa80db218e06a4060426d854609b28b7c5ab22dd463e318918ea36f19f48db51c9809a472292bc35708fd47de2f884ca992332443db51cf8122024c6cd513b8aae15b443650c58c5618bc498509383ea099283fc11705b523ee37d875b082123ae16582ec91cb239447584ad11f541f62b981ef0b5224ea83dc031003e080283cc319063e0c843724d9380220e926adcd930c41083e6ad820ea0ab18242b450538c160bc2828d16300f11a266ad8688a09f11140d886710a21411e0e891cea06b016c098502786e2383a7fec3c70fd93f7e29385648f4743a413487a29faf048c5df4fd586e20dbc5274fb7839a0a4c1054d4781ee351a79bc60d06b63cd629780369dab185489d86669da70d2c1ff83e88dc3077c3704e999c5a0952735c6730681392621e85109c8b16c41604e1f804604a23f7c29b04311b6e14480f52189145e02c80ac855f471c1d2406180c20abc28b806b00c201b492b8e6a8a2f01b41e38e48878713a423f406180c2387c17c8061093646e41e1432f8cce0726852862081ab07348fb4061855e0f0c06a832f1c8a0f14037806b1d42128c15783c301aa0cbc72283c50852053c07f806109520654079851723da1fbc4a191af1d8637e436d8287039239e634b86229c8b053c07f806f00d63b5474e842f069a06548f686c724520eb42aa8ed8865f0cbc1de80290036391424e83989c8b0cbc1e18415031a0354157806b1c860f14722426d861a09b265ac1fd0a950cbe73c80d5855e0f241e383c3029e01bc74c902f01aa03ac1e3803d01fe3f7c65a40d5865e0f1c1e4905504e6035274cc3c70792063479e4e85831a3cd2733c67d0cb5387e0358e1f24b63aea70fc2af07920f1c8394d4381fe47b268cc1a323d91fb63f683cd079e42423f6d07b07a241fa197c0ff065d145e2898516855f0abc1e1815701d6034c062807100de01b4012801b031a060c3f690271f6e3cdc7ea8195015a44bc12b82fb1a8645a41358ffd208e33fc0e6828d1a31350e03680711f6e01bc81390511c3e3a123f6c3c3055e0f446a18e66865f1fb41974e858442459270fc071004a0a1c149828d209e387c81a4e67830601c47eb40d581aa031416042af80d601c41e1818d055e390228bc5150a2d0abe035807100da399c0ca80ff02a247b4362870f018a006c0568257055e3a1475342af80d601c40368e67032a03fc0a891ed0d7e474c0378e9901a6009414681d1055e0bec89790929d0b031400d80ad04ae01bc038806b1d323b4c1358e851d62086c14380f1056d3b4e062801b04de02b2764c60708fd207625e87ff89d2118423f43c387861ffc038806b103a414c75b481d8ffe0f0c769881c9cf301c40358e791d8e3b341e58ed09cf3394476583bf1db139461e28ec8903b01ac7288e56878739e41e783c30ffe01c440e80711da63e327c0c25f014939e603887ff078641747698f8087871ffc038881d0ffe0f0c1e48e7902d63e2273cc7ff07860f249338f888fff1ffc012801b20f239e27c5c73f068939e683e8f8b1cf201ac72b507d9f1601ac1e383c51cb53e2e038907d1f1549b635d874908a941f683e87fe9eef181c24a482f8e3a)) (q (ReplayFast.packedGroup 6 0x13842cc824926164a2c09184e107be4cb4609862d21de0f7c95d9337218e0d9485985a50d1a1f44884876726aa4e1c2dc929b0b294e1e2b28c4f1b82318a996c1230c5a138432686812576168493a868d0fa208dc8848775265a07d416c82c321d205c46be936d989607145c5532d95d63e2c57a52bb8c5a319c57d8c530b4a4aea985d36709c21664124812321de0f7c985936d26594e160fa9302a65b18b462a8afd08ba16946df530b89c219343408c7d046e4b0c983c2cb21d24c1c0bd52978b4a2ac2859cae51b822bba2ccc68f07f2037401a80330b32093c06d80cb01ba335c858c64d216116661fc835706ca00cc34780db09c20f7c1908cd7046e4c2c8599327055a09a42a592b324ea18b499a8c1518fa2e74629859908ba42fc33290c0a167048c27083df0d0a1a04859932d0b46306c6028dc1181d42ce2709275182a31f462990b3252d4c2e34783f90066036c1908cd706ae0d94985530d8d0a175a985c3df0a8a186c270823724ea4c326bbcd7726154e0e3048564a70316e42ed537fa1e211d290dc7310ea11486290861724354df633e8672a6f71c0c3e0933e9b9715342a383931b95446e31e873f0e3a0b542f982c31bce165411b85b9062e176c192911aa6f3099c0c682daa6e307d49b85377a2ae0b6a9bac5a124e135de6bb85e0a47b48f42f05373837a28029b8c5230b4235541b484230bae178404f85b9055a165437e8266a6df15ec947536d89c24dae1ef8c12a6d316e48e053678246138496953658c2a18b46c853638c2a18742be8a20a6c316e49afc2ad0bb520be417863ca6bb1bec3c59354a6b707ac79c533781964cda9accaf5038a2ad29a9c5a126a532d601a802319694d5e06e80cb21614d5629285bb0b29304e95e92ee95f31a042eb4ad195f216a42d38ad095f32be42d58c12a6a716942d18acca4f749ec12753378d020374858c2c1264d09968588264a52f4cdc94b4cb586ca0d5c65a535189c213742718bf2a69f015c057534d89c62fe29a5c6171b214d262dd93478aca30ea9a2c2ad0bb14d0e2d0863ca68307c4526533f8ade46d299ec5a324f318f438a871d0ee249e299dc5a31b214ce62fa8472a66f168c2d08c08a66b168c2d08c14a6671254175856aa66316ec977532f83d60b527afcf5f030a3bea996c1231bce17c48a5532b96e607146075329a5c60fd2993c43f0bb94c960f8893aa64719f498f53218e361c743b8863d0bda11ca98fc3390ced49de93b8472a63b2dc40e28c0ca63749d498d83710b4e048c23a87710e2a18ac9698c80a6374c4c60b531997364c5e0e28c64a62b0714604530da62a4c349898c78a61b18b42d18de70e2a17c43b8930ca62b3054989c12325a545762d1915c9217242c23a52d3a35a4b4a988c1231b7d4c3e31a82cb1be94c360918470a61710fc2e95309a2d2153266bc17b19ad4c1e16591d7866e0c5a124d30701b6431c1b1824921de475c0d68494a3af0c8406d90c706c643bc8eb831aa60f0c841248cd721de4b0c0bd5305835205ea981c62d0a46168486e853aa6030aac2ee52ef8c5a148c2d091c0920b22840e289049b6718d46d9510f8c661832548c5810aea2a420f3d2f9221e4bf401484e908c2127492b81e503ce4bbc31f8ed2a5eb071497a52ffa52a188297cc24b013a00a497e909d25f1495e04e80370252495a97cc4e904964bf497bc02921de127497c92f6a5fb13a41c892fb8156108a97bc12925ed4be687792c2a5ef027423f8357258600da97ac1bd13f94bce0bd80db218d4bc60e28b9ca5d32e740e28c66a5cf2e9496fc1c518e14b3e33d867691bb018446e489980c2226294fc06111b1452e316868d1bce4424364851f259d443e018803304aa037486340d7822e0b5a014c02901ad31f693a8c7c9cd749d46294dc585f235d206bc0d7218d2d3e1b290c6849309245a74b518c6242a25a7c23707be4b9c7358b5124ea452c5a78b2d186e05dc6cd87250efa371c9458c28969f4b9c7358b5107be08dc93a914b07be08dc93a8123221e11747358b4f25be2d3430a8dc4a297452c93f90ef046e0f7c60f8b3718aa048c26687190f1615ac9518c4e96a339ac11b83df25d22d445978c4102ee366c392877d1b8e30b4945c4e725512d469738e6b25d2452c93f823725be2d42885c3272456442c65c4b5187be048c887845d0c5e43bc5aa8b5316964a2c3e0922b0ade15ac5a8528ba23a19b4381929f2515443e0bb8d7d221e366a977d14b0bad4bb63b8879aa5d308dc59d8c2318be048c97452eb899a447c91552e9858a0b5c38991e719720c9c5c44e6ba29619f433c82a304aa00d486380db1cd547de3e88de70eea47da973d2e104aa0374972d0c725c70d941ab8544a5c3079c0ec8546a5bf1a0493d868104aa00d496ed0c725b710fc2eb51f3864a47ca96cc38723554b5e17792d5834e043c0bd52d38c424b463e0911d0cda49e2967c5f305b211cc0f583690a9549969328622a59b1f0431152cb8e061a343e0910920521872964c43f23aa431a6e0cdc11f154b1e254812ca58b242c23952bba1763e2a95bc33705dd4ace3078635059647528aec5251bcd09268ae843f04924aae32585d6a52b37c43e04f8b88ba469a6e1c4690c19092621f83f101b6035c68e92a90bb643bc961826b08460da413482ad0c6a0c844a6824b21de) (q (ReplayFast.packedGroup 6 0x4bf41908029013a0e3c6ad8423261209e40f581f9213a11fc08b8ba30c2a4bfa5d1cdc105b61c743e581c5174537065478c6f0aee0b6c88f91b495b70f7c31d84d709ba37046228615071e4d6456d8c46996b072427485af0c2618d465a830b8cfa196c9be843f218e19dc18591d4996b07248a58cb5182616649b285a5252e07145774b9f85963b4a2ccc599173d452e27492a8996b072427484d709ba4d8c609c4e90b5e304c1c78cb50c9a108c86380dd0196036c8a580ad003e335a9b1d2a91889370662a8dc118994a666c8868d0bd24a629acc5ad23552e8e5d186170c414d5e29581f90a8d4d260df849d13814d060f68a86a6334ddc6aa530d823626ea94bc5a1252d2bde939909b03ea2bda94dc2cb066a0c5a8f9c4e309ba303a604c4dd1811373e2d092729b1b13742718b6c98734d04981857d149930262718c088b330714634424980be016c23f41c98b3207248f985af04924c3461c929b187d30e62cc81c923e609246ad8c390c2e4c3461183df18261934342867d185a31041658d8d0fcb13c43bc87e51b8e44840b88dce849347cc2d785990392308c9a484d704924c629a4c599039230cc9868c3f26924c8c620534995ba16a46119273099e13449548c2ca61b16640e48c2309ae4c348f9c3f9269247cc959c5ad196947ce2cc81c907f20d941b18c33256607242cc934915ba2fe42d58c2309aa18bc8f953498b3207246118bf909aa0fe41ab836506c618bc2d893490a8a30ca9a4c5a723e64ace9508c3ea3e71a34428933f187246dc9398c40839347cc95985af03924c6699b9318a68f169499dc2b3218147ce95985af03921a0430791f31b6545662dd935522b2387257cc5ad15f14ace0e492b307f14cce61384d517f94c6e2d185a117e94a863078635059618328a5d2a1049d072699181c8a237135c26e8c1c8d2f1a5c30e41c9a23607246e0c5ad0d0a452a0e4c59922364c3c2d683df1ab607246128c43185e30ec26884f104924c6c2d28ade9ab716b487785271fbe151421f8381218d072699986150b320f7c0e4863b1ab6134456d8c2a9ab718ec30a8c2115b7356c9aa41c98b5a166412481c90b4a49ca0e4c61515ae2b6c56a84f103923702999c5ad0c5a16648778c27186213441248cb515c2431c2d2843f1fbe4d2c61e530f8b5a4b8c1fc51a78b464c6a88dc59922362dd426b91a70d0a4c3c99985af26d54cce342868f01ba032c21f93278bae39142ed511ba61e469c34285992236309499384e709ae16bc2d0862d0b320f7c37d930d0f0e4dc456f53279886309487783df0d1e0fe45fd843f06ca13549a492eea2374c3c8d3859925161a141ef868f087e446c26792a8a61f166460f8c37186a4c3c26b9272a61f16642cf863b0b4616949938bf4a34f16648d3930ea65b1e4491551a78a46168431690ef07be4cb46128c43185e13c4268931b1bce4bbc38a8c3b046e16e43be8dc7234e05c422d933326630b2c18f532da65a0f7c26b85a10c5a1c543be868d221236442f385e90996060c16b532d8b4218b460e8c2709ba4cb2709c5a11c2646c2996c6150d1a214430e857d14d94c3e2cc930f0b5e18b460f8c37186a30a426892710b4a4c9e1248ad8a61f43bc1ef868f07f210fc1b18365264e16849878b7517022ddc278931b0aca2dea987d3270b424c3c9968c25188630bc278931b268d4cb62d0862d26624cec88dc5a10c5a1f44346876710a2175c6e4911b0b6207d49b18ae0a61f1684323932d184a310c61784f126364c3c61d532d8c8e4c3c996533b89aa13445f9533197e2307499d8c26a65b1684316932d266230f45fb8c2b2677185426d8d90a663168431686170ade18743e087a70e064d542688c30a65b2fc460e8c271842136c99853278c5a307c61b8c3518522fd430a84d12675452e8a58c12a6374d548ac8dc08b334c8c2cc51878b521c0a3cdd1870f35304e2d68c12a6334acc8634a1b83ea07c450d530d8b5e0922985d0dd236116662cc86570b6216bc34780dd01b60fe40198035049e335a95dc11f08e14a8629592a0a1331c7484c529b996a431c21f8af8a3e7133c124514b8c221a141908db309ce1a3c1fc80db264e00cc1b2835719ae09a42a550b389a6137c60350a18aee29ea7c5c5a50e2937062dd86190ccd316622e8fd09833047c96945998b32306462c8cb5218e10fc57c84e107be4d5c3428f8b02464d9c62e8dc118e13e2e2709313190131662cc84e11832048c7c590a10c56048c27083df2166316498c50b3a66e4a2c34750a189c2048c7c5862b26ce2bfc63c8c5d0b52428262ccc5915d237045794f8b98be31ec580862f18b307d42d4882e9833166427086350642092434783f901b600cc1b2835719ae30642a58269264e1a149898f8a98330c84270824907f200cc34780dd01b6335c2cc817b006a18d460c8c591f161a1499382ad256618ac60b8c79174a169c8f990c09f1713ac4a692e698b30f7c2cc84e104921a3c21f8c1902460c841fc803301b6335c11b930d0c364c6c6288dc118c930662708c5f18f63064317845d0246169c1b892c4982732d49ab90c68b3313842cc82490c5a43bc1ef9367182632d486380db087e4cdc9ab8fdf0c9a1a1485993590b4a1f443ba876726aa31b47c58c58a167048c2708c61160611742d2914b046e4b0c66b4c13a6ce) (ReplayFast.packedGroup 6 0x1174269937c86cb07d41b24ffb93f213544f04ff785f20bc27f4cfe91ff616447fb53b98a4616529dbc3390dd14ed619c8cf4988318ac3168c40a7630dc49d853b38a0a46da9bed37d0fa14ec61b78bb6a75f0dc41b78baca16b18b426a90b48393072429d53ad8c1a3cd62968f34870b16bc1c28418a7570dfc23f53a981e60cca3efc6150fbd19ce276867295ff16a42d08afea59b13646d08703160214d496653a781ea114a9d2c1f51b413ec633e8fb0a74719f433a53a18ade15f4544539f8b52168456e47bb8cfa1eea9ced37d0e25373e1658dcf11d516660f88598a7371a049ccc2f70c4d1e4e2f38792a72f136408f882ea72b148c2cb530b8c5a4c2a9c9c7070f394e461b79244a25348dc894538f8c5e18b462850d38df6148c869477b9afa1dec2ca427b80e209ea976c47325da46c28ccc1f523314d4e0f68a5695a34d4c56850dd8c5a4374813538d80aa04ba9c5c54500be07f288fc635223d3e2e3168f8aa14b18848528668a71316e42768464a70f10f4347538588ce18329bec775098d44561b5844d222a49129bbc62f0c5a300a878c11f21e243f29b8d1a50a894dbe02f9135a26a0e629b5c6e105c20c5a9b2c62b0c5a32029b1c43d07e919ce2dc8672a6b7047c87e514b8b9e175a3a1c1d922951a1e343874306e915262938548a66f0ed42b25323898e4c262768676a60f16b479c475b8b5a151a207c45d07c60dac226846f081e1d6c3b7530589da46da97ec5ad26b51e463c88620958f2b1c2d585a315b92b1e5fc85a5158d4be60a482f4a5ef117485550c3804200d41cc50a78c22430a632c62d18c936866d0871d05aa17bc2f48d90981b11748534acb981a168c2d28aca981b30342d58af294e729cc2ba857714a1426e23787730ee21c743e4909a94e72f042c08a72a5e718bc3168c22a5b313642698c4aa5330acc1a2525798961174617480580c22012912c4d118491e3626885190f1a1322169c461221d0b4616882d3006d476e317862d18b936863e58da0a2970a64127511f862e1b9430650b58fa21dd48554e678c2216b473350b18c2a45d263ec45b0bea31f2814c5ad129939ae91286689b8314ac29390de9ab716cc96c4c7d81ae11fa632c62b0c5e317a62cc2cb06720c625d3c2cb06720c5a580c62f18b12b6e1ab83f888cb19ec33943e1a532178c2f7917486cb48ac0f3d0b50f8217cc8ed41c98bd248da014c1c9005211940f381c907f20d945cf431b85961f92185d2950c45079e0e484e90b5e184c31a830b0636072456d92e703922c042d792fd07c20c6c63e81e71b822e9c26e85af0c2a319263ec1c9160216bc97e83e10636312463984d70c2a079c6e08c659ab63672609c3250d2d2c06609831b03922b6c6328c8118be31cc63d8e6b160218bc26887030d1a07d43e09109213531969738c6509ba126463e4c658c2a18ac62484d715e631942d48d90982716bc0e484e9071e304c19092fd07c242c497943e1805202741f0824b213939ae58085a918f535562d88db299af169c9394cb58b5a153249dd157127531f60e28b9b15662d942d4936e974f07145d34b9f8c6a2e7a56dc0290c2616bc2748adb218e00d4019802306c612cc92b4adb8d0236cc99b431b8392126c18d4a2583ea07c45124ab78536176218dc1c900520c6c232c4e5095e452c1fc80350066008c1b19256863711943478d1d08ca1a3c56d832107f200cc06d831b07be46d466b8237196a49d499a8e6b18fa30546338ab709e2447a65ac4650d1e10fc56d80db07f200cc1908cd70b620d5c1b28363004600d40e4854b04d2177432592f695b72b6c232c1c909d216bc18d902908ca0c8497c83e1260911968da85af07be4bbc93a85b9046e32d42318465218e037406580db19ae193416085dc996b0f7c8da9275046e4bbc2dc85a10c5a1a343a08cb506d23554683c1f503e228a265ac4e90b5e11fc65a864d0846341c2ee5029839216bc81492f907c20c8427493059b824bce65a847ea55731d40e28ba89b830e3c6e051b589ba135c62550b18b5e4be40e4502983920c6c60992e89b9f1b8418b4cb585964c1c08490e8987343a418c82a3049d2e8e32a85d695ef0c8466b4a238af628f22ccc1f514450f86305846521624c1418e431b87be16642d0852306361a3c1fc80db196a00cc1f08321156f335c11b8de687c30c6c1fc80330d1e036c1ab8363006a072465a80dd0b32093c2d0862d19ae1964814431b8392452c0e48599264613a429185a10a6618b41ef8ba31bce1c5497782370efa16e455b83211b82176c1568af7187218541f08a43148213c46e3869b02e20c9418d4af7a052430419290b0956f2e8c6e78af7038a2adc9c284990af62da2858c60b08c61194979831ea0531a34884847f022e40a46c84af78b4218b4346885122122bda5d1c5230b42135c26e8c4d0c2a0f8453d4599805207242cc868f07f22e8c01985b106c6008c01a843f255642c288fc5f1217d42c624e9256996b133c26b84e309ba4aa45ff4ba38b322b6e1fc80350d1e0374127803301b6032c66b8657216116660e486130b5e13a465a8db30d0a19f456d92f9174616646e086151b3a11846ad4dc1864216bc1ab8415218e09fc06d907b19ad356e88e86d309d2108c23f809f022e0b5c0c782c302e20c725d1c5af09d2184c6d9867d0d0a)))) (q (q (ReplayFast.packedGroup 6 0x16a413393930a7d52961e783d1079237fca528e0aa95b0f1c70853418b4e0722577c4151acd2896512934115dd52ae2f982d4a953063466c54a7824627baa46c5a92919529602f9498a947048c5de54a1882a0e7a6a5c0ef1a954c2e2d0930aa93f36c43ed549d8a1a3472a4dc123185d526630886130fc1525e0fa8a0aa92b125424c91dca92718c48605491822e45eaa47ce2d049d3c162dc8f04a91b07d40e44ca38042328aa45c1770f3152262e486e9236e1b641709487890e15aaa42c5c9266d520e374897b2902264c192833913724a644d254818b623ec2a23c1f10391506e2da8546a01f511c01b450f8a1e19da7f1c1ab28353ace7f18eb31d153f8e7f18221043a3fd27f1cfe3044e403a255c39f09560e6a163c2c705ad189631282f8843708a410d8ea0a8ff075c6af43658c2a16a41b251df89e21aca1f5c34b07d6477c1ba547da7fe0d5c060547b8b661532787c18d1e1d3c2e0c681831e15416682c85552021493e2aa945ca12b01041a58405249e423e071807aa11b065c07986baa05b0a9412a47938f263fe4826821b20391e4e3c98229043e40323c9cfed04463f72333c4f121461dd43c98666a05713843815025a04a40ac84685572129409684790250aa240b2847c5550aa6423a7a7cf4f1dc951e6091887e9e9f06147a74f0f83063c3aa3bcef9030a3d72a3ac22d00fd51ce01f8078a8e3449c10c546f9c5a0932a36cf93078e3e328bbc28922ed51ae92d83faa8d30d3421783a6a8cf00ec03c54659e8205547235111a2220c12567c541159d518e0a88eeaa8c3014410081fd28bf16d42a2545d9ae60e9ca08c011002e0d4a566cacd172e06fc4e14acd838a06f450245c58b4a17120f3c11725d507260f385e50391079e0f3861c943f2b3450f520b884e114a567c05f04052b36a088ad30aee15f42c08acf159a2ae41da852726b2482c9835411943e126c2529410a4170e349058568a8232ae42bc857f159e504456654098a5a0edc2b4521f89ae1c0a858c05f28113d0e2ab855320d5305e63c85a7182d0bf603182fc9e0f026c04b82771061350e0d18d429dff026c15080de98fb10bc1a683a49293068c09e494382ae05547a149399e0e38cc1128efe919b233439b4935864a4c22076c0ed00f5245e26c92d292070b1485848cd8e4221161628304902f182417845f7a23a18c416285f70e06133c63e4735908a1cd44a18061094a233238fc71f0c391cd649a89390c2e018446684991206129c40b8735122d24d64a4857d12692526038806f0ad6487c2dc89490f2e0c94038806f00da15a430482f4a8b716b41c591aaa77316c432685d505013ede2b193e4830307340c08fb6a36710a48d9518185164602694c19d1a514e562d093b8a53b16849ca438589d20e12733c6331ccd446e270911aa36316dc94e4f818b4246c26f1c5b31bc5039e0738f80a6af16d49ab4b558c562d527ffd0ef01811f0e14b87c29d87019c761441d80ca3ffa20dc41d0caa106a6a5c3cd008201e23d0c15523660f1c87187a1002a00146a55173812245caa2cc051223136b633f8daca8af013c04254558b5a3ec2a29c12309995146162811b22e936c62e78db0a89f142468e523da47a175aa26c0532289512e04b809d084151260a582f0a88f4f9c6e154458c160bbaa21c3b92883172c2b2543f8a520e0c2a2543d8a9a151c29483989603134c580543b96c616ec5b254398c120bbaa1bc45d08e550d619390c0a86750b413e5431a13a4fcaa17d27f285a159a970d2e104a950b62e68254a4cf386c933542b8a561d6aa14c2cb22493d1613f8281057a0952131c23b04c5398e2bb8b629c9b3d147318e4ca84f160491951bda37a165a903d2070cd550961629416a53307b494c4b558c6218b45aa54238706118c23f5421a8422cd426a8b22a843134426d8b2096e316ac2d28b70a83f07b451a541d846e32e2831c099013643a282bd05720c619948334863a7b6176a3fcc7f9106201d44315409813a5022a0dc1b10631506632685d8a82f0c9c18254158186033c160541385da4be417c4a998b0215d454c430384760c0aa08c5ad26b24dbc79c540fa7b61762a06c05f0a89338e9ed8ce2a71718240ed938aa81708ec9524d69806235a2a04c357006d500e621940318e9501e8f69405801a1af2a01cc8117de306c2078c60a8030a8c12a53ffa18e03028acc5a322b14ff60a4912505de4fee1538218a7f30aac2e953f788820eea94cd29912be48829fad1dd0bb54fce9f3860ca41f16ac1334be997d215dc52f4eaf9d5e3a049078fdca7e307b491053ef96fe0c9c59853ed878a0f4475b53e7859a4f9a9f5c2df0c194fa6242860ca7b7032406585d29d5f4f6c75753e7859e00da9f2c2a9043144b689680c0a14b1854852432f8c2a0cba38bd2210b461c5a9f1c5e708dd4f8617c8592a7bf30441f18c4ca7bb16ec638440f8b46103a9edc22704363a4a9eccebf209a088480e53d7a34a4f5623482cf0c194f4e8278511035e0bd29e8c14905e54f3e30582eca79b37bc25e53cb864e0c0a757d00d241e3aba9e4cb8b09e22e52086c10b021a18329e3c44508864b0a9e2c2cf05d94cce999900d044a3aba9e1c8bd278320d42bb88b0a287450c91553bf8a0e4ef60a68494a667088c1168e92a16742cc99943f1a1a235941f890d6a777) (q (ReplayFast.packedGroup 6 0xb040fe823d844a08b41158fda845f059c42a822b045a089406780c3003a026c0168099045e22549988477058207f47ed82e11fd908be42a8167045608b40c588c124421c4c88e91e70e6e08bc11e884525220c9467a896a847b0bfc1a2422fa54a05dc496418b928e07144604167819e00b40c5822f047a08642d6872b231e1bb44b08855112a15e446f8e491046059c3c981eb12ce16b404b801d013600b40fe827d297647cc38b88fc9047062c117823d0dda258442a857911be259c01680cf0432027444b8f7b044623f4a5e8e9a8fe30b2c831472b81a2026c04c933105960fa49fc941921d108f6117823d0ddb1cac340862705ee1bb445a81bd10451bb600e802b025200b406782190dd91cee44788330af2129443d44778136026423b423d819e030c04d8099058208f444a847785960c7211ec23d0e760be211ec96710aa0ab411788c1019e11dc11e89610af21fc401682190132221c80a8fcb043e0bfc6579220910f0344067809d012e023404c85510aaa3c7c80b8fc3203e10bc17f85d320b2406433880e90806406c0cf83328e7708bc0678961005a08640b3816b0e751e0e0f591468e7708bc4b086ed812e026471a88a70bf1059e06180970132059c2fc855521ce060c7a74477845e258401680cf0432030c04d894f229a401c2aa903a845f062c98381eb1fbe149c2b48887055a1e0c103809b013211dc42a88c1045e1bb4918911d0e7648841a28895064a4cc223bcfdf0baa4d6429385690a9e034404e8097011a00bc015801d0136026431382f705c20b749ff90a708ee04bc4078e4f1c62392c7298e551c8e395c0ce828f085e0d340ba48878f06025c015809b013216b49ac93070b9207ac875888704fa19343228d290c4e47f417b82dd214e11dc6554d29819e03341a08097112a25ac46083272522061471e4cab901e497a3c1c783003a025c04d802d0b5a4c1c4ad864d04fa07f23c1c72b12ce030c00e80871ab623f42d193590b920e2c4b5891309be1e0c156809b01324cc444a89670c5a50d4460494f9d4e155474745f98bf24082443c097013616d444348979d6215547484887864209f23c2c09701363b9c77182591dd1080e77185351ddd062e101818b0e57030c00e8087097646420c5c2030e5625544b385a103161e0e460832510aa25ac31580cf019a030c04d809906820b2c831831d0cae193416088751c92383c15991f32181062e4b3885512d6255404b809b01324cc444a88c1064e42dc0c5827710ea0acc0f7823b1fcd062e4608855055a22544b385a1012e07c478d818b0f311cae39594c312c2172433e80cf01864c9a395c0c3003a1b641f7c16d23210fa604d809907dd080e04d809904060fa41f7c33926610fa610183ef1c821e0ca6185510aaa19740678097003a026c01680990db208641008e7b1d1e39cc71b8ea3039e09741f48e951a521cac37743e98cba0b8c3388e5f07d23a7a3c1c0cf003a026c0168099129e223c45a8219109a08040f892211ce239f473d911d05fe088c655420387de033c06682030f0625944478341116a0c9c067801d005a086442682011d2a087c741478384060fbc72085550f0615cc06780cd005a0d0410c885b1066531474a4783819e0334016895911160d04457832704323a52101c3ef1c82033c00e809b005a0264165831d04061e0c2aa878510d644e410c8e7a8f0b39042aa801d005a080c1f78573019e00b410c883103ea39ea3c1c01d005a026c04c82cb063a080c06780c3129e21bc0fa8219109a0b04280ce7f1cf512ae06780d10ba50fa604c8e730336027474d834d085e00bc00e84c10a021e143c191c719a60e941f483bd07820ff41cd8e9687df225c1f781351eee15a444382e1026639dc44b895512d624b442a857f11be12ac4a384f11d790fbe1f788979cee390406880cd005e00742888897092e127c1ce8e5111bd0fbe443809d013602641f78e751d52398475584c11cb90fbe1f788871c6602741718eb89c67221c7208e331cbb0b8c099892c9c670d34217854f01320eb43a8915f05d6411c73984c11d3d0fbe72083ef1cd91d6623e839c87df0274734834d0132397421a84c10a9e1d641f783e907fa38cca5f4759886a3ee43ac4e33813a39a404b8e33005e00741fe84051cca0e6c258839e910f39dc44394c682eb01a40748174a993471c1d3489781a203342508510910f04cc04c809b26620bdca648897298a222c41987fb10ee15fc43d84b5038e221aa62c01d005a080404d8099064e22bca628838912f00740168201013602644ac889710b653160f894c4a993025c71e802b003a06340948e4e8317062ca4954c78132026c998889512aa00740168855040207c474194c59ce20bfc73e4e779cee1ba2760d1e7108939de73b86d912ce027404d8ea51d7217242c88ec09cef1724170856a9c83026473b8097030a3902a61c955298315cc42a54bf91fa52f61f1892c895700bc00e913109560f726e5c5b31b9552ee32c864d0cae0e1c211854d22d2383a94ac57d03e24a549154ec989d20e3c7648de2a97318b42d184e30e0552de26e84e1165552d631d94478afa511aa59c4d709c22ca21d7c633075d2cd626b84dd166952c626e84d717053dfe2da83951efd52be13f80f9015d0b26164811905ad52b626e8702a72732eca568e2284cf) (ReplayFast.packedGroup 6 0x235c3ae88f290270b14983945503d6488438991e702ee505c471875d11fd1e0e45c895d260e51540f589690cd305dc9484239825608c43f683850c5e08e43c1895c84730e14095866928aa22d405982310b021fb41c2812b0c5e033c04e809b005a026410c886f11ae1d74479914704720f8c10f900905fe3f12334c2fb04621fb41c2812b0c5e033c06683410cd225943c1c783260d19a611880b30b021fb431787d123ce1dd438187e3070a04ac30a8177102619a445a889b28b6228a334c09d01320c9c18386690b223f3a409d2f71afa1fe419383070b2219a2209c5a321690e160598577107204ac42982310aea20f43ae883f07c6168c29287ed0c5e1f443b3859526aa16e442d87db038a211a095c0b3070a15f409588310fda4e942d085a910e504ae09580b30b62095c1c2857d012e007404d802d04023c1c13f82ad0fda0c8442988330b42104a1c2c09b12a62124118862f013222bc1c2888b08ee4cc443587ed064a4d1a1c2c849003a00b41008231012e026c1c2929910d609dc1568177119a0d12403c87b1ab6223a3fcc89d116a356c44d47f590fe51e4a1b4413a9260e1620980b3064a0c9c374885b0afa2562118c02b003a08c409880b30fea08c408b838511d21fb4494862d0b461fe40f5882e8ff316b405993070a9a24941c587f8870b02cc04e8793070a247c2bd88ca846302cc11887f5923e15f442142318462127449487ed0fea24023fcc57511951fd6091882c8f2716cc3c9412b825602ca118c2310fdb137426b916d2262246a118c0b3013a00ac00e87f9025208c43fa87ed0b5e1e4c1c288210af6201a3fac7f9092e007401581290fea06fc49f47f582361fd405947ed9026202c1f188268463027404b8099046233cc3f6482d8fda3c342d680d1019e025c04c862d0b22163c38a8f5f21b61a343b885f5058a442416d81eb260e15342e9836908e60fa443f47f98166203c3fc92d3121d1fe600e802b025e203c3fac7ed1e1a163c1f047ed813a025c04c82311eb11eae08d83e08f2713a41c7944a8f0b220c43e83e311251cee39d88ed09a223a239dc4d509b6246a38bc2c521e113de05988310afa15dc435930710dd104e8a480b2881f07f49834175a20a45bc50f412b915e15f441c40b3825602cc4168413037e251a059c49d0256104c059891302ea1cec20780b301a200bc27b812b01661d741da89552982258227bd1b70775103e4b3802f0056007401684f711fa251c49684d9081e1c5a3bdc67d0dd91d7604e8097070e106a39dc48701651bb62d785d689ef129c86f41758256104c4b3894712d6244c06880cd125a1444278845d02ea42fc47e4175922613c4315809d013216bc0ba84f70fe222540bb8fd90b1e4eea27bc0970056007404d80991f923c940c481311ee105d622e809d012e196485f841f11f904ae059802f00560074016812b094a437a095c4a9093604cc209801d005604ac4078f0d0e76030c04280cd0166033c04e8097011a026427b82c108ee122c24391b7068235743bd80eb02ea3b7c7798ef71dda38040aa8431045f0a3c6fc4175819e03341a08099159a06147aa8175045e0c9c3fd44f7803a00ac095880f1e1a1cec061808509ee02cc04b802d01321bb41008483214e0b0c16e875d24be08941168f688ddb00740618085012e026c13b877b0ff21bb43c2477b812e026492f475d8fea210487888428e770ed405946ed84ba096c7b14413894244c447e841309aa24b2209c6ed0e7621d489888fd12ce02cc1da88df125a0f8c2d180a31f161d7420883cb08251cee89888fd0dda259c9d9896b1182168c066802b013624b426a873b15ee225239dc32704711c5e1da88de8ddb0344496896110aa15cc342913112ce255447e85250b460f8c2d6923d0bae0fa424b85b9112a244c0bb877a8d2700ec2c3908f0eae1a9a11cc631012e026ca499147055a07ac13b422f80e6055ca324175900600ac00e80990252046ca32416787921fb2059c1670166033c06180970056007404d802d013208bc38b8225045608e4349915b1c8a1a044a6827f0c4e080417b812902ea1bb44078f4e8ddb1c5c11280c3019e08e4349915b0d02189c17b80b3003a00ac094822b1c8a2534016809b012e09fc100817521ce1fc4900873b013212c42fc81770792232a0bac01d005604a426780cf0166027404b808d005a026410c82dd05ca0b842a7935906d211e440786ed1e1a3c447708f591eaa3d6c7ab8f41085e0d340d0828f02e91bb694187aa8d271c5c06180cf058208ac1168063013a025c046801d013600b404c81fd0dda3fb47f98fc11fe23c647f3821905ca0b84217834d0792038c2a78f9d1fde0e9c0cd828f0d2508e638b822b045a033c061801d013600b404c864d0c4e0bdc11c8793058207f43768fc11fce0b8417f8fee8f27193431382f7045a089442e82710f2600740158129012e0264401811b1e9e0b944a1485d803a00ac094822b012e02643c988030236208e8a98f4c8f2700740158129012e02642fc83c9037a12944034239847211dc43b81bd0ff508e6115822d00c6033c061809d012e023400e809b005a026416081fd0dda3f047f88f191fce3fcc17282e1085e0d34071803b1f3a4cc47f788930336040442e828f047245f238bc13305ee1fd40de88388ddb033c061801d005a))) (q (ReplayFast.packedGroup 6 0x1dac20183fd056200fc03c869f0d5634e46858adb1a1d225e6ea8adb1bb9222e309888a9067183c419488b825a0634439487f8c1e21fc0a782f91bc121fe41e82b1021e184c12b888b0262008c02e889701c61dac1fe83f910fd225e308860f0c263374676822b0a6a29c49b38a929117344c0c68ce4910f10fc1fa48538c1e214a441c0e30ed521fe6ff84051c2d21ee30782f919b1214e17c8dd4908f183c6e2483980b2184430988528d5b00a422342b181d620f4356810f0c22184c15e82570562360c6ff919d04d2017c41c8ce5108e49543b542b18d5a043c30982b110f621fc66e818d206a342a43fc61100be0804013861304d2211c1cf83fd021e095c41c90350ed6330401e80790d4e1d2443f8183199521fe3db845319d210940d5813e90f7184c6bc8ccf031a33e443bc05d02610ac635686110c2609cc6bc80590562214e1ab94a085631ab41398d7900b2214c0878613057a35fc1588079007a04c467c42b1884e1a7435391830e921edc2298d8707fa121c1588d7b1ae2362c2a78555043235b2356c0410d5a09cc6c183cd10a601e48f886a70ec621dc42e8d7e90ef09cc6c1810f0c261d243db8d87087a1a3c05581311ac233e40c18d4e90a7183c429484d80aa04c2356c04106d2043c32885b108461ab46728ccf079a09a441c884700f21a9c3a487b719d22134222885d07ea338242ec3ff24152136678842d26c6114c1ff8ce08d5b043c12b883d0082183c4268d831a721ab48f8807910a7053c6e2484d8082184c41c80790d3e063435590351a72344a41cc613029e055c70388728fb352a443945fd8cca2ee2158c6110c2600841584143852a08946fe413f8c22194c15f85b1111a1d4c04b90bc821f183c0878f13021e184c09f814f025904fe41c810f020e184483d8d75021235640758d2f01fa321443b410f804a00ac2ff860f0bfa0afc15e813f05f2043c08a814301be06a41774143828620e4307813f05f2184483d8d751bc203bc019801f0c2621ec1ce8dd51f2e37a2087c60f027e0be4439810f0423060c6ac4143907204fc0ab8872827f20e4308907b01fa053c0a18191027e084467c8d23007a47b407590e30d4620f442e4211907200fc01881430bfe17f409f81150352183c41c82f5035606440a780fd0ca2191c30985b101d6147442693cd077a084403c87d91a8121367db85d68423050c2ff85fd027e045441c81ab0c8e0afc2d883bd257a21320a1c1430bfa0094015888d0c8e0afc2d888530422175a43dc839007e10940398033003e184432386130b620ef443d80790d4e1d2422983fd073e0f7243dc4430bad21de41e947290e7183c17c8d0490df048c4bb4839857e007c4358839003e216e2538086907332cc41c82bf10b6007c435816b1941216e15f85b110a6321c00f886b029e32dc3db8763235e216a435d1911091216e07e818310b635640878d191a5d216e30782f9028204dc0b68c8a909b184483d885b007e213242dc0ef0c2241ec00f825710b6217434e869f0d4e1bcc36f87490f6e38a46c3818d045633a413580af1b720ff40e7845308b207dc05f842709ba4bbc121485d82ae01e242dc0ef1a3633e468b822b1921214e012802b0bfe191c2fe90d5035e06ac08a484d807a33e241ec2bf077a20e4426883d1c4637fc70583c9047232ca420cf9b1e8e09fa41ec853016620f44268839077a194430886530c8e184c15f82bd0b62175c6598dff294a0e5c41f827f1082107a42ac2f905dd214e41c8e22909b20e442683cf1c45213641c883d1965212630782f91941211e01a802321c1210e07280a4907b0ef441c840f1bc120e61de883907960f3465d840f1bd120e61de8839239220f441f8e0507a232a241fc059293120f69c983c507a232b241cc6470b62175c1de86510c2217fc3298613057e0af441e83971072107c13f917106ae10fc3a9839d004220fc12a48418bf617fc329807108860d54a4c80df23ba0084a17883f9fc600a241ec3bd1c0a0f44654840f1ba920e632886110c260e5c02f841f06ae0e72419c613029e04b417c81571a0920c66fc841d105b00541d2482790263fe480e821d1d7d204e4098225043e3a02409cfdd04563a4a18ec31d03520c5a403d33327b11fe69c581fe8feb087c1128e8c8e571cac0df81bd14851cae4bd81c512e11406088912e847b3acc395823d0a011fb610c82f48f07286c522472b9d6608a4115821f1d2119a62d38ab889ef06347c944bf878e0efc765440f81f605b4045438581f608e602980868463048c99c90da825713842718bf68167030c067812b0b5a0e1411c8257058202cc118872b111d08c611c812b04ae05d600e802d081d02ce11c825702560e1400e802d0166103c45a40b38186033c11c8257058202cc0958385046212fc2c082b30fda13dc46d895d0eba51540ba8969064e524a27bc62f013a026c2d2823b0c7a40dc38383e304c64bf441044bf85f6033c066809d01360264429884d0b4a08eca2a885b06820c9c81f8fc7097e130434d423982560e141188239109a20c441c930728aa07ac42d84770cd220ca11cc0b302560e141188581047213dc3c1847711251e0e23b87ed0c5e21ec447880726b221f41b4838b0b461c543b887f489ef007401681fd09ed08e60598581070a04ac11882390f06168c3fc88131043) (q (ReplayFast.packedGroup 6 0x46a48fa801304251b9e006800f0dcd243e10991670f8924060ca819711ff3b7c1758eec91db458c92c48e9885634c2471c5531df1237e3b1875f235e501a46dc06b01f6037a46bc093051e472a466ceeb05ca3b921adc35b1bed232e77582e51dbd22e61d38df30a9e155477d8ee527ca00848c848b581ea0efc3b1885c915f103c77548a7877e3bbc02983bd0dba451244ec3a71137155477c42779dea10a403481df03ae09dc01680fb0d423bd40108087077a0a6c773809300de391413f864d064243548a58ef706821edc7768749051e42320f0ccc1198a078c0f08832912f03bc03d45838b060e9a445c0f508ad22161728eea90ff10dc1d5487b8aa23bbc10183c11be6160e90d858290e70b84775486b812649a242dc2231df1213615c8ef88e6321343b146dd82da3baa128c0f104a11b6e0598ef88d3710a477a43538aa6088c8e886eb0e660d4c2c88585a1de3bca128c19904a10d4e65f82a3886e10e4778826d890e3bda128c553044609b40498091001e3b9c7708c9d06260a8c12b825084db0a1c033835301aa453c0e581d11dc6095c773826d1b461b741878c388287154c2c281428b8b3b7c2498ef68b0b000c0078d24865302542138dfc85730a2c07a842900d20f1442d83292302088c7758ee505c23bb40cb82b91be60d1c008834d0db60ccc779851507fa4d8c77b42b990b60ca48c08eeb04463b941708eed032e03d414582b904ae10a403491c72396024c3708ee686530ca41118eeb1dca0b841a18eec8653216c2a883c5051603d4214806919860adc34d83a70ea2471c39887450ec6160c2c28d3f0b8e17149d3845709b6461c3e887e30ece23c48e5832909ea448234dc28b01ea216c15b8551078a10a4034801107561d448e387310e8a1d8c8e585850b8e17149d38457065213d426d869a90b715441e284290e1a21368e383aa82c3022c0b08eea9083377c422415b8c5a056a41fc461292920f67878f5290732de41938b2c9067120c30647d9894a1dae25382f8863b0c8418e46ef809a454236fc12316fd17ee09189f088a74f9c17742b18236048c4c7415d8cfa143a0adc62f0c622cea09fce0d1f09043e0878f8f080a3bd2087c40d07fe3bca07fd1af026d01360ae8257056201bc0ad804d109232cc645814f01e60654087816f190e0b840c680ff026e329464186bf04d609cc8e98c9b1926073c11786ef084a10ac647813f035632da087c5ff02b60574026884902d60bbc158810f0ca616c42fd8841042a114c02d8d5688a70ac42d886531082085403786470fb1013615886df08a6056c037815d0bfe194c32382bf057a16c4177876b0042013410c87d984fe175c2e5942d066e04fa3b5c85b10d51b7e028824482b7057415f815b0dbd1bce1d994408bf7184c42642458c220912158c15d0562325c2298d9485630ac42fd815d0dbf052442445fb85620afc0adc15b02c6114c37a87d888a7183c2fd42b188a6057430782b105f21b7c641818d02d6321a36fc60f056217ee0b682f888b3008c1dd44538bfe114c17885ff0bf609cc13581e90c8e16c417a85d70b62057413984590c1e0be40a7807104d6043c221813f03521b7c6458c9b1976323c10f88848dbf01c404b8651009a47241eb803706ba10646a3445999260f648e44453907a09cc135815d0c1e0ac417c814f08a6116410f816d192511660b68c8b193632cc6568195051a03cc214924e88a732ec6de8d491c4638446778093051a0654079842903ee346a158c5ff05e108462d885d683ef03fc6fc415d81d6084430781f705c60b8417c814f02ba09ac158810f107a51cc34e91a12326114c68880bd043a0ad409d8d2a88a7184c6938137109a33f20fbc4530422183c17c816508b234cc147819701d60ac40e780930bfe0bd4037814f02ba00fc12b883d1a9251cc115869d0d3e0bf437986df084a1bbc0fb813f1a3e14d40d58d371a8a20e42188d3c88b303ac158860f04220be40a78195107a47e4a3944538c1e084417c816502d6053c0ae826b056200fc6958d01026e03ac87186a3107a01e2117c093045d08460ae810f0c2608444268d0484230844039811702de01b422986510422053c0ae826b0562018c3238dab039e03ac6f0851d035e04fc2128445088237b46ec876b078e1a74a3942118c26043c0ae938d10e60ac410884530a26194432382bf1bc214740d5845900c2140c09f445982ae03ac308861328e61a9c3a4845907fa20cc8dd445382ba0ac4087860f0c2603ac229938d10e6055c25e83bd1bc251cc41f86a723421d2443d87b71bc921ee24481371a5d20fe01f875f0d3a03ac3078613097a0ef403c87b702aa37942448d2e88a70ac4229822b1bd11dae148809304ae1bcc35e8243032206642c8813f1bca10f46ee4453829e03ac158815d04d636ac0e7803f057e095c03b869f0d4e1b7c3a481f710660ff43b58dd5107237746f0842708a60ef41e3883f1bb120ce6b38dd50ed714d46f4415d856200fc41e887f01de20cc03c869d23421dac66c887b02ba33040b28137198d057643d815d113a331a3b5c87f01de20f4158803f106601e434f86ab04ae1dac69c83fd0806225c419883d04ae222c43f80ef056200fc03c869f0d5634e434e91a1021e184c0c6889b0262057402e8d37113b065409d489b906620f412b887f01de) (ReplayFast.packedGroup 6 0x65ca6488d687df10f4044829f11b60f72104c44301120a7c36d88da82c30a1c07881cd041a457c2438ef70856213c04a8584828f10741d240d381120a0c14588db1dd102260a383ef1c62034c1de8ef5018e02240a7808500a63bbc1e58ef881130fbc71880d3077a031c04481611dbd022677a842b01a60ef4079848d1de20224772840f03523bb414982090a9e360477980951b49103e1f78e3101a60ef40448ee5081e0a1c4578ee8881f3b8477a842b01e645ca1f7c0d31dea06461e88ef881a73bd4069842b028f3bdc24680d5890e3bc2069cef501e6064406981471c620fbc77681ad035206c476f8e011dee03548f686c7034f1d243db40d5834e3bd4079848d1de202247728191018e053ca3183d91c2a103c77180d51dd10fbe77a80f301a6069c0448ee500ce064414982091dbe06bc4748ef6841302247728ef501e60a4c00941a79dea03cc0448ee5012202e477081a703523b7c0098eec828f3bd407981470122000c0068ee1034e06a476f8eed02aa414469d41479dea03cc06980891dca064477c822507de37f20a1c2251df1034e2a7848d1de2034c71883d9091a3bc477a80891dca036c06383bb1b02008c1aa8ef30836021404a8e0d029e051c76f8ec31dda06a40d88ee11dee13045d640d38a9e12347788ef501123b94033819101b6034c0a183bb1b020d5477980951c1a0cca069c0891dca0a4c10480d28287153c2468ef101123b940c880db01b20f5477c8eef044a050c0208efb05fa024477081a902ba174a246c0891dca123476f81ad1dda0a4c0c881a71dc2024477a80f3035e3bdc03385831c620f1c4744583891a3b7c36e81630b051ca61df8cd48dbb3bd42468edf034e3b84048819101123b9403380f3035a3bb414981af1dee0ef447446a5877a0f6c77c8b871ddd160e063808a891b3bd4079842901123b940338191018e1e8471885831dda06a477080910d4a1b748b991cb238e0eac1de848c8dbb1a9477a85831dda06c477b8515085203cc0448ee5050e3ba436e83bd1bf60eaa36ecef5085203cc3d088af1c611a96044889b1dc9160e77a842901e6022477282931136004a246c14f01150fbe14980d39dda0fbc069916300fd0fbe0d683a982aa3b7a0a1c225052a050a069c191035a06a436e8ede8113221404483a91df60fbc0638ef9091a3bc42a8858301a512361d480d903c208641a785611dd23bac77d828b07de06446628cc105c20b74776860d06861ed43848729066219942468ef681a73be41d48efb1dbe1a941a78ee901e2034c3a2c8731dd91a961d48efb07de031c01081d7232205b443d8ef487533b7c1f780c701b21a9410c83a91f6e153c778858302aa38c22c1cef9029e4644045805100a60ef4777820306923bd421485828d4b031c01086a50113022476f46dd9c0247b21f7c8cb07de0226718815501110fbe36e80c7042a04d477c834f1dd208a47758ee300a20fba36ec0c701b2086401086a58dba4642044cef91dd60b9417080888753036410c8ef91f6e3bc42a78191018e0ea43528e3107921d1477b8435110a3b7c45c83aa8e8b06bc0d8808981123b7a352cef9232232c40288549040625f21d4c0d9028a3b7c77c82190a9e064409d86c721c648a435186dd1c620f2403e80090751091e2458ef081a7064414b8437083a369404980b580223b9c1d6854f1f35022671880eb01123bec05a80d304563b8c7a3893f0a9e3bc41e487dd1dee06ac77087cf0d8e438c91486a300f200243cf8ef481a738c4075819101a63b8c01f88ed00ed034e0448efb1c6203ac49f8ef107921f7403f8ef70d3a06ac8d087cf1dc102d671880eb1dda06447748289068608b464c86a4811338c40758eed032202d41238ee103563bdc33280d301123ba2069ce3101d6091c77081ab1dee10e405a819101a603340318cc519821d141158ee31dd6075c3ee8f4705ba3bc42b0860d02260d6c777926f1e92501434e47459dda3bdc33284390b7203ac0c886a50e8a1f0c2a786791e8e21643de8ee2811303ac1a1822d01120cc249fc0d90ac6389a3eec0eb086a1e8477a4247816a38c415181010122064412340b59c6202d4148829705163b9c7768ee9035a06a476f8ee102aa24fc771803f04561f7249fc3371c350d4e03880b301be380c153829d1dce3b941a98ee88e970a541128425088210ec2e38ef71dea3bcc1e880ef065213d422b422f80e601a421480ef045e1a748f89183232624fc0b28edf041e3b941708f9b1dda1d2c773420f879208942aa820e845f0f1c077814f28ea01fca398ee9044a3b8c77281d705ca08bc76f493f885238c42a78b26845f03bc14d83c5016601bc0a7842905c20b7410c8eed0a9e06846a68eef045e3b8ca39869d230646843cf801523d908be0d08cc519820d6c02f81fd01fa09a41178ee68e97068446b434f9dbe240407d829b0432153c3a59191010e053c1de834f250e0f647778ef51de20d2421483a711731d3c871813a8e973be4011803900a2014c1018eeb02da3bbc77c8ef5079603ec04583d91de210a41a488b90e961cbc1ba83fd07f2043a43dc2b91dd203ec43d805304724a1c8c8487b9dde0d2443d4929877a0f3c1dd83551ddd247e77d842d01ea153c141848b1dbe01940d080131dca0a847738e2b0e8a171c332826c8027068403286e72396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3be406985511de2154c772854f03de032416841ef9df2034c2a785511de2154c77283d9010e36ec22c40d39dea034c7788ef905723ba445780d31de23be415c8ee9078a03cc1ed8eef0d4a160c8e38ef70ec60fbc42e8ef281a73be406980cb08763bd477993611dd207bc1d986b504723bbc20d8e0d0a92080c1e58bb083df16e40698ef526c23ba410984411dee145421d8ef319860d8420085b10b5a16bc5788c63181631ac0f78523021e099a200c5b90bae192c33e841f172231bc605866509c61004860421388823bdc77a851504262a241b0d2a904a31a145d1421388763bcc77a80cb1df20ecc35a82390406106c706854914c9034e77c80b300d6001c12880d31dd2088c1148ee51dc601440eb803706aa0d84a3040d39df202cc069806b011203ec3a988db0d423b9c14e8ee5012607447768067032e3bd410980f323ea1612128cef9016602241288ee526c23ba407d86a084a33be405980d3090e3bdc0cc82511dda10e477480f10dce1ed221cc4871dee0944776866508723be405980d300d6022407d87531dce474437587330b8d094621c8ef9016602241288ee9053a236a373c0671df202cc03580070e1a1c248fa8d6f041a47a477981cb1dc60d7402880368dbb1ed442746db850e10a41e2855511161d8c8e391f519911b3e21f829f11b51b1e28a87dc8d4b10a41df8a808d4710a42228ef7114e145444546959de23b94143806901e610944268efb087e11147798ef7012a0d34367819922fd0eb677480f1088610ec77d8ef30432075c0ef8ee31dce08a4385434f8346069447f42d1998a3304241947085430554465415f9dea02e677582e505c23b7c36e8eec816b12149f5401380e622e2003c033000e3bc40098425085e431c77940139dea004c77d87cd0f620a8477280071de2052c76f8065017203f400f81950f4237e48e58e31029e471c3524013816a3bdc00987b1000e3bc40a58edf017203f400f802b0112057c7748ef5032a1e8471888db01f610f48c88ef3029e02546fc415f800e3bc41508ee50aae1ec40a58edf0172216c0ca83ac80270a8477280071de2052c76f80b90f62057c77d855700263bb414e86da82bf052c76f80b901fa0aac1528eed1dce06840af42a185a20a6c77480f102963b7c1538eed03420a8477380930d290b460a58edf017203f43d882d11df61f348d481a10e890b4677a80071de2052c76f80fd069e38c41e382d10a9e0eac3a790e3239a1d121a7c0071de2052c0188ef9069e0ae477440b58dce3b9405a814b1dbe068c3518ee1017203f43d891a901263b9c189927e816b3bb40038ef101fa052c76f89490d8e48a48d786e71dca068c03280b90f6246a446b80b48dcf001c77888ed1df6155c0a58edf034602e407e87b10dce46a2476c8ed0f9b00cc04a87cd1de523b63d8814b1dbe068c34a46a58d4a451244ec89b07591f3621f90c6875b35cca0883ac8db7227477446c5829624fa351c0071de21a6c0a587b11dbe066c04880650172130c87187c4827b121c05bcef508563bda003c14b1dbe02e407e8007084a110421d8ef71de63bd40d1809501e646a2003cef504da03cc01980070776153c234814b1dbe02e407e8cc51982068c21591a901221b9c7708ee502221d32003c13d21c61a8c1ec8e31000e3b9405b8ee907aa03b64768eee816f00c436d829b1285001e1ec8e31027a438c35186c522be0ef405c80ed000e3ba405b86da800f0ef405c8143000e01ea076c22101da001e003820a827b052c76f813d034609b209ec14b1dbe03f409e46db82963b7c03280b901fa1b6c14e82991dda3b9c0d080930f9a1ec48e546db82963b7c05c80fd004a00ac04480df11b6038477a8e3102aa06548f68df921c6000c35186da92870a8c77d856304311a5605c8694927f0b3c95f48ed9aa23be245cc0eb1c6122764268ef490f73b9442cc7cf1df1213e77682e31dd51f762448ef68f9f022411182251dd2236c71847b181e63bd23a6c5610c190b460188218817302e41688efb052e1d12368c13d21ca31f2367c3c7114e38c21a8c7b11dbd0b4605c828300620b4412a8ee7051e1d12168c02b0506009405c8033003e00c46628cc105a211a410c830d8abe183205dd1eb0dc20c7a05cc283004a00ac01880891dca0a1c1468ee91dce02e4446824e81733b941498eed050602241a88341052a3bec21f8ef308863bc41a684451dee009477a828d1dce0a1c77482931dda02fc05d80b901fa00cc00f802b05f60b44189830d1dc244ec36791c70f463b8c0e68019007e38c4453889c86a30a5477d843f1de6111477b8ef5051a3b9c1498eed017e02f414180fd0062197412a82fb06263b84260913b0da21d341a847c3834a0b8c77647bd833223a23a5c553052a089410686eb0e921ccc3a5479f834247c403280f311ae3b9c34e9183026a003400a86bd05260a247728ee90f7a38c47cd854f0ac61e7c77847bd83be0d3a36ec1a102aa002447680f30db7064403c40098342019407980030012001401f91ed1dc61b1c8d78f472452153c3cf8ef10ac63bec2c2c42d052e472a076c22101d9160e77885830aa23be22c1cef1069210a41de848d874e103e8e387630f6d0fbe7778ef1069210a4034809d077a03cc044843d07de3bec1ee806b01f6236c3508753053a3b947738eed0aae) (ReplayFast.packedGroup 6 0x3bb4070800701121ecc17a8ee1059644ba05bc4a505f1004e28a84fe801f23340698e3102863bd424584891de23bdc2148199001e0a4c427400f800a038444e4005833e3bc4002800f0882058477b400f801e3bb4002819f1de201c404481e11dbe066c0d18ee11dee026465e80d51df5003e002819f03de3bc2002cef5016e004c0028ee5050e034c718822101e208247778041079a080c17e869d001e464c1054209841a3b9c04d8ef5016e067c778807100260014772828701a638c4078806301120d5410491cb012a3bcc21d8e0301be3bb41528efb123e001477288e310d908261068ee701363bd40cf8ef100e2004c0448209041e0eec70180df1dda0a9448f420f80260014772828701e2034c7188063016e067c778843b1de60254110914f04ae03741068ee7198a3304241948e841b02dc00980051dca034c718822101e233aa104c0d31c62004c0028ee504423bd48f882031dde067c1ea8ef0840701041e6889683df06840d285c481ab0d4c77c40b7816e067c06a41e1848e067e77a8013000a3b9414380d31c62088407883c70852226c3444005800a0aa49af8012800b001477a416182c23baa002c06f00260ab40698e3101123be4059822d07a2037c0cf83ad1de20ae477d8445087e3bdc779834f11961b4463e800524521a9c09e419f9df2004c156819f1de2158c2ed419f8a9e034c71883d100260ae477d8445087e3bdc779840f1ae1004e77480131df105863e181a31dbd04f61e388968027034c7188203002602cc04485530aaa3bec778829f04f5004e0698e31002601bc77282251096034c718801300de3b94112813d00da3b7c0698e3102aa1fca09ec07100de415403682f11de2034c718822f1de9004e05980d31c62001c0448cc5198204f40cf8225045605847728ee31dd61a840eb82e1084a0b74009835b1dde0f3c0f08ef1054235320f0ceef1dda3bec220843b07663bdc33c841b021e17f20cfc13d1df602cc069808903c207bc772856b033e1d4c06f8ee711720a7404991d11dda47d424382a31c423bda0f7c1e1027a02cc04486a107723bc49c18ef501a638c41e480b3000e331466080f303de3b8c0eb835b1dde1a9402092290d4e225a0f0c0d31c620784101c15f1dc907be0698e31079200fc21285bc83c304f477d80d31c62022414a819f0ea63b9c45c91d123261a740f78ef1086e07820f7c0d31c6224a40698e3100f60104777835507aa0eea0cfc29501a638c421287b103c23bc4220843b1dea3bdc77983d106521d2c0cf81a503a23b847768ee70626386c0e68ee283c30f24344413d8166022414f813d01bd05860698e31044a08ac7728f471dc504f60598ef501a638c421f8ef308863bc46b892290d4e1d448af84451dee10941e880f3027a3b940b08885075201e20b0c0d31c62001c6628cc1000a010401f8eef1dc6075c1ad82e906a104f6069820f1c61034e044806b1df202cc0698efb02c207bc09e8ee9053e172c06f413d9dea07bc0b0854f027a3bc40698efb1df202cc035808908520f140f082a901be10fc3518ef30ec60d34a6441ef82c2153c09e8ef101a63bec77c80b300d6001c6628cc101f63ba477a8429078a07bc772820304523b8c775805103ae0b7401b830d06b60d1c1b18eef074e3bcc8e388b48407058477c80fb1dd23bd409e8ef1078a10a42a782031dbe1b1c10442039df203ec7748ef5027a3bc41e2842902c2153c10182098e62222a101c16101a63bec77a80fb1dd203842a7813d1de23be428985151dee080c144904f1dd9080e0ca83c5085201a410191830d7a00441d34203832a0f1421487090576071c20e83aa83df04f47788ef91dea0f1421480fb1dd2038406580c902c2153c05987cf050e080c36d4161827a3bc477c80b302c23b942aa81ef0192032c07080fb0f9e3ba477a86db050e10a41e282038d8e36dca2e41ef827a3bc477c81611dca15540698efb016601ac04481e11dd20a7c3678ef501be3bcc21483c5088a0d342468ef683c33b9409e8ef9016601ac04481e101be1a5477a41e19df2088c09e8ef10aaa034c77d82a505563b9c776820323a1058609e8ef101a63bec77c80b300d602241548f9b27ca389c4808ee700423b8c0b080df010e0ef413b80d31df63bd42228ef701e6024c09e8ef100d223a414281d51dd10586049813d1de201a477c80e101f63ba477a828504b208a4214914e827b034c77d813d02c23b940f093e482c33be40698efb04123ba40f78ee3045205843b191f5050e073410541ef827a3be40698efb04123ba40f78ef5019203c40288e271dca019c143822302c21d9438786dd1dbe06541ec8d81228a3bcc0a7842711bd058609e8ef901a63bec1048ee91dea03c4221816107b20eea09ecef901a63bec1048ee91dea03c4059806b000e153c2b18ee5050e088c09e870d0e2247d43a4820d039607347718051006e05861aa835d1dde3bcc1e5885c827b04f477380d31df608247748ef90ac63b9411182870a9e3bd407886dd056e3b7c12b821302c23b8a109c051222d04f60698efb04123ba477c85631dca088c143854f01e247448fa870d0dba3b7c0ca813d10d507be0698efb08863be4059806b011207bc06f4203a3ea1c343da41ef81a63bec1558eed054a3b9c1048ee91df20aa477282230f6a1c348fa82b481a7)) (q (ReplayFast.packedGroup 6 0x18143058e2d285d0f0e30c83c284c70f1425f42278b4a098a10dc22704351b6e2708da884430884712455187a2154236cc4290e51003e0b4800e8da313a49d546cf83ba2b3a363c0e328cd1b0601d908e8d7701bc77f46a580d65162351c1d924cd1a6e31791f68d2b16c47a24689888a4f4a33cc62f259917f62d390dc8bd316a484945c789b244522e2c5291b8116f633e914a8b2f134c60645858af62a422c1c05b2231154e02c8357082a0e6a2a8c03f0456225a152c2a51b3114f692e90688a7706fc0e289be8a7329d42be8c3289e708647a3852b0a8d001e139800689df3e6c18b41e9842a07a2246c4e7075d116662c82cb06724b5a225c4d702ee4df221fc5271bc510ee2db8db28873184491f42398c2608e220ec5b11c9110461c79358880302a41f843ef8b4216a455943c38a4a16ec2ad43ad82462e021d5c52f04a90ea61c39250874f01743ac4391858a0b621b1c6e90b921b64170856686c311f409642a785de0bc4153947086bb3e7c0aa8e9286b707c41a8c6fb0c7a1e1c38e835086a716a40fa8795223a0d46a55853a869f2dfc9cc89b48653374c42242ff80c223743cb88e085fb10a43d042d18c120b3c16691a524a10aee22584f326590ae61c3947a856f15bc30b91e2832310f40c842a99e023eba151c2a314ca3c54151836b14ad0a8e7ea8f148543048c08d89ea853f1384942427ba7c6188213bd0c7083509b658b81c71609099634685eb0a71097e1b892ec84bb1b049fc831681430284272849b093a31d40df8a16814313940508c73093a06fc50a40a189d2139405093df04ba0f8c136825e814302841328499093a2752132c4e904ca09b626785a30f55099e52f857d17c9099624c8bb8814313a427280a11822097624e81bf13c50286632825d014206fc12fc49d13f509762d184e5099e509c54740a198ca11e42678655089a09742c080a10af6147c2a28a948143113412e85810aea168c47d85a3011e028437d8de7037206143c5878d0b2a13bc14885c70e66215c35d425d8b460974208825f0bce187a12fc5a3030a42d212ec5a30fa508360f8820d05b5096e028914484b307c416291e2848f16bc34290ae84731a14459422f8b4e1684601422d8b42434a111c2232066401410e8edc84471fd4751822b1fc9084e1098223045a1454743422d9fc2089474442238456087c74f85151d39084e10990030a2a4002109c2130446087428a90308447145476d4213a41240ba0a2c14505964ada107c3910785077e325842282bf083c0ef8617188e1ba41078a7b041e077c30b8c470446084c2cf820f03be0cfc48d873502be16a4571867d293a22342ee4223841e077c30b8c47288e084ea2a8c44841f077c0af87da83bf057c30a85e90bca31340ef8c55150a15f40f882d50e321e1c29d85a70d0a1bb4603420da2ae14f20f0c52d076e15920efc1df0c2a185c62d8527150a1844499892f094627ec2b283b9076a2f4c2c080750d0a4c1c2d69359017a082475f41df8c2a185c62d85270acd057e30a815f189a18542dc861718b6172c62f81df260e4d6402f81eb0a4e1844499892f0bd2179454281e1093e2f4c2c082d50e321e2c104920128124f9c106803703f22bb42d2859704762cfc31a8832841b052c6e182f5227e0fda104c2dd042a0b84a3e820c83c3185454281e10b02127c5e941e18c2a185c62d8c5f03be4c1c9ac805f0a4e1844499892f1bd6078410a8563041208366e1835a8413182c16582cf05ce4efc59f902d225e07be82d903d05fe3f320f0c6151266185c62d892f240250249f381a083bf185462a8615150a16842f4857d03e244a20d0c48b05e1057e2e4815e833f108c20f819186ae431a0b0c5e32465057e30b8c4718ae185c282867f263e2ce467a833f064a125c6108921124a17a4a4f84e11c5e2b9c15f81438b621782084c0331c3d00360068f291e3a096479340d580de0352076c5ab0146138c13240d384c20dec16a40c58b6a152a05fc325214902f60b985e081734b649128c2e811318bc9dd407b8c120bb203bc10902f5003e0278d0c801b003481c825d1fe9003612f825b1fd500260798d08800f43bc20d4005800a0034774400581123b943a280051dea0224772807b001e3b7c0698e3102aa001c05f80bd01c20a5c0048efb00ee1a743cf87d68113003c76f80d31c62055400280e101123b8c67f86a70e92001c1498eed052a3bec77a80bf1df20f443db84571dee144c8274089800e0a1c774828d1dce001406482691b3101ee00280cb0192030c43d800701a638c44398eed0512057c774400d800e0a24776828710e63b92003c0071dea1a6c778842b04d9001e0068ee510e6001a006c00f1dbe034c7188155001a003c76f800501c2034c718819522c9003600280cb0192030c42c40079dda022477280ed02863bbc77a800701263b9c0ef80951de6001406290b11dc60034001800f1dbe02e4774807b0d3a46848e6407b81a638c4113800501c2064403d414381da0034001800f1dbe068400280e101a638c477a83cd02aa4652076c00f1dbe068400280e101a638c403186bd0d3a3bd405c814301da3ba20a1c00f1dbe06840698e31000a038406280c3000e331466080b91dd23bac16e80d51dc600fc113819105f903560eb835a8173034c05c8e30811300140078edf040e) (q (ReplayFast.packedGroup 6 0x1dd40e18631036a193426b90db031e027c22f84990892101c6be84c9261230c222fcbdd0cee13b4264858f17b1112600c8181099a1c4c8f382c5060a0c94a128775036a193424c844917e61f3422e93228893196432b8dae838706041628019036a19340e18b8f17aa311426b8177099a1c4c3ba91e7060a50941928c690cee13b4263845d093230a20e1c019036a070c31d844916be12649698b768893070c2d3863b03020b1400c81b504ae133438c87130e361c7491891e70daa1f2c99f8449188e05dc9d08a89037a0c140c781f10686220c11a444980320604266871323ce070c2d081b5066205dc6244331858a509418283250dd231ca0e1c181058a18c400c81b521b6446c24c84d7179106060e18321036a0604184c885161108fe0de89a4838706d4190801903022cd49698b2a830307140c08321036a2cd400c887283030c840e2849d024306fc4cd4019822e0c8432c864503021e6400c846108fe127424c9423072a070c44c81208387046c401412188c24f9c76990a71b1222cc8aa80db03560eec9de4119908a0c241928519102a132200cc18102462df43a28181036a52c40918b7716ea048408c84490386117c2f3864d04ae363c0bb81190242227c45082c50c6221141848325051e08fc40a801909921bdc396877d21761fcc3f386b303720cc20e1c45f0bce05dc44f88a1058a2df41f28d8f108a0c2411f80190372070c46b44498302046c09189b502921d145ba8177036a2ddc3cc94b1058a18c419086530c8a19343bc93d50f8605fc40c878f0f821d9432e84490e461c94393877d0c7a132c5be858d0eda51543d945198b1e2df2224c177113e2284162884506120c9414788150a3203cc0dc818d06621cb492991af098604dc22484271dfa2dac20a8f988ecb186c3b248198e421ddc42284c7064a205627684f10cee2e023bcc51f16fa1de429387b38c2e2dea3bcc63121721db439187790612163c2654799824606043cc849d261a060432c8117093a118423f8369036a52c424c88150af64c2c3d94815823626c23d9c11b137d1e660c0850f96f2143c2d08b7c8a1f511c51f42298c2e15dc30e41818236048c0c08499036a129c42641bb8ca6191432b93572356149c9eb4181838a060424e8745036a06ec0918177183906ee0918745036a060424e911b294606ec19287b3058a18c43268c1d186219dc2768a6f0b02188c91987c10e421ddc18484c90b1e30b20ddc799108a1c8c392872110a21b5439b8623068a08a40c686db14dd03a607481ba84b33ec45e04181838a1d141628117036a0c8432687350246046c40a881913ce27cc4e5881b09ae05dc09081190f662814a4189ff0c2e15d489192650f821f1c39087770f12211419286770a1e19d4276848922aa16e426388bb0be2117c4fe82590302156a45dc65908c211fc329839528464f9c88781151b111d160da83210e8a127445d811b134922ee19081c511751d160918321117606d43a248bb8246046c583849d133522e610b85cd0acd22d61a0829d2601227644e85448bf7046c2fd48b38c124b02457c8a70afa16045b048a79446291244ecd8903f6153244dd35726e121ee0bb939d099906d625181b4869f0d3c5c586df06551eae06793e70f551ff687d88768f57465c22947538236048c4f24471886646a2194c11b0ea506ee201842707cd06d60dd81b50942125c19081bd06510e4633690fc86530ca444b81230e961ecc0bb89e486530ca44f7890313410ca627092d313f226b487e82c502ee1da48f39416837706d424b849f09420c8432681bb09c2048c96983910a0a19dc19281bd13f226b487e817706510e460de8a16837706ec1928cf5037a27c20ddc1bd13ca27bc4d089f1138e05dc28288450e46442442881bb09990cae90a90fc8377448c8db82a0836b125c250832104ae06d424b864d03764d9c5ba89b517022c1c08d85050cee0b140bb84cd064a44420ddc497094219345c58b7f112e2ea486590fd0a0a19dc0bb8769064a3b020dac32104ae18ac2388b8b16fe225c86588bb1382134c0bb845d26b636fc3b48773036a06ec3ba91e70dae1c7426584c7108a1b6c1c884310656101c91644718cba18ac30a87ab136e1ff44da899b09a605dc22e812308e236fc3b4877321461dd48f386d70e3a132c26390ad108a1b6c1c884f90656101c02280e507cd1eae08d87ab210618ec439d2d3160d1eae3d5887309c226d45838b7f0236240a439c62b0d1a4424939887a8f572e0443989c309c21eaa44bc11b294d22160de849d134921ee86586df099921ce5ab8c430c621fd2435d0890a2a421242ec1bd10b730bc24e8a0290b31374939485796da0dac5af484f947e07c45bc484d838a279a425c1bd13cd20e630482a68feb138409190a88fe7162c12147dd8b422f0a3ebcc290b4230b23e9cb7b0b762df23e7d36717011f369b38bfc8f87195c2a247b5a6ce2daa3d9d29328491ec66338a87213e2f523cfd36714e11e3641c8c368ecb0eb46da86de8eb328dc2d08a388ea7048c4da4751a5622e4a3a5c123023626823a2c1c516551cce0918b2e85270a4c14790068e630be4153453b8a764dcc5c94729985a06fc4f64711a1da0b62387c3270fbd1c369b38be28e174d9c6194709965a4d9c5a646e78bfe18143058e988dbb143470444bf8c12) (ReplayFast.packedGroup 6 0x18e4316863707c22faa10dc5af219904be1899154816f08542b3407186920dca037c5e30bda1c7a036c5af0a31009e2d19100804b126c17c401b803606f4013401b8036009405b880480d710a41d24025894e0092030c5a30c3d009600d82f700c2237441d802500c207c446881ed10c216d40f5802700de01b4035821b28363ce430488d505ea15dc30b8c12804b006c17b88dd00c220ec01288d50aee08a430b87c10f8e44743c482d5244217cc161887924262384097855900e2156a097c5bb11b101c6030921311aa01bc2ab82ff064a4be2012c0612406234494f857d296a4c0a00dc01b004a01c428b880c80e3129c038402580e20094253846b2371009691380710036129c24f8829122e1cd200dc14f004a006c28b812f245d145e24c807180e2045c91388dd004a006c3cc88c90a2e04ba3ccc061092e12749114517a5a61364251873480e301b4035816f1c9a2012013c0711162145c00d80272406080228bc79900de01ac413883480e3153c3d8861b27861e643d9807100de145a3d9c06d0f3201bc3d9832505e51ece2dc879900e201bc03682f320a61ecc3e1867109291f0e3d8879711851ece2a793c10f6322f434086270f331f6444c43158c1a0c54a3746678cce1e6463b857f17cd1e662bc857317c5199e52e8a930ae22a5a131c2631db23b1484842639ffa098c7684549a6420b5c2f785f52589150e29581d70a8d06ce19f815c828f3e040a2c9632729013e0b684870ac6176c03580fb07720a6c043801d01be05140278149042a472412287650952053c2b081470a9246dc24e84a30f3206cc0b882c11b9216c413f85d7046e192c211854326a2199c3d881c50f6a335c3e747b1838a4d9c5bc4667a5e21ec4598866717f51ec609193b11f0a14547c345438a862d1c391d3671655150e6cd872322122144a2984cd0f62216c537857d0a851e6614d82e71066492416047258e4a208a3bcc185030600123b2c64f0c8e175a392c18d03063c2227bc4f71e79150e0c68f32828f014c1eb814702da45120a3c48b00a60f5c043835507ae014ca4c806b0186032c9f383bb05de08542b08146848b01ac02881d7048a1d94043825b018603240658e270a8615843bc835527ce00dc0a082090f1e4624229454380d601440eb82450eca021c06180c91c4e1c942af86b5240a08043bc87b30a8607f48e487c31a420b2c3cc47c380d601440eb82450eca021c06180c91c4e1c942af86b5240a08043bc8381201d1ece1c194308f3306d4a19472580a21d9404380c90e4a389a0a3d1890f1d00464188011028d179e1908316898f36443e885e70eea131c0e2815e8f1f4e14807476587b6075c3bc81d70ec91de602882010a4e5182154cf0105523c0c2068fba8edb16dc86647658fde1d169f285da8e4b075c7ef8200885b10b422b46f79e6606347be46dda06a21dc2a54417882e359a359c62b0c622d5a333c5a71b3d16360b583608487074414682428a031384091882e863f05ec18f431183520c4428045198c26336a28bd0771e86407227fc093050a472a265c68509ce178420f80f90841117e2da889d26ae4692224c6090acd108620f851708310f7e1ef8c150b562bea1efc5a90b4e2b4a1a7caff15f6169463c423f83e2498c2b9893a836b193432b930704e217820c3c4ed217d06061678186824306d400c818102420c841a78b47236a217462581770c9a11aca2987130eea479c11f418183020d3e0e28120830306d432683210936446c090825703024e640de89f28303126c0dd81810c9a0c169cc884a830305dc22e812328a606dc389871b0eea479c36a87711afa131ca1286db08e610c42028047108613fc3c086a8824300640da83210cb2195ca58812116122e0c5ca817709362ddc252945302461174389871b0eea1b543b88d7d0db611cc1ef809f06d2108442b4121824200640c08b8a82430c1400c812126922dfa182c1210936070e0df81c28243095c190801908d61934090814f27320d3c8654121860a1dcc38e8123099a0482182c12321f9044e0bf915525aa044c01980db077612520cfc6590cae067a16cc1ab22a908fe4229425038a0c9463a8c4b24ae4c8a0e1c4a9136906ee254823e830312a40df89b6823307144f94019837604640c08019038645ec1de82c50aea16045238a4102ee193432b88a71e7251540f58271149a0b642ec87130b72199a0e1c1bb0232060400c81b5170605dc0e185811485070e5c194b103860b1432684cd08921c4c2f3877523ce131c49a830488934784266433186aa1b741dd41c3a5d62e5a0ddc181058a18c400c81b50c9a1334389877523ce07140dd92eb24d6179c0af84d702ee436c1828d9b098e132c19284ed0b1e19dc63941bb823215d4326801903020714266871d0f961c4c8f38775058a18c40da90831b6a179c0af84d702ee436c1828d9b098e132c19284ed0b1e19dc1988c6e823304640e281ba823306d4a5881bb030200643268119093206fc24e89b082334b4c266871323ce1dd4162863121b62dd40bb8118837706d40e1844916be06d40c088ab0e6a00640dd8b910c2e0b149358577148511260c082c5003211240bb815f22e91126224801903020b140e181b50e6a2f2448d815f24d606ec8508c46889300640c084cd0e26479c1628305064a50946cd871b0daa)))) (q (q (ReplayFast.packedGroup 6 0x36d43df90a30f82319488d8703262614e43eb85a123be307a21bc857109a035c5e98bed17ca168433c40d78b021d62027d1b70546186c0f084bd029211242b0856509060ee402787650f421d3416182dd086e36d43e0911d01ae05ba3d0d3ff0e730b842c944498546186c25e8149236e22bc22482f5064a176c15683450e7221446da84368eb315ec54a4563a96e1d649394437a6ce2132151c4a3086e17342e585b927661a1405982a309da141c19780df10c216bc70780f907e10a8e251861b05f210dc2dc88190ac60a8c24a9445017e1e82151c4370946186c17c8819090a0ba4945861b05f20e5c44282a310a6375c1864819894616e43d090a5064a0bcc176848b20a91e869d9885b108910de376839709464ecc30d80b305f2226410b88850546214c83388190a06141c243848901be41747d385db20c2038421b88db0f423ad240cc397110a0a8c6eb889910e60bac17388190ac3181c2b084948ddb1a143764873872e22141519057108a21344398a6a913315ac22481a0911b4c6c29c48858afa16044e68bb110e62efa441c4c50b462ec243dc14b0251218643088448f23185426884f10f2121e632a864b0bb121ce26f8c1890c321348598c1890b7125c42d884c90bb181c248856890b7138460c485798d215ec5ee484d978e15ec61b4845941a15ec4ea483b89ae21ea41ad22112be492a26cc4d9183120c6315862d18f51f3608382f088cf119c3e6482389c2138c5d5481990661592406c597030643f22b3c1c5162d155e16581af035602ec17a4521a5aa0bd208ec11d0936061e0c38b67023a125c31c41878cfa04743198521030e2d842ab880d0b520c845534557830e155c5b041878a42061c2b38321089614840c38567064219a656085a517c1159e2cf867d023a18cc28c84c50cfa04742cf86330a322ec42d18be0830f14840c38819023a208c2b382ff0ade185c334882989ba187a411c67d0c260bfc6aa84cf0e061f0499f8567838a159a40cc1870f1d155ea238a3c8a1316bc7d844018a121002290c521093a0472290c8190cfa047431989cd133a14844c585b10aae169c4e281210a31155ea2389728a4327342d485572442148438989cf23ce1ba41928cb90476274240dc57717bd20660c38815837a06fc5af480d8b3e169c28c8b58900b2d840e38bd4900708ec94e47dd89c613745d74405880a1f7420183ff1e551f7682f840d1e5d1016798906f080a4182334d48d157d15663cc82f0830f125c08ec11d16b615642508187023a2efc5e286690f820bfc5dd84d70fba1c0a334d33f276e2f0208ec11d0cd22d7c26c8b6110062d642d78fb116c628f40f8857326062d92401cb5f09b20bfc2d383710246242a334c669023a19f440188050b422f3c52d812303e24a0487e480589c20bfc34686c9038a1fca401cbd5038e09623f9cbc9294643f23f7c71f0bc11e3e0e28bd48037006c3c745838036160a22fc01b08bd1eae00d87aa8fcf006c44d42d180360b42104c01b04111f3e00d8f348f9b006c9d644538036114a3e1c01b27e51ece00d8d888f63006c6d8479980364f9a3b7c01b1b951da600d8f368e6b006c8d2471f80362232388c01b21a9037e00d80de806f006c01b470d80364272334c11d26ce18e60e28bda8acf4edc5eb411d8942159c5b08b67023a11d6282928a823b047425189b0823b2d641b884c509c2047423a876f0f0e4ecc5b1856f1d9d159e25184e1037a4c4c4e9455b8b5207d42804559838a2ef2263c5a90cd113162d385a1176911be0e389cc86034d9c58941878602061c33e846f16be06fc9cc89b088df19f40e281bd2732272a1d7cb5d038a2f220c3c3010c1e061c2d784e7075e513c191928b0803006c89885af0cfa142c44685dd080236c2232d26322ae41f2209c4d308ba047c38892ba86030c045898b5b177605dc5dd84d7178a2efc17f8bc30b424d2c263930517810c06180870d08264d9c5e8441389a611942d0841288cb0bfc3fa444b8b5216845614413a6262faa180d367163909669cc89cc830f061c5d68b1117562ec45da8a4f0b42134c17f868d2212498a0c3c259030e2eec5df8bc316b60f8c26a867d2732271c1808505038e2ef2180c71f08c9061e12c84df030e0dc41808567179e104c5e68fb10dd216c41928abd089611bc2fa8e2e88971dbc3c381f5204d104e2b38bcf06e2137c529857326150c0658a84c51635061e5e5845d030e46dc27690bf17c1061e5e5845d09be2f7c5f085250602061c232430187c6168c17f936884b309645d58bad08ba2ec458882ff060246dc2768bb50b42112a180cbb709a62ec45d9856f0c2e2ed42d0855884f715f42b78a5884b30bfc12c8bcb17762f449d785a709be1a3442886c904f5096631c84d50602169c2ad8bc3178a0f8c2918de704762aec20985b104b11c7e2dc92ee8ab7169c17f855a828f0f8c0a3441385fe4dea180c4d50c720bfc5df8be308ba2f842d183e3082642fc27691b717be185c292830122b918e658c8b151626159e1b885a7160113161f184d506e21174922876f0ed21e2c3ba9395271213122adc45d06e2137c7e8455985fe187a28bd087210213047e942ff8c5a2d9417f81c517b10bfe250862d0a2e2f0c09182fe8a2f127424b85168aaf07d44e645178c5a2d944e881c717b10d260e289ca85ff) (q (ReplayFast.packedGroup 6 0x16b4308861b0a8e14e430386010429177e10c93e5156d171e06a85650c36013c00380b305a216b417c81dd0296122c242845f0a7244dc2d685670c7e48f22b3c61101664364352873507b914e62d680b30a9a50ac39a40d58aca013c00385ad23564c1c29c80b305a2186c17c859301a9159625380068a730f5c1229200889b02b48b48862865f06f40e289fe841316b49288cd10a8d001e10480070de60cbc0de86b8865f1604395410583520412003c49d0c36177c17c8209000e0fd402785ad06b2186c2e3832f0c021824294852b0a724f3427687df064a159497c4437a69e09f2197c61b009e16b41ac92512186017c1cc81fd06aa00649e684ed0fbe0cbc19285b905ce176c30a86210f961cfc15684370d72492c2b34437889a10da2e3c61b009e16b41ac86110a8e180430485290a724f3427687df065e0c942dc85c725f1177e30d85df09791ae67318a3c8bbf013c10485ad0292177c38782cf0596151c36e875927a244f435c816e8eb309140b7450b8f323b4a226c5810aea142c2268a66886f16042ba84370a151b362d686090d991c3e30481dc8b9b18242e646ad81661ab2384c25b289a1532379c6f30aee16044e746f392e615d44bf46cd8a560bd49f28f470bb11ab601b87b30cf30e04928465384ee4b6c20d464f816615341c0876e8b9b4e2c2a34007800e082430d804f0b5a184405984bd071e11843f5947b0a8a016c36686010f6608560a5873083bb0bc410a82ee800f1274059804f000e0e041c98799041205242d6861107ea17342a085df02d636d43e0866d0c9e150c97c8325214a0774a1d81c50fe62ef2327c799006e006c234925b0229177e9fe85432249173610483f50166013c003838107261e6430d81490b5a18442a386070c0214e49e684ed0fbe0cbc19285b905ea171e2ed8585853651c229ccdb50f961cfc027861127ea0eec15680dd28e24be419290a503ba0d14a1d41dd8b0215d429c850a800f013c2d68545016616143d985290c12181ca3d81dd0412052430d93fd07ea07f40b58115000e4f342768d63065e106c20c85b904e621e2003c00727e9161602785ad0a8a1824303947b03ba08240a4805707ea159497c83250fbe13b424a8d81083515967a387448a1716042ba8a8887eb2a645f442158a864fea104c61b009e4d64983805f0a4e16b430880b32886142c10484bd287e11845cf83f50f8618fca3e913d0bc202148bc86b10bae06c49de82151f6d082624e81490c36013c285852728864d64983805f0c2202cc1cc9409048a08243fe816e8a174d641c7850b0979035629386110166429c9ea80d510ba3fda285c0b326b24c1c02f83810f32184429394430a1615942bec5ad0c6a18fc32190c7116a256c20f827322a11596293861101664f5441980d52401142e0a48ddb04120bd219fc33f0a1619da2b1c5a307c64d72277c5b92745136690885d685cf0b2c173446f816611ba173c4ef25f1013e02782e7093e09ea237c5b10fdd0b9e02784d90aca11bc17381c70ac515962b7857d274225fc0e38a468ac72e642bb8a448a73071452344d9809e129c13d44c589c62fd2173c2e7150d11be4be8577140d10de3c88a7e8767118424a42e78aee318a13dc58504f6161440d8a5684cf122417a4081818e032c288404f8102126402742178d62481a040c04f094e013c1338081042e037406585cb0766176c2b28e451f621224276861b05f250e419287df1599085e21b808104ce013c1da821705ce4e0c374846e842f013c1da808104ce085c2b285c908df16e4276832f1599085e04080b3086e085c2af85db055a013c244852d076a13b4133861b05f20bbc19281b10fbe236c1ee8acd1f620ce43bd859f26a2056c2ef8e4d21824c4c4da44378102013c30d83b520aa0ba62448ff68547195ca0c41a5866a0cdc06f4081809e02cc1da92c30102037406586f30b96111c2ed852d0f9e075472285d70c960fe41c492fa8103013c1da82a30102182c174849481030a8c0278267086e02042dc861b05f20ed48db83bd034a121426282ee8683048413f41a5842a50b410b91b701664ef41a080df01c211bc46d8593061a37446f28dd91bc236ac0d2806901260a3c474446fa40a0c340f0c64f0c8e1782040c2a3042a085c0278267076a4b0c8db80b303c2159401b8607277a037c04085db07ba1c7c1c48ad126a249cc56642a3809e099c1da92c3236e41541514437876a10dc2e586ac886f0b2c1da92c3236e186c17c82a3086e16e423784c5864a4294566446f859618d41778485061a193c32386530bc201346e74437876a02cc2b286070ac24ef41758dc90bb61c7c6e742a38c360be4059856b0ad20bb417885b90b9a1f3c1928d03214a02041ee805f10262a3c53c84d91309099e24f804e81af220c2628be0809f013c24e804f092e099a027c04f09da0a8c2dc85c9065e035a151c04f09da0a8c30d843701ae3ec40c385af0b0215ec5438a7114ca171c53e4437809e10dc2439382886f22bc02784ed0fbe0c9438786150cba18ac21b81e1054602cc23785570a720e74288911b019636442ed8dc90b3e075418b871104d6192c2119313111914e605d8557003e05ea237c61b0e1215f42b144498e3e176a21bd487009d099e457872b0afa16042378bd481af035c133404f809e16e48db82a3086e) (ReplayFast.packedGroup 6 0x29b22dec7b30c410ea62d6867d0b7a0ea2466cc7f0ae62a6a465c021015923260618084918f0f8c34d476f88d21dba461c6310c5a2d4a247c48f05c619da0d4d155035206ac33b46a588460154056841901962d3a095c6690c2e04aa334c61f0c3a04f633484e10d4a1f0201fc03f027922f6003923290af138442b48bba7b610b245ad46d1cb522ce06c824f23ad21865f58bb707c62f423a1c74310c2396a458c6b50bc122be61f8c3b0b76310a236c6fb12163f443c3846c898f131c5d885ab1581229ea57827886d7229c1b58c349157138426b8c2490cb44148b7886486d70dac1b78c14914f0db41b78bfa90eb21d411d8894913f06fc0de8b94913b280c0e289c09137135c26e8bfe86930d244d84899936e13c44dc488d865e26f212fc45d04bd221675f81551f51124624882f0880b027404b8405118d028e051920e898b1314930474382ae05547a544678e8639ba09fcdc308ce00da087c10f027e3e0a441c3b9088d0e76019839c90f31a3c9c38d1c90c3054473747258b5a14ac2a544c58e4a087426247439f7a0f347da426984d23a4a1cdc05f073509a680a83c72031098e1348742828b05147d6416782ce098a404ced71d5a164476e43f587ea21e229ec53d10c2202475d48799d7e41cc1e3906a90e729a41f18a8290c3491c1df8eb490bb41b480f855520ed216e9fd82f08a171ecc28546a5a9721a9242bc4d7184d214e27184d71641213627084d7183d049ea128183099904963c98ec91bc6049409387b284cb18743e088510f2a0992422c5f108e5208e04d809704fd206e8e48e92903316c48b04813a6ce4c6a200c40125151d9631687648ffb16942d1898c8fe7168c94747e786d21ffa3e7c1bf155d1f0e86b80288f4316c406482bf0dce09e23bdc62d24651dbe883910e8ecb1694a564667a5ea4a245c74557866e155a216c6850bb909ee13d866681eb03d421644bf8bfe12fa009c42b00250bf607582fc8ea319e43b740b78a5e02da097c1a9025d1b4608e8be4867f19fc19f46798a5219e2231c4630da118a63228641050218a413f423189c208c205cc0b928051cc63168da684bf169c12f44f3853613ca116c62d045900260cc80088027066400946f38c62451a2fec4df0bf91bb629d85a125ea4a243a846dd8d0a3552366c5b104711ae6055805d084501be003923300de4bca139c0c121de064424a40b184e602c2352c4d717e119a6270934c87170e2c65a43d587aa1252327c5f90aaa13167858f4e87530ae41c383a91c1e45a4294827686771384262415d867605722bed3670af9188639a9250889b015c22645d189c6137453143ef87de4a5c5cd45c78b4a31ea2bed39f15b21694619457589c62dba2b3c4e102464dfa2b2c5651572168c56145658b4a16ac5da44cb838a2952242c44b0cd111be2db8518886f09cc2ed416782ce394476383cb1d990fd69f68ebb079241a20eec4e12621035621b8278817f1a14707404f86720c7a00ccf9b017d001e1fa8019000e18cc027861b016616b433e81b3293a0cf416880df12b603ec06a838d090a077423782f8890b1844059814b0f661214887446f894e006206ad25107ba181c253848b01a900661fa80070c66013c308861b016616b400c8461093a50fc23783950f323b4c3d9814b099511be02783f50032127423080070c22186c92886090996052c23744cb8c661cc2237c0070c66013c308801908c232d486c85ad036650fc24e80b30b0600dc02b817b0c36116e17c883c8033001c1fa804f14e6116c67a8339094600642b2445b87ea001c33e84cb0662013c2d6861b08b6430c1ac93cd08de1d6c304856688df001ca4e81b30cfa017c23781fc88b70fd4003867d09960cc41b48a73293a06cc059833d01be013c2d686330c22186c1c983810f3217842eb84f301f215d40f585410c1a4b2422d841f099e426a2bac67d0b5a175c32792c3097a19c497c44cb809e001c1fa85ad0cfa527465a92510a52132c5398575094615963798565183115d602783f50b5a001ca4e92510a520eec29586090c0e186c9e68567897a19f42ef92f90ce2175a265c5e122d209da19ec33d0ba24e8a00cc6110b66123400c832287eb001ca2a804e828300d40a042158b6a1f9a104c541003506d60a58734828300cc01191370b6a085205fc219053609e2003c007093e001c24b804f000e1a142d684cb036a08242f082bf017e07ac9a7814121f648f406d817b07ea185430d84a305f23c3c97f41418996013c2d680070d0a02fc0fd85d70c3606d410493570bbe02cc2a28141278e1eca05fc0070d0a013c2d685d70996178415f81b504120fd49ab854d0a8e43ec6b3923d01b616e400c869502f602fc83c41418b5a02cc2a287b327f24f14366814105f1082602785ad06b21a14293820912b6013c9ac83551fbe172c05993bf0e3d06d634285ad0c221bb470781b51aee43448968275048d06d6376861126b24c1c2e581b50702091c2be93fe8acb208c2ba812a8997001c342804f0b5a175c2658ce30bc1132e9839137260e16b434285e122d2149ca2182091aca132a29cc1b10a210ec6127829923fd085605987350f66151206ac0b305a2184439840078aca035430d804f000e171c10a80b305a216b41d882f903ba052c242845f03aa44dc2f0863f0acd085602780b305a2))) (q (ReplayFast.packedGroup 6 0x31b22f6c5ed0bde43da422c7711089152e308854b0c8218324bcc03b0086396a08ac6070c1204524b8c09319bd25a66838a9303da2bea2e3c5c715f92596868808092c718f484c861e92bf19b488e902b04cb1384132495d8b4a08ec8de84cc92b30acc1134365800e0d921bdc0072519089e0f6822706f64fc2464c01d1191049e38e8727024d25560fd81f9006d069e0d386a6928705bc1fa8942835b18240d649539efa060c7e6494f8b5a1a142eb894da38a49441ab8886929303ac03f494797ce2fbc2dd8bea87bb0fcc1ee46498b5a1a0491e41df8c92077a3c1ca1b0f0607b4558432f829e0cbc0df8b909167017c02c8f44905b172c2b64371a3ba175a118c37104610c5626a83148f7307ac3794779884e0ffc3dc46f58126463221ad1a1230610d44168d18811716c4045439d803e0e72045c6f51242022a2fcc8b302f630e21e3d2610ef20f1c2fc494396ce06f44e9493f80c601a475b47cd803e0b3c6664109821204a43cc87cc80f73b2403d4929a92e266248fc4e50a3921d643a89669207466c8bc827c91770e341be88bb0e691de63bc8f171eb523fe2da8f44862f3e6c9fd831680371e6401b801b24b61b1247dc6110c0e180429480a6917b4d5c01b81fb0ea1029e3cc80a7006d22ee0a585eb0f560862386c6071efe1c32453c7150ee24e5c91d81eb0189226e6b4924288bf048c22f910d21f92266092813c902715142a3805f0035156602881630ab11f2636884f117950e061c083930f311ef68f385b9120632e23dac123187d1e6e0918a768ef7048c56f476d83e24c0a373c1f10dcd11b61b7846c8dcf07d4513469992ea0dc44bb466983ea07c44b645eb859e512229fc10908c50fe68ea83f888db11b42f585ed0f3614fa20cc4e90831174626b897887570eac93f85688b0b16dc0d9949d0cfa1fba1c4c0ab07121db22bac36f06da2daa2b1c33911d514de305801a88df00d4956445f82ee165a19dc12108dd061e03785a703d63682037c13d00de061c5b79315027a01bc22f84970675117e0c3813d00de001c24b892f17e906963e0911d0e42049a0c3c06f027a06940038187092e3024202811b08be18b424e8a0888bf06940c38497027a001c0378c092465061e0c381a500de04f42d18497262d0696003806f027a0cec0d2877b0e150696037813d0349061e0c3813d00de15d40038b9b0b46127422f89ba830f04f40378575030d142e0908322830f4c4c5bc406f830e01bc28594470ba2001c9bb92328a1701bc0c385a1263901be24b80070a1618ec037450b830e001c2859447080a048c530450b800e16844978bf884cb048c16d853724ed061e271850b027a186c2d3800704ca0db40c3849909c6001c2d3944704ca0dc453a862d1179142e27180070b4e3194919426584ca17942f18f5088bf046c2024459a51e17ec20244438246101696585e30bde49aa0f4c52f03d10c56316856285a7487418a41b581e61ef20d6c58505e90696409870a82c314f4202413da60e01ea053c14b054d01ee03d80a7092e001c24e813d0c46226c3e0413d8c46247c29d407b814e127424b813d02c201ec05384970b3e186c47d8cb5072a0cf43088121034a229c1698b9f0dcd05865b681bf136504f62d1853a80f7029c24b849d159a029c1c5849d0eb614ac2d680070c220584090801924561f2434c84970c3604f417c813500f60c943cb924d035a14ec2dd832e835b50ec44c811b02b201d439541a5824218042d68611072a229c04d8383093a052c09e4161800e48ac3e080a7092e05840d281ad0c76226a0d6c62b11fd069631584e311fd058691587c11b1a4a3c5b88ab329722aa209ec2f90a1503161b48cb4814f04f409080a712860584053942b027a04842da80190c360be406282cb08ee0bc40a5845f0979029e30d8161027a048417c942b0b6a069419e81b30fb6116412a8695114e025c05341a5827a04842da942b02c2006430d82f9000e19a431d87b5018a0b2c23b81a505e206d465a40c5824216d43088695012e351c2c981ad018a24a449f41ad82420064285807b035a50048bc8278834b184409085b50d0a001c16584770dba14841928e79055a0a0445d85dd1a8e105c0d285b908863abc29e879714bd058609e8121094605844a1c4eb1ccd029e05387b082c3128c9a8800702c2001c25193510f6a18dc9a8892f038a30c46158bf3185a158c60e493f8c22031402c801a92531e846b347b58f6a168c4978b7c827b001c494806f8c4604f403749298c7624fa037c06f2466048c979466998ca19a430a8617216624a461e493f925e2b1a0b0c1610c3e24bc620483981ba44aa285c6070c0220e21c1c3950706142a0f4c2cd03d11c3e387854692774d9c5284933824629e2497c123235a4b4430e492982464b2a490c0fb0501247ea5c87c091374ddc44d8702889328842d58a6084bb097422445218a4247aa48dc16707ba0472481c325274524060f187b3019e0862006c09b0166025c006448fa79e123c17a48ffa46623ee0e28aca91db2c941f18b3c91d316e4116400d801a08f478346e3a1920bd2121c2b50dc6090a471c9f907c627823ddc6330f750c7618e817a91c32dcc5d283e31715237e86c8d2c919b233463c40b180ae02c246ed335182d23662d888d5857a1772468c4e309ae3012310c4d709c2) (q (ReplayFast.packedGroup 6 0x274001828301be06c480882930512403413588cb049d039e1df842900d24ea2008c01301c2406403c9013077e10a4079809d007e000c0d580df050612247cf81950021004e03f901900f2404c1df842901e60ff480d85150025038603f901900f2404c1df842901e60ff40048f6b007e10f480d851508a2060c3af8fc3086a4b547cf40c7a1ca04da03fd01900f2404c01f8d471d26352c34e807180f2404c8c191a10db201c480a407980f201da038c487203600247b5803f091601c203cc00315dd01de78f807380122612038cd431f3d01066a58dcd0ef1005601f83bd07ae3a4c80e80ef001e1d8c8f8807f002a4cca004c009094601ca007c3fd082a039c22840098012129c0074015a2d2209a007c00f02590026004800f258d002600a9013001e12f40b48e930012003c25e81691d2600541e74009808203ac01f80790d4e1d2480c80090f6e406a00ac015001e21da00ac1071f3e003c1ce8015202a01c425e81691d260bf480c4071807e000c6ca8d970952515c0868e930a82407441383c912e5005602e800f1b2a365c3f0835507320ff400a8fc310ee00c407e810b020e3e7c03885271b8501c60cd8355007e36041dd93f7191a405c06e842520361be426086bf2316334c0bc83ed05f609548d14015801e017493e400f89324064007849b093a01da007c49d203211f4809800f08d600fc00189cb28ae3a4c0208d4b0d3a1a7c8d0872f00e20dcc1bc9015002a14cc08e848713aa122c80d84f523da3e7a007c003077e0f3480a800f1d2501de23e9013022e00fc204840d08163c7c8f28e93079a0f844e94073892e04b201fc14f000600fc74980731f3e05443ea8f6a80e740740a7803f1d2640642458cb109124054809901b0782103c36c403f80e6055c7b5835d020e053c01f8fc30252015407a403f80e64b541ae4003818601dc78f80f71d26000c0a781571ed60154084400380ee3c7c07b8e9301f2403401f901b20320f140639007000609bc75781a71291031e0318093050a06d2001c0771e3e03dc749806301f2403401f901b0332406428a842b0006182430580e1019236540f2824d05a60c3c7e1901101220d0c8bb4077831a3dac063818500ed03d60c28f1e807f406407a9013032e00fc7498d4b0d3a460c36c8102832f26e401fc10301ea404c07b803f1e3d03d680c80f50852040e243901481eb000c80c80f5090e122480a8f9f0206080c74991b321c6065a101c103202a000c1e280e1018e03ec806819500220a2c142901f200e19c4187919a8207053c658814f00063a4c0a98f6b0216040a0cbc6f906223f0a07ad011078a03840cb80f51d2603ec8068289090e122480a8f9f0022053c65840f5a032002624380092029039e213901680ef01dc7e1403f81f6176c03490190852103401f9011078a038482785130027004c228403f81f6403404783c52032038414481970665000e8e1800280271d8c8e386d88013122417e8f9e8007406480d85152036000c80a80091e3e023c0349019078a06d4009901908560f1401f8e9301f6403414482852022401c1f987630ec2471c35580e718fa405a073d01901ea039c7ee81d9205a0c4c4c640f587fa10344438357202500fe80c842b078a0384065803f0ec611441fe8403081a405c8ec9012807f01cc1e29019238e47c4363814f06ba055c7b581070db2040c8094013a03e01a41e29019007e1edc3b1875f01ea1e042e1801281eb0f148e3887e807f023c80c83c50369002600190152036002480d9017069a066407c900d00d2406421583c501c200fc80382af09fd00fe80b80f901ee406406480f5007e04be1378d98807f3a4c757803f1fb903d61a6901908560f14920400981f2403480c842b078a0384004869d0d4e460c3a4812f08a203d41a383fd110e407a004d01908560f14070800908ad04be1e2901908560e92004c069203210ac1e287630ebe471c0978d93001104be065868f01f2403414290070516407c07b8e93203202a420a82a520263abc1014003a036000c09790ef202d04be80c842b078a0f2c3b1876123e2334c355812f201a03e407d8f1f1d2626cc363412f878a40646ca8d9705120a2c1429011203e401c2418f1f0806039c7ee81d9025e404c02f82211d2612fc4c2412f9ad613040978fc2897f032c061835507ae00dc1dd855d0219088611086c08907401c80c80f71d2640742a88fdd04de43d21e5c3c52032038422884031e3e03e4445900c8007406480d842b07963c7c07b83f31d2640641e280e11366018c3b1875f23e20024001807887e70f1480c80e108ad0f2e80c901b08560f14070808f09163e7c03281a30d7a1d7c1f98450878b0ef480c80cb1b2a365c1e2901d07a20f2c749901301f603dc1aa8487201a3c7c1dd848b0906406c28a81991f3e01944de828905160a14808901f200e34d418784be937b4064215808f01c249b41f9c3fd08060fcc80b44bf850a12fc80343c5a03240541e2901c879f404c1e7901c937312241ae49b389160d724c6c1851f8526160c68f6a8dff0acc0f6863b0dfe1f02446c33d01bd1bfe37f911d26f11abe7b38e5b043a3dba197c32f1119191630091b10b6a19e4a0d8545070e19148b4895a8c8b19144c28087070a0324357827c930b4b7439cc0c1042f1ce410b497f974206f450881c50946) (ReplayFast.packedGroup 6 0x2b409e849f02ea05449ac417582c6001c1fb80ff255219642d686850c22196c2f08ce304a105cea06854682c7127c07f80ad0b5a1a144588547196a14a4029891f0731055e09e800704c605cc8398ebf207a3ccc83a80f30f6e018c049842b03321d8c3af86bd23e21bd414786c70006416c1758884826f0b2c29040ff8a06141407f81370b5a1a1491e9359260e02b424f8151892e4dba09bc5030a0e16b434287ee81ff02b49c385ad0c221a1400e80c3093e021c07f81210e72146c32d40ff815a1284282916d003a3194016809902ea07f409e896112d623f44b38137118103de2d186f2815b139c6d6928b09ce16b4308868502a24c1c056865b0c06180430286450a96064407f40ada5160544983868509ce048407f85ad02ae03dc21e80ad0046431a0abd28b0b5a0fc20a8d28b0b5a1a141f891690bc1050649288f3111e1354379413991da2d4a09bc5bb0a4a18642d1831522661cc41928327046e4cc459e41158b561a32086cb1d29162f42084c1eb00dd005e00b8a4a820f0714555403f8cd200fa081ca25038a1e0a07fc5af083e108407bc0f9281d03d6270892e81cf036c06580dd01a2391438840e3800e384a070c33905960c7a067cf651eda087472c40c78c0e150423f407f9832273203cc07716ee1a041824077985e446c0038c2d0c5a01e4595807f186248cc03b8ad706422e9c125833905961f5ca2a93a327ca148203fc07916560b2c03b8ad7064230b46178007223648ac94787c70b3e1f5c3c4807f185616ec1e190a5040e0c9417382f905d901fe30882cb00ee2b5c31a8907260e149c0fc881280f32ddc6168c2f000e446c03c8c31251e442c2c5807c80f301fc5bb8c2f000e01e42cf87d728aa19f49d18c2b064a185c9a2869680f330b43168c2f000e446c30f86171856515403c407f96ee30b43168c2f000e446c2dc807d186201fc30f86170b9230aa03fc07d186230b403b8ad7120e168c2c28bf280fb0c9c85240799852511c537407796ee30b403b8b2b109618b42d284a9223630bc93880071862187c19c86e90c2e30aa03bc95914dd01ce38f895a807f26540f6897c8077139c037403994522a6c51d89692815005e0e28a8c802b01cc8cf8051002a129430883bd0bd6164c001803f0076005c003814112fe155403f80c700f23c8471d8f2d056a01dc8c980370d3a00e402d807d0932001408f8a76818f005c0398003094a467c003897f0aaa00fc00a82251d6e0b440d0407f80e617ac028803f002e05044aa81d904a643d4475407980e6005400b8007000614cc1de80791d4a0ad437587570b0d01e600b80070a660ef4349407783b6124486c4017807601cc0018015077a3afc03c80171e6601dc81e403b802a164c0398051007e17ac30880570f66085489b879927d20bc200bc079002a3afc039919f00a200fc0018533077a07648b588bb1e66419401d86c104c6425434e869f209a41c48c9872f050e082c00b837507fa0f7203cc079029201cc00a880700a217ac24c8e0722d21bda03cc073007e0b44178403f80e6000c00a83bd0132026c0468097013a02cc7998ebf207a41c47e680e3051a01dc403803f00f23ea483b819b020211c203bcc950d8100fe1de801500e6467c03b8003100e01e4245803e80f302740599071013640f404b8f3301a2033c00e802d002a164c039919f00a207ac2e985d50eba0fa483981fd0806048421c88f710fa133c2c786f280ef02740599071012e3ccc410840320e501ce00a83bd00e6153c1da893f00ee026404d8097013a02cc7998ebf207a41c48358fcd01c651a4217874f238e438c3e28fa905d6416c0ce88d680ef1844039852700a2075c00a859327aa1cd49ac407380a2389c06781d7117649440288e27019e075c8a08f470c1250e447d814b00ae016c06c93e505460c5c897883c80a3005465a875b260e16b41c680510fb2209c387814b120101c6091854880d7026c04b80b312ce23f449683e906820f8c43a904880a332d41c684a5057204f41c58a7715360df46c28a8d14d2137c2d1862d114e129c4c14015802a0f6c65a4015802a09148cf805101f6256c33e93da80a301440354015802a091402880710f6608542de81db0bb603ec0b98cf725f101c602880c300d7129c8c8403f9e86217200ac2450fb217aa009c74b05b5004606681ab022a00da007c4450ce24fe2004c3132801000e00180731e3e0054809800907fa359a004c0091f3e004c245800f00e63c7c80a801104d2058c8f240118022405c1a691c700d64062009c013203214540798011202e1d8c867400980123dac00990190a2a03cc00890170862115407f8762802b003c0398f1f0026406428a8011202e00fc020881a801f004c80c85150022405c01f800f202a0054809804107b23a4a00ac00f202a01cc78f80132032145400180151acd003e1de80731e3e004c80c851501e6004480b8003069a01c4809806b238e003a038c011202e0d3400990190a2a03cc21883ff08a21d8c8e3806a801f1d8c0078d668027406c2438071002601cc13491c91e3d004e80d8487202a004480b800900263daa038c487202a004480b80091ed60ef4009c48918fa031c7cf401180ee01fc80c80112036145421580f307fa01c409c4011820601fc80c83fd00f2404c0088fc30122064c073801301c2))))) (q (q (q (ReplayFast.packedGroup 6 0xbfc256855b138d0a162898348850707c40c3426f93a6001c17f826f13aa18cc08e867d28aa000c4e789cb0c2e4d9c41489c70b4a168c4c5833b138909be17f89c909ae49c42d0804504d3000c1a441878ba2061c137849b10dd061e4c1826904ce25f40c3897484df09bc133897d04d225d42d383e10936260a137c26712fa09a44ba85a712ee1a642a4426984d21cac32686470c7e091a134c26f1306099c4be8007291a25b42db826912de18d4190851901ea25da134c26f1306001c3188269246509be13784a112f509be289872a84d3099c4be85a11301099e001872a84c718bc2804259871e126440e404380ce1bd201ec03d0085042e085903484a7134ca1b425185562362089c2d90225093600388cc8443048c22e8177107624d4420413f8c6a149c30885b526ae05cc165813e842b28f426584a104170bfc52e8203149e296c00385a300de138c0f58962840729741018a55042a297c1058a5d000e0882125c0030089088652e821514be48ac3e085b7147a080c52a82ff034a28bc31a8321000601144af823914a108561018a5500060472105ca1d00060d9402242038a26080c52a8a3d038e12744b94203927629720fec63f0c8907ce0d28b5a83cb2fbc9b38bc680ff4d9c5ad404596c207f40f28bbf008a2b0436882ff04160ff403f8bcb04062f8c30a80071b6a187c76a87c10b4a447433687771a2a3f5c21982db24ee07cc1f5420b808a1b440fe82ff098e1c0c3e08db517c6082c340880504b1082e36881fd008a0bfc26387030f8236d45f1868d221212e44e68045158207945df811f26a60b6a03fc1fd03ca2efc3e48bd50942128c03f8be283fb07942708bbe83cb2d8424b878e808b2d8410186d103fa2c645f18615000e18740f287c10f7e0c943bb90a323de05c4022868517aa082c3688007251e13445e5420b97c21b4431d8bcb0f9213242c491de808b07f458c81e5064a47bc0b886d10c2a001c30e87c10eee2f841908635041618ec06b804500da2f545e58597177d082e0fe8b190da21854003861d0f820c8431a94b9251e2ec4036884c83fb07f45b08203837a12a44e641fd8da22f8c00392eb1fae046c24e89cc808b1b44003928f03fa01145e541fd86421212022c0070da2135c94782cb03fa011418c41fd8b3e001c30a861d0f961cfc1928797068a16e4156842c808b001c36884d7251e185430e87c10eee19b488e86d3119e234c0b88497177e35f47eb82c90db60b6c1639277080e01141a5868683cb001c36887df09da2d840e28bd5064216c431a8239177e1b4430a861d0f820bfc815928b01ad075e88d892f00f1009e29280268117096c04541bba2361a320dac4a50ed600520d4c8510c45069e19c82cb223e1b0c62c41a180ba32d20c4c1f504764884952871906ce06242f4419b847613344ae87bd0e25065e4018f050605054e23381531f260f347c441919f2a063479f41838cf222f2092c125030612945a3418386121c8a0bcc109039104960928191168d04960928183032e2d0c0bc9306832f2c5c0cd84a9032e28d44d281830b5a049458b80750e1205e4745419d80b21a520cbc1a103d606740cb41a18b5a060a0cec183162e3ce45a1819b8af228d20cbc12500f2048c0c88b4703062c5c0cb819b0952269451a870900ea396a0cdc1830b6a507c5504197824a04b40c884a9168d06460928185a2364c4c03c41258306126c5a3818503d604f409289a5037a2c220c2c49b168e2c5c51a8581030a2d0c30b861d0f82447416d81170306126c5a38b17146a16040c28b430c2e18743e08b450fd652e4591418589362d1c0c18b17146a160459a945508222d2459187f31689060e5a08185168e2c5c2bd862303061f020c2c1bb1611060e5a08b17146a15fc0f887951f5a2d120bcd11b00f207ac25284a9162e269412d811f25060da49ac8a35134a01d45a18579134a01e408f812d1cb5012617c885a8087010c0248e3e82eb378c09e41638cf64c7c19c82cb04cd055e33d92a106720b2c247415189ce10ea095c63b025503fea0080d481d32fac5db886122b22fba056c9c913a20f8c4e240038942058c24f80ad0b5a1a1400180e910c203fc9ac854502ce14a41b840ff815a000c34280ff01d2128c28e84e5112e133c32c849f0b5a058c1b490fb218605d40a88c0517f60cac14f856711da07ac16185f9260e00640ab887282eb225c2d68c5d187e0cac14f856716a607ac16185f9260e006454d815785f2209a0a8d1db07c6168c4858c2481d302b434285ad0bae253425180ff000614742728897025a16e4267849f23b6058c0a88bb701d22faa0a8cf911f1e0f4472a40e98b46225c09680ad0b5a03a416b87190f16165428f892305f23de2074c5a30be64702058c8e31425000e251816301fe02b409e800702a2095c17c8ebf00c6000c4a7905b20e241d40cc80ad0b5a1a1428e85e120e6139413180b1025a40f47998e19051e03a2001c4a30b5a001c17c800301fe1a14192851d0bae13942dc812d0f2e17ec7be400382a24d5c0b180ad094603fc2d686850a264ecc0ba85df2652197400385ad05f20cf498f8ebf20ea000c83881a925c2018c0cc80eb086202547e6903d09820a3427e415182a203fc2d68685276602b409e84a302c6127c2f080b1226e0be41b883f502ad05d6342914a82a3) (ReplayFast.packedGroup 6 0xf629e8e4d01150016023803d0009013e24c849b003e12748a282cf08c2184c02482f90bd6164c18685da806701bc033402b805e1b14281850d0882111406580dd09da00cc92d8469059e007c0158031009e127425490fb073a00b48538087093a0b3c018821925f20c94039809d047a0ab403f409d802e001c9268933116901fe111807f12fe4aac2bc85bb0f6a22d203fc007249a22d473c83ac80e7080c1118947000e49340f2404f805e1b14019925b009e183c24d8af90f99013e017801f006602140a582f91286001c027403388d2052c1ea80330a1a129424f84a709da0b3c17c82ef00d70c9403540338066052c00f802b005e1b1423483d5035601cc06f87d90f5501ce24f84a700e612640be84a5029600bc362846907aa01fc2d7809d1f62012204ecd6312c901fe24c849f00e605f40a5802f0d8a11a41ea81ab01f2176c707866f0a2101ce028801b805e00cc00f802b006218442a0801a8093052c167803100922152035cacd0fbe019e44f889c809f41cc75f8fa905fa41aa017c3610b1a0b3c018802b006611a400f84a7074e05a43088593214e029a016c61107020822006c00d0366527433e8073001a19f40d981b5005a00bc03394550b5a175c3ad86090a561b94027849b072a1274150404f8cfa18cc87d84eb0742013c191406783665274319861100be15040ed93d50e3e0e0c89a402f996a0cf4006945500ce00bc01685ad036652740da806b00fe076c38f87f9282501fe33e895b0c6619f419c850b074206d4006802d005e0cf4a2a806700d632d414581b3293a184438f80f9226e35a489784eb08c212742c1845a80d751542d686330c222be424d806b03b649441ac81ad001e1252035c67d02660b8c16f86e280cf08647138724805f5154a4e867d036a0cc41dd852924a100b6006833d03660a2ca2a85ad293a19f40da867903b6175c1dd82ad11b603e4279827707260e3c1c0802d27324be41928339001e044c9618751026207ac01783c7021a39e403f402f800e193c4bf402d8cf20034a4e828b03b603e413b838f06d21614a2a81b50e5600b4017806b154e019c5ad406b836a022c035809b838e01e2035c1c7157e019e0f6829e805f15e4197402d801a0cf40d9949d03b651540da86790776236c39585ad051603e413b838f025a0e041c984f3055a16143198611005a48d415884bd02c6044c36287b327d21d0c11381f8805b1cac3578f7d116a3664367853b043e0be40458f7302ae08ec136400d867a06d404c802d01360074015802f012e027406180b300d60ff43c9800d04ae021c098818b101e001472d8f911eba3dcc075853b032625e42c880670b923e52033d0df04323dbc7c68067085e0a341f3418b812e0fa400681210b5a00b47a281eb00d619f49cc818b07d21e4c05986230f824474910947906150036061801d005a16b419e81b5010e43ac1608f3904320032035c2a30b5a19f42f085d70b9201ac319849b282a04842758438854719f43198865024210e4151849b09d50a8e43281210cfa18cc21c84eb003a02cc0158099093a0be409489528283149ca42406b87d2463c151873b013a05043dc806a82831cec8c780b3027a07ac30f861702810a8e39d83e90166223c44a889310fa185c03041ef8166027404d809903de1e1483842a185f223ea0edc67d12b507660ed81d9063a43e2149c11f2501072631d81c8851f133409242838f62037c33a829d0bb9087e141828e843b0a4c10f821d1d590a4e805822b1d1d0a3e4c481c513250a0e0de87ce820f041c03c426fa442049212cc36d13ed07e608a826f02490456250801383f2269c08a89af135a26ac0098003024907e608a89af135a001c91587c10c56257c4d081f9135a04544d786150c5620a424b8124822b26b408a89a705060962145d49d0366223212cc007039207e62d089aa822b26b40fc8114840b001c30e41f990a2079e0038622822b268c3fd862f0006049426881150b0a261c34685a5135504564d680070ff651544d486170c3a1f0488e8003024a134433e862f0c66267c09e81eb022a261c09081f903f610e417c88fb09d60b541618ed28027001c12c85a3040a004c037828b133d004e12c85a1002607144dd4013840a144c00981e704df07144cd4013840a001c142911d0c36144c00981eb0525004e8a18012840b0a3c12c85a10b3e0a143b2866d040a265413782a1131e0ac487e42a18a7e0e3c3e18418840b09642d08007064208144fa84f124563b5442885890635081623b813f000e48ac3df90a3051e0814142911d054607ac16d82a10b76477c3a942a38c36144c149c2b909790816274853f071e1f0c102428f8c6a09642d185a1050a447400387fd00de277440581eb03f248ac9b382d50f7e275c16190a30e1a429c4ef85bb23be2762145c1eb22850966003862d0515079e003861b03ce0962145c61510510a267d585f722350a1630a8d9c84df1d944c8426989c2048c106c1f105b60834422871a8117022c4e84211a1821bcc31e82ad03d61c9ca0e8278811709bc340808b0b72084414240ad85c23ffa045c285024209a44d88289133a0a14022826f0c1e022c0e289cb1392135c0bb92ef28d6091c056428986920a1413786810c1e355426783210c6a09a40228247015a4bba142c2691316011414289cb04de)) (q (ReplayFast.packedGroup 6 0x27645681f1106d01ce02b936711422264039408783ce015a039c1bf1001015e02b80cb100201cc25081bf1151015e02b8087013a0714433409d80ae021c03981bd09721fda02bc09d03d601cc04380930d02015c09985ad260e1d6c65a82f70a5632c493d85df043a099a04ec09d00af032c0de805681974e6c039409d813a01cc159813300060bdc395409d8122023c049826101a61c0438285ef22121b5407682db038a1b6c08b88e500061fac03c408780e6126c043809d120a015448c88a5038e204204ec073013a19ec9cc409d81220254047809d1262040406e8914813b027406580e900f2040624d807281d3246402ac091012a015206ecd7d0efe1b5c36d40cb80e61a0c8628091012a024c06587af0f5a1c9c3be80e90006037426b84c909da1a6c93a85a3251623ba06ec0730c1e024404a8093114a247418392751102133c271843b11cd032e03980cb01d2000c06e40e9812202544938d7d092e243206ec091012a23c448e8d7d095a2422065c0730122023c3bf877d0dae1c9c00180cb11e2247426b818f095a12e48dd40cb80e6183c0358091012622dc4938951060e135c44887150642169c12388f4813b02740e288c4813b07140398091012a023c4528dc70efe1b5c04e40a1838a252a04ec6db037e22842598800810f1284039407f838a24f2039c8bf00e607144a24073925622fc048808f00e61dfc36b81bd105612bc36d891080e7024404a8d7d092e2442035d25b1aa5015e412881f011e024c47886fd0bd101566be877f0dae023c36d404f800e5232023c4cd03f100f609086cc805718e45b34025a4720a02008c49900210076074897e80231274309846100e600740088025093600ac13d803384b60fda015c46f11bd009624e801103d6007424d8073004a3b4c01584970a3e0be440b8489236e019c33386ed06f62b32015c46100e6184c0128df50022007401584e90736118400e8011093a009403986131da600ac3d28655061a015486c820100ae3ec424e849b05f2004412280a100660ecc17592d51e1e3dd2019c489007900ae01286130022118486c801d04920802012c49d0022007423086010c860094015882d008e51fc23f402b802212742308643003a096c2c9802b28fe0b84a3e847e8057004424e84610c860094039801d0056096c01a86010c66190431a81210ada074c8168d5f04fa125c23f85530d12016c1d9402b88c200cc02384970055011e30080cb1c2a164c41682e105ca09ca019c6430c02118424b847f005651fc416402b8c664ffc86385390766096c02d4025893a00441db83b921de4ffc12d82168023127424c85b10936009424b80110ffe00ca008c4790242208c02380730936118430980110502479402c802b0c7e013c3b4402ba7c2196a008c12110460074309806b23ca154c008865b0b261ac417080c08023011c13581e9003a154c02c80f923ca01cc012849709361184309863f1da637d43b4814b00fe00ac0438011090e1a842b5408780e618fc7698561010d00ae015888280ff157c03f406b88c20094090804700e6007424d861306820a640358ed31bea196c74c87c32772021c3a682f919620afc1fa808b013a0bbc0a68489088e1aea04ec2eb1c99021e2b5848b013901ae1a082990c6a18a41d58ca321de107a029c14b0d8a002417a4047804a125c00e849b00e60484230806b0b6e083c231804700a63b4c29881e300ff0be4413872a80a7009400e849b00a501ae24b849b0065014e13d812108c2190432183f708fe014c02340258b62009202ac35f224e1d342984025804a015402e8497093611ec2118032804b0094090882300fe021c06e846100e6184c769801d224e14c42b084ed092e126c7d882f900d6114a06ec07300fe3b4c012849b05f2205a061cead1d42202412140b3a10e425c1e68eda810f01cc03f8ed3004a0484309847b0cb6021c04ec625102d021e090807f00e63b4c2968035003101fe0128121008e11f424b865f0d2213ec025806500fe0d1c90c8d5307f61f1408086bf0d1607340e7866119f6198a03fc5930c7e118403f808721ae0304170800f0d621772043c59308c2125441f90ef018247ec17086b10cd501fe27d85930a9e01fc24a90ef01820b8490686610d620fec0e6866b050e243a03fc601090e435c06082e1209e15b202dc59305c60302012c497093621ec01984e90d71007624e8025002a01cc03f8ed30a5214ac23090a70936048430982a727fa052c02d84e509d200744aa8032803b16d400e88c9104617142a0816080b7184c039846100fe429c153814b1da616d4090805b08fe031c411838280b701fc309807308c2429c153814b1da614ac9fe812900b6068203fc49d093218047bf849b228a4f82039c60900fe517c039408596e62e945d488e1234d01ce24d808500fe0b3c16682cb00e5021624e82cf059605fc04282cd0402015c3d2845a810b127424b803280e701cc24e81290ffd01fe03f82cd059e021404b80370c0a0e0c237837f059604843d080ae810b0b3403f82cb024211f434a80850fd6118c85b8798810b184c302812108f201fc24e849b059a0b2c34a80850cb619f410082cf059618140908383019a0be448181ee810b0b34881407f859a0b2c090805f033901ce09084610b6e02ac107805b1e89011e8f289210109) (q (ReplayFast.packedGroup 6 0x16d42a685270a520a049fa805925861eca0b2c2bf27b610dc13e416390c603520b0c16d0ab1055e0d5871082a718b499e40f7824a31c407b8c0e829b2dcc2d18ba48283306c2d18c8081ff44f407f40cfa3aa1f0a004d11b064a0c840c081710012090415680cf12fe02bc27692ab0c32444c3f187e90da61cfc0c783450dbd033e31187c10da639e40c78123006502be88d897f002e4aac30c80af0dbe39ac0e293dc815f063c06786d50e7a4f22012c0d5205a00840578024825f168c03841298c5e339a073c68101ce192208cc1c50065043600180b7816e00ca048c1f5012100ce0198075147e04340068b78806701d45c08079006613c45ba403382322dfc5c0803316f628fc2bb87d31da904360f8810c823301d40e18078821b00cc5bd810d0ae628fa086cb7d1f5a1d042d0862d037601d651f800316f207c42508b7f03ce1f043ca800316f200cc5bd856f00e900ce0198b7f021a000c28740759f5a2df2019c10d097226d425a8b5b16fa000c5bc8a3f00ea15fc0f88fad0f3a1bc411a8233055a081c019410d821a51543748b7906722c1c08c8b7f03ce1f0488e8129244104663748339160e51545bc8fb106c62df42d8851f155606240cd410d96fa04645c0862b223604bc55585a5021a49c45bf412f970204bc0a08b790a460434094814c821b043451f414d86f62dfa0a0c8a3027d04be45185a1027e2de208cd11b11462c1c08c8aab025e1bcc2d185a116d62de40c1935900364c1a097c1eb260e213a094c1f1147d04662d286f303d607d49838b78821b2e04315911b0266043455581ed0b4a20bc17b8328821b12945ad88a3027e2de42bf810c80672df430788a316b600cc5bc810d017e15d41949318821b446c3b640338b5a149c983920102e600cc1db879910650426003857912fd04168a885e082031ad41c2854c81df03d458f40ed83ce1f040038703251e18bc03640e9947628dc0278a1881bb258c2f185ef23c502de0e28078805b00b46d240b3805a130a058c02d229d02b600884bc8117205404540a3843e013c33340a1805a0f441e680ef0166408c84581531f12068c14a81f68107153c1d186350d6e02b49ff80830cc20b8c33584fb050e02841fd890f23f6072c0e8942d0cc5028631a810523f502462d48350811f023c0df81bd1705023e08c89b680c301b4030808f023a02442528c530b622bac0fa85af180a317424c85fd184902460368061011e04742528c530932127c7d8897f18ba16848ed911b0df61e1c03f8a82811f000c0478bd116ba2f240e384a90115023e00184a526d902369ab85ad25c240b446a406181220234030811d162a2eb409e800303d62f2426d86f30b462f3a030c08f01422cdc59080030282508459c8617000e056c0308b3a814304241628095800e4992047c007045e05e2046c091012a047424c80070b5e028459b8fb11672185c046808e81430b142d7809326ce29b47d881f1056e3082049d367183d02460488093000e0ce437480a10b320724a46930315d102865728b85189e31449c78a7d0c2e169411486ff0c3d024e04980958752000c1d74093812202740ff806e8123186c1908ba705960ce4a408f9b2825023e30e87c1223a48849b38b28811b07c4519406d810e01b46304087810e4d9c6134087810e12645e94087950a01b463085810c461f043ca808718aa07c47d68c5e810f2e3400181c5189901b603684a9000631344fd81c7171901b662a806d0936309a036c46b00da215c043406d88d601b2043ca850d0212945e9836f0afe083408f939913f501b6613812310ae318448b800702be101430e863712be1f02035c00311b9015e2d880a9237d011e509806b1416168404389f90c5e135c34686c9008e015c4f0404780ce1a144fc862f142601ac50585a109ae1a34364863d0e3a021c046804721fa18d4190806d13dd023624b8896810f284c4fc862f1332169404389e11ff602c431e870700d62664505892925de4d840514087810e01ac5054087942626642d289f90c5e148c0fa84d70ab620bc4fb89ef022e1f9a03fc573264901ae001806680af08c400889ee80ab059417c402d805a015c003805500d623c202ac02d00ae013c438805500ae001c31187c10eee024404a8d7d124d0156008890c805b01540168951000601fa016c057000e00b4035c1a90f5100b602b8087014221b40488095012600b4035895711de36d42d187c10b361ddc2f890ab123901ae02b8007012a023c04986110a4e4c1c45c806b0c6a0b2c1fc9049025e3cea035c057000e02540499185261e4122016c057010e0284436802d0a3e17942f982050f824474390877700d64cbc983406b80aa024404a809312ae4f2c444891d1afa2e7c484402d80ae021c050886d012a024c2cd859d0b4a16e4016895710d20a1403585af00aa024404a80930e421ddc1838889064224746be8dc7121208e449b402d8b5e0234293930726b201ac0b980b70059028602a809501264a8c4ab80030141021e043809d80060032043c0dd10da021c3e087a70e4202540498951013a149419c84ef0b3903769db80870f821c84a2a809c81a70b749b540cb83d6226204ed1cf111101ce95987c280ab22dc02a885f00e6229426b862f00ae001c2d2896280ab229402a8011114101ce03988a900060272039c1eb00e6) (ReplayFast.packedGroup 6 0x446c0088053008a008c88d802b03ce1f0488e87dd00921fac08b804305b5008e015805700a6011417f81e70f824474381856500b616949b380231575016e0228ac326ce08545e181ed20fe1faa02bc053008a001402b8059893a02b202bc02b003e079c3e0911d03ca0c04a2981f280a700ac17f81e70f822144029868d089616844af80111785014e0158051a96a082a024c4dd157d010e0f6820a80831384038402b97a20bfc0158003008a010456285a903ea135c2ad882f178a046c257804680832f440158041064218d43668bc508ba000c02282ff17d616840ee4041808204745f78045163a2f4417f8b6717d6049c26b93428083000c015402f803e30d433d93990066026c4f4402d803e00b461f867b27321ca4016c02f003e00b4299911b0082167c7d8824c808301c429a91db0a0100be254853a805b007c973867b005a4e6491a402d8cf614cc88d802d023a0dbc1068a8b1492071c9cc8980805b12ec29d401fa6ce007c05b402980f2514c0924025932a1694504401f88ea4ed403781eb003e009438e87cb03cd007e03781eb003e000c0038ad101b900969108852803f000c00f881907d2142a00fc5b1067a513c19f871f01be10b402b8cf50b92079c3e080070672056c095870300de07ac0f387c1223a001c00f40238fd6127444d85b3087e05d4274807b071e1a9200ec62f243d006e33b84450ce90056512826e801f1a0400785ad013a041400a8681000616b426c40158d0216b400784a5002a027400d81d5273204cc2e68709282a007491e86110a4e15a40418832803b184417284f30a860b842b093ff1025006e2d692b4802b008c89b943f0cf250f2007c0050d02256c15f80150c0216d4046800f0a9a04841a084170741003e25280150d0200244ad82710b6a2be4293801b0956003a00dc6810b6a0054294852706e200243138607259e0b8c24a401582660bdc24d85b50a8e04b4a2f800502e64d5c00d80150d5a05fc0c18097101e51da00ac5b50a8e517c34080bd02e6184425283591246329c3138009092a016c05a400f801e149c2948681094a0dc4961400f8a524d5c2da8955006e22cc2a6400d801a0044007400d80060014008800d024a0714587400f8006446c002814d013a005400e800f260e07ac0e280f6803b2d4c2d18b24801f25fc30c8327001e0ab49258e6b0e6e22bc88e9452801f04842da800f004a176a006c0051186000c88d85b5003a003400a401fa4420b6c39985a301dd00765a886df002f0c9c0908210802b2d545ab81410fea310a007d3570b6a032415f825503b6327c0b14009a6ae16d4004800f01b2036c0d781b125ca030424090a70fd9003e04e8003001e149ca218510801f027400280090b6a4d5c00a86810bbe122417a9179001e176200ad3570b6a00542798744802b02740048005282645e400785da8013048404e8003001203340688510801316d4304854703d605cca2f82c309da001400180090952005416880110f320e0416e8ca725c61a8c900816501aa0ab415e801d0ba6005a00ec4ed088a005e04a897f010a02e481288350271005600485b50c1205cca2f85470c0a00149ab82cf03060e0c09881490eb20bcc0d8917901fd002600482f9002a000c05640098b6a18240b986050d0240a4313879905ba502407392ae800b0b2c190809d000a1fc409f8fe3002e111457c800526ae0c843f8813f062e0024174401786420972004c00906421fc41909357027e3e6c94d8218801300240b69428801312a4002809d26ae000c2da8017090e122424084a7093a480400f816b08ee0b2c2ab92f9001e00742a6823d04460afc0148009030605ec6b384c480130b2c97c805321f60d0404f80088053001c0848946803b18449ab85b5059618d423b88130a521f0c19a8005001e0c9404e84ed000615044aa86c50102055c0b385db0c960ab48ce841f003a001c3ef8e7916d1007e1908827100e05bc0fd810b24fa1e8a00bc005090e480404e84a9000a13b4190800305ce0c9400b87df151e07145264005864218d49ab80030b6a184412b802908ee0b2c00888130c0e14a42938317003e07ac0fd854112aa029c07e92c302960bd419a802f029e12a4253816b02c24fd41b891dd0776014c8ce842503be04340028215005a001c00b402d818613dc0508466800b00140218041005a0a7a020d045209641240208eac8087001c0848bda800b01240168043000a3e9428a8fa2800b00140ca813b0d7e1aac028818d021e210a028cf271e9238e2021c0f301ca3c8a016c005008600b407980e501d6390a016c195027646bc032802d12e20a340c88f491d45010e49c82a901ca4cac05280070d523e847df8199008501264358049052201447428f8480a303cc28a802d1f6501268208515208500be0248625094a0dc200fd357064218442da82cb0c6a11dc4098527062e14a430380030022446c028854d06d205a4080802f003e01641c9805d027a04340578def092a04d41338213026e280409789da826f047c91d86af0ee61b2c0ac822504563d82057c05100060dc41dd868101b605ec2628016805f16d4028832108ee18449ab82cb0c6a204c0b48101055a153429383170a52181c0088029013a000c3d980a7287a4b0c1b88137005e192c3408625064a1b1420f8171013e002400380ae82d3)))) (q (q (ReplayFast.packedGroup 6 0xb6c08b8ed31ad214ac06386590bf1009624c8058803f000c005c01f0076002c00a8028803f00ec00f800b000e013c947803d0086046c24e80248087002c00f800724561f0488e82db092e289201ec1c507dd00ee26b80448053079c428804f1062171c346401f800e00540148001001603d4003804f186e48ac00f928e8053002c2be401f809e2b6437f80328017001c00a800b009e004407a8c368017013c005801f002230ca00fc00b009e11ac385400b8b62002c00f800724561f0488e803b002200a201dc04f26ce004459640298d0a01f4a298074803f002c342800724561f0488e8635064201c402686cd099e00ec0f58da105b6048c98d400b8016001c00881d68017005400f8045000e4ae4005804f00221e3200fc00724561efc85188510c2a0054027883106420b2c02291df0fca16244144015813a007c3198043002a139419f802900de00f40ff4029a89e19f42d780732262067c19180a90505005604e80430052079c3e0911d003e004400a4029803e00440f38851008a04a404e801f15a213a40464001811e0274024802900022a7451587650f82079a000c08f0002001403b404980ee0014047400b9b6a1f043bb866d1019000630a808f012a000409e81eb26ce4bfc04984488003197404780010092008a000c00724561efc85187c70eaa1f043bb866d07fa00a426e807705f6013c15d81b9008a1e4495c91df038a113c14b832d0e5a494c3a380b3101a018c000800b00d20ddc1e9409590b200a2047c04f148a07140144077809e01dc3cf8077009e28dc0f387c1223a133408d849d12f901de03b81e70f8244740148053038a28b2029d22103d6014a03bc077011e36d43e593670135023e00f936714f101de9b38a308053023c03b81e70f8244740148095051e049408d92210196061a04ac00300ed00a6047807703ce1f0488e80030051023e03b80070006075c0f387c1223a023c03781eb05b6024e08d849d030d023e02d8077809e2a1c5228007037a25f425780f514e1014e029813c809f025c047800703ce1f043ca807703d63eb40278bf9000e4d0203bc06f009f013c30d81e70f8219b40498023012a18d4190809700c201149c8811900ed026e0938032812b025c0f387c1223a026c91081f10cda024c01180452722007c53c81e70f82026c88e80a1244207c40ad9375012902860f387c1223a026c91081f1012e188204dc04f0022079c3e0866d0126008c022939102b6007c5978b330b4252cc93840978022013a04ac95f14e9024e253849903ce1f043ca8007009e186c04a84e7071201c417c80971f0202fc1b490f30126164c0304097a23a48d46f884cd03e228e204ac499003e446c00384590a661bb203ec1e70f961cfc925921700f9024e10d8275017d00760f387c1003a0112027c0930a66013c0514093892e011426b862f03ce1f04027918703ce1f041588391006606f44c7404f8946023c24e804f020d023e0f387c10cda4474003826509c2110a046c043064601ca045c08b008e06f45ce408b89464ba2043c123108102162cb80328107008405588fe807f00fc0674081807e069a03dc03f102501ce01f87ba80e300fc36e406d807e1232030c03f048d017601f860c80af00fc303853680a316a48cc404580a2000c030804500ae12e4629405780a20184022805709722a0a02bc05d03e2015c030804500a212bc25b88ab184a11b40114057808a017403d805680c3011403080510942011a032c36f00450116032801f00da079c039807b034a01c44268c5101da1694040804480e301cc0f38065003e01b40d287c10c5601444af8c2326ea133c038408180ca007c03981e700da069403d805109ce024c038c03f03ce1f0400f806d0c560d944af807080e7001c03280f50065019602884af00e601bc0f58065000e01849a089d880e70144257803f00ca001c0f387c106a61f2c02884e500c226dc4c886dd022a049c04381210f750196028800300a2018425789f480c306f4032806100e6046c03d8b85252a2902039c0650046014425a807280f7000c028406580ca125c028406580ba0194039c1bd1715019601f814f0ea60144289815f003e01b43158db528a24bfc3e081eb007601942bd895f06a601c659486dd15a90196028800701ea000c60f405d8942014604784a900a22e0c5c5936700662e240f387c10eca00445564051838a312c0f3805100da069409281851892079c3e094b917fe016c62285a1288e29ea028c09d03ce1efc3e08c4902be311402185a101c6148c028812480b7001403990fe80af314c2d08c5c80a7001ca488ec880a30da4144404d807e0542024c5ad0572356c1c38679089a077c3294045800e4a3c2d18ac9164200146004043807e007c19c92a705964e8c37485570ede2e7c00886e501c100fe0f086ef0bfe183c01f829d0536504a01fc04d282a075446d803f0946010c30881ff15460114667816b031a33e2022c4a30c22040a021c61103fe040c6ba403f8c2207fc328860f05f221244238783007e05540e38d2f144a1224954402380461284011804305ee022a021c133004500ae31d807f03e248da011c02b0046010c12582ff0a6604740f387c10f961c0c2cf844b01ae168434284e717da257c5e186131b662d940938b1a808700ac02180510089010e00180238046) (q (ReplayFast.packedGroup 6 0x1bc31e868d045a1b5c36485bf0b8200440348013007201cc129818f105e012c0db81c107cd006e2d0801a80a300dc8f7402d80a2015c0018013000e0254016805b0b4a017602781c500a500b6018871521b620bc3b885f503d600b4062847280af004c05e8055015220ba02ac007012901460098031017202840638007006a18ac028808b0122129c0114051859600c405c809b018e001c01a8051064a504c0508ddb0c6a16b406980bb0c9a02642a185df0a4e01ea028c62b00264cec01fc5a500b500e60918072806b048c01d40318936125c031401f8246007a017c01316a100b602c81ed001500ae0f8808a8053129c03340238afe008a013c1fb01050086301805680371354463400d801a02d200ac0030185004e05784970125001e00a867d00360114009800f0c4e0bdc0108007005a009a003c67d002a001c00d80450026003c31382f70042004424d8039004f01546194021804219f4009862705ee003c00a86668043168401080150036004c09282c50cfa189c17b80450c5e001c197872b0ae600ac1ad40218cfa1684009862705ee0114003801502521d04197807f0e55004e01080450c5e006c00380150cfa02fc02d809d011616840178013024a009426880510fa217d43b38e0f0052009c33990be802719f402d809d011600bc01f85a1000e02fc11f8012805f19f40a18021813a011400d8007002a19f401880350042189c17b8039005e015402f811f00ba0cac092405f83f2061c4ca89591375017687881c7058a2c2a02acb4b0e2e282201cc0390dce01540c38a8b038e292202ac05d00aa2c340e389aa80ab0b1491087190f0e015456e90f1132d015683e8055141d01760928c6b08ca2bca01cd11b007207c402e812500f20b1401f8413132501762d0862f00aa451c0fc4055838e00cc149935a8073061c01c82c5007e43c45104039824a071c5164021806a0082014c071007e00a201ac2bf0242206414540318022126c010c08b00360114003801500b602f40499303011602fc2b980e902ee00e200dc01b00be19f42d885d70b9e17840ae871e803719f404e8339263e19d42ab80810cae196464f805d0062006c37080e080370fa419e867d0672006c98f855701be03e401a87c3083e008407d82cb0ac60bd4249891b19460e7c258805480bb19f419c931f0aae0274003863307624cc40bd86c30222017202fc09d0642206202ed10700b900fe0fa92210e321c4c3c591e7058a065a003c0070b92176a003c007094a001c02d850928aa52042e486e9236e0a7499b93870a5e093c0ff80bd0ed63fa2003d45500460ab428486e9064a0054022862f1f62167c2d89489000e02f4047808b0a460964035401588ea125c2508003011600fc00a807103ea1284039805b0b42098c022401589421004059803f0006022c02d85a1008a33d41928015005205dc5a88087023601cc2578046807f1284022805b07c6128402d80030116127c9d987db004600fc05f85b90ae2051201fc05b004614cc3ed93b3092e01142dc80bf0ae200fc23a80a7028e07d4038403f80464ecc05f8571008a125c2828cf50a6616c4090803700da044c43c80a7072e145a01bc011064216c401f805f04f20ab401b8015064a016c00280b50191017e01b801503d6016c002805e80d74304037405f8116030c2fe80b6806f01ac1908005103241ec23781d90f8600dc055805f083501ae02d80050116168419080450c5e005401f85b1048209fc156809f22360c9416590e90c7a43040b886d70136063a01fc0cb0b6218d4035826b002a0c3c01f841f0c96016c002808b012608dc47485d68197001405a806b055a016c00a8325019318b404780c301161a3486086c904620044019406b80b608dc00a80050116168429180930191005620e8337057e1a14128847701be16c419080450d0a01340598003011618d4366801500061a142eb85cb093e09ea00ac05b0c5e01ac0f880150016031c12f406b80d60d42064d3810e61018e24e806680b7018c02d81bd0946011a02dc05b038a018a000c0012935022e000808a801b0004006406b800201aa063c0010f35011e00080468187000499540678002019a01cc0010071030600092aa817f00044bf40bd800225a205cc0010ef502d600088dc8167000446840af800222aa056c001115d02a6000834e814f00041b540a580021aca051c00107bd028600088968137000436f409780024fba04ac00126c9024e00091b4811f00048f9408d8002250203ec001122501de0008b0e80eb00045ca407380022fea038c00115a501be0008b7280d3000447c406380022e9202dc00118e101660008ade80a7000457a404f80022ad2024c0011605010e0008ba8807b000460d403b8002310a014c001164900960008aa4803f0004598401d800228ea00ac00114d1004e0008a288017000453b400780022e9400092df276a00040e28c7100022d4c24b8001008a19fc1108c3e80030054005801f003a00a4000861b002600940148007003e04949b38118800f007c0f387c1223a001ca29811903ad004e0f387c1223a004c01d93f10f824474a298033034a2b8201dc00701ea2a7c2d28b2e8027079c3e0911d0c36014c09281bf093a004a014d3670016007c014805b016d00a6165800b000a18d400e81e70f82447409e8ac703d6) (ReplayFast.packedGroup 4 0xcc00280130c7a1c74a29802d00ed00060048003038a0002001c00b0012000c05e80130246001402a882e8003004c002800116a200b4092400b801206f402381c500f2002c0038059002600ec31580030116024425b8022801307140038011014a16c40098005001200bc00b80348013001c0528013000a007c092868d0006442404582db03e20072002c009001a16ac00280a300060172006c005001200540514009801a0016002808b0b42016a002c003005200949ab86790242001c00280270b3e002401087e3223a006c0f58823260e1d44a3d80190f324b0c6448839282500860128003000e00149ab86790242009c0fe8021006e04940e28076804301f401d80970f32008485380bf015a387201bc12300570cac0224025808a00b4015803f004900ae0158003007e016422f80528057001c01f80488037488400f82da80230114190863500220184015801b018100ae31a832100220184031401b8022004c002808b00b6168402881710c6a0c8403080950fa21dd400d80b7002200dc16585e7046e004c002808b00b6168402881710c6a0c84030822d0b82148c6f383e5012a1f443ba82570112165c27c8665011a430407880b10056140200dc08500e9004601b82cb0bce08dc0288171000a022c02d85a1012a004c12b801b007a))) (q (ReplayFast.packedGroup 2 0x3c0088013009a00ac5854013829e199a008c0310066047c1f7800522360032007c031173600cc08f8b6f09be054a006c5ed24f1000634080008017000408c84a100f100262548000800f003c000400589420002001c4a5000300c40008007000a000c027801100ee026c01740038002095c00380430c56) (q (ReplayFast.packedGroup 1 0x2c032804100121bb2000c03100660004006800300ca008c134400d800200c40198a490b421384091800c8003000400489ba800300c40008033023e) (ReplayFast.packedGroup 0 0x3000e002c000800500124bd2005c0050062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36942 : (runProg 6 (evenMask 217) (s36942,get4 s36942 0) p36942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h91 h96 h104 h107 h108 h109 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s36942 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3999 u96 96),(R (R Z7559 u104 104) u116 116),(R u1 Z3 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4885 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1927,(R Z5726 u109 109),Z1927,Z1927⟩,⟨(R u121 Z2958 121),(R Z6612 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z180,(R Z4391 u109 109),(R Z7806 u116 116),Z180⟩,⟨Z1128,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1128,Z1128⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5871 u117 117),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6796 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4560 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,(R Z5309 u117 117),Z1464,Z1464⟩,⟨(R Z2427 u43 43),Z6122,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3530,Z6909,Z3530,Z3530⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4764 u84 84) u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1744,(R Z5616 u96 96),Z1744,Z1744⟩,⟨Z2686,Z6380,Z2686,Z2686⟩,⟨Z3750,Z7145,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4028,Z7605,(R u65 Z22 65)⟩,⟨Z976,(R Z5063 u84 84),Z976,Z976⟩,⟨Z1975,(R Z5763 u109 109),Z1975,Z1975⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6680 u104 104),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4431 u96 96),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u71 Z1167 71),Z5228,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5990 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3353,(R Z6816 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4630 u109 109),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R u126 Z1535 126),(R Z5534 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),Z6172,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z6972 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),Z4816,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1764,(R Z5645 u96 96),Z1764,Z1764⟩,⟨(R u62 Z2777 62),(R Z6432 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3799,(R Z7225 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4152 u84 84),(R Z7662 u104 104),(R u1 Z39 1)⟩,⟨Z1044,(R (R (R Z5119 u84 84) u96 96) u109 109),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z5785 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3197 126),Z6724,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4464 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5252,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2310,Z6030,Z2310,Z2310⟩,⟨Z3425,(R Z6847 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u91 Z522 91),Z4665,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1603 u96 96),Z5566,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2596,(R Z6214 u104 104),Z2596,Z2596⟩,⟨Z3620,Z7037,Z3620,Z3620⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z4836 u96 96),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1821,Z5667,Z1821,Z1821⟩,⟨Z2840,Z6492,Z2840,Z2840⟩,⟨Z3859,Z7309,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z88,Z4206,(R (R Z7743 u28 28) u104 104),Z88⟩,⟨(R Z1097 u30 30),(R Z5138 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5837 u109 109),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3229,Z6752,Z3229,Z3229⟩⟩,⟨⟨Z334,Z4510,Z334,Z334⟩,⟨(R u91 Z1372 91),Z5276,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6078,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3498,Z6885,Z3498,Z3498⟩⟩,⟨⟨Z580,Z4704,Z580,Z580⟩,⟨(R u65 Z1701 65),(R Z5592 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,Z6268,Z2655,Z2655⟩,⟨Z3690,Z7082,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z851 65),Z4857,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,(R Z5694 u117 117),Z1876,Z1876⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),(R (R Z6550 u28 28) u104 104),(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩,⟨Z3881,Z7498,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4006,Z7572,(R u1 Z7 1)⟩,⟨Z924,(R Z4890 u117 117),Z924,Z924⟩,⟨Z1935,Z5732,Z1935,Z1935⟩,⟨(R u121 Z2962 121),Z6632,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z191 u84 84),Z4399,Z7816,(R Z191 u84 84)⟩,⟨(R u7 Z1137 7),(R Z5173 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5960,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3318,Z6803,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),Z4567,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1472 u30 30),(R Z5514 u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2435,Z6136,Z2435,Z2435⟩,⟨Z3545,Z6918,Z3545,Z3545⟩⟩,⟨⟨(R u14 Z657 14),(R Z4771 u96 96),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1751,(R (R (R Z5628 u96 96) u109 109) u117 117),Z1751,Z1751⟩,⟨Z2722,Z6392,Z2722,Z2722⟩,⟨Z3756,(R Z7150 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4042,(R Z7616 u116 116),(R u65 Z27 65)⟩,⟨Z983,(R Z5071 u84 84),Z983,Z983⟩,⟨(R u7 Z1984 7),Z5768,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3124,(R Z6702 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z289,(R Z4443 u96 96),Z289,Z289⟩,⟨(R u71 Z1174 71),(R Z5236 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5998,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3372,Z6823,Z3372,Z3372⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4636 u109 109) u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1563,(R Z5543 u109 109),Z1563,Z1563⟩,⟨(R u121 Z2541 121),Z6184,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3606,(R Z6990 u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z745 71),Z4821,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1789 u43 43),(R Z5652 u96 96),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u62 Z2790 62),Z6452,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3805,(R (R Z7255 u28 28) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4168 u84 84),(R Z7676 u116 116),(R u1 Z44 1)⟩,⟨Z1051,(R (R (R Z5123 u84 84) u96 96) u117 117),Z1051,Z1051⟩,⟨Z2032,(R (R Z5819 u109 109) u117 117),Z2032,Z2032⟩,⟨(R u126 Z3201 126),Z6735,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4474,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5260 u109 109),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2319,Z6036,Z2319,Z2319⟩,⟨Z3437,(R Z6858 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4670,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u1 Z1663 1),Z5571,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u116 116),(R Z6226 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3642,Z7050,Z3642,Z3642⟩⟩,⟨⟨(R u16 Z783 16),(R Z4841 u109 109),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1828,(R Z5680 u109 109),Z1828,Z1828⟩,⟨(R u120 Z2856 120),(R Z6516 u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3863,Z7340,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4231,(R (R Z7749 u28 28) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5146 u84 84),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5842,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3233 u64 64),Z6758,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4524 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1381 91),(R (R Z5288 u109 109) u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2391 126),Z6090,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z6890,Z3505,Z3505⟩⟩,⟨⟨(R u108 Z587 108),(R Z4720 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1712,(R Z5597 u96 96),Z1712,Z1712⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6288 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3707,Z7096,Z3707,Z3707⟩⟩,⟨⟨Z859,Z4862,Z859,Z859⟩,⟨Z1893,Z5701,Z1893,Z1893⟩,⟨(R u57 Z2941 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3886,(R Z7502 u28 28),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4019 u109 109),(R Z7588 u28 28),(R u1 Z14 1)⟩,⟨(R Z942 u27 27),Z4896,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1948,Z5737,Z1948,Z1948⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6646 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4407 u117 117),(R (R Z7825 u104 104) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5178 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2230 107),Z5968,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3325,Z6807,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),Z4583,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z5521,Z1485,Z1485⟩,⟨(R Z2451 u109 109),Z6148,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3551,Z6923,Z3551,Z3551⟩⟩,⟨⟨Z705,(R Z4776 u109 109),Z705,Z705⟩,⟨Z1756,(R Z5633 u96 96),Z1756,Z1756⟩,⟨Z2735,Z6404,Z2735,Z2735⟩,⟨Z3760,(R Z7161 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4124 u84 84),(R Z7630 u116 116),(R u65 Z31 65)⟩,⟨(R Z992 u28 28),(R Z5105 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1992 7),Z5773,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6713,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z296,(R Z4450 u96 96),Z296,Z296⟩,⟨Z1187,(R Z5241 u96 96),Z1187,Z1187⟩,⟨(R u108 Z2282 108),Z6008,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3382,Z6832,Z3382,Z3382⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4647 u109 109),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1578 u27 27),Z5549,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2556 u117 117),(R Z6196 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3611,(R (R Z6996 u28 28) u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R Z4826 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1796 107),Z5657,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6464,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3823,(R Z7267 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4175 u84 84) u117 117),(R Z7713 u104 104),(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),(R Z5128 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2052,(R (R Z5824 u109 109) u117 117),Z2052,Z2052⟩,⟨(R u126 Z3205 126),Z6740,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4490,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R Z5264 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2351 62),Z6048,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3449,(R Z6867 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u16 Z547 16),(R Z4679 u117 117),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u1 Z1677 1),(R Z5577 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2619,Z6240,Z2619,Z2619⟩,⟨Z3649,Z7056,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z823 1),(R Z4845 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,(R Z5685 u109 109),Z1837,Z1837⟩,⟨(R u120 Z2860 120),(R Z6534 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3873,Z7367,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4239 u117 117),(R (R Z7757 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1113,(R Z5151 u84 84),Z1113,Z1113⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z5848 u117 117),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3257,Z6765,Z3257,Z3257⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4535,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5293,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2404,Z6098,Z2404,Z2404⟩,⟨Z3515,Z6894,Z3515,Z3515⟩⟩,⟨⟨Z599,(R (R Z4755 u84 84) u96 96),Z599,Z599⟩,⟨Z1729,(R (R Z5604 u96 96) u117 117),Z1729,Z1729⟩,⟨Z2669,Z6356,Z2669,Z2669⟩,⟨Z3713,Z7115,Z3713,Z3713⟩⟩,⟨⟨(R u26 Z879 26),Z4867,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1898,(R Z5709 u109 109),Z1898,Z1898⟩,⟨(R u57 Z2945 57),Z6576,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3966,Z7515,Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4023,(R (R Z7592 u28 28) u104 104),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R Z5059 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1971 u104 104),(R Z5749 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3029 57),(R Z6656 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4422 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5186 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5980,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3337,Z6811,Z3337,Z3337⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4623 u109 109),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1496,Z5526,Z1496,Z1496⟩,⟨(R (R Z2475 u44 44) u64 64),Z6160,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3568,Z6948,Z3568,Z3568⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4782,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1760,(R Z5638 u96 96),Z1760,Z1760⟩,⟨Z2743,Z6416,Z2743,Z2743⟩,⟨Z3780,Z7182,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4140 u84 84) u96 96),(R Z7641 u116 116),Z35⟩,⟨Z1030,(R (R Z5111 u84 84) u117 117),Z1030,Z1030⟩,⟨(R u7 Z1997 7),(R Z5779 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3182 62),Z6719,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4456 u96 96) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1206 u56 56),Z5247,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2287 108),Z6020,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3388,(R Z6842 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z515 u43 43),Z4654,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u91 Z1592 91),(R Z5561 u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2581 u58 58),Z6204,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3616,(R Z7020 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z4831 u96 96),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨(R u107 Z1808 107),Z5662,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2825,Z6482,Z2825,Z2825⟩,⟨Z3833,(R Z7276 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4187 u84 84),(R Z7734 u28 28),(R u65 Z68 65)⟩,⟨Z1077,(R Z5133 u84 84),Z1077,Z1077⟩,⟨(R Z2056 u56 56),(R Z5830 u109 109),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 Z3209 126),Z6745,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4498 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5271,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 Z2360 62),(R Z6062 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3469,(R (R Z6876 u104 104) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4692,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1694 65),(R Z5587 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R Z6254 u28 28),Z2634,Z2634⟩,⟨Z3665,Z7062,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z843 65),(R Z4851 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1853 108),(R Z5689 u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6542 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,⟨Z3877,Z7385,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z163,Z4374,Z7769,Z163⟩,⟨Z1124,(R Z5156 u84 84),Z1124,Z1124⟩,⟨(R u108 Z2173 108),(R Z5858 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3263 u123 123),(R Z6777 u116 116),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u71 Z363 71),Z4545,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5299 u117 117),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2417,Z6114,Z2417,Z2417⟩,⟨Z3522,(R Z6899 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z625,(R (R Z4760 u84 84) u109 109),Z625,Z625⟩,⟨Z1738,(R Z5611 u96 96),Z1738,Z1738⟩,⟨Z2676,Z6370,Z2676,Z2676⟩,⟨Z3737,(R Z7131 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z897,(R Z4881 u109 109),Z897,Z897⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5713 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2950 121),(R Z6596 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3984,(R (R Z7529 u28 28) u116 116),Z3984,Z3984⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4000 u96 96),(R Z7564 u116 116),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),Z4887,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1928,(R (R Z5728 u109 109) u117 117),Z1928,Z1928⟩,⟨(R u121 Z2959 121),Z6620,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4392 u109 109),(R (R Z7810 u104 104) u116 116),(R Z188 u84 84)⟩,⟨Z1129,(R (R Z5170 u84 84) u109 109),Z1129,Z1129⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5954,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3302 126),Z6797,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4562,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1469 u30 30),Z5312,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2432 107),Z6124,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3531,Z6911,Z3531,Z3531⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4766 u84 84),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1746,(R (R Z5625 u96 96) u109 109),Z1746,Z1746⟩,⟨(R Z2689 u56 56),(R Z6382 u104 104),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3752,Z7146,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4032,(R Z7610 u116 116),(R u65 Z23 65)⟩,⟨Z977,(R (R Z5065 u84 84) u109 109),Z977,Z977⟩,⟨(R Z1976 u104 104),(R (R Z5764 u109 109) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6682 u104 104) u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4432 u96 96),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1169 71),(R Z5231 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5992 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3355,Z6817,Z3355,Z3355⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4631 u109 109),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5535,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u57 Z2512 57),Z6178,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R Z6977 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),(R Z4818 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z5646 u96 96),Z1765,Z1765⟩,⟨(R u62 Z2780 62),Z6440,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3800,(R Z7233 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4160 u84 84) u109 109),Z7664,(R u1 Z40 1)⟩,⟨Z1046,(R (R Z5120 u84 84) u96 96),Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z5788,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3198 126),(R Z6726 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4466 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R Z5254 u117 117),Z1235,Z1235⟩,⟨Z2313,Z6031,Z2313,Z2313⟩,⟨Z3427,Z6849,Z3427,Z3427⟩⟩,⟨⟨(R u107 Z523 107),Z4666,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u16 Z1614 16),Z5567,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2605,(R Z6216 u104 104),Z2605,Z2605⟩,⟨Z3632,Z7042,Z3632,Z3632⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z4837 u96 96),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1822,(R Z5668 u117 117),Z1822,Z1822⟩,⟨Z2843,Z6500,Z2843,Z2843⟩,⟨Z3860,(R Z7322 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4208,(R Z7745 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5141 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),Z5838,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3230,(R Z6754 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z335 7),Z4512,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1373 91),(R Z5285 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6080,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩,⟨⟨(R u108 Z581 108),Z4707,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u65 Z1703 65),(R Z5593 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z6272,Z2658,Z2658⟩,⟨Z3691,Z7084,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z853 65),Z4858,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5696,Z1879,Z1879⟩,⟨(R u57 Z2938 57),(R (R Z6552 u28 28) u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3882,(R Z7499 u116 116),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4008,(R Z7576 u116 116),(R u1 Z11 1)⟩,⟨(R Z938 u27 27),Z4892,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1936,Z5733,Z1936,Z1936⟩,⟨(R u121 Z2963 121),(R Z6634 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z192 u84 84),Z4400,(R Z7817 u116 116),(R Z192 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5174 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5962,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3319,(R Z6804 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),Z4571,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1474,(R Z5515 u96 96),Z1474,Z1474⟩,⟨Z2437,Z6138,Z2437,Z2437⟩,⟨Z3546,Z6919,Z3546,Z3546⟩⟩,⟨⟨(R u14 Z661 14),Z4772,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1752,(R (R Z5630 u96 96) u109 109),Z1752,Z1752⟩,⟨Z2723,(R Z6394 u116 116),Z2723,Z2723⟩,⟨Z3757,(R Z7153 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4043,(R Z7621 u116 116),(R u65 Z28 65)⟩,⟨Z986,(R Z5072 u84 84),Z986,Z986⟩,⟨(R u7 Z1986 7),Z5769,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6704 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z292,(R Z4444 u96 96),Z292,Z292⟩,⟨(R u71 Z1175 71),(R Z5237 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2279 108),Z6000,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3373,Z6826,Z3373,Z3373⟩⟩,⟨⟨(R Z488 u78 78),(R Z4643 u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1568,Z5544,Z1568,Z1568⟩,⟨(R u121 Z2542 121),Z6186,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,(R Z6993 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z746 71),(R Z4822 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1790 u43 43),Z5653,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2792 62),(R Z6454 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3806,Z7262,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4170 u84 84),(R (R Z7680 u104 104) u116 116),(R u1 Z45 1)⟩,⟨Z1054,(R (R Z5125 u84 84) u96 96),Z1054,Z1054⟩,⟨Z2035,(R Z5821 u109 109),Z2035,Z2035⟩,⟨(R u126 Z3202 126),Z6736,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4484 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5261,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2320,Z6038,Z2320,Z2320⟩,⟨Z3439,(R Z6861 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4671,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u1 Z1666 1),(R Z5573 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z6228 u116 116),Z2611,Z2611⟩,⟨Z3644,(R Z7051 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z811,Z4842,Z811,Z811⟩,⟨Z1830,(R Z5681 u109 109),Z1830,Z1830⟩,⟨(R u120 Z2857 120),Z6524,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3864,(R Z7355 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4232,(R (R Z7752 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z5147 u84 84),Z1105,Z1105⟩,⟨Z2136,(R Z5843 u117 117),Z2136,Z2136⟩,⟨(R Z3234 u64 64),(R Z6759 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4527,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u91 Z1384 91),(R Z5290 u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2396 u78 78) u109 109),Z6092,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3506,(R Z6891 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u108 Z588 108),Z4732,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1723,(R Z5598 u96 96),Z1723,Z1723⟩,⟨(R (R Z2664 u116 116) u123 123),Z6292,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z3708,(R Z7097 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z864,Z4863,Z864,Z864⟩,⟨Z1894,(R Z5703 u117 117),Z1894,Z1894⟩,⟨(R u57 Z2942 57),(R (R Z6564 u28 28) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3895,(R Z7510 u116 116),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4020 u109 109),(R Z7589 u28 28),(R u1 Z15 1)⟩,⟨(R Z943 u27 27),(R Z4899 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1949,(R Z5739 u117 117),Z1949,Z1949⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6648 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4408 u117 117),(R Z7830 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5181 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2233 107),Z5974,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3326,(R Z6808 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),Z4584,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z5522,Z1487,Z1487⟩,⟨Z2454,(R Z6150 u104 104),Z2454,Z2454⟩,⟨Z3563,Z6925,Z3563,Z3563⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4777,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1757,(R (R Z5634 u96 96) u117 117),Z1757,Z1757⟩,⟨Z2738,Z6408,Z2738,Z2738⟩,⟨Z3763,(R (R Z7165 u104 104) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4136 u84 84),(R Z7632 u116 116),(R u65 Z32 65)⟩,⟨(R Z994 u28 28),(R (R Z5107 u84 84) u109 109),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1993 7),(R Z5775 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6714,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4451 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1193,(R (R Z5243 u96 96) u117 117),Z1193,Z1193⟩,⟨(R u108 Z2284 108),(R Z6010 u104 104),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3384,(R Z6837 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4648 u109 109),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1579 u27 27),Z5550,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2560,Z6198,Z2560,Z2560⟩,⟨Z3613,(R (R Z6999 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z754 u80 80),(R Z4827 u96 96),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1797,Z5658,Z1797,Z1797⟩,⟨(R u126 Z2815 126),Z6468,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3824,Z7269,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4176 u84 84) u117 117),(R Z7716 u116 116),(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),(R (R Z5130 u84 84) u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2053 u56 56),(R Z5826 u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3206 126),Z6741,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4491,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z5266,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2354 62),Z6052,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3452,Z6868,Z3452,Z3452⟩⟩,⟨⟨Z548,(R Z4680 u117 117),Z548,Z548⟩,⟨(R u1 Z1678 1),(R Z5582 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2620,Z6244,Z2620,Z2620⟩,⟨Z3651,(R Z7058 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z828 1),Z4847,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1842 u44 44),(R Z5686 u109 109),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2877 u117 117),(R Z6536 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3874,(R Z7375 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z141,(R Z4240 u117 117),(R (R (R Z7761 u28 28) u104 104) u116 116),Z141⟩,⟨Z1114,(R Z5152 u84 84),Z1114,Z1114⟩,⟨(R Z2161 u58 58),(R Z5849 u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3258 u123 123),Z6766,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4536,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5294 u117 117),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2409,Z6100,Z2409,Z2409⟩,⟨Z3517,Z6895,Z3517,Z3517⟩⟩,⟨⟨(R u14 Z603 14),(R Z4756 u84 84),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1734,(R Z5606 u96 96),Z1734,Z1734⟩,⟨Z2670,Z6360,Z2670,Z2670⟩,⟨Z3715,(R Z7116 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u26 Z881 26),(R Z4876 u109 109),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z1919 u109 109),Z5710,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2946 57),Z6580,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3978 u84 84),Z7516,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R Z7594 u28 28),(R u65 Z19 65)⟩,⟨Z971,(R (R Z5060 u84 84) u96 96),Z971,Z971⟩,⟨(R Z1972 u104 104),Z5752,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3071,Z6664,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4424 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5982,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3341,Z6812,Z3341,Z3341⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4624 u109 109),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1497,(R Z5528 u117 117),Z1497,Z1497⟩,⟨(R u108 Z2481 108),(R Z6162 u116 116),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3569,Z6950,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z716 7),(R Z4813 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1761,(R (R Z5639 u96 96) u117 117),Z1761,Z1761⟩,⟨Z2744,Z6420,Z2744,Z2744⟩,⟨Z3782,Z7185,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4142 u84 84),(R Z7645 u28 28),(R u1 Z36 1)⟩,⟨Z1032,(R Z5113 u84 84),Z1032,Z1032⟩,⟨(R u71 Z2016 71),Z5781,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3191 62),(R Z6721 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4461 u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1207 u56 56),Z5248,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 Z2288 108),(R Z6022 u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3390,(R (R Z6843 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4655,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1595,(R (R Z5562 u109 109) u117 117),Z1595,Z1595⟩,⟨(R Z2582 u58 58),Z6208,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3617,(R Z7025 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),(R Z4832 u96 96),(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨Z1814,(R Z5664 u109 109),Z1814,Z1814⟩,⟨Z2836,Z6484,Z2836,Z2836⟩,⟨Z3837,(R Z7278 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4188 u84 84),(R (R Z7739 u28 28) u116 116),(R u65 Z69 65)⟩,⟨Z1079,(R (R Z5134 u84 84) u117 117),Z1079,Z1079⟩,⟨Z2083,(R Z5831 u109 109),Z2083,Z2083⟩,⟨(R u126 Z3210 126),(R Z6746 u116 116),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4500 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5272,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2362 62),Z6068,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3471,(R Z6881 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z574,(R Z4695 u117 117),Z574,Z574⟩,⟨(R u65 Z1695 65),(R Z5588 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,(R Z6256 u28 28),Z2635,Z2635⟩,⟨Z3675,(R Z7063 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z845 65),Z4852,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1859 108),Z5691,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),(R Z6544 u28 28),(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩,⟨Z3878,Z7490,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z164,Z4376,(R Z7798 u104 104),Z164⟩,⟨Z1125,(R (R Z5165 u84 84) u109 109),Z1125,Z1125⟩,⟨(R u108 Z2175 108),(R Z5859 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3291 126),Z6793,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4547,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,Z5301,Z1447,Z1447⟩,⟨(R Z2423 u43 43),Z6116,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3525,Z6900,Z3525,Z3525⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4761 u84 84),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1739,(R Z5612 u96 96),Z1739,Z1739⟩,⟨Z2680,Z6374,Z2680,Z2680⟩,⟨Z3738,(R Z7134 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z909,(R Z4882 u109 109),Z909,Z909⟩,⟨(R (R Z1923 u109 109) u117 117),Z5715,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2951 121),Z6600,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3996,(R Z7530 u28 28),Z3996,Z3996⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4002,(R Z7566 u116 116),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4888,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,(R Z5730 u109 109),Z1931,Z1931⟩,⟨(R u121 Z2960 121),(R Z6622 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z189,Z4393,(R Z7811 u104 104),Z189⟩,⟨(R u7 Z1132 7),(R (R Z5171 u84 84) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5956,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6799,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4563,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1470 u30 30),(R Z5509 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2433 107),(R Z6130 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3533,(R Z6912 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4767 u84 84),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1749,(R (R Z5626 u96 96) u109 109),Z1749,Z1749⟩,⟨(R Z2691 u56 56),(R Z6384 u104 104),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3753,(R Z7147 u104 104),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4035 u117 117),Z7612,(R u65 Z25 65)⟩,⟨Z980,(R Z5066 u84 84),Z980,Z980⟩,⟨Z1977,(R Z5766 u109 109),Z1977,Z1977⟩,⟨(R u108 Z3116 108),(R (R Z6684 u104 104) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z270,(R (R Z4439 u96 96) u109 109),Z270,Z270⟩,⟨(R u71 Z1171 71),Z5233,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5994,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3357,(R Z6819 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z470,(R Z4632 u109 109),Z470,Z470⟩,⟨Z1553,Z5540,Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6180,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,Z6979,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),Z4819,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u43 43),(R (R Z5648 u96 96) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2781 62),(R Z6444 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3801,Z7235,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4162 u84 84),(R Z7665 u116 116),(R u1 Z41 1)⟩,⟨Z1047,(R (R Z5121 u84 84) u96 96),Z1047,Z1047⟩,⟨(R u71 Z2023 71),(R Z5817 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3199 126),(R Z6729 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4467 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5256,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2316,Z6032,Z2316,Z2316⟩,⟨Z3428,(R Z6854 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u91 Z525 91),Z4667,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5568 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u116 116),Z6222,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3633,(R Z7043 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4838,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1824,Z5670,Z1824,Z1824⟩,⟨(R Z2848 u56 56),Z6508,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3861,Z7326,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4212,(R (R Z7746 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5142 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),(R Z5839 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,Z6756,Z3231,Z3231⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4515,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u91 Z1375 91),(R Z5286 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2386 126),(R Z6082 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,Z6888,Z3501,Z3501⟩⟩,⟨⟨(R u108 Z582 108),Z4708,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u65 Z1704 65),(R (R Z5594 u96 96) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6276 u104 104),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3694,Z7092,Z3694,Z3694⟩⟩,⟨⟨(R u65 Z854 65),(R Z4860 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z5697,Z1885,Z1885⟩,⟨(R u57 Z2939 57),(R Z6558 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3883,Z7500,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4010,(R Z7578 u28 28),(R u1 Z12 1)⟩,⟨Z940,Z4893,Z940,Z940⟩,⟨Z1937,(R Z5734 u117 117),Z1937,Z1937⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6636 u104 104),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z194,Z4403,(R Z7821 u116 116),Z194⟩,⟨(R u7 Z1141 7),(R Z5176 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2226 107),Z5964,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3321,Z6805,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z422 65),(R Z4575 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1475,(R (R Z5517 u96 96) u117 117),Z1475,Z1475⟩,⟨(R u107 Z2444 107),Z6144,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3547,Z6920,Z3547,Z3547⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4773,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1754,(R (R Z5631 u96 96) u109 109),Z1754,Z1754⟩,⟨Z2725,(R Z6396 u116 116),Z2725,Z2725⟩,⟨Z3758,(R Z7156 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4044,Z7622,(R u65 Z29 65)⟩,⟨Z989,(R (R Z5102 u84 84) u96 96),Z989,Z989⟩,⟨(R u7 Z1987 7),(R Z5770 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6708,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4447 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1182,(R (R Z5239 u96 96) u109 109),Z1182,Z1182⟩,⟨(R u108 Z2280 108),Z6002,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3375,(R Z6827 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4644 u109 109),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1574 u27 27),Z5545,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2547 121),Z6188,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,(R Z6994 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z748 71),Z4824,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u43 43),(R Z5655 u109 109),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6456 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3808,Z7265,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4172 u84 84),(R (R Z7695 u28 28) u116 116),(R u65 Z62 65)⟩,⟨Z1070,(R (R Z5126 u84 84) u96 96),Z1070,Z1070⟩,⟨Z2041,(R Z5822 u109 109),Z2041,Z2041⟩,⟨(R u126 Z3203 126),(R Z6738 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4486,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5262,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2321,Z6040,Z2321,Z2321⟩,⟨Z3443,(R Z6864 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4675,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u1 Z1672 1),Z5575,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u116 116),Z6232,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3645,Z7054,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),Z4843,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R Z5682 u109 109),Z1831,Z1831⟩,⟨(R u120 Z2858 120),(R Z6528 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3866,(R (R Z7360 u28 28) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4235,(R Z7753 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,(R (R Z5149 u84 84) u109 109),Z1107,Z1107⟩,⟨Z2145,Z5845,Z2145,Z2145⟩,⟨(R Z3235 u64 64),Z6761,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4528,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5291 u109 109),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2401,(R Z6094 u116 116),Z2401,Z2401⟩,⟨Z3509,Z6892,Z3509,Z3509⟩⟩,⟨⟨(R u108 Z592 108),(R Z4751 u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1724,(R Z5601 u96 96),Z1724,Z1724⟩,⟨(R Z2665 u123 123),Z6350,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3710,Z7104,Z3710,Z3710⟩⟩,⟨⟨(R u26 Z875 26),(R Z4864 u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1895,(R Z5704 u117 117),Z1895,Z1895⟩,⟨(R u57 Z2943 57),(R Z6566 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3918,(R Z7512 u28 28),Z3918,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4021,(R Z7590 u28 28),(R u1 Z16 1)⟩,⟨(R u91 Z958 91),(R Z4900 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨(R u57 Z3019 57),Z6652,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4416,(R Z7842 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5182 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5976,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3328,Z6809,Z3328,Z3328⟩⟩,⟨⟨Z436,Z4587,Z436,Z436⟩,⟨Z1490,(R Z5524 u109 109),Z1490,Z1490⟩,⟨(R u16 Z2463 16),(R Z6152 u104 104),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3564,Z6926,Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4778,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1758,(R Z5636 u96 96),Z1758,Z1758⟩,⟨Z2740,(R Z6410 u28 28),Z2740,Z2740⟩,⟨Z3776,(R Z7172 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4138 u84 84) u96 96),Z7636,(R u65 Z33 65)⟩,⟨(R Z996 u28 28),(R Z5108 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1995 7),Z5777,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6715,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4452 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1203,(R Z5245 u96 96),Z1203,Z1203⟩,⟨(R u108 Z2285 108),(R Z6012 u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3385,(R Z6840 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z493,Z4650,Z493,Z493⟩,⟨(R u91 Z1590 91),(R Z5559 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2576,Z6200,Z2576,Z2576⟩,⟨Z3614,(R Z7011 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),(R Z4828 u96 96),(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨(R u107 Z1799 107),(R Z5659 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2816 126),Z6472,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3825,(R Z7270 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4184 u84 84),(R (R Z7725 u104 104) u116 116),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),(R Z5131 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2054 u56 56),(R Z5827 u109 109),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3207 126),Z6742,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4494,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5269 u109 109),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2356 62),Z6056,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3456,(R Z6869 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u16 Z551 16),Z4688,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u65 Z1689 65),(R Z5583 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6248,Z2623,Z2623⟩,⟨Z3656,Z7059,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z830 1),Z4848,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u108 Z1846 108),Z5687,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 Z2913 120),(R Z6538 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3875,(R Z7378 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z161,Z4248,(R (R Z7766 u28 28) u116 116),Z161⟩,⟨Z1116,(R (R Z5153 u84 84) u117 117),Z1116,Z1116⟩,⟨(R (R Z2162 u44 44) u58 58),Z5852,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R Z3259 u123 123),Z6767,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4539 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5296,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2411,Z6104,Z2411,Z2411⟩,⟨Z3519,(R Z6896 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u14 Z606 14),(R Z4757 u84 84),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1735,(R (R Z5609 u96 96) u109 109),Z1735,Z1735⟩,⟨Z2674,(R Z6362 u28 28),Z2674,Z2674⟩,⟨Z3733,(R Z7128 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u26 Z882 26),(R Z4877 u109 109),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1920 u117 117),Z5711,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),(R Z6584 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3980 u84 84),(R Z7520 u116 116),(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4026,(R (R Z7595 u28 28) u116 116),(R u65 Z20 65)⟩,⟨Z973,(R Z5061 u84 84),Z973,Z973⟩,⟨(R Z1973 u104 104),(R Z5761 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6668 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4428 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5189 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5984,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3351,(R Z6813 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z453 14),(R Z4627 u109 109),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1498,Z5530,Z1498,Z1498⟩,⟨(R (R Z2504 u80 80) u104 104),Z6168,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3570,(R Z6957 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),Z4814,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1762,(R Z5641 u96 96),Z1762,Z1762⟩,⟨Z2745,Z6424,Z2745,Z2745⟩,⟨Z3783,Z7204,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4144 u84 84),(R (R Z7650 u28 28) u116 116),(R u1 Z37 1)⟩,⟨Z1038,(R (R Z5115 u84 84) u96 96),Z1038,Z1038⟩,⟨(R u71 Z2018 71),Z5782,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6722,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4462 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1212 120),(R Z5250 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2294 108),(R Z6024 u116 116),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3422,(R Z6845 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4659 u117 117),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u91 Z1597 91),(R Z5564 u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2584 u58 58),Z6210,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3618,(R (R Z7029 u104 104) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z4833 u96 96),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1818,Z5665,Z1818,Z1818⟩,⟨Z2837,(R Z6486 u116 116),Z2837,Z2837⟩,⟨Z3854,(R (R Z7285 u104 104) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4200,(R Z7741 u28 28),(R u65 Z70 65)⟩,⟨Z1082,(R Z5136 u84 84),Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3211,Z6748,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z332 71),Z4506,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1369 91),(R Z5273 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6070,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3488,(R Z6883 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z575,(R Z4696 u117 117),Z575,Z575⟩,⟨(R u65 Z1698 65),(R (R Z5590 u96 96) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,Z6260,Z2651,Z2651⟩,⟨Z3677,(R Z7066 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z847 65),Z4853,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5692,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6546 u28 28),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,⟨Z3879,(R Z7491 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z165,Z4380,Z7800,Z165⟩,⟨Z1126,(R (R Z5166 u84 84) u109 109),Z1126,Z1126⟩,⟨(R u108 Z2177 108),Z5862,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6794,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z387,Z4548,Z387,Z387⟩,⟨Z1458,Z5302,Z1458,Z1458⟩,⟨Z2425,Z6118,Z2425,Z2425⟩,⟨Z3527,Z6901,Z3527,Z3527⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4762 u84 84),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1741,(R (R Z5613 u96 96) u117 117),Z1741,Z1741⟩,⟨Z2681,Z6376,Z2681,Z2681⟩,⟨Z3739,(R (R Z7135 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4883,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,Z5716,Z1924,Z1924⟩,⟨(R u121 Z2952 121),Z6604,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z3997 u96 96),(R Z7547 u104 104),(R Z3997 u96 96),(R Z3997 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4004,(R Z7568 u28 28),(R u1 Z6 1)⟩,⟨Z917,Z4889,Z917,Z917⟩,⟨Z1934,(R Z5731 u109 109),Z1934,Z1934⟩,⟨(R u121 Z2961 121),Z6628,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4396,(R Z7815 u116 116),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),(R Z5172 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5958,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3317,(R Z6801 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),Z4564,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1471 u30 30),(R Z5511 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2434 107),(R Z6132 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3534,(R Z6915 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4770,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1750,(R (R Z5627 u96 96) u109 109),Z1750,Z1750⟩,⟨(R Z2692 u56 56),Z6390,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3754,Z7149,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4036 u117 117),(R Z7613 u104 104),(R u65 Z26 65)⟩,⟨Z982,(R (R Z5069 u84 84) u117 117),Z982,Z982⟩,⟨(R u7 Z1981 7),(R Z5767 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z6688 u104 104),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨Z285,(R Z4442 u96 96),Z285,Z285⟩,⟨(R u71 Z1172 71),(R Z5235 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5996,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3359,Z6822,Z3359,Z3359⟩⟩,⟨⟨Z481,(R (R Z4635 u109 109) u117 117),Z481,Z481⟩,⟨Z1557,Z5541,Z1557,Z1557⟩,⟨(R u121 Z2535 121),Z6182,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R Z6980 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),Z4820,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R (R Z5649 u96 96) u117 117),Z1788,Z1788⟩,⟨(R u62 Z2789 62),Z6448,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3803,(R Z7249 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4164 u84 84),(R Z7668 u104 104),(R u1 Z42 1)⟩,⟨Z1049,(R (R Z5122 u84 84) u96 96),Z1049,Z1049⟩,⟨(R Z2024 u104 104),(R Z5818 u109 109),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3200 126),Z6732,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4472,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5258,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2318,Z6034,Z2318,Z2318⟩,⟨Z3430,Z6856,Z3430,Z3430⟩⟩,⟨⟨(R u107 Z526 107),Z4668,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1659,Z5570,Z1659,Z1659⟩,⟨(R Z2608 u116 116),Z6224,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3635,Z7046,Z3635,Z3635⟩⟩,⟨⟨(R u16 Z777 16),Z4839,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1825,Z5671,Z1825,Z1825⟩,⟨(R Z2850 u56 56),Z6512,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3862,Z7334,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R Z7747 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5143 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5841,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3232 u64 64),Z6757,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4523 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1378 91),(R Z5287 u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2388 126),(R Z6084 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,Z6889,Z3503,Z3503⟩⟩,⟨⟨Z586,(R Z4716 u117 117),Z586,Z586⟩,⟨Z1706,(R Z5596 u96 96),Z1706,Z1706⟩,⟨(R (R Z2661 u116 116) u123 123),Z6284,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3696,(R Z7093 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z856 65),Z4861,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z5700,Z1888,Z1888⟩,⟨(R u57 Z2940 57),(R Z6560 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3885,Z7501,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4012,(R Z7586 u116 116),(R u1 Z13 1)⟩,⟨(R Z941 u27 27),(R Z4894 u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1945,Z5736,Z1945,Z1945⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6644,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4404,Z7822,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5177 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2228 107),Z5966,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3322,Z6806,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z424 65),(R Z4576 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1484,(R Z5519 u96 96),Z1484,Z1484⟩,⟨(R u107 Z2446 107),Z6146,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3550,(R Z6922 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4774,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1755,(R Z5632 u96 96),Z1755,Z1755⟩,⟨Z2729,Z6400,Z2729,Z2729⟩,⟨Z3759,(R Z7158 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4046,(R (R Z7625 u104 104) u116 116),(R u65 Z30 65)⟩,⟨(R Z991 u28 28),(R Z5103 u84 84),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u7 Z1990 7),Z5772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6712 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4448 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1184,(R Z5240 u96 96),Z1184,Z1184⟩,⟨(R u108 Z2281 108),Z6004,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3380,(R Z6829 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z490 u90 90),(R Z4646 u109 109),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1577,(R Z5547 u117 117),Z1577,Z1577⟩,⟨(R u121 Z2548 121),(R Z6194 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R Z6995 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),Z4825,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1792,Z5656,Z1792,Z1792⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6460,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3809,Z7266,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4173 u84 84) u117 117),Z7698,(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R Z5127 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2048,(R Z5823 u109 109),Z2048,Z2048⟩,⟨(R u126 Z3204 126),Z6739,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4489,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5263,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2348,Z6046,Z2348,Z2348⟩,⟨Z3445,Z6866,Z3445,Z3445⟩⟩,⟨⟨Z546,Z4676,Z546,Z546⟩,⟨(R u1 Z1674 1),Z5576,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,Z6238,Z2613,Z2613⟩,⟨Z3647,Z7055,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),Z4844,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1834,(R (R Z5683 u109 109) u117 117),Z1834,Z1834⟩,⟨(R u120 Z2859 120),Z6532,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3868,Z7364,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4236,(R (R Z7754 u28 28) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5150 u84 84),Z1108,Z1108⟩,⟨(R (R Z2157 u44 44) u58 58),Z5846,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3245,(R Z6762 u116 116),Z3245,Z3245⟩⟩,⟨⟨(R u7 Z341 7),Z4531,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5292,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2403,(R Z6096 u116 116),Z2403,Z2403⟩,⟨Z3512,Z6893,Z3512,Z3512⟩⟩,⟨⟨(R Z593 u80 80),(R Z4754 u84 84),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1726,(R Z5602 u96 96),Z1726,Z1726⟩,⟨Z2668,Z6352,Z2668,Z2668⟩,⟨Z3712,(R Z7105 u116 116),Z3712,Z3712⟩⟩,⟨⟨Z877,Z4866,Z877,Z877⟩,⟨Z1897,Z5707,Z1897,Z1897⟩,⟨(R u57 Z2944 57),Z6572,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3947,Z7513,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4022,(R Z7591 u28 28),(R u1 Z17 1)⟩,⟨(R u91 Z961 91),Z4903,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1968,(R Z5748 u117 117),Z1968,Z1968⟩,⟨(R u57 Z3020 57),(R Z6654 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4420,(R (R Z7846 u104 104) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5185 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5978,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3333,Z6810,Z3333,Z3333⟩⟩,⟨⟨Z440,(R Z4622 u109 109),Z440,Z440⟩,⟨Z1495,Z5525,Z1495,Z1495⟩,⟨(R u16 Z2469 16),Z6158,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3566,(R Z6927 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4780 u117 117),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1759,(R Z5637 u96 96),Z1759,Z1759⟩,⟨Z2741,(R Z6412 u28 28),Z2741,Z2741⟩,⟨Z3778,Z7179,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4139 u84 84) u96 96),Z7637,(R u65 Z34 65)⟩,⟨Z1023,(R Z5109 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5778,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3181 62),Z6718,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4455 u96 96) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u56 56),(R Z5246 u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2286 108),Z6018,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3386,(R Z6841 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z514 u27 27),Z4651,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1591 91),(R Z5560 u109 109),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2579,Z6202,Z2579,Z2579⟩,⟨Z3615,(R Z7017 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R (R Z4830 u96 96) u109 109),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u107 Z1805 107),Z5661,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2818 126),(R Z6476 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3830,(R Z7273 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4185 u84 84),(R Z7733 u28 28),(R u65 Z67 65)⟩,⟨Z1076,(R Z5132 u84 84),Z1076,Z1076⟩,⟨(R Z2055 u56 56),(R (R Z5828 u109 109) u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3208 126),(R Z6743 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4496,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5270,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6060,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3458,(R Z6872 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u16 Z557 16),Z4691,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1692 65),Z5586,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6252,Z2632,Z2632⟩,⟨Z3663,Z7061,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z840 65),Z4849,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z5688,Z1848,Z1848⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),(R Z6540 u28 28),(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩,⟨Z3876,(R Z7381 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z162,(R Z4372 u96 96),(R (R Z7768 u28 28) u116 116),Z162⟩,⟨Z1123,(R Z5155 u84 84),Z1123,Z1123⟩,⟨(R u108 Z2164 108),Z5855,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3260 u123 123),Z6772,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4540 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1430 91),Z5297,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,Z6108,Z2415,Z2415⟩,⟨Z3521,Z6898,Z3521,Z3521⟩⟩,⟨⟨(R u14 Z609 14),(R Z4758 u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1737,(R Z5610 u96 96),Z1737,Z1737⟩,⟨Z2675,Z6368,Z2675,Z2675⟩,⟨Z3735,(R Z7130 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z887,(R (R Z4879 u109 109) u117 117),Z887,Z887⟩,⟨(R (R Z1921 u109 109) u117 117),Z5712,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6592,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3983,(R Z7525 u28 28),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R Z7596 u28 28),(R u65 Z21 65)⟩,⟨Z974,(R Z5062 u84 84),Z974,Z974⟩,⟨(R Z1974 u104 104),(R Z5762 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6672,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z247,(R Z4429 u96 96),Z247,Z247⟩,⟨(R u71 Z1165 71),Z5225,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5988,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3352,Z6815,Z3352,Z3352⟩⟩,⟨⟨(R u26 Z456 26),(R Z4628 u109 109),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1499,Z5532,Z1499,Z1499⟩,⟨Z2507,Z6170,Z2507,Z2507⟩,⟨Z3589,(R Z6961 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),Z4815,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,(R Z5642 u96 96),Z1763,Z1763⟩,⟨Z2772,Z6428,Z2772,Z2772⟩,⟨Z3789,(R Z7217 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4148 u84 84),Z7654,(R u1 Z38 1)⟩,⟨Z1041,(R (R Z5117 u84 84) u96 96),Z1041,Z1041⟩,⟨(R u71 Z2019 71),(R Z5784 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3195 126),Z6723,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4463 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1224 120),Z5251,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2304,Z6028,Z2304,Z2304⟩,⟨Z3424,(R (R Z6846 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z520,(R Z4660 u117 117),Z520,Z520⟩,⟨(R u91 Z1598 91),(R Z5565 u109 109),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2585 u58 58),Z6212,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3619,(R Z7036 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R Z4834 u96 96) u117 117),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1819,Z5666,Z1819,Z1819⟩,⟨Z2839,(R Z6488 u116 116),Z2839,Z2839⟩,⟨Z3858,(R Z7290 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4203 u96 96),(R Z7742 u28 28),(R u65 Z71 65)⟩,⟨Z1088,(R Z5137 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R (R Z5834 u109 109) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3228,Z6751,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z333 71),Z4508,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1370 91),Z5275,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u62 Z2365 62),Z6076,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3489,Z6884,Z3489,Z3489⟩⟩,⟨⟨(R u108 Z576 108),Z4703,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1700 65),(R Z5591 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,Z6264,Z2652,Z2652⟩,⟨Z3689,Z7067,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z849 65),Z4854,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),(R Z6548 u28 28),(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩,⟨Z3880,(R Z7496 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z166,Z4384,(R Z7801 u116 116),Z166⟩,⟨Z1127,(R (R Z5167 u84 84) u109 109),Z1127,Z1127⟩,⟨Z2187,(R Z5864 u117 117),Z2187,Z2187⟩,⟨(R u126 Z3293 126),Z6795,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4552,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5308 u117 117),Z1461,Z1461⟩,⟨(R Z2426 u43 43),Z6120,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3528,Z6904,Z3528,Z3528⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4763 u84 84),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1743,(R Z5615 u96 96),Z1743,Z1743⟩,⟨Z2682,Z6378,Z2682,Z2682⟩,⟨Z3741,(R Z7136 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4884,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1925,(R Z5725 u109 109),Z1925,Z1925⟩,⟨(R u121 Z2953 121),(R Z6610 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z3998 u96 96),(R Z7550 u116 116),(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36942 ok36942)
