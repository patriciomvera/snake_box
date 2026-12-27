import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s27935 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1106026) (lf 90117) (lf 90117)) (node (lf 94569476931722) (lf 1026915280154820652) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107603027) (lf 136353804124246) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 8560145008904202862600) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 1008916274136809496) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 954868679756480570) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961290) (lf 138001058463756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490077) (lf 7305766419586253045782) (lf 3490077) (lf 3490077))) (node (node (lf 116558702723204) (lf 9150404801462079504412) (lf 116558702723204) (lf 116558702723204)) (node (lf 13624729795) (lf 1116998268757950528) (lf 13624729795) (lf 13624729795)) (node (lf 129757741859012) (lf 1130512369261789222) (lf 129757741859012) (lf 129757741859012)) (node (lf 3539301) (lf 127550328537124) (lf 3539301) (lf 3539301))) (node (node (lf 53328528777241) (lf 125354795368476) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490512009) (lf 112157702963276) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 7305586267904576503816) (lf 1941613) (lf 1941613)) (node (lf 1116987274916986924) (lf 8560289153779092930622) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1335431) (lf 1008892084880637976) (lf 1335431) (lf 1335431)) (node (lf 129753983303820) (lf 1116992771199549494) (lf 129753983303820) (lf 129753983303820)) (node (lf 1761367) (lf 15033303136) (lf 1761367) (lf 1761367)) (node (lf 1007725) (lf 6125012663782550487052) (lf 1007725) (lf 1007725))) (node (node (lf 647185) (lf 1117009263874179096) (lf 647185) (lf 647185)) (node (lf 34638710399003) (lf 963886874261880890) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101304989) (lf 1130511268676403222) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 765696602269892634) (lf 3522861) (lf 3522861))) (node (node (lf 1677910025) (lf 7527136358968959959068) (lf 1677910025) (lf 1677910025)) (node (lf 125907840311491) (lf 918844282260521032) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 138001460478000) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539313) (lf 855775192826642470) (lf 3539313) (lf 3539313))) (node (node (lf 8265006124671624773776) (lf 94564040261676) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 113263389532298) (lf 1117004865827848268) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129856929895) (lf 7010483398720960593928) (lf 62129856929895) (lf 62129856929895)) (lf 1138746))) (node (node (node (lf 1122437) (lf 1116987273641295896) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 112162400469046) (lf 16040452263) (lf 16040452263)) (node (lf 1108003719927611542) (lf 136347495825514) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3219847) (lf 1071933684510490636) (lf 3219847) (lf 3219847))) (node (node (lf 1695903) (lf 1117015860944044056) (lf 1695903) (lf 1695903)) (node (lf 96111964126363120197550110) (lf 1117015860944044090) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122609909481630) (lf 1130512368456482842) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473729) (lf 855771894291759136) (lf 3473729) (lf 3473729))) (node (node (lf 10478164998020239958028) (lf 9150485866255372320796) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1630279) (lf 117661166649416) (lf 1630279) (lf 1630279)) (node (lf 7584161895) (lf 999903578733396030) (lf 7584161895) (lf 7584161895)) (node (lf 3441021) (lf 7305793449980110340134) (lf 3441021) (lf 3441021))) (node (node (lf 100617059360931) (lf 8412616112101741101100) (lf 100617059360931) (lf 100617059360931)) (node (lf 1695823) (lf 9150593983432754987092) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 6272640657369000624136) (lf 974947) (lf 974947)) (lf 116557561593940))) (node (node (node (lf 4899151881) (lf 7114014744) (lf 4899151881) (lf 4899151881)) (node (lf 1466515) (lf 1008906379606097974) (lf 1466515) (lf 1466515)) (node (lf 8120868937) (lf 138001058430984) (lf 8120868937) (lf 8120868937)) (node (lf 3293453) (lf 82466593603606) (lf 3293453) (lf 3293453))) (node (node (lf 1204243) (lf 7527046286976412385308) (lf 1204243) (lf 1204243)) (node (lf 11806208975238779502624) (lf 109964048269376) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15369789603) (lf 1130534359092019232) (lf 15369789603) (lf 15369789603)) (node (lf 3539277) (lf 765703198936973348) (lf 3539277) (lf 3539277))) (node (node (lf 4228112407) (lf 116558702215196) (lf 4228112407) (lf 4228112407)) (node (lf 8486466157489772093574) (lf 1117002666804641864) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835915977) (lf 1130534363923857512) (lf 136904835915977) (lf 136904835915977)) (node (lf 1105944) (lf 999903577189630000) (lf 1105944) (lf 1105944))) (node (node (lf 7046733833) (lf 954857686519414828) (lf 7046733833) (lf 7046733833)) (node (lf 16040845519) (lf 117654858448982) (lf 16040845519) (lf 16040845519)) (node (lf 1126035161941164210) (lf 882780298319101960) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1138778)))) (node (node (node (node (lf 548875) (lf 1138800) (lf 548875) (lf 548875)) (node (lf 33538393350187) (lf 9150620983040286703660) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916691) (lf 1117018059967332442) (lf 14295916691) (lf 14295916691)) (node (lf 141303956299961) (lf 8191237149027105013768) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 81000833945388945089052676) (lf 109958679560216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015642742935) (lf 1026926274868150330) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321755) (lf 1130525561656688652) (lf 6510321755) (lf 6510321755)) (node (lf 3244321) (lf 8560181045397803286550) (lf 3244321) (lf 3244321))) (node (node (lf 84023517438318590189256710) (lf 918820090991296540) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235375299) (lf 9150593972437638709312) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 138000118186026) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359083) (lf 999903577189629988) (lf 3359083) (lf 3359083))) (node (node (lf 87045020344130017658339344) (lf 10469851164) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15638012041) (lf 8486511192379956658252) (lf 15638012041) (lf 15638012041)) (node (lf 7315742765) (lf 693629111821877256) (lf 7315742765) (lf 7315742765)) (node (lf 1026920779927552054) (lf 8560181070686570725444) (lf 1026920779927552054) (lf 1026920779927552054)))) (node (node (node (lf 1597579) (lf 1116978477548142616) (lf 1597579) (lf 1597579)) (node (lf 3288719399) (lf 8265006136212335362102) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470535) (lf 126459138850916) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056429) (lf 720652909414711308) (lf 2056429) (lf 2056429))) (node (node (lf 1187979) (lf 1026938369496236056) (lf 1187979) (lf 1187979)) (node (lf 94905178124558541550665754) (lf 116555749425210) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1130525562327777302) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 8191210137324945391642) (lf 3359035) (lf 3359035))) (node (node (lf 85231410240267290920763402) (lf 8265006121918684200988) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377215173) (lf 7896161336625625464904) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394278) (lf 138003608223792) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3252619) (lf 1044926379994775590) (lf 3252619) (lf 3252619))) (node (node (lf 2885984291) (lf 94565516656684) (lf 2885984291) (lf 2885984291)) (node (lf 42336231399437) (lf 136353133035596) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902862) (lf 8560009900915381501960) (lf 16040902862) (lf 16040902862)) (lf 1116998270033264704))) (node (node (node (lf 1613957) (lf 963870381587218456) (lf 1613957) (lf 1613957)) (node (lf 4362477613) (lf 116560447045686) (lf 4362477613) (lf 4362477613)) (node (lf 5839167561) (lf 137999850315814) (lf 5839167561) (lf 5839167561)) (node (lf 3350935) (lf 6125012669280108625942) (lf 3350935) (lf 3350935))) (node (node (lf 1140957193) (lf 126451354222616) (lf 1140957193) (lf 1140957193)) (node (lf 864796144030826654) (lf 1117019159478976570) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821471) (lf 1130534358689366042) (lf 17248821471) (lf 17248821471)) (node (lf 3178821) (lf 999887084515098656) (lf 3178821) (lf 3178821))) (node (node (lf 10805813389) (lf 918820091930968092) (lf 10805813389) (lf 10805813389)) (node (lf 98531217821732469624815622) (lf 123158724870216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 1130534361105285182) (lf 66528037642341) (lf 66528037642341)) (node (lf 3383707) (lf 8781695105466144456742) (lf 3383707) (lf 3383707))) (node (node (lf 1035923583015338118) (lf 109962706092076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 9150611997831264501844) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 7231871349203642138632) (lf 811091) (lf 811091)) (lf 117656804786262))) (node (node (node (lf 900799099506311300) (lf 900825483422728216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1507506) (lf 1026920778115612726) (lf 1507506) (lf 1507506)) (node (lf 6510157849) (lf 1130512367248523272) (lf 6510157849) (lf 6510157849)) (node (lf 3260687) (lf 747680004737122326) (lf 3260687) (lf 3260687))) (node (node (lf 1466515) (lf 8412490002516081475612) (lf 1466515) (lf 1466515)) (node (lf 140750441922744) (lf 8412634137495366893632) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 16845832228) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 891803990382395428) (lf 3277145) (lf 3277145))) (node (node (lf 10805829783) (lf 963856089681149980) (lf 10805829783) (lf 10805829783)) (node (lf 57729259987013) (lf 8265096220299510841420) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 630578717038575624) (lf 128108541542600) (lf 128108541542600)) (node (lf 1026906486276390940) (lf 999907975236206640) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 1333122667527831560) (lf 8265105209906579554348) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15101173961) (lf 8412724221582542372950) (lf 15101173961) (lf 15101173961)) (node (lf 2023543) (lf 1044909887320358920) (lf 2023543) (lf 2023543)) (lf 1035953267949748324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819740897712504856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 11543593004) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 136347495776346) (lf 1744981) (lf 1744981)) (node (lf 1153058410315186360) (lf 8560181037701221892104) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 112711552835717) (lf 112156226453528) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076626847213796245654) (lf 963880277192015930) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 1130491477466808342) (lf 6510321749) (lf 6510321749)) (node (lf 3408169) (lf 765696601867190298) (lf 3408169) (lf 3408169))) (node (node (lf 118209782210711) (lf 1008892084880883740) (lf 118209782210711) (lf 118209782210711)) (node (lf 55531042054213) (lf 12885770304) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643271) (lf 1130512369530224682) (lf 128108608643271) (lf 128108608643271)) (node (lf 3285391) (lf 1071984262045827108) (lf 3285391) (lf 3285391))) (node (node (lf 106113677910173) (lf 7527091331768779194412) (lf 106113677910173) (lf 106113677910173)) (node (lf 58829979639883) (lf 8486529206778466173004) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693645) (lf 828747002958528520) (lf 7315693645) (lf 7315693645)) (node (lf 12214919222) (lf 8781695125257353756746) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 7158066364012550996100) (lf 954857684640038936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468971) (lf 8265042165009354391606) (lf 7449468971) (lf 7449468971)) (node (lf 65427317907479) (lf 1117018059967430756) (lf 65427317907479) (lf 65427317907479)) (node (lf 1941725) (lf 1044912086343516172) (lf 1941725) (lf 1941725))) (node (node (lf 1695889) (lf 14362001432) (lf 1695889) (lf 1695889)) (node (lf 4094124061) (lf 1008923970718318650) (lf 4094124061) (lf 4094124061)) (node (lf 12913153249393488019486) (lf 137999044345882) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3506491) (lf 909815090625413152) (lf 3506491) (lf 3506491))) (node (node (lf 86871888846986) (lf 9150449837458353291292) (lf 86871888846986) (lf 86871888846986)) (node (lf 125907840311429) (lf 8486457146985404858440) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 138001461477438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 909828290939273254) (lf 3449251) (lf 3449251))) (node (node (lf 15235080355) (lf 7896071249239915102252) (lf 15235080355) (lf 15235080355)) (node (lf 13758980237) (lf 9150548947436481200212) (lf 13758980237) (lf 13758980237)) (node (lf 131407076245678) (lf 101164196855816) (lf 131407076245678) (lf 131407076245678)) (lf 13422878792))) (node (node (node (lf 319495) (lf 1116992771199516696) (lf 319495) (lf 319495)) (node (lf 62126769446957) (lf 8486466144289054965814) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120967255) (lf 1130480481410842632) (lf 8120967255) (lf 8120967255)) (node (lf 3211529) (lf 720658406167543830) (lf 3211529) (lf 3211529))) (node (node (lf 3288473609) (lf 868376) (lf 3288473609) (lf 3288473609)) (node (lf 864796144030826654) (lf 868410) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564941984) (lf 87968782352416) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211591) (lf 8191210140623480274976) (lf 3211591) (lf 3211591))) (node (node (lf 1302559) (lf 918820093407363100) (lf 1302559) (lf 1302559)) (node (lf 127007083520195) (lf 9150611991234194735176) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121032805) (lf 1130525565549002822) (lf 8121032805) (lf 8121032805)) (node (lf 100064886702104) (lf 1044928579018031146) (lf 100064886702104) (lf 100064886702104))) (node (node (lf 3288653861) (lf 918828889097732140) (lf 3288653861) (lf 3288653861)) (node (lf 1695943) (lf 126458065109076) (lf 1695943) (lf 1695943)) (node (lf 2023635) (lf 8560036922513145774088) (lf 2023635) (lf 2023635)) (lf 123154631229530))) (node (node (node (lf 106507) (lf 1026926274868150296) (lf 106507) (lf 106507)) (node (lf 65425170161687) (lf 126456051843126) (lf 65425170161687) (lf 65425170161687)) (node (lf 12691792315561036808216) (lf 1130534357481406472) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3211543) (lf 765694403246637078) (lf 3211543) (lf 3211543))) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 14161207443) (lf 14161207443)) (node (lf 4765294659) (lf 116561118134336) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 138002265882660) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490139) (lf 855777391849848868) (lf 3490139) (lf 3490139))) (node (node (lf 12819095707) (lf 1026906483659063324) (lf 12819095707) (lf 12819095707)) (node (lf 57729259986953) (lf 116561923440716) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084363) (lf 7010393326728413020168) (lf 61030211084363) (lf 61030211084363)) (node (lf 10470121500) (lf 1044943977549987910) (lf 10470121500) (lf 10470121500))) (node (node (lf 58827831861283) (lf 117659287601196) (lf 58827831861283) (lf 58827831861283)) (node (lf 123159128408264) (lf 125358687682646) (lf 123159128408264) (lf 123159128408264)) (node (lf 7986798679) (lf 891813890416492552) (lf 7986798679) (lf 7986798679)) (lf 15301959780)))) (node (node (node (node (lf 1335429) (lf 918820090991050776) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 900819985864540214) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832804051) (lf 16643981402) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 6272568601973985820684) (lf 2056315) (lf 2056315))) (node (node (lf 7527046280383705464964) (lf 963886874261880856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622839) (lf 13422362682) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 137998776008726) (lf 6241820701) (lf 6241820701)) (node (lf 3260715) (lf 7010510430214329516058) (lf 3260715) (lf 3260715))) (node (node (lf 963870386419851398) (lf 85769423634460) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97926681079912863791333380) (lf 7822338331533634011208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 1130534359763107882) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408241) (lf 7453250308979743342630) (lf 3408241) (lf 3408241))) (node (node (lf 123708011454609) (lf 9150404810258172526636) (lf 123708011454609) (lf 123708011454609)) (node (lf 99740291233317385855918090) (lf 125358016593996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676909) (lf 720650709586149384) (lf 15906676909) (lf 15906676909)) (lf 9329000506))) (node (node (node (lf 4630585349) (lf 1026915279751708696) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 109963377180726) (lf 11745452199) (lf 11745452199)) (node (lf 122609976533143) (lf 15435907174) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248821441) (lf 7453250294686092181516) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302663) (lf 1026943867054456856) (lf 1302663) (lf 1302663)) (node (lf 1564735) (lf 7114276922) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 137999044444186) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 828753601639006240) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 900805693421453340) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412634141899923931268) (lf 8265105225299742343240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498697) (lf 138004682702958) (lf 57731273498697) (lf 57731273498697)) (node (lf 3219847) (lf 7305766428382346068006) (lf 3219847) (lf 3219847))) (node (node (lf 6778363941) (lf 105564659515436) (lf 6778363941) (lf 6778363941)) (node (lf 13758931085) (lf 1117009263874228308) (lf 13758931085) (lf 13758931085)) (node (lf 13577312605488510992432) (lf 909801896485879816) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 112159515082828))) (node (node (node (lf 1368199) (lf 116553870163992) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 1116992771199811638) (lf 1466419) (lf 1466419)) (node (lf 8120885273) (lf 137997836386312) (lf 8120885273) (lf 8120885273)) (node (lf 3178765) (lf 7231844335302459260950) (lf 3178765) (lf 3178765))) (node (node (lf 1187981) (lf 6715389547731715719196) (lf 1187981) (lf 1187981)) (node (lf 35738356260897) (lf 7822320312737077985344) (lf 35738356260897) (lf 35738356260897)) (node (lf 6778806307) (lf 1130507970812559392) (lf 6778806307) (lf 6778806307)) (node (lf 3162443) (lf 8191246169420499304480) (lf 3162443) (lf 3162443))) (node (node (lf 6375612447) (lf 8265096193911231774748) (lf 6375612447) (lf 6375612447)) (node (lf 127008023109831) (lf 126457259802696) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161865) (lf 1130531063375659082) (lf 7584161865) (lf 7584161865)) (node (lf 116557561364504) (lf 127555697705008) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 7046832167) (lf 7896161321232462676012) (lf 7046832167) (lf 7046832167)) (node (lf 14966972619) (lf 1117009263874408532) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 7305676339897124077576) (lf 2056371) (lf 2056371)) (lf 9329049690))) (node (node (node (lf 1155211) (lf 918844280247222296) (lf 1155211) (lf 1155211)) (node (lf 11437512780695877238806) (lf 12214730806) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398212635) (lf 137998104821772) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195163) (lf 891795194289455126) (lf 3195163) (lf 3195163))) (node (node (lf 1286277) (lf 7527091322972686172188) (lf 1286277) (lf 1286277)) (node (lf 13356277955) (lf 963875880487796800) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 137999849750566) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391845) (lf 104457765781540) (lf 3391845) (lf 3391845))) (node (node (lf 14966841503) (lf 8412724189696705167388) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 117661435084876) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 6124994647185017716744) (lf 61030076604459) (lf 61030076604459)) (node (lf 963864887317676076) (lf 8191237178713918963774) (lf 963864887317676076) (lf 963864887317676076))) (node (node (lf 90068884532267569981440010) (lf 8486511174787770613804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123159128375440) (lf 1117010363385987158) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712130775) (lf 7231979435594699227144) (lf 16712130775) (lf 16712130775)) (lf 1117019160754192486))))) (node (node (node (node (node (lf 155653) (lf 1138794) (lf 155653) (lf 155653)) (node (lf 95668988559498) (lf 1026915280557473836) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107619411) (lf 1035951066443415642) (lf 6107619411) (lf 6107619411)) (node (lf 1117028512710705334) (lf 8781505937789120135176) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 42333143932933) (lf 1026930672914726936) (lf 42333143932933) (lf 42333143932933)) (node (lf 135802505339063) (lf 963875879145439290) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357961242) (lf 1130507969470382092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522845) (lf 7453340372176197894166) (lf 3522845) (lf 3522845))) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 12885639232) (lf 14161600707) (lf 14161600707)) (node (lf 129757943210180) (lf 1130514568285077542) (lf 129757943210180) (lf 129757943210180)) (node (lf 3359079) (lf 130849266073636) (lf 3359079) (lf 3359079))) (node (node (lf 53330676293661) (lf 9150620974244193681436) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638012101) (lf 1117004865827717196) (lf 15638012101) (lf 15638012101)) (node (lf 7584194667) (lf 8191029983444245594120) (lf 7584194667) (lf 7584194667)) (node (lf 11543863340) (lf 8781650082664010203198) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1597575) (lf 1026906483658555416) (lf 1597575) (lf 1597575)) (node (lf 15839109260) (lf 12214288438) (lf 15839109260) (lf 15839109260)) (node (lf 6376054855) (lf 136354475212896) (lf 6376054855) (lf 6376054855)) (node (lf 761917) (lf 6272586616372495335436) (lf 761917) (lf 761917))) (node (node (lf 647179) (lf 14227767320) (lf 647179) (lf 647179)) (node (lf 34638576115739) (lf 1008922871206674490) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832804045) (lf 1130512368188047382) (lf 14832804045) (lf 14832804045)) (node (lf 3359031) (lf 828755800259641370) (lf 3359031) (lf 3359031))) (node (node (lf 2214797321) (lf 7822284264148849655836) (lf 2214797321) (lf 2214797321)) (node (lf 125908377182403) (lf 918844282663174216) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 138001863180336) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 891803990382477350) (lf 3359091) (lf 3359091))) (node (node (lf 1008911880453079184) (lf 1026915279751823404) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112163810721930) (lf 13691076684) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856929871) (lf 7231844327605877866504) (lf 62129856929871) (lf 62129856929871)) (lf 954868683447631936))) (node (node (node (lf 13221568645) (lf 11543085080) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 7896161326730020814902) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553853078) (lf 917610) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3252619) (lf 7453376395475658784780) (lf 3252619) (lf 3252619))) (node (node (lf 1695919) (lf 15033171992) (lf 1695919) (lf 1695919)) (node (lf 11732417495893935505438) (lf 15033172026) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 1130514567479771162) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 882793492458635296) (lf 3506497) (lf 3506497))) (node (node (lf 10805813403) (lf 109961632350236) (lf 10805813403) (lf 10805813403)) (node (lf 56630687899719) (lf 1035937872303833160) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 1130525565012131902) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473789) (lf 8191246172719034187814) (lf 3473789) (lf 3473789))) (node (node (lf 127005875298467) (lf 900814490588217388) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 123159530176596) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 747672308155727880) (lf 974931) (lf 974931)) (lf 14228185172))) (node (node (node (lf 79791760533807327459983364) (lf 7516667928) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388643) (lf 9150593966940080570422) (lf 12282388643) (lf 12282388643)) (node (lf 5704851481) (lf 855758703843328008) (lf 5704851481) (lf 5704851481)) (node (lf 3162383) (lf 891795194289356822) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 7895981168451274506268) (lf 1812127763) (lf 1812127763)) (node (lf 1441187618913386528) (lf 7822338327135587500096) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15504007363) (lf 137999849668644) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 91262686642212) (lf 3391829) (lf 3391829))) (node (node (lf 6375596055) (lf 963856088204754972) (lf 6375596055) (lf 6375596055)) (node (lf 8486466157489704943750) (lf 13422690376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 5534653800828964536328) (lf 136904835899593) (lf 136904835899593)) (node (lf 1138712) (lf 1044939574134423600) (lf 1138712) (lf 1138712))) (node (node (lf 7046832137) (lf 9150539918246993887276) (lf 7046832137) (lf 7046832137)) (node (lf 13893214409) (lf 117655261102166) (lf 13893214409) (lf 13893214409)) (node (lf 991349) (lf 891787497708060680) (lf 991349) (lf 991349)) (lf 123154631360608)))) (node (node (node (node (lf 286739) (lf 16644104312) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 126455380754476) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 15301640282) (lf 14430134467) (lf 14430134467)) (node (lf 136905775456441) (lf 8560172030501967134728) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 81000834017446539126980612) (lf 1117002666804314136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010591510958326464662) (lf 105560230330426) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 1044912087619141644) (lf 6241869909) (lf 6241869909)) (node (lf 3277089) (lf 8781541974282720559126) (lf 3277089) (lf 3277089))) (node (node (lf 84023517546408279848181766) (lf 954848888547131420) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 138001058709546) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391851) (lf 1044939574134423588) (lf 3391851) (lf 3391851))) (node (node (lf 87046200935750735069642768) (lf 1116978477548830748) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1044945627757707400) (lf 1008918473831350348) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194661) (lf 6125012661583527231496) (lf 7584194661) (lf 7584194661)) (node (lf 100064887128118) (lf 8781695121958818873412) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 1335443) (lf 10469212184) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 105565330604086) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470487) (lf 125351842627684) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056413) (lf 8560009903114404757516) (lf 2056413) (lf 2056413))) (node (node (lf 1187975) (lf 1035945568885194776) (lf 1187975) (lf 1187975)) (node (lf 94905178115550791936065562) (lf 1117009263874179130) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034775) (lf 1130531059885998102) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 747685501624156192) (lf 3391803) (lf 3391803))) (node (node (lf 85232590831888008332066826) (lf 8412580074508629049372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111478853765) (lf 954873078205808712) (lf 117111478853765) (lf 117111478853765)) (node (lf 8781695141208057757862) (lf 138004279394352) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375481) (lf 855785095410728998) (lf 3375481) (lf 3375481))) (node (node (lf 2886000675) (lf 1116987273641410604) (lf 2886000675) (lf 2886000675)) (node (lf 51132458639373) (lf 8265105231896812109908) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040902830) (lf 747672307484622856) (lf 16040902830) (lf 16040902830)) (lf 12886007872))) (node (node (node (lf 1105927) (lf 1008906378532012056) (lf 1105927) (lf 1105927)) (node (lf 3288702993) (lf 963870381855916086) (lf 3288702993) (lf 3288702993)) (node (lf 8120885333) (lf 138000118751274) (lf 8120885333) (lf 8120885333)) (node (lf 3482023) (lf 828747003898052630) (lf 3482023) (lf 3482023))) (node (node (lf 2214731789) (lf 1117019159478976536) (lf 2214731789) (lf 2214731789)) (node (lf 105565935550638) (lf 15435874362) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101321377) (lf 137999446999072) (lf 15101321377) (lf 15101321377)) (node (lf 3195205) (lf 1044923081459892256) (lf 3195205) (lf 3195205))) (node (node (lf 14832378013) (lf 8265060165114212745244) (lf 14832378013) (lf 14832378013)) (node (lf 98531217821735768226848774) (lf 8486529204579442917448) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227529) (lf 1130512371275055172) (lf 62129454227529) (lf 62129454227529)) (node (lf 94567060045835) (lf 855777391849898026) (lf 94567060045835) (lf 94567060045835))) (node (node (lf 1035927981061849222) (lf 918828888023990316) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 125358553464916) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 7305658325498614562824) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1117010364392734806))) (node (node (node (lf 109960357789828) (lf 954868679756480536) (lf 109960357789828) (lf 109960357789828)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (node (lf 8120967193) (lf 1130514566271811592) (lf 8120967193) (lf 8120967193)) (node (lf 3293455) (lf 828753600967917590) (lf 3293455) (lf 3293455))) (node (node (lf 1728659) (lf 8486276978811053899804) (lf 1728659) (lf 1728659)) (node (lf 140750441922720) (lf 112163071557696) (lf 140750441922720) (lf 140750441922720)) (node (lf 57731139018789) (lf 138001460477988) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342681) (lf 1044926379994693668) (lf 3342681) (lf 3342681))) (node (node (lf 12819112095) (lf 9150548916650155622428) (lf 12819112095) (lf 12819112095)) (node (lf 40136939708425) (lf 8486457149184428113996) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 6124949611188743929864) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 85771235967004) (lf 1071984262045827120) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 1400875) (lf 8412679162496524402732) (lf 1400875) (lf 1400875)) (node (lf 13758963857) (lf 9150593984532266614870) (lf 13758963857) (lf 13758963857)) (node (lf 8121147495) (lf 1071931485487235080) (lf 8121147495) (lf 8121147495)) (lf 125353654567012)))) (node (node (node (node (lf 1106053) (lf 85765799510040) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 1116987273641852972) (lf 33538393350181) (lf 33538393350181)) (node (lf 5704933445) (lf 868442) (lf 5704933445) (lf 5704933445)) (node (lf 140754200477880) (lf 8781541966586139164680) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 112711552966797) (lf 1008918473160097816) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651826838) (lf 1008916274136809530) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 137998775910422) (lf 6510321741) (lf 6510321741)) (node (lf 3457321) (lf 84665616859162) (lf 3457321) (lf 3457321))) (node (node (lf 819742003734659206) (lf 1026906483658801180) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042086981) (lf 1116998268758130752) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643239) (lf 1130514568553513002) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309935) (lf 765703199339659302) (lf 3309935) (lf 3309935))) (node (node (lf 123705863954589) (lf 7822239236948668891180) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829979607107) (lf 1026932872340865100) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693613) (lf 7010456377123196321800) (lf 7315693613) (lf 7315693613)) (node (lf 12214951990) (lf 8781695136252470034526) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 1089541) (lf 963864884028997656) (lf 1089541) (lf 1089541)) (node (lf 4228243495) (lf 900819988146356278) (lf 4228243495) (lf 4228243495)) (node (lf 122609976631495) (lf 15301738596) (lf 122609976631495) (lf 122609976631495)) (node (lf 140754267504860) (lf 828753600296828940) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1302667) (lf 123151745499160) (lf 1302667) (lf 1302667)) (node (lf 4362575917) (lf 117654858416186) (lf 4362575917) (lf 4362575917)) (node (lf 12913148743045081579550) (lf 1130494776270176282) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522875) (lf 999887084515000352) (lf 3522875) (lf 3522875))) (node (node (lf 85772310036618) (lf 105563585773596) (lf 85772310036618) (lf 85772310036618)) (node (lf 125908377182341) (lf 9150539933640156676168) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 138001998348358) (lf 1908841) (lf 1908841)) (node (lf 3473785) (lf 999900283486847014) (lf 3473785) (lf 3473785))) (node (node (lf 12013887651) (lf 8265006130714777223212) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 117661971955796) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 855758700152127496) (lf 131407076245678) (lf 131407076245678)) (lf 954875280517398604))) (node (node (node (lf 581639) (lf 12214255640) (lf 581639) (lf 581639)) (node (lf 4362477585) (lf 963870383332311094) (lf 4362477585) (lf 4362477585)) (node (lf 6510272537) (lf 1130485978969063432) (lf 6510272537) (lf 6510272537)) (node (lf 3227913) (lf 720658406972850198) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 136347495825432) (lf 3288604689) (lf 3288604689)) (node (lf 105015575691422) (lf 136347495825466) (lf 105015575691422) (lf 105015575691422)) (node (lf 1859683) (lf 87969185005600) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 8560145022098342395936) (lf 3227975) (lf 3227975))) (node (node (lf 2214846491) (lf 9150503880653881835548) (lf 2214846491) (lf 2214846491)) (node (lf 127007486189767) (lf 125357748158536) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258185) (lf 1130531063107223622) (lf 7047258185) (lf 7047258185)) (node (lf 9328607256) (lf 1044936280029069354) (lf 9328607256) (lf 9328607256))) (node (node (lf 2617548809) (lf 918828889500385324) (lf 2617548809) (lf 2617548809)) (node (lf 1827023) (lf 116555749605460) (lf 1827023) (lf 1827023)) (node (lf 2023603) (lf 8781397851398063046664) (lf 2023603) (lf 2023603)) (lf 125353654517850))) (node (node (node (lf 221195) (lf 1035933474257109016) (lf 221195) (lf 221195)) (node (lf 11437260579116744491030) (lf 1116992771199942710) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691900401952093700120) (lf 1130485979237498892) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3227927) (lf 101165136478230) (lf 3227927) (lf 3227927))) (node (node (lf 1286291) (lf 94568469331996) (lf 1286291) (lf 1286291)) (node (lf 5033730115) (lf 963875879414054976) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304034852) (lf 138003608223780) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3277151) (lf 1044928579017981988) (lf 3277151) (lf 3277151))) (node (node (lf 14966579355) (lf 85769423896604) (lf 14966579355) (lf 14966579355)) (node (lf 7047028805) (lf 8412679180088710447180) (lf 7047028805) (lf 7047028805)) (node (lf 61030211084331) (lf 7305541231908302716936) (lf 61030211084331) (lf 61030211084331)) (node (lf 94561892663303) (lf 1044946176573243466) (lf 94561892663303) (lf 94561892663303))) (node (node (lf 90067113590792198824411146) (lf 94565114265644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008919579920498832) (lf 9150621006130030886998) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 7986798647) (lf 909828288926007304) (lf 7986798647) (lf 7986798647)) (lf 126453166194790)))) (node (node (node (node (lf 1597573) (lf 954848888546885656) (lf 1597573) (lf 1597573)) (node (lf 11611226252) (lf 954863182198292534) (lf 11611226252) (lf 11611226252)) (node (lf 14295916741) (lf 125359358771296) (lf 14295916741) (lf 14295916741)) (node (lf 1007723) (lf 675616913140924428) (lf 1007723) (lf 1007723))) (node (node (lf 7527046286980976582794) (lf 1008922871206674456) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136902151184567) (lf 112156226453562) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241755165) (lf 138001058545686) (lf 6241755165) (lf 6241755165)) (node (lf 3309867) (lf 7305658335394219212826) (lf 3309867) (lf 3309867))) (node (node (lf 7896026205551422750854) (lf 1116978477548388380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111478853827) (lf 918844281186779208) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608413863) (lf 12349038640) (lf 128108608413863) (lf 128108608413863)) (node (lf 3441009) (lf 8191120071929467584550) (lf 3441009) (lf 3441009))) (node (node (lf 864779649745649808) (lf 100067101294636) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99740291233317385788735498) (lf 9150621000632472748108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 6125039683181291503624) (lf 15906480301) (lf 15906480301)) (lf 9329049658))) (node (node (node (lf 2483134469) (lf 1035922479140667416) (lf 2483134469) (lf 2483134469)) (node (lf 12819226795) (lf 8265060179407863906358) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568553951430) (lf 1117019159479058534) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303889002688) (lf 8560054939110678544396) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1433735) (lf 1035951066443415576) (lf 1433735) (lf 1433735)) (node (lf 35738356244535) (lf 136347495645242) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269340830) (lf 138001058578458) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375425) (lf 7453232291282698944544) (lf 3375425) (lf 3375425))) (node (node (lf 51129505521677) (lf 8265042150715703230492) (lf 51129505521677) (lf 51129505521677)) (node (lf 8412670170696942895236) (lf 963880278534307912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274597) (lf 1130511271360757822) (lf 7047274597) (lf 7047274597)) (node (lf 3375485) (lf 8191210143922015158310) (lf 3375485) (lf 3375485))) (node (node (lf 1368103) (lf 7527172396562072010796) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 14227816532) (lf 14832738445) (lf 14832738445)) (node (lf 1657386792662138928) (lf 999873890375467016) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1117004867103031372))) (node (node (node (lf 1630343) (lf 117653516009496) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 12214550582) (lf 3959873587) (lf 3959873587)) (node (lf 6510256201) (lf 1130494775062216712) (lf 6510256201) (lf 6510256201)) (node (lf 3195149) (lf 8560009908611962896406) (lf 3195149) (lf 3195149))) (node (node (lf 10805715081) (lf 774704901707366428) (lf 10805715081) (lf 10805715081)) (node (lf 35738356162593) (lf 7896107289032050409536) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 1130512368859136032) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 8560199065293870940192) (lf 3195211) (lf 3195211))) (node (node (lf 2080595991) (lf 954848890023739420) (lf 2080595991) (lf 2080595991)) (node (lf 7896134315035445444742) (lf 109958679838792) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121032777) (lf 1130534361910591562) (lf 8121032777) (lf 8121032777)) (node (lf 9328869400) (lf 882809985133166640) (lf 9328869400) (lf 9328869400))) (node (node (lf 7046750217) (lf 8265096202707324796972) (lf 7046750217) (lf 7046750217)) (node (lf 16040714443) (lf 14227996756) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 8781415865796572561416) (lf 1859795) (lf 1859795)) (lf 136348770959450))) (node (node (node (lf 1269899) (lf 954873077803057176) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503480342) (lf 136351656640566) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909905947) (lf 1130494775330652172) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 999881586956959766) (lf 3244315) (lf 3244315))) (node (node (lf 14295474309) (lf 7896026204447548293148) (lf 14295474309) (lf 14295474309)) (node (lf 13624713411) (lf 963875880890449984) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070778040516) (lf 138001058676774) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3424613) (lf 107756703318052) (lf 3424613) (lf 3424613))) (node (node (lf 8191210140627843104918) (lf 1008892085954936860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595147973) (lf 1008918473160212556) (lf 128106595147973) (lf 128106595147973)) (node (lf 109412288176133265261609034) (lf 675614714117668872) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 94567328858156) (lf 8191246185913173721150) (lf 94567328858156) (lf 94567328858156))) (node (node (lf 96218878664867) (lf 1008900881645305900) (lf 96218878664867) (lf 96218878664867)) (node (lf 123158994157712) (lf 14362165334) (lf 123158994157712) (lf 123158994157712)) (node (lf 16712130743) (lf 7305766411889671651336) (lf 16712130743) (lf 16712130743)) (lf 15436177510))))) (node (node (node (node (node (lf 548869) (lf 136348770959472) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1117015860944044122) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 7305793433487435923464) (lf 2039929) (lf 2039929))) (node (node (lf 42334217805837) (lf 1035937872303685656) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 105559156588602) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 1130512367516958732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178785) (lf 8191210135125922136086) (lf 3178785) (lf 3178785))) (node (node (lf 47832447000599) (lf 864776894657544220) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235342531) (lf 8412724209487914467392) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1130525563401519142) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 104465953177636) (lf 3424615) (lf 3424615))) (node (node (lf 35736342700049) (lf 126454307012636) (lf 35736342700049) (lf 35736342700049)) (node (lf 13490495625) (lf 13690945612) (lf 13490495625) (lf 13490495625)) (node (lf 7315742821) (lf 8559964864919107715080) (lf 7315742821) (lf 7315742821)) (node (lf 918834388870463542) (lf 8781695118660283990078) (lf 918834388870463542) (lf 918834388870463542)))) (node (node (node (lf 1204363) (lf 1035913683047514136) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 7379562420672666271798) (lf 1433647) (lf 1433647)) (node (lf 6376054807) (lf 1035953266137808996) (lf 6376054807) (lf 6376054807)) (node (lf 14020074998952721350716) (lf 693631311650439180) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 647199) (lf 117653784674328) (lf 647199) (lf 647199)) (node (lf 34638576050203) (lf 1035944469373550650) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 909809595953266710) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 101165404913690) (lf 3408183) (lf 3408183))) (node (node (lf 1269787) (lf 7896071240443822080028) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 9150503904843137646664) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805189808295) (lf 138001997414448) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391859) (lf 909818389160394790) (lf 3391859) (lf 3391859))) (node (node (lf 1008911880453062800) (lf 1035922479140782124) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 113263322349706) (lf 1117004865827897420) (lf 113263322349706) (lf 113263322349706)) (node (lf 110620845065368920025317422) (lf 7453205256490795139080) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 963875882433953856))) (node (node (node (lf 1155205) (lf 900819985864507416) (lf 1155205) (lf 1155205)) (node (lf 1071961176664260774) (lf 8486457137089800208438) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 16643981418) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3285391) (lf 8781559983183671934988) (lf 3285391) (lf 3285391))) (node (node (lf 7600842271574581133446) (lf 125351842578456) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11732417495893667069982) (lf 15301640250) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510338081) (lf 1130525562596212762) (lf 6510338081) (lf 6510338081)) (node (lf 3522881) (lf 891800691847594016) (lf 3522881) (lf 3522881))) (node (node (lf 88521223397517) (lf 7822338307344378200092) (lf 88521223397517) (lf 88521223397517)) (node (lf 98530627489893313900199942) (lf 1117002666804461640) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032807) (lf 1044939575409836094) (lf 8121032807) (lf 8121032807)) (node (lf 3506557) (lf 8560289140584953397286) (lf 3506557) (lf 3506557))) (node (node (lf 127005875364007) (lf 900814490990870572) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 8486529211176512684116) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 828753600028393480) (lf 974899) (lf 974899)) (lf 117656804606038))) (node (node (node (lf 79174032212100) (lf 136347495383064) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (node (lf 8120868889) (lf 1130507969201946632) (lf 8120868889) (lf 8120868889)) (node (lf 3211535) (lf 999881586956861462) (lf 3211535) (lf 3211535))) (node (node (lf 1237139) (lf 774704903854850076) (lf 1237139) (lf 1237139)) (node (lf 106115691389089) (lf 918839883140268096) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 138000118136868) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 101166210138148) (lf 3490133) (lf 3490133))) (node (node (lf 6375858207) (lf 8265105201110486532124) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 136352864600136) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 5682227753418909384712) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 819740903416971292) (lf 1071961172301299760) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 1333122667527847972) (lf 116559775957036) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 15101190349) (lf 1117010363385856086) (lf 15101190349) (lf 15101190349)) (node (lf 958565) (lf 909801896485978120) (lf 958565) (lf 958565)) (lf 15033491552)))) (node (node (node (node (lf 548883) (lf 16644137080) (lf 548883) (lf 548883)) (node (lf 33538124898341) (lf 94565517049900) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134419) (lf 1117019159478976602) (lf 14430134419) (lf 14430134419)) (node (lf 141303956185273) (lf 7453376393276635529224) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 81000834017453136398098442) (lf 13422362648) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 9076653869361651925158) (lf 1116998268757737530) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 1130534357749841932) (lf 6241869901) (lf 6241869901)) (node (lf 3227943) (lf 720660605190799386) (lf 3227943) (lf 3227943))) (node (node (lf 84023517546408279781031942) (lf 963856087936090140) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734412161093) (lf 125357211287616) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 1130507971483648042) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 1071961172301299748) (lf 3441003) (lf 3441003))) (node (node (lf 87046201075363972919820304) (lf 136349911810076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 6272586614173472079880) (lf 7584194637) (lf 7584194637)) (node (lf 100064887177270) (lf 8560289158177139441734) (lf 100064887177270) (lf 100064887177270)))) (node (node (node (lf 1597587) (lf 864785690750451736) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 7896107283534492270646) (lf 7449485359) (lf 7449485359)) (node (lf 65427317907527) (lf 1117018059967381604) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105581) (lf 765688905285795852) (lf 2105581) (lf 2105581))) (node (node (lf 1302673) (lf 117655261069336) (lf 1302673) (lf 1302673)) (node (lf 4362575931) (lf 14227767354) (lf 4362575931) (lf 4362575931)) (node (lf 105784551419033653416149022) (lf 1130534358420930582) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440955) (lf 765699900402073632) (lf 3440955) (lf 3440955))) (node (node (lf 85232590957989897410068490) (lf 864776897476165660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571875973) (lf 8265096218100487585864) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076843046387410583718) (lf 138004682096688) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408249) (lf 882806693175001126) (lf 3408249) (lf 3408249))) (node (node (lf 11476983971) (lf 11543199788) (lf 11476983971) (lf 11476983971)) (node (lf 12249124504285601103884) (lf 8486466160781729382484) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 131407076245678) (lf 765686706262540296) (lf 131407076245678) (lf 131407076245678)) (lf 109960491647048))) (node (node (node (lf 73735) (lf 1026920777309929496) (lf 73735) (lf 73735)) (node (lf 7583703085) (lf 8265105215404137693238) (lf 7583703085) (lf 7583703085)) (node (lf 5839167513) (lf 16845283376) (lf 5839167513) (lf 5839167513)) (node (lf 3383707) (lf 7010456384819777716246) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 15435874328) (lf 3288473613) (lf 3288473613)) (node (lf 105565935550622) (lf 7517061178) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101304993) (lf 1130494776672829472) (lf 15101304993) (lf 15101304993)) (node (lf 3342661) (lf 855785095008075808) (lf 3342661) (lf 3342661))) (node (node (lf 14832345229) (lf 8412634117704157593628) (lf 14832345229) (lf 14832345229)) (node (lf 98531217821735768159698950) (lf 1026930673317609544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161893) (lf 1130534361507938372) (lf 7584161893) (lf 7584161893)) (node (lf 136348770959367) (lf 891806189405732906) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 1035927981531652230) (lf 8265060173910305767468) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 1035944470044786772) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 7453232278088559411208) (lf 2056439) (lf 2056439)) (lf 14362402902))) (node (node (node (lf 109960827576454) (lf 963875879145439256) (lf 109960827576454) (lf 109960827576454)) (node (lf 34638307680279) (lf 1035927977370370102) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120770585) (lf 1130525561388253192) (lf 8120770585) (lf 8120770585)) (node (lf 3326223) (lf 7305658333195195957270) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 774704904928591900) (lf 10403111059) (lf 10403111059)) (node (lf 140750441873568) (lf 954868680159297600) (lf 140750441873568) (lf 140750441873568)) (node (lf 107598678076773038304280644) (lf 138001863180324) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359067) (lf 1071947978161569828) (lf 3359067) (lf 3359067))) (node (node (lf 14966595743) (lf 117658213859356) (lf 14966595743) (lf 14966595743)) (node (lf 7047028807) (lf 954875278302806092) (lf 7047028807) (lf 7047028807)) (node (lf 136355080093896) (lf 6272523563778688778248) (lf 136355080093896) (lf 136355080093896)) (node (lf 85771236016156) (lf 1044939579503476798) (lf 85771236016156) (lf 85771236016156))) (node (node (lf 58827831877675) (lf 963864885774172204) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101173905) (lf 123159664394326) (lf 15101173905) (lf 15101173905)) (node (lf 8121147479) (lf 855785093397463048) (lf 8121147479) (lf 8121147479)) (lf 125353654616164)))) (node (node (node (node (lf 1138821) (lf 864776894657298456) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 11543642156) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 136347495825498) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905708339384) (lf 8781695088973470040072) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6346382602072256233604) (lf 1026932871938015256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653868811560468630) (lf 1035937872303685690) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 1130494776001740822) (lf 6510321693) (lf 6510321693)) (node (lf 3522857) (lf 6272640667264605274138) (lf 3522857) (lf 3522857))) (node (node (lf 963857191810515078) (lf 1035913683047759900) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681115943860034904130) (lf 12885819456) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 131407277777095) (lf 1130525563669954602) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342703) (lf 828755801064947750) (lf 3342703) (lf 3342703))) (node (node (lf 123705863938193) (lf 819749696221659180) (lf 123705863938193) (lf 123705863938193)) (node (lf 99739700883462732043010058) (lf 1026932872743518284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 7231817306008113594376) (lf 7315497005) (lf 7315497005)) (lf 105557411708935))) (node (node (node (lf 872488965) (lf 94564040146968) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 900819988549009462) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631447) (lf 136354743648356) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249018081) (lf 765688905688498188) (lf 17249018081) (lf 17249018081))) (node (node (lf 1433739) (lf 136347495645208) (lf 1433739) (lf 1433739)) (node (lf 4362575901) (lf 1117010363385823290) (lf 4362575901) (lf 4362575901)) (node (lf 123710025162911) (lf 765696606900404250) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211583) (lf 1044923081459793952) (lf 3211583) (lf 3211583))) (node (node (lf 86871821664394) (lf 7527172387765978988572) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670172896167502018) (lf 116561655005256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454243941) (lf 138002266783818) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539321) (lf 1044936279760633894) (lf 3539321) (lf 3539321))) (node (node (lf 15235113123) (lf 8412580083304722071596) (lf 15235113123) (lf 15235113123)) (node (lf 14832738501) (lf 1008922871206723668) (lf 14832738501) (lf 14832738501)) (node (lf 62129856913457) (lf 882780298319003656) (lf 62129856913457) (lf 62129856913457)) (lf 112159514902604))) (node (node (node (lf 1122439) (lf 105557411708952) (lf 1122439) (lf 1122439)) (node (lf 7583834161) (lf 9150548930943806783542) (lf 7583834161) (lf 7583834161)) (node (lf 8120885321) (lf 1130488177992351752) (lf 8120885321) (lf 8120885321)) (node (lf 3260681) (lf 828750302432985110) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 917528) (lf 9731940489) (lf 9731940489)) (node (lf 1581121) (lf 917562) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 137999447097376) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 8560172043696106668064) (lf 3260743) (lf 3260743))) (node (node (lf 2214846487) (lf 112160655638556) (lf 2214846487) (lf 2214846487)) (node (lf 127008023060679) (lf 1035937872975020104) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 1130534361642156102) (lf 66528037642313) (lf 66528037642313)) (node (lf 105562444922904) (lf 8781505956480817807402) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 7046750245) (lf 9150503889449974857772) (lf 7046750245) (lf 7046750245)) (node (lf 1958095) (lf 1117009263874359380) (lf 1958095) (lf 1958095)) (node (lf 2056419) (lf 765686706665242632) (lf 2056419) (lf 2056419)) (lf 126453166162010))) (node (node (node (lf 352267) (lf 105560632983576) (lf 352267) (lf 352267)) (node (lf 11437512784544503578662) (lf 12214681654) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449786056728) (lf 1130488178260787212) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3277079) (lf 855766396733620246) (lf 3277079) (lf 3277079))) (node (node (lf 14295474323) (lf 819740897981153308) (lf 14295474323) (lf 14295474323)) (node (lf 5033746499) (lf 8265105220901695832128) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132963) (lf 138004682096676) (lf 130307766132963) (lf 130307766132963)) (node (lf 3318163) (lf 1071950177184858148) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 1116978477548650524) (lf 12819095703) (lf 12819095703)) (node (lf 4899512329) (lf 963882477960216652) (lf 4899512329) (lf 4899512329)) (node (lf 61030076801099) (lf 5682272789415183171592) (lf 61030076801099) (lf 61030076801099)) (node (lf 900814492802809900) (lf 1071984267011932264) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 90068884478223274941366282) (lf 1116987273641672748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113263389507728) (lf 126458199326806) (lf 113263389507728) (lf 113263389507728)) (node (lf 7986667575) (lf 999900281473581064) (lf 7986667575) (lf 7986667575)) (lf 126452897808486)))) (node (node (node (node (lf 1138823) (lf 963856087935844376) (lf 1138823) (lf 1138823)) (node (lf 15839109290) (lf 1008906378532044854) (lf 15839109290) (lf 15839109290)) (node (lf 14832804037) (lf 1035951067114553440) (lf 14832804037) (lf 14832804037)) (node (lf 1007707) (lf 8559964867118130970636) (lf 1007707) (lf 1007707))) (node (node (lf 7527046286980775231620) (lf 1035944469373550616) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711688377) (lf 1117004865827602490) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 855766400424722454) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 7453232287984164061210) (lf 3326251) (lf 3326251))) (node (node (lf 18143619768329) (lf 10469457948) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907571876035) (lf 8265060189303468556360) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 16845832240) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457393) (lf 8781415882289246978086) (lf 3457393) (lf 3457393))) (node (node (lf 1008894837821505680) (lf 864785690750566444) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927853687049044106) (lf 126457528238156) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 130307430383788) (lf 720650710391455752) (lf 130307430383788) (lf 130307430383788)) (lf 136348770959418))) (node (node (node (lf 4630618117) (lf 94565113888792) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 8412634131997808754742) (lf 16040452267) (lf 16040452267)) (node (lf 999917328870719638) (lf 15435956326) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3187075) (lf 855760899175481356) (lf 3187075) (lf 3187075))) (node (node (lf 1695879) (lf 123152416636952) (lf 1695879) (lf 1695879)) (node (lf 35738356244527) (lf 737338) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269275294) (lf 1130507970409906202) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408193) (lf 8560036935707285307424) (lf 3408193) (lf 3408193))) (node (node (lf 10478164998020239958042) (lf 900805694495195164) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8412670172895966150788) (lf 963880278936961096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 1130512370872401982) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391869) (lf 8560145025396877279270) (lf 3391869) (lf 3391869))) (node (node (lf 6912663591) (lf 7822320301741961707564) (lf 6912663591) (lf 6912663591)) (node (lf 15906480269) (lf 8486511196778003169364) (lf 15906480269) (lf 15906480269)) (node (lf 1657386792527921200) (lf 1044909887320260616) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 116557561413716))) (node (node (node (lf 1122313) (lf 6040272920) (lf 1122313) (lf 1122313)) (node (lf 1499315) (lf 8412724203990356328502) (lf 1499315) (lf 1499315)) (node (lf 8120967253) (lf 1130496974085505032) (lf 8120967253) (lf 8120967253)) (node (lf 3244301) (lf 747680004066017302) (lf 3244301) (lf 3244301))) (node (node (lf 1187977) (lf 7084324429206577840156) (lf 1187977) (lf 1187977)) (node (lf 1441187619047702576) (lf 900825484630753344) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15504023779) (lf 1130514567882424352) (lf 15504023779) (lf 15504023779)) (node (lf 3260747) (lf 8560289137286418513952) (lf 3260747) (lf 3260747))) (node (node (lf 4228112411) (lf 954848890426392604) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 1117002666804592712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835916005) (lf 1130531064717836382) (lf 136904835916005) (lf 136904835916005)) (node (lf 123154631229464) (lf 891817184522125360) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 3288637449) (lf 8486457131592242069548) (lf 3288637449) (lf 3288637449)) (node (lf 14966972615) (lf 136353669906516) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 101164196954120) (lf 1859763) (lf 1859763)) (lf 737287))) (node (node (node (lf 1400971) (lf 963880277192015896) (lf 1400971) (lf 1400971)) (node (lf 101717107957911) (lf 900825483422728250) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 1130496974353940492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 1044917583901753366) (lf 3277083) (lf 3277083))) (node (node (lf 1745053) (lf 8264961085922410414108) (lf 1745053) (lf 1745053)) (node (lf 14161584323) (lf 117660629778496) (lf 14161584323) (lf 14161584323)) (node (lf 129757943210210) (lf 1130507971215212582) (lf 129757943210210) (lf 129757943210210)) (node (lf 3457381) (lf 108856349163556) (lf 3457381) (lf 3457381))) (node (node (lf 1318945) (lf 9150593952646429409308) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 1026932871938129996) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261609002) (lf 828744803935240200) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 94567328989228) (lf 8560181067388035842110) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 783720904639398026) (lf 9150593961442522431532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 1117010363386036310) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 7453340364479616499720) (lf 16577781975) (lf 16577781975)) (lf 9329049706))))) (node (node (node (node (node (lf 548871) (lf 1106032) (lf 548871) (lf 548871)) (node (lf 26941055131685) (lf 125355869110316) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 15033172058) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 7453367386077380771848) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 80999653353768227677749252) (lf 109958276907032) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802102669479) (lf 1008911876090232890) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1130514566540247052) (lf 1810525) (lf 1810525)) (node (lf 3211553) (lf 8560145016600784257046) (lf 3211553) (lf 3211553))) (node (node (lf 84022336846697872777953286) (lf 900805692213379100) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161633475) (lf 1008911877164236864) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 1130534359494672422) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457383) (lf 127555697704996) (lf 3457383) (lf 3457383))) (node (node (lf 53330676293657) (lf 1116978477548781596) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595131529) (lf 8412724216084984234060) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742797) (lf 5903651732698609958920) (lf 7315742797) (lf 7315742797)) (node (lf 100064886997046) (lf 8191246189211708604484) (lf 100064886997046) (lf 100064886997046)))) (node (node (node (lf 1335435) (lf 85769423388696) (lf 1335435) (lf 1335435)) (node (lf 3288719403) (lf 7896071254737473241142) (lf 3288719403) (lf 3288719403)) (node (lf 5839052823) (lf 9150621013826612281444) (lf 5839052823) (lf 5839052823)) (node (lf 2105595) (lf 828747003226963980) (lf 2105595) (lf 2105595))) (node (node (lf 81605370723245044590002182) (lf 1008923970718318616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 94905178124558541550665770) (lf 116555346772026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832738461) (lf 1130514567211335702) (lf 14832738461) (lf 14832738461)) (node (lf 3424567) (lf 855768595756875802) (lf 3424567) (lf 3424567))) (node (node (lf 50031738724379) (lf 864776896402423836) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840344261) (lf 112163608428616) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394310) (lf 138002265882672) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424627) (lf 999890383049981990) (lf 3424627) (lf 3424627))) (node (node (lf 1335331) (lf 94565114003500) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 13691125836) (lf 1679437) (lf 1679437)) (node (lf 13503521126143398363182) (lf 8191075019440519381000) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 105562445135936))) (node (node (node (lf 13221601413) (lf 954863182198259736) (lf 13221601413) (lf 13221601413)) (node (lf 4362477615) (lf 9150539923744552026166) (lf 4362477615) (lf 4362477615)) (node (lf 6510272597) (lf 16643981424) (lf 6510272597) (lf 6510272597)) (node (lf 3293443) (lf 693636808403271702) (lf 3293443) (lf 3293443))) (node (node (lf 1187857) (lf 15301640216) (lf 1187857) (lf 1187857)) (node (lf 11732412989545260630046) (lf 126450951569466) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321437) (lf 1130531060154433562) (lf 15101321437) (lf 15101321437)) (node (lf 3547567) (lf 909815090625511456) (lf 3547567) (lf 3547567))) (node (node (lf 10537361549) (lf 7896125283639350624284) (lf 10537361549) (lf 10537361549)) (node (lf 98531217785703672605851654) (lf 13422510152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274569) (lf 1130531062570352702) (lf 7047274569) (lf 7047274569)) (node (lf 3539325) (lf 8781650069469870669862) (lf 3539325) (lf 3539325))) (node (node (lf 819750800901554310) (lf 9150485875051465343020) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 1026937270790029396) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 7010510420318724866056) (lf 1007715) (lf 1007715)) (lf 1026938371845161046))) (node (node (node (lf 900799099506311300) (lf 475160) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1515699) (lf 8486529194683838267446) (lf 1515699) (lf 1515699)) (node (lf 8120967241) (lf 1130511267736879112) (lf 8120967241) (lf 8120967241)) (node (lf 3244303) (lf 1044917583901655062) (lf 3244303) (lf 3244303))) (node (node (lf 1269907) (lf 8264916049926136627228) (lf 1269907) (lf 1269907)) (node (lf 106115624272032) (lf 8265060184905422045248) (lf 106115624272032) (lf 106115624272032)) (node (lf 1035953273856082082) (lf 16844718116) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178841) (lf 855775192826560548) (lf 3178841) (lf 3178841))) (node (node (lf 10805829787) (lf 8412679153700431380508) (lf 10805829787) (lf 10805829787)) (node (lf 4899528773) (lf 954875277229064268) (lf 4899528773) (lf 4899528773)) (node (lf 136355080093924) (lf 5903588682303826657288) (lf 136355080093924) (lf 136355080093924)) (node (lf 864776894657298439) (lf 891820483057057840) (lf 864776894657298439) (lf 864776894657298439))) (node (node (lf 1333122666856742920) (lf 963864884297777196) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 15101190345) (lf 14362034262) (lf 15101190345) (lf 15101190345)) (node (lf 958549) (lf 999873890375565320) (lf 958549) (lf 958549)) (lf 15033524320)))) (node (node (node (node (lf 548899) (lf 774704900767711256) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 1116987273641803820) (lf 24741897609229) (lf 24741897609229)) (node (lf 963886882651390098) (lf 15435874394) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140754200477928) (lf 8191246156226359771144) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 95118293082253) (lf 963882476215304216) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651925142) (lf 12885426234) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 1130488178931875862) (lf 6241869853) (lf 6241869853)) (node (lf 3309863) (lf 7305631313796454940698) (lf 3309863) (lf 3309863))) (node (node (lf 118209782145171) (lf 85767947239452) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530505183301) (lf 126456722931776) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 1130511270018580522) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457387) (lf 891820483057057828) (lf 3457387) (lf 3457387))) (node (node (lf 87046201075363972919787536) (lf 819749694074175532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979623499) (lf 123158993305676) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194605) (lf 693629112627183624) (lf 7584194605) (lf 7584194605)) (node (lf 1116992772475125814) (lf 8781650087062056714310) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 1597603) (lf 900814488306286616) (lf 1597603) (lf 1597603)) (node (lf 4228243499) (lf 900819987072614454) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 15301689444) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105565) (lf 855760899175383052) (lf 2105565) (lf 2105565))) (node (node (lf 1433745) (lf 1117010363385823256) (lf 1433745) (lf 1433745)) (node (lf 4094124077) (lf 117653784674362) (lf 4094124077) (lf 4094124077)) (node (lf 12913153249393756454942) (lf 1130491477735243802) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473723) (lf 87964151742496) (lf 3473723) (lf 3473723))) (node (node (lf 711654513434574986) (lf 864776897878818844) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377247941) (lf 8412670170690432434248) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 104465953628222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424633) (lf 891813892429758502) (lf 3424633) (lf 3424633))) (node (node (lf 12013854883) (lf 7379562415175108132908) (lf 12013854883) (lf 12013854883)) (node (lf 13758980293) (lf 963886876006727764) (lf 13758980293) (lf 13758980293)) (node (lf 16040706222) (lf 74770012209160) (lf 16040706222) (lf 16040706222)) (lf 1008916277022687304))) (node (node (node (lf 188423) (lf 100063074762776) (lf 188423) (lf 188423)) (node (lf 35737416605713) (lf 8412679167994082541622) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510272585) (lf 138002266234954) (lf 6510272585) (lf 6510272585)) (node (lf 3178761) (lf 8191048005539336503318) (lf 3178761) (lf 3178761))) (node (node (lf 2214731785) (lf 7517061144) (lf 2214731785) (lf 2214731785)) (node (lf 105565935485086) (lf 136347495776314) (lf 105565935485086) (lf 105565935485086)) (node (lf 17248821409) (lf 1130496975696117792) (lf 17248821409) (lf 17248821409)) (node (lf 3162439) (lf 1044936279357980704) (lf 3162439) (lf 3162439))) (node (node (lf 990879889489084556) (lf 918820093004709916) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118210990497987) (lf 1026930673720262728) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500738633) (lf 1130514570432561222) (lf 66527500738633) (lf 66527500738633)) (node (lf 94567328481304) (lf 909820588183650346) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 8486322024707295297670) (lf 8412634126500250615852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695947) (lf 9150621005030519259220) (lf 1695947) (lf 1695947)) (node (lf 2023651) (lf 8191102041038283653128) (lf 2023651) (lf 2023651)) (lf 14362435670))) (node (node (node (lf 1138699) (lf 105559156588568) (lf 1138699) (lf 1138699)) (node (lf 34638307581975) (lf 9150620988537844842550) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449786155080) (lf 1130531058946473992) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3162391) (lf 8191102048734865047574) (lf 3162391) (lf 3162391))) (node (node (lf 12013723795) (lf 774704905331245084) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 9150539929242110165056) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 138001997414436) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473755) (lf 93461709930532) (lf 3473755) (lf 3473755))) (node (node (lf 10671579287) (lf 1008892084881145884) (lf 10671579287) (lf 10671579287)) (node (lf 4899528713) (lf 9150539935839179931724) (lf 4899528713) (lf 4899528713)) (node (lf 136355080077512) (lf 630578717843881992) (lf 136355080077512) (lf 136355080077512)) (node (lf 1116978478823964700) (lf 891820490707484740) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 58827831894059) (lf 9150548925446248644652) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101141137) (lf 1026938370301657174) (lf 15101141137) (lf 15101141137)) (node (lf 8121147447) (lf 882806691161735176) (lf 8121147447) (lf 8121147447)) (lf 1117018061242564708)))) (node (node (node (node (lf 1204357) (lf 900805692213133336) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 136350985551916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308438262509879364) (lf 917594) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140754200363192) (lf 675616912335618060) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 7526974222789667537028) (lf 13690830872) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953526455) (lf 109958679560250) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 1130496975025029142) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 828753601236353050) (lf 3195179) (lf 3195179))) (node (node (lf 963870385950048390) (lf 85769020981276) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926090784102505085681668) (lf 136352327729216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 1130531061228175402) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375473) (lf 7010528451209908797478) (lf 3375473) (lf 3375473))) (node (node (lf 123708011454621) (lf 819749697295401004) (lf 123708011454621) (lf 123708011454621)) (node (lf 99740291179273090748661770) (lf 9150611993433217990732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 7305604282303086018568) (lf 15906676941) (lf 15906676941)) (lf 9328869434))) (node (node (node (lf 2483101701) (lf 1008900880973791256) (lf 2483101701) (lf 2483101701)) (node (lf 7449600047) (lf 9150485880549023481910) (lf 7449600047) (lf 7449600047)) (node (lf 118211661586583) (lf 126451354255462) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018049) (lf 7010528436916257636364) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695883) (lf 737304) (lf 1695883) (lf 1695883)) (node (lf 4094009373) (lf 14362001466) (lf 4094009373) (lf 4094009373)) (node (lf 123160269340878) (lf 1130496975293464602) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277119) (lf 747685502295261216) (lf 3277119) (lf 3277119))) (node (node (lf 1286173) (lf 7822320292945868685340) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 963880277460566088) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755045) (lf 138003608961118) (lf 66527500755045) (lf 66527500755045)) (node (lf 3187075) (lf 1071957877524906022) (lf 3187075) (lf 3187075))) (node (node (lf 1017911383730471075) (lf 9150449846254446313516) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 15906480325) (lf 116555346821204) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792662171752) (lf 891787497707962376) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 112159515033676))) (node (node (node (lf 1237127) (lf 109955995090968) (lf 1237127) (lf 1237127)) (node (lf 7583703057) (lf 117659958689846) (lf 7583703057) (lf 7583703057)) (node (lf 5839069209) (lf 1130491476527284232) (lf 5839069209) (lf 5839069209)) (node (lf 3326217) (lf 7010483406417541988374) (lf 3326217) (lf 3326217))) (node (node (lf 10805715085) (lf 16643981336) (lf 10805715085) (lf 10805715085)) (node (lf 35738356260913) (lf 16643981370) (lf 35738356260913) (lf 35738356260913)) (node (lf 7181475939) (lf 138001058627616) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 7453376406470775062560) (lf 3342663) (lf 3342663))) (node (node (lf 4228128799) (lf 954848888949997596) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 9150620998433449492552) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121098345) (lf 1130525565817438282) (lf 8121098345) (lf 8121098345)) (node (lf 109960491499544) (lf 104465953177648) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 3288653833) (lf 112161729380396) (lf 3288653833) (lf 3288653833)) (node (lf 13893198023) (lf 14227947604) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 7010528434717234380808) (lf 2056403) (lf 2056403)) (lf 9329000538))) (node (node (node (lf 614411) (lf 12885426200) (lf 614411) (lf 614411)) (node (lf 11437512784544503578646) (lf 1116992771199991862) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189211) (lf 1130491476795719692) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326231) (lf 882787994900496406) (lf 3326231) (lf 3326231))) (node (node (lf 1745043) (lf 7379517370382741323804) (lf 1745043) (lf 1745043)) (node (lf 5570617411) (lf 8412679173491640680512) (lf 5570617411) (lf 5570617411)) (node (lf 128108474425541) (lf 1130496976098770982) (lf 128108474425541) (lf 128108474425541)) (node (lf 3514795) (lf 12348424228) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 10469720092) (lf 14966579351) (lf 14966579351)) (node (lf 7047028745) (lf 9150548943038434689100) (lf 7047028745) (lf 7047028745)) (node (lf 61030076801067) (lf 675614713312362504) (lf 61030076801067) (lf 61030076801067)) (node (lf 954857688331354156) (lf 7305793463174249873470) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 90068884532267570048622602) (lf 11543461932) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123159128408208) (lf 117655261233238) (lf 123159128408208) (lf 123159128408208)) (node (lf 16712130791) (lf 1044936277747367944) (lf 16712130791) (lf 16712130791)) (lf 126453166243942)))) (node (node (node (node (lf 1204359) (lf 85767946993688) (lf 1204359) (lf 1204359)) (node (lf 129753983303820) (lf 100062672142390) (lf 129753983303820) (lf 129753983303820)) (node (lf 120960574963908) (lf 15033253984) (lf 120960574963908) (lf 120960574963908)) (node (lf 1007675) (lf 693631310845132812) (lf 1007675) (lf 1007675))) (node (node (lf 385041) (lf 116555749425176) (lf 385041) (lf 385041)) (node (lf 136352328261814) (lf 13690830906) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 1130507970141470742) (lf 15101305037) (lf 15101305037)) (node (lf 3391789) (lf 8191102050933888303130) (lf 3391789) (lf 3391789))) (node (node (lf 2214797335) (lf 7379562406379015110684) (lf 2214797335) (lf 2214797335)) (node (lf 117111747289283) (lf 8486421118188385828936) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 104461456883760) (lf 127008828350631) (lf 127008828350631)) (node (lf 3482023) (lf 101166210220070) (lf 3482023) (lf 3482023))) (node (node (lf 1008911880453079196) (lf 900814488306401324) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 927853687049044106) (lf 112157703094348) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 828750301493461000) (lf 1957999) (lf 1957999)) (lf 1105978))) (node (node (node (lf 9463472261) (lf 94565516541976) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 9150503894947532996662) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568553951382) (lf 136354877866086) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 1044912086343614476) (lf 3195139) (lf 3195139))) (node (node (lf 1433759) (lf 123152819290136) (lf 1433759) (lf 1433759)) (node (lf 35738356244511) (lf 1035951066443415610) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008928926440472734) (lf 1130511268944838682) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440961) (lf 765699900804775968) (lf 3440961) (lf 3440961))) (node (node (lf 10478164998020038606860) (lf 900805694897848348) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412670172896167501956) (lf 9150548940839411433544) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454243913) (lf 1130514569895690302) (lf 62129454243913) (lf 62129454243913)) (node (lf 3416479) (lf 8781505954281794551846) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120685952352403462) (lf 7896107278036934131756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 1008922872280514644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007735) (lf 1071931485487136776) (lf 1007735) (lf 1007735)) (lf 1008922874092453972))) (node (node (node (lf 1677860873) (lf 123151745237016) (lf 1677860873) (lf 1677860873)) (node (lf 1466531) (lf 8486511180285328752694) (lf 1466531) (lf 1466531)) (node (lf 6510256153) (lf 137997836484616) (lf 6510256153) (lf 6510256153)) (node (lf 3260685) (lf 765694402843934742) (lf 3260685) (lf 3260685))) (node (node (lf 1319057) (lf 7379472334386467536924) (lf 1319057) (lf 1319057)) (node (lf 1441187619047702560) (lf 8265042170506912530496) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15369789635) (lf 1130525562998865952) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 8781650066171335786528) (lf 3342667) (lf 3342667))) (node (node (lf 6375596059) (lf 9150539909450900865052) (lf 6375596059) (lf 6375596059)) (node (lf 8486466154191170060422) (lf 13422641224) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 1130534363252768862) (lf 128108608659657) (lf 128108608659657)) (node (lf 125353654517784) (lf 909831583300042800) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 7046832165) (lf 954857686116761644) (lf 7046832165) (lf 7046832165)) (node (lf 16040714439) (lf 1008923970718351446) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 855758700152225800) (lf 1728691) (lf 1728691)) (lf 1106010))) (node (node (node (lf 1663115) (lf 109957203165208) (lf 1663115) (lf 1663115)) (node (lf 105015777091751) (lf 918839882200645690) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 137998104920076) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 855785094336987158) (lf 3375389) (lf 3375389))) (node (node (lf 1745029) (lf 8412535038512355262492) (lf 1745029) (lf 1745029)) (node (lf 15235326147) (lf 105560230543424) (lf 15235326147) (lf 15235326147)) (node (lf 127558718603460) (lf 1130511269750145062) (lf 127558718603460) (lf 127558718603460)) (node (lf 3506533) (lf 111055640854564) (lf 3506533) (lf 3506533))) (node (node (lf 35736342732825) (lf 123155772080156) (lf 35736342732825) (lf 35736342732825)) (node (lf 15638012103) (lf 1035940071327088716) (lf 15638012103) (lf 15638012103)) (node (lf 109412288167125515646877738) (lf 7010438362724686807048) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 94567329038380) (lf 8781541996272953114686) (lf 94567329038380) (lf 94567329038380))) (node (node (lf 95669055742090) (lf 123156845821996) (lf 95669055742090) (lf 95669055742090)) (node (lf 5839167571) (lf 14362214486) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 8191210127429340741640) (lf 16577781943) (lf 16577781943)) (lf 136348770959466))))))
set_option maxRecDepth 524288 in
private def p27935 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb4165507b85ea10bc1a65079a03608ec0158202a0eb10e42604d35878e0f2c630cd271ffa34920d3cffd1aa1001e0039057207a1dec0d38c611a1534761e68fbd1a29320607080e3209232da630c77b000e069c11f80590c4e01d468e8c8105da0b2c167826b051202b40a8817902e2326c8398c60990334743bd8007034e415c11f816b05a609ac1448c811936016483a815b01c6013c066820b046201d469a80df018a0f0405386670c8619cc08683d307a234dc83bc42f1a6534d603f877d0af234d283ad03b197534763bd8007034e3472839c04100c941b61e780c4834f415c81e823f00b218ac13f904f20520b4c0e380b3018205440bc8171003200bc0d3814f074a41b48398cd5197231fc6738d091a52349c09c847d041e2392839c04f20ee41d48398207041631e283ac04f20ea33c283bc62b029e31f46728cb7199e344c68a8215027211f4472506d82ea02cc81e906d192d41be66b80a6a0471ca43394cd78ce61ca43334c6198c2013c11680d119ae32ec811811d01c619a47f78106a0d701cc03a8cb6a0d332dc0ad8c96a0ab01e40a4902ea0a31cdc3374007800e08fc02c85d920d6071a811cc9b1a6e013c1e680a6800f18a411f807920d208743bd8019005600bc8249023015a03040a8817902d6026404a83a5074e04dc003817520a9001e0159049034e0064314823f20d2087402c8075046241bc027800720ea32e46948d2701c60f3423e857907324144095467d8e2219f283ac1dd040e41cc0328c6aa0e708c403a83c70af227cc0fa86970c82199405380d3195e11f466f400799ce32c46658cf319e2038c0698006a04708fc02c82d304fe408c032907199d234740ee8c60a0df18a411f9069043a41b4169827f0512326a836c02b209200bc060817902ea0e9464c8c93191e329c65482070af211f44f95055a0aa325a835c27f04d1408e31380ad01ae408a82ccced18b20dac6775055999e342465b8d151a26034c116807301c6001e1e6847d000d1dee314877b20b201e482a823f043a41a60d68202a0cf0de419c50658a0a0d32831c6dd0d09418613f82caa0ab33d482c90551a0e074c638803f1f9d417e0a4819a828b0514098505d83ae34b282dc7390cf141663bd90578c52088a82ac77b0c52414e06c82228dbb1cdc36746458e721992003c12b0cf219f432086450cca1b7405380070729414633e87110db940963139024a067029c8198684826301ec098504f82d60b94167504b83ae341a824c171203534e607281128ef71dec81e8d191a5a081c67a477b8ef6412469c829720960b4a824c77b20960b3a3bdd0490ef5412e11f90379a0e34b4818c1d119e91dee3bd90370bae1734056817902ea05c40b58d5f195a332407190311ab63ff4825504d8232019c1c0843aa0973554222842f13cd41262eb85cd02f205d40b88d5f195a332423e8d5b1ffa3554222842f13e140f603e903ca08f0ec41d04fe580fe3f92822c03f00c91c2e39f870aa0870a04089503d847607fa81bd03719c240f4664815b195a34e4820c281207f0b94165503da06e33840a8903b80f640e60a18130a06f05440a98155199232b481ac07b01da04d2819c7370cc540c66648ce1206240b4039862b08fa2394095814f0cfa011404c8645074e1b741ca82f307723532818c13702723234817c045012940b61e483c5205735547fe8d5aa05302b4813c0af05a501ae02a806a8e3b0a64308464b8c961c72812c0af20470bb41674fbb80863eea810c0d500d1407631585d72039407e4198455105d4076194841ea03701ec09a42cd8bae17341ae835f07ba10fa165c2cd017e0b2a80cc0c1059d405e19290158946107a809c1af03621782808c5610c1d1aee35d82de827b049c09e46c38d860b7a326c64d0d75403e16f8277201b1aec351c7490d45402e08282768e4f1c9c2e550098de21bdc35846ed8e921bb2803c5e1200b00ac01684e6a00708e40fe43fb8c6a183a1f8c3f101620fea800c4fb0c62107a7ffc017005a0cda1cec30107393ff603f83d706020e927fdc5110bc1185e31a86169fc73f8c30a4ff987ba05dc21c84b89fef02c4060819c9feb016c1ae85fd06b53fce02a80db00cd3fc636a8fef8e2219d27f6c35d0a33144428c85e09fd702dc05e80309fd3189437d87310e813f9e02d83d706b53f961ec83a49fc717e425b4fe180b6183c2fb85f906c53f7e1f080c49fbb03ac2074fdb8b9e176c21f4fd987a63f5e0b684b89fab18dc30b4fd38bee18527e8c0db1f9f01540324fcd9f7a3f020d2c0e50201067e0d280ad033d3f2e2cd86329f93132c221c3d307f10e1e02a838700d10e7603f83d7073910f622185d10879133626784cd0c653f1e26484c70c653f161e98fc387f202b425e4fc198d611f46364fbf887e10f42fe84ba9f7301fc17d8fb889770f4402d837905f20d7225bc4bb018212da7dec16d09960f4c25e4fbb80aa03741c280669f730ebc1e7839c9f6f0f441c0835a9f6b189416e873d0e7e1af27d9c4a70c653ec6246861d071e161c7d7c4810c4a1bb47d6c7490e753eae11e81fe9f53178c30384ef1f4f1cb437cc73f0df13e962cd8fa3893e18ca7d0c61d091a0e3c2424f9f87ce0fbc0624f9d880e10240184f9b8b1e09442de4f998c3e096c15d82ad054d3e5e7c18f7b0a1a3cea7cac1bd03c9) (q (ReplayFast.packedGroup 6 0x191a873c60721cb1894396873f0e791a4e38f86929003200403d903501ce04cc80d814311a2411486e50e38e2219a286ed0db1922048c62950db8242047c62b48019002433486a82b90c4e41e462a80550082019406d82eaa0f334c465c5045815a02e48394d3183ba32c253ad04519f1200e1bf83f4900329d45888801100634c446890db197a0b948149079195e04748398c54a1b7039c8538133203643740a180f9015a3364032811d18c934c686d8d30a1c3095416e4a7594ea0b5416590dd020632f42e685d721c212a44688105087e2fea870c07b1a8605cc35dc0e702691aa635487490d751cbe398872ea1bf19ac05350dd997a40d464f5079a0f2429c64746e38e7e1b8a86dd0a71975433616a90cd15a1435654590cd94ea0aec588464d85ba193435450c7832e0baa860cd3f078e352285cc07b040207fc01580bf203505160b38144a16f14dc7d4503582de40d283bc07b20ed42ae03d8035190641de07381470265415606b9054a04b090c674c3d50b5d18f665b857919850a2614480070c7a33a27e0c0ad01b64092144c63d051233a667d81d119d1326e7e08c548513090c85582cf05a618f41448c9b1a6f0f542d94c9b8c4e0bb42e685d70a463ef42228c9b1a6e41dc4f850ab848618f481e8627018205440b8817502f205ac2d9906b05da41f429182cb04d626e46998d370792091c1298c9b197610bc07190bca1470f54062504f844e08a467b463d8c7a413c13f90d118b641a60ee8ce2a09f18f48229043848627cc169504187920f14860502f815a02cc8174fcd80aa433263cc05702ea410a320c3c10b5d18f631e82430c8227ce06085ae8c8318f41218fcc8c7b00cc31e864102a24292320c04100aa3f4467682812052019231eca11006605443bd903d13e631e43208ced00f618f40618fcda16e0b4a676d0a3191e054c6484641806627cc0a8903519da054c3204ced83ae315263cc151199e054c0aa8cb7206a325a4f9c0330ef640f4820904f016a030c31e90a720d118f62bc81d702a2314c635815b074a3154016901a8147029c322869680671dec82290b300a208b405180d313e642ac7e68077014e198c31e8659217200cc01f804320ae40f484f81d118f233b41d4808aa13f435484f8c7ca17327cc02a8065015a02bc81490b7852e0b3a7e6c9f31f9a411400385cd0baa14c402a877b01ba01940368015003600fc1c490572172282c85b90ad879e0e92855c5d70b9a0f041e683cb1f9a35440bc9021888213027e6c05501ba32061c0806c95ff0f2c1e383c100aa32148458c87070200fc81049f3a1ae4112321cd131ffa3442051d0450ef64344051864183ae315a051d0d1216608b40b5904f05ca02bc05a80c304760b2c0cd826b026e028c3219057012605141d0864113e6034462e8c551f9a15e41298afe93e741ac8554641a0d6330c6538c6b01c6034432040a38142028c1e383cd079642fc863863d0cb21a347de8d568d1b0e8464283a7006a0222321c2e5059609ac827823b018602d4028822d13e60e341d290b5005a412483580a70cce190c34681d718ba42fc0d5850d037d27ce4f981d718d527ce09b82e5059609ac827823b018605ac8598051045a01dc86d8145190215e44f990ab83ae314c62a80e30c8127ce0688c551f9a092c4f9464180a2029c85e866503ae10843208c55098219e47e0812a9903325c64090ab2159436e03b813702d6014411690d9014e1994320869721b6325c64081432159436e03b822d035615e40eb81f50416314286cc0d1019a314285bd0b719e1435e0e881d718b1435610a820b19c9434e06d9072a1a30154867c041219b037403250cb8d12194e3948652a193015c69c50c780a208b433180a7078e0f2c0eb90bf98d63ff46345045a08a42ce02b907982ea0a0469c5045800e41e48228c95216605540b190bf199941e6037807300ea32cc67b817120f1411606380d118b6015482250b3800e3254859804f0ef6430c11680a70cc6199c31e86430d0a19cc8638cf7219233340b5904f05ca030c165826b217a108426084251a09432608f90b3009e041c084826b08420b2c16a818f098612dc682842f095634046098ffd0af2340a863c07d047607fc10190570032008467181dd18b6431606a8064a1870f1c1e590c19a063ff468050bf9f7a341285ec04f014e335c086504581a2033462d904518f542ce07080e3216542ee3a486a8a17314242868d52a16f0814103903d1a2542d606880cd208e3142859d049196542c606082d2990b01fc7fe83a10762321261bc507186d42be06980d118ad42b603b9069196e029c33286670c82190c33c86730256043423e842109823452855d03d018e034c06880cd199e317463e816b05ca015401f806700f20264854c3e90345429e0b890a581ce406a851c15502b632ba850c42517c1427e1038c789fe701047f9509d8bb217340b5904f05220b4a84dcd030a1a353a84cc7390cb5425e8238c7a9f5b172c3128fad0e454256642907519113f367e68c56a1271ce434b5091832e0bb283ac3dd20e9423e03c803f012942360208066a08f0f3c823508b878e0f2c6a746498dae029c324866ca113190c33380a6a10f029c1a38667210b1ca4369508380a2014c68050819a4a41fe28682f50699411e03c9046a0fb189c2ec85cd0522) (ReplayFast.packedGroup 6 0x422e8458d550786356a899c13905b624ca898c663014d44be8238d3ea25b0b6c152899ca257445c1158d0ca24f34ac28a8d24a2470f141e48d3f1ffa34f2890d121046a08dc67e51219a0e08cc6a4505da0ba341a88dd047191944666778d04834f069c6ab511585b62c0a883cd1308fa303a87ec07319fe31ec01c8139011142e6286912aa15715e455c507b819e034466a506f88fa15e46095059878e0f2c88d4d6183ae34826aec5791a191c960b6817919b11a3e39f87250b951986330868e99df075c6944cab998a05b46574ca394b60aec55e46cf9ffa111455b42c1854a0b02346c0c1017e16ba33dc0e300e604a433d86790e521ce433986870212062c210865b898612da291c2bb10cd0626890910a81c3054406080bf016605c40b981672242328c0708cfd1a0a33346558cf72172080c102802b005e04cc1d281371a0601dc0c482db19f1062608e8cef220e062434587110cbe41dc0438c7a81c3030405f91011aba148c36780e08a4701d4038807718fa041e8238d1281c344040b3817102a201340708d0d199e033c2918107014d148e88080c1017e08dc2d78d18820f328c0b39101199e033c0b88d0d0d1a198c33387370e521a14339911505b63422070cca302ce05c40a880b3009a3584070811d19b24164117803501ce029c0998663026e1cdc32c8087041e332a070cd610d1a328c0b88151009a038400190ab020e08bc83740e19ac235743468ca302e2054406080bf017202cc026865b026600ac01680e1074a041c33a87110cd21b54053822f0462072469f8d490a0a148c83d8d3c9ac303246b0465b82ce01748918171222e04dc6ae868d024a40e40a8804d014e19a487e87110cb61adc10581ed058e348288bc22f044e348287ec68d1946059c334871120b2446445b5059a0ee31da6b0c1252072059c06080bf019e31dc8238d6119b9196e0648d5d0d1a328c0b88151018202e4026808721fa197432d83650e521ce433986650216029c210842f045e08c469e8d490a460d826aed1010d1a328c0b3817302e205440268d4319be34540678075045e357405386630cce1cdc39486850ce6445416d8d289abb05cc06080bf1aba355c7fe8d51079616bc6af4d5d818202fc1e183c71aa2357c6a9c5230b651a36346817304d644846828cf3220234540929039018202fc05c80b303c2071c6ae802f224a0e946af85791aad1a36890868d221532ae890904102e233f488381252072054406080bf009a01d411780a70cce1ca43698cab1a0615e42d78d0699df00d483b8c7a995744848208ca3018202cc0268ffd074a340417782fb085e0d141b58cfe8d1b030405f868d0d9f0f342d7902c8d1b44040b88cab0d9e1b4c39b87290cb2199c6778d531a1a1a341188d4903c244946a34d5399de32ac36987290cce44040b38151009a416466780cf03c2354c68b8077224a029c832c2371a3141666778cab0da61ca433381252072059c0a880c1017e013403a822f014e033c6a98d618af216bc6704cef99561b4c394866702ce05c40a8804d220a33ac6658075045e033c0534cab994632ac6b080c10166013402e8cf11ffa0e9467782ef05f610bc82c83449ac332ac6a94d59818202fc05c80b31a7e3ff41d28d3d005e0bbc2179065039d354e880826b1946059c0b98171206a054406080bf017202cc02685cd0bae071c0e6802b005e04cc1d2813719ba34fc68980cf023a01d411780a70cc6078439b8d590d0a146c0c48d4f088a0aec672c42f156d32ae880826b1946049481c80bf01720134655857919ca07840e68d170a0a146c83d8d10995709ac65180bf017201340e6850520f632ac6aa8cf50a3607846b04cab8a46449467781e11aa5328e89081252072059c0b98171206a05440268c951922327c6549101019e445c64b8075045e029c33387290da6449c1358ca1194e15e465691251956078c64c4ca1818202fc05c80b3009a3ff41d28ca3005e0bbc17d81cf19421414895c36b068d44a628281c8a24f40d40b98ca9222e05c464f9121192a440464b822f02ce32440678151009a01d405386690e221adc64c82db0589449606080bf0a2e16ca891c0cf215e3352890c1d7223f074c673511d879a40b288dccdd1ffa336a88cc68b0cea0544059804d023a041c08580e1095604cc09b818aa22b0544059804d023a041c0c480e12229445e1e283c9194e3ff46515115826e04ca346c17102ce336406781731a86054406080b3009a41dc0738c83026601c409b80a7078a0f243468d3ea07734841378c988c8b4334545463f82ce40ea008c011014e191431f511380ae05a469c469b8cd607cc37a869aa21b44346645111874a33c2887c0c307f144361528d188daf1ae436b510ba0d233e2884c665014d441e06780c9199a051463d5105a2023392881cd09054a3482880c07d21d543fe2ec8268a1fb0134064808700c643ee329865ca1f3122420184ab090543de2558c1aa1eb01d40f950f3a1c6029a83cc2b304920b8a81cc80100f641e40b390388d571cfc35550799002234481a907919aa047464c507983ba332c08e8c929003200465c9079195e434462a81d7197632cc1428c8f023a234283cd07918aa43c602a90d2a1df32cc0e98cb08cc31bd433050ed8e5e1afa875c1ad0472080a874c36b197d191e34d80110dea))) (q (q (ReplayFast.packedGroup 6 0x11f469380b521d640b20d4d13b08fa027c8a181a9228a344c15287a10f3e40ac06241a9a27611f46ad91431a2608c488e815f00e601340d480a701a2349a0d4d13b08fa450c689809f0352451669f9141000e340a0d4c6690e221adc1e88d4f017a356c118815f0b9a175c15282c7035209ac21d8118a28711f403e90eb20a545060e98cf0a27f0f6c2d7513ba27633a41209118a27b075c682513b99d2090411280c3016a11f40af807320f63ff41d09047075e0e94177912f0b52141484491379a0244d60eb8d24a11301341e49089225144be06880c918fd44a602686d3068e0dac67f81d71a45449668490a183ae33da83dc24120a7349c816c1d71a0533ce03e8203004233ca815cd271a260ae4313862901be036466e82eb190e087c6a6c20b225933ce314807d03fe414c0624cab868a108408a4c75840e0a225f0c2430b5d218603e823d040600bc1ed83a48c8f08942d7427187aa038611e85ae813f02fc06080e104e2032404f8c75208e16bc655409f84e2032406080bf0c8e05ac0b6809f190a21842d78be119e6350c6ab8d5f054a42aa679c861157a2f8405f80c104e2027c2d7886101923214323816d02d605a42e685d7054a327c6a48d3f0af210fc8504be183122184323816d02d2440464b8d1517c210945f34be18c8e05b40b485cd0bae10fa430c2710192030404f8c850c8e05b40b58169031244042e685d7207240bc83d82a510c2355c21f8425156d218604f864702da02fc060818904e203242d7902b220240bc0b59039054a05a483d85790242218204fc64702da05ac0b4827101920624880868d013e339488285d70b9a0d042228d43193e3524641842f208e40b45f04ce58bae17341a084451a99027e2eb864702da17340b48341088a05ac13880c903124404083907b22460a94672809f035133966728cc3a08e32220d4ccc31aad027e0c4910104e20324323816d020e05ac89182a502d241ec071868d013e038483582f508fa357c2bc81a919e5448e6a18c8308fa44ba83dd0e9208e31ca083cd1518fa11f40834647a0f609c20d4c04d006e06a432381f8a0cb336c832908aa2230e4c1cd5105854a2af2336c66d014d10ae152842aa1d332a423e8ca6a057357c23e902aa0df190c1e38d189ab319ec6ac50658272321281ccd3d1a863ff423e8d3ea05f190c23e8d14a05b15e469f4d599a1a08c46a44d4d992e34542178be69a632af41528c971a2a10bc2594d2b874e0e8268ec04d023a0422661c5d7095217341a08445157a2adc23e842f194d32ae0c4910101c21c9681c863d8c7a33221cdc57907351b3e23e89768cf708bc83243cd8cce1ca436982ef005e01341b59129068d09c60c480e102a2030405f804d04e232e41e68d2102d605d40bc800719aa326469485b3224a354c08e80e30a0a34ac6928371079210bc0848ff106950f3613880c1017e0f3469a85af1a59168e09c8906879b062488082711a12038465c82a5018202fc1e68d251ffa349c6a98d2d085715e45684393845e0a94006800f025a0e4c0fc43cd81c20624880906b04e234241178151009a029c33487110d6e03841388cb90312440468482a502a2030405f80b90166013431483cd19aa10ac69481771932047433d8137027231fc10e902e88574404684822f054a2af4163847d04d6349c1d2802f038d0f361a085cd0bae05a40b68c99088a33946944271818202fc2d785a301c20624880906b009a001c89587250b4610ac1e6827088630a9454743cd878e0f32138c0e10312440483580072256054402680a70cd21c4435b8271058610c40ee9104886303841528d308857077467a427183124404003912b0b4603848358151018202cc0268d5904e23324670910d02d205b46568d5f01c640b405386650cce1ce439486790da604b423e8d5b1ffa0e946aa82ef05f610bc1a2836b1a9909c602680e10312168c00391012256356416b906b02a203040599111085615cc2bc8577079a029c33387290da609c46578cab198605a47fe83a5191e330417782fb085e43a41a243cda0b20f348374271854a2af42d180e1031244048358151009a173430c85d7014e199433386690e721ca438886790da61adc163826b086234740b4816d04e2038c094848f04da11ec20186cf1aad3476880862919960874650c207135909c60c48ca1194d09b6138826d1f5910c606080b30baa18a42f28c4f158a0e841d283210a0110ae83581510b9a18642eb8ccf196e312c68e816902da029c64b8d150cca199c33480e30e721ca438886790ce61bcc2158d130c863ff42178445021a0aec55b442b81c611f42ba8571025a04ac25784b305461254218842b1f5944468358151100243341359111199e34740b4816d192e345407190bd085e304c23e8642a2230a94568506f879605b40d34d59a20241ac392c72519b232f46a48d0d1a8605a464f80e320de054489180a70cce1ca43698d3f1ab23ff41358d3d085e42f22d1d13704aa062406080bf0b5e001c313817d05d644dc12691012256038431491350b46332468c821d2259168e0c480c1017e02e405981dd0b46071c88290d5005e15e488845a381c20624880906b02a201342d180a70cd21c4435b826b0589168e2d18b10a273092458a51378312030405f85af000e189c0be82eb162a0b6c89ac1dd19d5) (ReplayFast.packedGroup 6 0x422c83d8ce8825312c4117815d006e01cc04f804d014e199c394867302520bdc2158d4f20ea0f7469d8ca685ef04a4258822f00e6057402680a70cce1ca4339803705ee330c1e685729987027c17b84c1084201341c98c4f81c634aa2b9c037013e0bdc2608421096208bc039815d009a029c33387290ce6352408383930b52075c0ed91268727355483a8cac820f0574039810685ef0f741f08d54825312c4117807302ba013405386670e521b4c3328739054a00dc254809f0c320e4c2158c4f0b4e1304210836f068a1a5c33c8073001a003c17b812903f207cc24782b70ae63eba2d3c3d3006d0e4e2d383931ab621861208ce88b4f414c1c9c4b1045e01cc0ae804d014e199c39486d30cca1ce434b8679006e0e4c66144b182ba00dc03984b100fe3ff42d3867b21d6218489b83cb20b919ee03f83d9074a0bec04f84bd07420e3415c81250c56189c3218d0f06d6411c7de83e918fa053c66782eb0272342416d891e8b4f027c1ec84c1084201fc1d282fb05de3ff415c804d0b4e43ac4309121014e199c39486d320ba44dc0268345069a0dac2868cfe8b4f0f6403f83a505de0e340268643158e1b4c3948667014e089489f867a896300dc1a384b10b4e0f2c1e3906f00fa43ac8a090c28b4f12c411b815d006e01cc04f804d014e199c39486d30ce6169c8808d131ac2344483a83dd1a76325a6b0c2f519870f4c563c09f009a1304210836f0689169e25880370b4e2b1c01b815d046e01cc02680a70cce1ca43398cc31a93027c0268d0120ea0f7464a8d3b8982038c2108d2b82420422661c237009a029c33387290ce60ae404f8cc301861304210913520ea075c677c04d20763264090810a9987027c89a83dd19e52b1e11b815d20a601cc88582f5009a029c33387290da6027c56345a7846e01cc0ae804d014e199c39486d3013e344c67b8cc31a2241d41ee85a7192d330e04f804d05ea2b1e286834d084219ae1e984c0896300dc1a384b08b4f1304071826f0aef108485e44b19a3201f4875905c868f0f841a383cd848216ba1a3c09f07c20b5c89242c387860b0a119c22b046633e216bc23d19e50b0e1388d12820f038c13790bc806f44ec01b810705ae08c46a18cef058508c61a3807302ba08c21a3c0c9198508c66af82311ffa35441e5807f009a029c33187370cb234a482383cf058e322216bc037020e345403f90eb223106a62868ac6820f44ec01b8d57020e350c0d482c3800e34120d4c03719dd041e89d80371abe041c880842b1a29041e88c8037a27606a401b810705860b5c064800722450b5e01b913b0352041c16180c7046201fc88e815f00e6013405386630e6e19640038d21079a448a163c20b05ad0b0e0af8073054a12c403f8d2b01860e9417d82ef005e08bc0f58ffd223a013431480a70aee199c334866b0e521c4437a86d30d6e1c4c16382c3208e087c4d68d3b0b4e0d1c1288d249a7709ac02c850503950d1e02685a7068e09441b58d229a57450c117805903d63ff403f911d013e013431480a70cd21c4435b82c3208e3ee41e7821f0742031456a89ad07d609446918a9906d634922bbd11d045e013405386630e6e1964696807f22360f3610583cf05af34ac23b4107835212c489d81a9006e0b5c08380c700fe030c1d282fb05de08947fe911d02be01cc02680a70cce1ca436983cd226e4224286847a879b44ec063804d207233f485c8d3a820f030c11285cd1ffa1754298911d02be01cc02682a5020e029c0648c8522362b2c2869096820f08942e685d50a62057c1e686690e221adc2e685d50a62041c68342d7835212c401b913b05ae031c11881a91ffa01fc88e815f00e6027c02680a70cc6199c39b87290cb244dc8238fb9079e0e841d283a700460bbc062912901be143487e8ccc88f729d467d42d7a27617340d48ffd0baa14c401b815f00e60a941e682d70192446a16bcd07045e17347fe85d50a62447402680a70cd21c4435b8107959606f41634037a27600dc0839101000e3432083c037224a041c11d8d6119f9041e89281a900fe11ea063c77b1a9100de0d4807f227644740af8073009a00dc061822507420e941d382fb018e44046878d090072034408380a70102198c39b8659213e022a063c1a900fe00dc06183a5005e0894063820105ae12c6823912e85af081489d85cd03523ff42ea8531223a057c82e904705ae0f365688acb0b422b5216bc073009a029c33187370cb201fc1d083a7024e023463d81d718fd031e89d8d1905ae03240834037835201fc89d911d02be01cc02680c7006e0164880902f0cf6029c7dc83cf1a1e0f341d240c780fe027c06380c9020e080c010906c806f44ec15c9121035201fc88e815f00e6013405386630e6e196401b82d708f7080c01790ac88ef00d404542d7a2764474039815f0572448402680a70cc61cdc32c85cd03523ff42ea853100fe40bc67b850d1596049c08383cf006a34ac044403780fe01cc68c81ff0406081401783a319ea0e9c1d88037011632320d4c47d03520b5c69f823f20a50b5e23e902b1a2606a411280af017644ec6ad8c4f08ee11ec88e815f00e6027c0268619054a2b442b985771a4e034405386690e221adc37982c7058609ac16a82db05ae337413690e90232068c21084c30961450e02f8866a05b108408c502b8352)) (q (ReplayFast.packedGroup 6 0xdc04f85d90b9a189c15282a31f7a0bac1188a85052a0b6c83a8cda85470a8c89e8c9e8547003c64f81d7208107de64f81a7001e0f0401b8125013e18ac1e183c903ee350c69f84bd158e3ef403f904707420fa40a78c8306de04e449c41f7801e0f241e18037054a0a8c0fb82f6854707ac3148d57208e087c644820b134108c66518b02834f003c01b86270462447413882a307960f1c0d38fbd09620bac82c8ffd222a34fa151cd1900fa43ac82542719a6a34b2118c00f013e08c468682710c860f141a38d1484e30f24161867b1a2908c61e082d6801f2b340078231000e11ea118d025001f2b3401b8073009a19bc13891012256029c33287390cf21a5c36d8c4f04620a8c88280c71a7a3ff469f85a70af20e6c1cc800d001e0e9c09581f5026e08141058c8301b2026a151c231189e19bc039804d159a09c4880912b014e199439c86db0cc61cdc32c80370546031c33a8d3f00fe411c1e782c719050a8e3238231989e19bc039804d159a09c4880912b014e19a438886f30cce1ca433980371a323434685823114ea344415184291a2e16d460b442980b20dfc28d8360854700dc21086cf09661a62118c2a304e244046868c4f0cde01cc0268acd2256029c33487110de6199439c86db00b200dc04f86270852328c58182eb1f7a34c4118902d096510a6880807304d60a146728c970982038c2bb42a384e244046258d0d189e34643378073009a2b3489580a70cd21c4437986650e721b6c01b861907a60f3c1188d1309660bd41ca842d08522af460984af0b0e0a8c1508575143d313e4308271959a330c630866f00e601341389121014e19a438886f30cce1ca43398037013e313c6838d0119ee35241e88c851a09330e66182a519af075c67e4cc3806e2af2630cacd20d209c42e685d5068214c401b812920b9313e0eb8acc84e309c4337c15d02a62b1c337427184e2445c566803700e6013405386650e7219e434b81d719fa0a94096800b03e6081c6714271959a09c48504acd959a313c003911f19f1313e8128acd806e01cc0268d2102ba327c6968237014e199433386690e721ca438886790d2e1b6c33986f3189e34946308acd220244446844acd87a23484696815d006e027c67c8cc31a522b346848c85895e33cc26180af18260f442ea85cd182e0fe42d0837f0a52303a627cc9f006e32148808c4e993f0f5401b809f193d11ee0eb847a9987027c2608439084233ba64fc2d7189d32161a085cd0baa14c467c81291a59313e8818abc959b44146904a979f7a19ba53aca75220a0f4469e4a7587a2344250fc4931f591b3e210804d1a2210e46278c968d33354468a8d5f1ffa0a948558d56846300dc0398d5f1a2a08c46ab867585ea0e6a337c15d02be350a323c0372209169e03e8d5d0fad15ce1378a5a89630f0404f84bd006e0494315908b00fe0e848238fb91f7a0fa40a78d4b20ca0dd449c434b82721b3a0fcc07f074104a62868c0e806f00dc50f8037013e189c0fc8129047e0b3c169827f1f7a0bb2094c1f922020d2c2d381291a7a34847fe85732256430432341f9869600dc04f85a70982108409281f90b3e19bc54b8fbd0cea41d4676907d14ea12c40eb8d34896301cc02680a70cce1ca433981d7096232640718d1c8ceb17342eb8441216634ca337c1f90b3e0d2c0948d3d159a3ff486041f98b4e04a406381f917c2031a0fcc0370252169c04f84c1097a0d2c261842100e6017467e8d3d1a422b1c7fe907505ae3ef482790dd02a634fc64f8d0d0c8e0e4407181ab1a3a19bc33a87370e221a1434c818b024e07e2566d1210c8f0d2c01b809f0b4e1304210812900e6013469e9075193e038c0ad8121014e335c084434b806e027c2d384c1084204a4039804d0696191c063800707963484563822d06de054c0918005814e198c33387370e52193c3698063000a0d12323c129048216cc28b90251a42078c6a3434b8b4e04a401b8073009a191c06383cb06962a5c36987290cce029c0a984b11f7a075c666464786de169c3238acd078600dc04f84bd0252049431586290b5e02d4121823d1a4234fc68690471f7a0e84641821f029e33641f481390416237a566c36f006e027c2d384c1084201cc0268acd014e199c39486d3068a0bbc17a83a520a52b36094803702a616bc1218ac79f7a33621a5c3cb0682027c2608421009a2b1c17782f5074a426c1b7834a874b01fc1d24ac787962b1a54bc22d046a33e2094c0370252287e06780d10961267e2bc8a1e89633ef466a412989620a94094899f006e0f647fe81eb024a18ac3148d25190a02041058fbd043e336c0a7813911b5267e01b812903ee12c22d1c241227d07de03f83d9074a0bec04f84bd07420a940f582b90c4e18a48238fbd07d2087c17581f706de2a5c4cf825114f907de3158125029e348c63f8cd506d6168a094c15d006e027c02681290782130425e842109860bdc0fb8d4f20ea329c0718121021219bc39b86851f7a33740c782db1a4d15ce1208d5283ef00dc258812905ee027c1e084bd09860a94117815d00e601741e383910ae60f348458cc320ea19bc33a8fbd0e6e1c4467090dd159a1a1434c818f03ee094469645738572027c2ec85cd0c4e15cc83a8295219a2a2c7de82ea8ae70ae43138d251f7a336c175842b85b62a2a17bc3410786) (ReplayFast.packedGroup 6 0x41e66e815d00e644740538b03151e198c09387370d0a13140c640a38c4e0bac03380a305ae0d2c2b98107001e12c462b410780fa08cc0ae8073001e0b6c06981071a0e316c86183d3097a18f434587110cd2029c027908320ea3252083c0d305b601f40ae807300a20e4c1e380a70cc61cdc342810707a618f425e410782ba01cc0698051078e029c33387290da6003c1e984c10842041c629907520fe31a21c9c05101a60b6c03e815d00e6003c63883d3097a1304210863d0d121a2c39487110ce619a405383c30726038c1cd463d8986035401f8055031a04dc33780968ae712a4119815d00e618ac0a781f3018612f426084c3084215cc6668ce120b231dc02880cd014e041c3338c910e5241d4369907f19b515ce0ae807305b6034c2b98c7b02721d9c320457382ba01cc0288641027232341e38107014e31cc33390950e520bd428686d306990d2e31382eb069612c40078c57193644521a5c1f3017602bc315814f20e6003c62b834b18d90b5e31382eb046633e466a82711a5a01440c28d290c7a01440ae807318fe032c05386670e521b4c0f980c3098210840838c9920ea42020f9c07d0c52088c0ff418584660574039847d160622dc0c38185095e029c87186f28147189c1758067048a0b5c2d182f700aa028c03c80d50731028e033862705d60b5c3158629043e053c2b981f30b46189c175823307a612f426180a28ae7333c8998c7c885704e449942f7801e31c462e8c570af20a9421542d78742440c568406780ce08f44f9862900fa08f40ff82030446008400c82d7218a003c86b8c5a85af003c62f80d52145019e3468066849f093c23d8642849f18a410f85d90b9a0a546848cf71a2a325c23e826f213e26520f9cccd1a9a31ea033c00f00ce31ac68982a5026a15dc6898d270c52087c643820b135904d668982a51a4e189c1758cdd05b62a3a033c1f31f7a0b5c321847b0aee04d2005c03f0c860a947de823302ba01cc314847d1a0a014400587390cca1ad42b980a705ee019c127821d1359019e02a82a501be2a2c1c78a7f2152019a17bc05501be3ef4119815d0b9a175c16a82c104d6413417b45739f7a0f0c6a883811fe5002e03986790d2e15cc00541359f7a003c09a8c6c88f70a94119815d00e618a410f847b041603344d08773134e11f41c88d05014e06ac34d4643854a3ef43148d2908fa087467389a1041e415463f42d7801e43c462e41f387aa08cc0ae8073001e189c17581f318b633dc67c8ccd00aa037415282db01a61e545458a85071e0e4423e8a7f014e341433184bd0e6e130c1f48685031a04e416b8c7a83e7189c17583d50466168c25e84c10986108405181f3054a190c25886468cdf0fa40344647801e315c85782db15162a141c7839114fe041c1dc83e918a6319c53e907506ce31a2321c5a30466189c17583d5097a130c051863d801e12c462f41f3801e12c462e40a380a20574039862b0c52087c0a78643054a06ac323863d0cde31dc10580cd134e07cc1c880a28cdf427c8964647801e434462f464382ba01cc6848c7d199e04e406682db0c83063449689270d160e4487945a78cd2029a2d1c62705d60a8c258862b0c52087c0a785a3054a169c31e847d19be3534644463d950a268416d820b18ed169e66a8c7f1a5204e423e890e8b47342463e8ccf1a2a04e416d847d124d0a8e0078c5d18be315c64d82a5054515de01f8fd08ae7081482a44b1807e0154862447b8c52087c63f8c8908fa427c4d0442d801e316c6298c9b0ae50d2e1a58c508853003c64d910518b90f06152899e81a3034468a439987a60312094c5cd0baa14c40078c5b18e231a464d812886d70064032434780b6320217bc47d21d209bc68242d7807e01a2163c2a50f4107de02b9072835318f44004189801e17542e68c5b18ca31ac63882a50af22ae464d90750a6206a4634413588fa003c8828c64813f344c68c83c719ee014433386690e521c4436986f3026a027c68a41359a2634641e38cb708fa12bc2598453116d04b668a83d101a317542e68d110a6207dc883409fa0ea1304688842105ea07dc1a6405f807e4312005c1f3001606ac0968d0308fa3412007c05f214e017c0c4809f047e0b4c13f800f1975017e007805f068e32f202fc00f013e0b1c7fe818900b2440417b85a301a2055c02f83d9097a0e6481a84cb195d03467fe807f001e027c06881351981034603f809f05ae04d4007809f009a32e4647906b199203441e580a70cce1ca436983cf074a0bbc17d8cbf06d60d14210842f0982331216bc00f013e013481a8cb920d6332406883cb014e199c39486d3079e0e9401682ef05f632fc1b58caa826b04d401690ac858f0b1c0c49101068e0b5a161c2c319590e866938d090af234b21cdc26f02190b1e04f90a5058d0e66007809f0b9a175c810805e868f01ec04f86ba858f0f540078cb9058e09042d9851703c6331a17bd1172256342216bc00f0e490b1e00790ee858715e464b41f79a32143467b41a78dba193a02fc16102ca32a481a8cc4806f1c8436386c505c5003e01b800f00be22da007c00f034e07dc3bd800704e2075c86141f7834e003c1e08be0834f00dc0d3910503ed0a8e16d8a8483ef003c0fb911d2182031c6a18ffd079612c20fbc00f03ee090432041f7993e335c0fb8c9f034e)))) (q (q (q (ReplayFast.packedGroup 6 0xfd2145c28b0ba60a4a345c05b1fd90b3602d82cc88ef055468e407180e211da2bfc00f1935018e02680628afb186c2bf457b8c3615f2278c61b0af5120630e8480872f1794278408b80e2022a0fac07503e904ae039812a8693014c1a4408780e2021a1a6c077072d0d160298344837f014c1a6410d80a206fa027c04f0219042602781088217013c085439580ee0e52044c07101110236038808c882f179c20b46078bc6181a153c61f054d121630e84848907187424142ab8c3e0aaa154c61f055113ce2f284f289db179427644ef8bca13ba342c7310e4d1a0e39887048d031cc4353467b8e621bea218c73f086119e639f869e8ceb1cdc89846738e6e1b62337c6c70d8919a636386b28ccf1b1c35046658d8e1a52331c6c70d05191e37b86f08c8b1bdc37246438dee1a02320c71f0e1d18f638f87068c4b1c7c37e43e18e920f8230cc7490e11172e3a487028b471ae438a45778d721baa2bac6b90d9915ce37a87128ae31c4437944b38e221ba2257c7110d1511fe39c86ca88f71d1c31244798e8a1892218c73d0c4910b639d862488571d0c31244298e8218921f0c7230b950f0630e90f8874717dc80843a18bf2184a1cfc07d20050e6e02d8fb68727037c7e4409d80f2027204cc0790131071e02c81c6872301fc1cf436b80fe0e8a0e7c059039d072e02c81ca839301640e441cd80b20732101c07d040507f603e81fc83ff01f40ff420180fa08021aec05b06b9044e02b81128233015c08c411b80ae046a036c05500d9025e03c8096812b01e404a409b80f2026a08bc057022d045602b811480d30154034412f80f604ba099c07b02650d7e02d835e86c3016c1b0435b80b60d6a1b1c00f217d0d2e1808fe685ef003c63842db801e31b216cc00f18d50b5e0078c68858b003c63342c3801e317a160c00f18b90a8e0078c5a8543003c62c4271801e315a136c00f18a5093e0078c508467003c62a4231801e31920f9c00f18dd06a612190a28323048c0c5418d877a13320c4c6391f45061602b8169022504d62cd821c825b17e4307412989963f62083c05b06c5036e0b684c081a3037c1fa40c78d721b7a053c071019a085401d80868017002c31f800b001e034406391010c4e0bac00580a7001e317c62b82db001e317462f862920ee314410f820b137103460538c64818f002c05180a781ce411480d40a3801e316c86b8c5e813f0154839400b8016440404f81a91972090465885ab03be145c663409f8146002c04f800f18ca036c05340a3813e028c06d800b014f016483940a3813e002c8808fbd0851027e005910100b2003c04f8c651a7e343443080c70af2037484680c71a42003c63285d50b9a0e241c08d470a4e34f42da8c36813f189c175800b2202027c6938cdd1a260b6c218409f8016189c175809f00b2433a04fd101001e317c15182f700cf09041f085ae80bf0d54220400b801632cc02f8cb880cb01f47d5405f83a232c2005c00b1a4233f40e88cea8017028c7de80a3001e002c635806501a1002e02f80a300ce003c81b81070016027c636806581b6015403e818500c9027e1e3823302ba17642e6847d04621f7c14a816921a601cc04f80d720bd027e3ee81f321b202bc05381a30cd2130c38886f3095d002e03380a3020e017c81b85d90b9a10a404f8d15054a15e423d813515724334094800a813f028c02f85d90b9a11f4882823119ee027c094c1690529041e096810680bf017c6818d2703a233c2068ccf11a4e18a4689821d054a328202fc62705d20b540518067001e03440c4812918b6341402a847d0fba017c0c6412983120b54028818d0aee04a414b842d02d2016c69c418d878e04b403e823302ba01cc31481f3017602bc05f818d04460dac100418d801e326c63690d9014e19a438886b70de60b14259826b084204642164189858604b603e800f18be036c0968185803200fc82b8200825b003c7e78c5e81a3028c007810701a2027c62d8cf708f6002c88240d1814617642e68629015a05a40c88295049e10b410e908e813f019c0518107030a0f1c2ec85cd013e034414a85770859034605183c7013e035c03c8067048a015c062812d03120a942bc800b1571027e02880a3020e019c119815d00e6093c23d8c7d01a203341e8809f014d06163148d19221a357c23e821d19ea081c4d041078c863422051c067046617642e6862705d6028c0c28d031a4e337402882db01a6041c6ab8177052a0b046534185814602fc059862705d6019c0c284a902ee06340ff81f304da333466a81d1199509b62ec85cd052a08c423c847f0c3209c416d90d5058615d42b882d718923254515826d05422a3a16bc1d1145609bc64942c3a062341a138c5d90b9a0a54118847f19f2313481d8a2b05b243347d88a230462049c4818093148106362ec85cd052a189c1758233031a09c46668ccf19c2324413783c084e308c40ae807305b6034c86a83910586013c05386690e221adc138857919ee0b061378a2a84e305746838d1904de0b020c6c3a1220619120c2c62705d6019c2d1834b19f233541388d2900a2061209aca85151611f42bc8d5e8147189c175806704660574039800f014631ac6818d271ab6337402882db01a604d403e81071aae063404083d3097a18f434587110cd22bfc053418d99ba18ac643814f0855) (ReplayFast.packedGroup 6 0x1e2e62d80b5027e02dc2d680b5004e071c6378f750b421e2a637c1bd1e691fe62a087f898b7202462d85410ff5316e62d85f71012155c4064c5b8a66084409f87f118b620142a887850fd9316e2ab813f0a661fc4108854d0f0a1fba4cfc5f70fe318dc30847e79ce63c7c1378f56842308443d047d18abe13ea108c7b7042220323dfc1b909e51ede31b813f016a02cc16982e88f271f9c25587e08ee302d4363c027038d1ab605b80a907f108463c98c650d5a04fc3c187b70f7e1fc43b886c70422267c3e842118bc602d403c807d004e01ec247812704b60abc30f8ea31c4e392c108847b0cd20aa413781c71d2d1b1e3c187b7027e1efc3b8825b055e01e403d85810fc2123c09386c71c4e082c75247f18f6e1efc63947d78bba09a23dfc0fd0d6231fc3df47b788d61d8a09fc13f18da1e0a3c4c07900fa08823c2c07900fa1664110413f827e1e82358c07900f6320202fc5fd00bd15ce2b990de827f0a744068c7d027e1e1405a8027038e005403e807b1d223b8477781d71b5a3f443584785816a009c0e3807d0df631bc03e8c5a8df702a437d47698aa21fc209fc13f0c5e02d4059876900f20b943c287b6827f005409f8fd10f121edc05a8027038e01f403d8e951d42075c6c64789802a3f4405a8027038e01f43c487d718b631be6e081dd1e25316e0e981d11ba91f5e05a8027038e01f4641478985ca01e43c2c2a50ecb1e2410782071c7904fe14e880d18fa04fc3eb82af0c3e08143be8765024e1f443c387d9092a1e123b2c7650eda17bc2ab87eb849a1dee3e9877b0e651ac603e8eef0d6209343b647d78fae1ede3db8c6e8faf01e403e807b1c4631c474847b780f201ec10782071c491e26717820b1df11e162f782b98bc60ae23b5c4d709dd04fe14e880d18fa1ab431c813f0c651da616982ea8d6301e403e8e2d02723ab2356c0b5016601fc169800a827f02a404f8027016a071c03c807b027e1d943c381270d621e1404286ad1c3d1ac605a8027038e165c6428788827f18e409f42b9a1ca1f4a09fc0a9013e096c3b482eb057201e403d813f03da1dac3db87d7010a31bc356ce2103a6359209fc25b0bde0abc15386ad0d621cbc32187d30eda04fc3ec47d38aae181a09fc2af00fa01ec2478127027e31c463747698bc6165c17582b9190a1da43e987eb091e316a642c07d037231bc3eb81ed19073bbc6d681d71dc11f5e3eb876a98fb01e403d8c7d190312840cb814e98f706e463d4c7d81fa31f422e8c7f88ca1d7263ec75908d61efa63dc07d18de31ec1528ee71b66075c77c4c7b9de2397c1378ee098ef17d48054c73804a00540804c71842a3a82637c07900fa01ec70f8e9104163a4a636c07900fa086a635c631029d31a61378d7503a6391a363c61f00fa01ec1558cb50d8d1abe2c481ed055615ec32086ae8c4b10ac31284ec98b7187c1578c5a8faf049c3eb477d98d21ff42c7877c98d3160c2c4877e80e300d403190fb00e1319e15685ef04b60aec8074c65804a02cc0894c618c9610aa62fc6f90862171c2774c5d847206b40e44c5b8b1207b421690bb054d06d60d981b50bc1316625f80ad07ed1c3e17c870e98af03340698d6698ab0f441fa4c53805a2a2c7ce810098a3153c2a48b54989f14f42a18537169d31362a484f318973e9c30345c580ae17121cbc4d7072d312615982511f6908de11b857a986f16e432587328e771cec1a24aff88ea2b362bb86568b8b016c21e427b9d123a2c2848e6c84e709cc2e2827a958f01f411d80c4957308fc0e34a8b89c62a162ff85e0950302c405785ae94ff14042cb859901391f761eb87dc94eb242c15a8a80943f135427749f38c6e18ca4d0c635093a18ca4cfc49d02c924b624e841e924f17343194801883e176c27d47dd86020d7219fc67b0e190cd619a801b067d1e56215877b8c9616f23b9c0d901310ece02383b305f60cda3b3c60f0b9e13f23a4c5dd0a011d1e31a86328e8b0cbc28047438c8611e23a0c32920011cfe27080308e7b08ec167467f89c2137c0184195a1da0b7a0c9c195032603121ccd0bb0cfd08de397870c82cb18e43194161808e025a0aec15d02b608da0aec15d1c9a058c754415d82c205740b28e4e846f057c0ae8e84845708ac6ef82371bd508b60b680df073108ae116822b1c051cee0d380628e730dbc1ba8f668e6f39142868e428e63166c1df4687810e1a1c0c5438780860e1a394c16f022514860b581a28a3b147429085e08e4f0fa40344725860a0c0c2f04723899a067a390c697066d1c7e1e8835c8e2b101420f471384ba09a2388c3dd020d1c3e1bd835c8e13018c383d0fb01111c1626581a28e0705dc08946fda01a0b7237dc0151f9d1bde1c080688deb011404a46f3817e066a378c0c307e51bae2518632848705e412146e9820203a413446e5880a405a36fc2f1068906a60ba805703511a1e84c86868db71a5c19d46d9892e11ea121c2431fbd1b4e1ee835a8d9f0f441ad46cd87a20fca149c0d705251b2e05780ad059d053606c814d0776025a363d0bb08591b1601783388d770be408346b984d642f20d0c2f906b9063604b818d03411ade1e881068d6b05d486446b38cde11ea353c16b03351a8612182ce8d3f03641dc80988d370be419d469988f619bc16f469785fe0bf42f0469581be0fca149c3f9031a)) (q (ReplayFast.packedGroup 6 0x17dc2984d11830605fc45c4d0f81ea00c2646cc8d12553436233846b1105342606082d08f63004c3d842aba0120aaa092c125029d008e0118d089a17102c0184d09817a0e9237fc4170c8b191437f4d078bb6173c21d4d05864e1f42681c0df07f134062ae84dd19f933fe38587190b6d33f62fb8526990f117c6434cf99fba178267bc40d0bc10b8635982e099eb02fc0d14cf38b422f42342c6850e1a15f2678c0bb006133be193850099d7162c23d433f867e13ba662c2550f2932360c08870990f116c223887c98b3114444c4c5189423232343c0cb0d0d1ca61e48cc48d7314dc64346af855e1aba0c8c0cf032116ae1e98c58827b0ac409e43b586de0ed2263c53718a10e5e30b8fe285b705cc2d542d982e604ba114c1690229022e2c28396804303b4394401f804202ec101801f0172406c835805700aa09b411980e300b60b5c01180bd074a0b641e1808b00b20a8c11484c705b61304210815b0016427485786b905a531f631a83a0829b01140a64a1f943e36e40eb8efe943f07440e98de48e771cbc30341e798fa444a004c53b0372164c50f40058a7606e42c981e7143e1be43484001800a0004004873a99cf177c148409b81b2026a672c3db047a16b2671c179097929d653a82ad0562248a670c2ad05622492615c96d05622ada4a4c48b12912e565ca8c2b0b1a162c5c94c2b972a30ac2c88b9e972b160c2c3858517292f4e4ef858f17a5252624c84971291337e2f885ed187d337630085ff06bd14fe2a5853f0aaa309a66dcb590b422d7a66cc5ff09ba149a5abc5570a822d5a66bc5590aae2d42627c5350a9615245ab4b4b96a2313c5a54cd580820692667c173026104f6247813c999b178434b8ccb89ca00c2657c2f90d9d0e7e0d6839e8ef332bc0eb87788b570f6425e45a98b52030c2d54cc980e6038c0ad8010998f113422984591781331603980530846057c32485a2998716442764c878bd6135464386069967075c0ee8e5c9963103c2f04ca78b2e3eca62bc163085e04223e2c25105660b8a3d2cc5700b632c43bcc1d31df914be1d480888993406c0a744c7895202f405c805b00ae0154011801f0bae173413683a520361114217857f0f8900ee01d8df106ea3dba01dc36f06ce37ba009c03b003e004c29784a1093a040201dc4c706de00ec25485c500b6016402b8779099239b23bcc4c700b6015c3bc81d71cf11de601d84a90b8a132621287cc898f14bc263803a86e70db41b98e04898f12a42e28365017a02ec055805b00ae015401083f509920b5c6f18d81084a131c319859b077a1de40fe8cc71ae5132625485c508461f32263c63919650ed61ba83771f1100ee01d836f00760dd402d83b50e72016c02c81d71e810ed60558365017a0fd4297803b076a131c26483b70f49315e0eb8cb08f4b003c31943b58992003c1b280bd0156016c1ba8f87076a3312264c05b0f4a0dbc2648f688f4b0dbc02d805903ae13247a1403b86ca02f4055803b07e9089e70883671c1500ee01d822700aa016c6db80590e97372c0e88de2844f016402a83671b9236d40e88de080770edc1dc83af074e14bc3d284cb1986329c01d8fc701170154161403b85aa088c664805518ae02ec02d8057009600840fe874b1996089c01d8db71aee36646dc8155199a0f0c819403b80b2015c02a803b0116197c25781d11b3635e4666c11f02aa063a113c05900aa08a41138dc09997015402c8d6903a235aa664c0bb00aa008410281fd198e35a41038d6c994f0edc1d7852f0f4a329c7e34cc7841608546d64ca7817602e4167800a8f4b0d9405e80ab00b6015470785c5194e0d9c70483b5198e18b431c87a507ea1f246f383b904a2088c3bc43b58046004c1da841d066d331e02a805b1c1e0d9c70482db06ca02f40558cc58c660edc1fa4c7598ea0b02661c4c30a5d330626b858509dd32fe26e84fc997b176c2e784409937326c6e84cab8ade15b426e8500992317f4655452f86ca3242295c52f0b9e14aa65dc36f1ee11fc621084be863300e4031831908fe19423dfc5930f7d0a6e2fd829b0fe132e62cc8632992b17ec14c8c94996f09541714cb5884e3972659c7a504aa1f22658c05b00b201546e58caf9dd207747914cad80b2015c02a8dab02423972655c05b00ae32a62028440994f016c02b80551b06109c7074ca3823e35f2650cca11e8a3d0c2838f46994332847c685091f1d3286285850d1f25327e2d7852e993707446f44c99876a18ca64bc1d703a63bda3a4c5990e9209a264ac05900ae09741484c9389ba14b2648c0bd01560fe234ed00d05bd16962ed85df036d168e178836706890356252841e807f00fc06a45739fd60d7212bc0c10162068a125d013038d07d618485e081ab035403441ab80ee15e40d5824b03ea1a7484985a32212095c2d2424b849a092c2b985a4991f0ccc2804c8da14a053a377c6410ddd322602c81c9004e0312643c72d0df213b2642c405190718042f046b78d6e0e2a640c04100d531fe26b84ec813318c40a7804501311f4626e87d098fb180421d4c718b36024c10f47b78b260acc0dc824904311e2e3db878a98df1e14108478b84221e2c3c285668f1b3c5479885791e6d1e2e62d80b5004e071c09f878b0f1a31bc3fb478b98b604fc05b80b500fe01f43c58f531ee616b43f985791ee9) (ReplayFast.packedGroup 6 0x4096017802b203641240609021874a002a183c30707214046148828d02ea04526f7c2b31bdd3bbe0568eee9c5f1f74717843aa01f0f741ae5003a006285a806cad7057629ea7f4c0f91fd1320e12e8c829bbb0abc1598a8e9b6b17fc34f85e09b63165410c4d8d85f23c9a64bcddd1b62325c772433f9b6a3632109c213067d402e148900981e21782801cc4503da2b5a800c60119ed3fb627e84df09c23fa607980309e4f097c13080308d3f098c7934047808e1a7a6eecfe91bb93c9e132803087e70f4c1f94de79bce3c9c0f18dce9bcf07640ed8de6846b09040e441ab846a06aa7f4c1dd03a23712708c601081a09942f04c879bee3d640eb8f3497a7321c5e98e109fcf177c1464fe388ba286a643cb6517ba116c611487b990e21ea7efc8b7095622c26eecf1f192e3772000c05300013f66024833704ba1a5a7e8c4a10e8d3f2607480eb0bc13ede0b582ce9f5b3eb478f81db1bb91cc625387309f632d5c5aa854516c12b5653c82bb15a931460778440811f064c062808f18a13ebe2f685eb17e93eb60ec81e31b893eae2c682b89f4f0bec2804f93916e118c5a34d439a6a350a7c7c48b116d3e3622c889e937b2f64469844d17f920be4de846108ca20ba4dec9bd08da20c27c4c9e508ca210a7bacf7508c23e1e232888c9eeb2cd423688a291333dd47c3846108da22627c3cf75166a119443e4f758896115459a4f7388b220ba4ecc9d90896119441949d993b2116441844838802122c2414f6f8bfa14a27b3cf6f1eea3d9a224cf731eea223422488b09eeb118c2268b409ee72cd45d9845711453dbe5d888a108ae2cca7b3c88b089222ba7a9c9e313de1134420470388821c0c21d457d83d615f27a3c5d1083d15f61c6857c8a7314e461d4b77871e2dda1ffc40107fe2f8a7a2c5ff0a513d0e18586b89dd30c4c7744f418c7216743194483890610b2752cea504313c8e14f82689dff17dc31a90109ddf02c42604ee986222c921f6c40108062ec2104c5350b4208221f2c3ed07ca03125f4c8b908b22fa2377c6ef1f413b862288ee09dcf2f2c23288c69dc311ac4544a118c3612345084d618bfa1784665c4e3199534ce6a980309a330c2c6b04ccd88b2230a3b5c465118508362f7820c8c3317f4666420d89ae1614106457b88ca2342106c5511a6508262c985e5041210c42168d190e3218642dc82070af5082610487190df21c2c3b5820d0af53ab6232844b114d355638086651f2915c61e984b8895b169c2b884ac867f301c2458bc2842712442448bba8413135c2dc820904260cfc2bd4a039aaa160c2c48585140515ee26b857a9d5302b406083f89d4b199c3804e919d2216f201bc0370b793a8e1288f9b1d220b72750c4db0be61684749c1bd0a1d273e37784f0881f00bc2074645882e191463f495992b2273a721c725020d38f621f844107ba12f2594c241049521ee71e8b2908a621ea59cce43167211344404e918c961b02745c0c107e53a2606f81a31cdb03041fb4e4f84aa26ba691c2b3030e348c23d41f987b207e2725c24d0b71391620585e089071bb42414e438892118c4534e3d889e11a444c4717865a13fa2e5c5cb0e2d38be1ec83909c5b186c2184e278e6618f42874d1d89ba3472712c241038d356e26e84fe9a3b0d5468e4b7b830e0b8a5b4cb7b16d12ed600c802f066d2da65b4849309122d9a5b4cb69091a2ed2542c4dd15092e2e30d8d5a939b2e2c2c3858913992e2e5c5859513f52f4e22e846108ca220211bc2370c0d27865e985830b1227825dbc61d0c362eda70fcffd087538465e184671669382e5e1846b1145382612682169c0b444c7df4def84920b726f2c5ef0bd629c26e4c4db0b4215ea6dcc84108a627ba6dac46b08a2119c43e4d8d9b1a11642368b389b1b220422a88a69afb13840db4d758346053a608c61d0c3630426b9c5ed0bde2932508c42d0dda3e824e9ca110b12160c50a49d193a2161c2c4858313a5283e50785870b122752507ca0f0b2a2e826b3c55d0c29359627084dd0ae535861fe841e9abf070c6aec52d0a520f7c1ad4d058b2e34126adc61d18252e7e21886bd05c52846621858f142128362488489176d27464e88b9f0b2a28326abc2fb06d527462c6858f13a135565088593185d354e2ff84e50bc135462ed85d1038614c26a7c41f1a9b0c2c6254d4b80920ce2045c30b01151b0e2fe85e08c87190c3614b8d971a254c249897c971b126c24a8b8c970f2e1c2498495129935266a48ae7093624a26a4c493092a24825c3cb87093625e26a3cd47171e126c4bf4d47892612544aa4d43977612345b84c4b8b0a312c63f4d3f8b2610c269ec40107fe2f924b7c49912dd34ee1e781f89a731384280496f891612444b74d358916125c5c24d3383723ea25bdc48b092e12445bd442b892e10aa698c5cb0e5534ae26a85eb216d1cfe28184fd06621cfa691c66f20f12e4e0bf9078940317ac69141f5860e07d24acc58512b1273e4e785930b2227424e7ca010b2a2e4a4acc5890b0e273a1edc3db0a61252e4a58d2b128a124c4ac4d2b892a126c5b4494b892e124424c894a92472b8c24d89229a53161c2c28b869a4f036404b4d258b0e16144a64d238a6e181a690c5910d7134762fe85269a33186c26b85851a2f3fa4277488388aa220a0f3c1e7087934561e783f89a27))) (q (q (ReplayFast.packedGroup 6 0x11f43cb87a705761e1a037c1f1003a02cc05b80a9016a1b1c0ed821f18ca01ec168815d009a01fc03c806f05363a7474d8e211c923a641e28371019210bc117864920d90a6e0f880b501660b440f181db003a02dc05486c7058e3c8210fc0b501660b4403e807b1e363cec1638e9e83e314cc14d813f133e1e2a0f7c1db03c6078477140cd8f3a00440ed87ff019a19b402680b7016a02cc00e80a900fe01e403e807b0d8e319409f8f311c663a5c7978f151cd6032401a83c305ea07c40f78cc8819b1ea43ff801103c6076c02680b500fe01e4037807d004e04ac3ce80cd0f0207b47898f4f1e9a38d47a581c906e20f0c17a80c9057e0af42829086825702d405982ce819b01e403e821f0b321fba008c12b00221dc429980cd0bf615e431a871c8af314cc2fd8579039e18bc38e41cf8b2e073a2bcc0b705a702a41fb41cf8d5a0c9c826412b80221dc4299910519b103363fc88048023004405a80b305a5023603c807d010735b40418d69040e35ba041c20b041e36ba008c77100fe01e4037807d00f631bc37d81cf0e9a1e3c3ff87a918ca1e743f682bb1b26375c6b88dfd1bbe35fc0f781ed03e203341e182f502b6038c04685a700220e3c33e80830255073e3b886fb0b5e1fec05a80b70b66009c0e785790fed16be05b80b50b5e34023f6c07d00f637643f68d968af3142c2bc47718ee21fa22bcc0b5016e16cc05a8027039e01fc6e6807d0af2374c28387f28af337042bc8dd28ffb04e40c547718ee220323ebc0b7016612f44ed84c08ee314cc3eb85f7016e02d43b88c9e8faf02dc05a8533053216bc3eb8cfc8fdf36b43f7479b8efe1ff40f6879a9b5b15344024d6d9ada36b410a8dd48fdb0a946fd47e98fd214ec2a087ec8fef384c2848dca8fd31fa42a687f6a20b02dc05a85ae8e7f165c39f51038b2e13ea869c4dd21a543f630d8587093610c287dc95f092225f287cc977092a301a647c599191d43d615b8495086143ce1898c7e989b162c62650ef8dba1b9a0d3c1a720d943b60cb84d0a1d703641dc816096e7162c2c68b72832b17bc0ca4bbd977a11ac44e50e988ba119445d50e588ba119445f4fdf9fbe230a871c5ff05293a4e2f98e92846f136c2d0853d046d437e2d085b69f333e640f5821ca1b3095486bc2bb21ab187c1568fb498a3314438141af838e06bc13450d3a0f614c2867c1b91981092e11f824a9b730abc6dc50cd86aa1c0a362c0190d89431612f82689e53166465f4eeb8b3213f26dec4a3065e107a576caed0061326e7758c9b1b793bae77581d703a63c02775ceeb03ba3ca2861c629043a40e26e8c1df03a23742860d02105f6002a85fc49d2177012420f50b98bde1f4a827c5970a0508f603e823d209d42de5f988cb089a2f3a7f3c5d11fcd1ca60698728a15f083c1d489d6a15b08f41014f598be606f4832436187a20d82326cf9905761932783d0ad1e0e3d640e88f34a15b42b40ef81d51e3d42b677b81d91dc942ae06f84d0a153179c24c8430984f309c2a285510aae3092613cc3b186215046134c3b8a76153461d50a78aa630c2363c6c70189328e0918ca2a147048c08f8d7aa143048c08f8d76a13f07340e48287202542760148338810f00d4043509b81c6042284bc0e30255425610d859ca1270b4c05783f4a11f109c238508d86f232ba845c03500c528b62f785ed1459422605680c107e9420e078811aa103109c43e42a984b60aa283fc177023141f626e855d09f941ee0d68239038d41de83981cd01e202fc089486d90da061c0c1881c90db21b40c08924a0eb41d45858877030224ca83ad07512fe05fc4615075830e060c4154fe581ca045a7a9c2410399276e31a812c9063276c41b845d106127f64f189fd08be21024edc46b08ca276a4ecc9d91ea5387e206844099ff0ac4218466d852e1c4a1caccff09e1031e7f28e1e811b0bd41e1805300ee056c3369109018e424c84c839521ea049c0465073a026072a837c3c90b4541b61e182f506891c261ba83a90e1106462628159032103b607682d8a0d73b24762842f1ca541a624984308783049c1e045ad817a02ec2d6400380060422832c25b057609d23e8c3290fa11cc6049873098ff161463f47458b2e1d12820c599208108a60728228a0bf3ff40054c53805e314a0c6c0d9031934fe2f28d3e98bf179462f505d891a10a282cc0491ffe0402829c14d0445413e06f90a2832b06543034ba1a09e31042c68ba0a09f160c2c38ba49aeb01ec03c8d74a09b01e403f83bea003043c678c441201e10fa576c69f20012b9626f832309f52b8e5718ae5092e2bb23dac48b092e1ed23d7c0b519e11d763ae846708d61d5a3aec75d08da1eba825c179059d411e2ff852c8813102480d50458e7a05ac0b8814ea083138427e4cf5815e33d2806d00d162d39163008e449de3053c0798ef0a07709745454db983da085a571c48b091a2b8a144cdb913f9093e1618289049d33de2fe8cf69de301ec0184e378eca3d2c71b82151de135d605480b31ae940c603f9030a0730b0c0058c75054140de021806a9d1702b47455033849207a25fcc2ad13590a2681e828904160b02378c0af0de12dde5f28b7717f1409600f814f00f6409407390a70092002c818c2fb00613e9e1b584df1f4d40be0248336a05b117442c502b8476080a63ad03d18e9) (ReplayFast.packedGroup 6 0x324c03385269b1b070c0db4d7584b21a3a63bc25b18ed35c60728114986f30dc3034d6f894243b26b6c2b70b1e10a26a8c2b50851342e685892c9a67163c7044d27a1560fd262ccc3f188e1684622406f80de37b25d5c3d507f12cbe2f285e7165d2ce62728202965b2ecc23288b090f721ec59c8b2d1136115c5d546fb98b21bec70c4d0b9c0a1342680c44101ca1c0a13cc10504f133fe2a08ea099930b2c7ab4cc789f215a2661c29d19450e6609382b102fe0aec09e83990551328e13485d30c251bbe2eb84190c6513c61c786ef09e108d68098234993f187c12d868e99371c6c3418e92990f2d945a48451168124160aa818a8a2f145c7a948db920a237415688da920b0acc157890498df0adc15a89b28fd30adc15889aa87b30f643f44c5b80b6363262cc0810df6397c10a8e70989f1c941ad4c49803200ac08046f3815e1bca5dec02b005e2ed439f833a969703e40798cca8db7012436d4acb8c3e33fa238c3c9098a108c1a290ef08e129c615d8ae094230dd40c890cb0efd27f60f687a8939f10a42e384ec8c8b0c4c322480981d6342a402c3d108791fee12e903b1a651fe62c88587185d1fde33f87a68e870ac43a1813c8a9f38ac1d48ed48a87011469340d781ae14fe02280968a731c941af44c7898e14fc29c854f0a86309229cc53f186213a429f85388fe71fcc3fb8d9d03a63ada3fbc1dd03a2366a3f9ceaf1b32075c75547ef9d4a13ba3f1c67f09fd0c26184836a83b7076c7a48f1103a638520edc1db1ba6078477647df8626330a38bc5c71f51186626e855f0e2d0b7e0bf82df0cde126c23d428d851a301c2f58c0f0bde296c2f68be70bd2097445b82690c320a142f58c0f0bda2f9c2f487de8c3318643efc46d08ca2d1c5dd83551951186612e87e10fbe043c2368465168e2eec1aa8405125a03fc29885d50c310a361468c068b3f0d54649428d851a155c60b428d982e17bc52d825d0bda2f9c2cf85e315021a346098583116e1fbc5a3828d052e2c0c12a85b90e3211945dd86e501fa2e144bb87e321f90a363f087df051a09047cf428d8bd217bc52d87e1051a06a414847ef88da22da3f6c0611bed1fa617d83a48fc70ad4156890e8fb3126449c47d7998e1f5c232846b1755083e8748bbc840f083c71f8e31040e38ea3ebccc717d6331c22f8bb08fab12ac5ff47cf9836162c61047bd8f7a23044508447115d1f060b9901a8f7b1ef4756889a8f7b117462c47b98ba2177c14747b589be1c9417c86290a011ece2cd83f48e3b328c38e47ad880a36f23d4c5831b911e9e2cc85008f470acc69f47a1a1f6126424a8bc08f3718bc31683bf0f33036404a44838c3a179c24147978bba173c146420f8f2e3d441078f008f2f08541058ef2898f2d2c2638c4f16c11e4e17c835a8087010c7e7478f87123202292c51f0a4a1782027c04f1fe241b23c3c37f0d9d1e0e1318d511aa51dfe067812300c51936156864c8efb06d4101411b82ea046a1e3c1c70056045a1a6c2f3069906ae1e381aa8eef03bc804439b8e4a0e6a3b8c177022906fe28682f1079606fa3b6c55f0b3232aa3b4cb0f15960aec538475594d62c3415d8ac48e9b26e44cd82bb1359148e429852310ed1c766cf81211ca91bee37d820f040e386a37dce1704163982363c83113f919f608886498c0210fa038c0c900e116ce00683448aab3eb464341db83aa076c6df44cd899a3aac0ed8d98899b07840ea8d9a83df326c2aa81ef099a326c2aa81ef1b5d16be0e482948b4f292455682bb15e115e655b8a5705762bf22aacc9b03be07840ea8dc2899b07646d544bf95c20ad41568906827704ec3db42bf85660ad446f42bd8b0e284200ec4050d85004600e82bd057e004403c8025002a01ec29987d90aaa14f43d687d5197e356c63583290201007615f8011003a01e40148015004e12fc266876d1de203f425087c108ba1f8a266c557002112fe15e8011004a005409b81010f0a12042ab877f0f3601fc3dc44818b2e120203fc07f00f201f403d80851c72388c1c781270f311206251832f20990b1e1948714857f0af405980a9057e066c0d180fd097e0b1c00884810eaa11943d144bf816e02d405980290b2e0b3c81084cc89030afc05980a9033603f43d082ad0f0a1df430f817d0022178c23d866f09021f043e2877689031df4240861f055a178c23d866f0f8a2022240c4650e9d0b8615682e0858f1ed43de848d0f650afe3368c5a857b1da4008c011101902361c78587139e1202008c011016e00a40128015004e14cc0468573020e04b431782bd080a107c19487e8857b14cc15e8011016e00a40468107025a31cc31b8578811b0afc15e80a9097e005405982c70a66068c03c802700f60eb46358069016a01f40e3808c8af318bc6ba44bf816e00a400882bf06b617dc15e80b3004a14cc63984051c7a044c1d6c2991fa50b1e299829d133d0afe0088355057a0afa046c2210f0607bc04642bf8bee02dc05a80b30152005401385330c2a12fc14c8fcf038e379c3c987ce857b004405b80290a6620344ed835b1dfe041a14dc59b1f65087e2e985dd0a4d07c62c78c48819b02141d6406f9d9a047473f401180220334037815d84ba0a64134406f80de14cc3eb406f83e2007405980b7015202d436381db043e0b4403f807d00f601bc74a8f191e2e)) (q (ReplayFast.packedGroup 6 0x1a7615d81870d3a31da326c1ed0c991fd62ed85df1ce105ae0b8816b21120ef463547ef8bda2e42380c0850fdd19960dc800904921c043328ef28027004c65e47d780261f5a07ac01301e91f960098ac68fc7004c3f147d980261fda3e6c01317791f2e00988088f93004c66547c7802635823e1c01316951ec600987fa8f57004c6da467f802619fa11ec01304791e960098fec8f23004c81847778026343a3b0c0131e4d0f9600983e48d3f004c34f408f8026023a39fc0130e7d1c160098c528327004c0c9422d802608b2121c0130485031600980c48b8b004c7cf4031802600c22d6c0131f39133615a817f05c50b7e15a82de881f16142c58b5a857f0afc48f82b7135d094e24c84971269091e2c985851385068e24587d8817b02f466041678bde2e4205eccd70e0102ee015840e81730abc5c840ab8c362d7a053cb331dd22d42039c1670286066a02dc31f202901660098fe880af070c7a2401f8eee0452009c0131986007a02ac5970311013e2c887e6809718e4848401f8f62202c00f87e508d61d8200fc013003e0a5c027401f8f221d8400f87c31015007e039804b00b6004c31c801f017a02e424e86330b02015438a84c080ab015c02a830b07060ca402c8c91184e1334091811f1b09016602c80550f961f243e385ef0aae1dec3828c4c80e7132c02d404b820a016402b804b1966373a025c05900ae0154025405b80b6015c02a85c500e61f2c08280a71b06108c6c040a780b2015c3d28dcf0846075c73740738b8a11643e6404f80b2015464b40138ec2004c73481d703ba32b2009c05900ae0154009804b9af6008e6bc81d11aed004e78c80b90156066c0a48143026e068c3b087ab00b2015402580131b86362c6b58cad04a6091c039815b014e196433a84cb18cd004e78c80b90156066c0a180bb00b601542d681d11bc6363c213801304d609bc81f8dde8027038c0ad805500b6378c009804f0046287a2d6cf19017202ec055819b0286068c3d888070f56016c02a8db71b5e3624213825504a6091c039815b01c616b414f826b217a0f242658dba8b5b015402d8db70ac21fd42d6850d1b7d3c663b0805900ae015478bc7f32146048c08f90a11ca707446bc41a38ec21eac05c80ab00b201543f281a3030e1fca6cecd9d0242394a734c7610242373e02c80571cc2372e0e98e68992b020c09086fa899b016402a84cd1d6a36a40e98ebc900f016402a81ee8a7b14f44034c6780b6016402a8dcf0792372a423cf851e7e142c7bf48078bd6160c2d08c368fcf187482e479f9d423a12168c0930b36088a154c2ad055102ee3b0805700aa1c7405d880b0fce0b440be87ab0f3e04143e647e781561f9a3e1c4650f850b4605582d10fcf05b42e242d185a202ec38988468f3f319c3cf42d1817202ac16880fd03350b4602b80550e3902ee64a80bb0f5602e402c805705a2201c3c882550fcd389e26a8e269e27160c86f4de7891e2b2a594c2af056223c210fc5dd0ba617642ef852d1652087a46fc2af0562237a4c7c23b1bcd23d64c782b711e920062b183290c1e18b431788009de714ec7ca45cb99fe172c2dc4ef18c1e173c27f47418b9e17443a04eeda202086a66bc6671b712d865b0855119ae156c5a74b619dda429c5b04eed8a9a335a003c00700153b8e19d83371dab165c65f4ecda272285265ec601088232f42eb85df0fad153e2a78eda9d5b092412a8a129bb317b46ec4ea5884e3d72576cbff04aa2bf23ebce4515d91ef63eb87bc9d47109c2128f689d4310942138f7a80a7014c1e5908689070ac42414e9f928a254c22589469d3b106c7ee408d891a136c2d0808c846f17ac11b4e9b88da11544564e9988963e325c8c5e321cd2dae2128ce6963f2c7c5b583111721386e70d891c9d2b12ac5a04e359c6a3f6a70ec49b092e24da521c0851c39211e4238a4310a2112c4244a43889a119452a4847908e290c22c8a469d272f7422f8c229d033fc467347ef8566164c12481b90fdd39fe21184251d01281673f8b970b2a281273fc5930b222752278c403024e13c2738cc4f0a611d166de85db0e89397e2f2858b1595395615d86fd1eb1120e093861f090613143a146a98b163542321c2bb0d520aa209ec6430279392600a909c9c7f157c65f4e3d89b63a4a33ec4b50cf938ee2c6858b173138e662e821a9c6b403c65e4e319c621a22256c7b9047e03ea1e2c07308fa0f142564e31a046339a70dce1b126538ae202892c9c4742ac0cd84d08e1f14443874e21988e095458b42a985760aa270dc2bb1205384e45c8585117938262c28ba29c0b22fc43a8183104d37f66f68f0503ba3d5a6f3c5d30bb2177c3be4dd98bde295a6ebc5f514f537462f68be68ffb054c3fe4a11807228426dcc5891b711c160ee8dd082db05b43824d6f8c7235ba146c4c30519093e82b824e9bab03248454dd3884641ba06bc14901ad373620290be9b9317342ea85a90a5a0f7c7fe8be10015314e0148c529b830994805420985663a8a0d5c61b0411014602881aa913322647b34d6589be35926a9c2631aa536b61bc86cc8ffb032c3fe4ce782b6426a043c20b010d2b1e0b88ac681f7174467340f581f603d46654cc38c6e330a6d5c23f0399367e17c906685c3187c1704d9b857631da4cfc4a50e2916de2b0899e8a4f16342db406789ba) (ReplayFast.packedGroup 6 0x268c4964bc7923e11b422a88b0977f10146e680f70f8d2df6520849b12050b761718b7d05b92eb6499849b15d52df65be8522882b178c26b8c4b082a0f825bec17f1c3528365068c1e96db316c3e34445a1f21224247897e87b33ff41ec844496cf123c41a4a89891e2e42529c16714b9293e01683571b3526a65eb90a91311224e24a889290932e442f685ef1ae611ac42449a3863632424b4cdd91721257620f8545880e32420a7c5570a89039e0cb84a101ce053a489c95d12d2113441348e991d2244c15b89a291d30abc15888e89233293c48982b5151123be4d48919055e23ba4d4c2b1056e26a2527c2ad056224aa45ccee117d1227e45c849510450f9e2ab83e68b3f167c7128d1c87cf227c07e83e7149e119452943e78a660f9c2a2886112ad15165e684650a89227e5b3889f07ce22b61948dc0913f227c4568465179922b65b383e7003e14cc5b68956913f2d9c1f3801f0a66227c2a2844b115a2db62cf8d1d048231240e34b678aa230ca1aac5fd06aa3402529c5511189293e2a88bc6929b253424d8b7c8a8b151446449579d322ebc23288ac92472524491895692b7123c5b3494f949e256c24b894e949f126424d8b6c92af25244ab8e9e90c33474430859e909b293c22c884c909f294c22c884e892312444ae8495177d1246248849912f529462958529211a3d1a29bc53711511abe26d86ae936b17ac528483b907611ac4fc49a597a211944664915975a26d449548eb922a23ac15889a4922b0adc15789149ca326148548bd0948b297c22e8a449c8b0adc4d64e35805a006c0804e1d8bfa0d546eec4051a0136ee5208497149136d657582bb153d366e205870298a3177c6284d8994ca11745244d8384d203e43b04bf99bba2fe44dc48f991f2125424d8a3a9abf357c4b0849712a9357e24c892389362dc2490c9230932125c4904b81856a2e02601c2b7055e24725c0c2b311e523e647c849311f9167e2fe859e890b096c2424a518bda17bc5284b4d891a124c6014b21938a0adc49f49bb964226ec2c389c2964316242ca8b20938302ac5a4894321ea2722123c247138216245a649738b361baa4a8cb8112a212344b94b818936123c5c04d55864625c612f8c90929b25c4246894c936b0adc4da4b7d891e2df2687c66b09a1336662d821e9997332c5ad85891389332e2c1858f13850aae12d82aa8eef0c8c3bb43218642440a62ecc5d0439325e7e48100979b15145e64c93806219fc7224b55881a1a82540c5971b051f462cc81648d6f233c2c4883e8ab7186c61c43cda1ca2efc235889e803f314c2998a81079a156c00f8b55065224b420386b707de027a00fcc5315020f342ad84dd002214cc3e8862904ba2a1420380ff1aaa070c00f8d5e8fa3314c26e85ff002214cc3e88ae509f636246ae832f0386343c6cd455b893a314c00885330c020b1c2028dcd16aa36f449684dd06461eac6ab800b199609fc64b43cd9b7609745408c530bfe156c3148a8519260f342998d5b0d2e3f72649c5331b69156e6298533197d0f9e2ab855b16c50f362ff853306aa336464983e70799007e26e85ff192614a41a9801e80cf32fc318862d1ab613441bc80669b9f16641114dc1802214cc27f8d8189be3602540ca811b77155c2a28c3c96af02bc06183f696ab156c3028b570a8a2d5200fc5ff0d1a2f8400f90e29a1f0dac6874d5f89ba17fc008853309fa356c31483330646357c6aa4db589ba17fc27e8d5b0c52165c7ec4d9b89ba0ccc6aa4a818a66314c6da84dd1b3634141fb8a8119b20de427f4db587a20f5466c4d9b8a663b541f84bab95022eaa6ccd0411921363e4c2848f09362dfa6c5c24f00151a86300900082e305c43504d89a06e140a6c1c0110a66140c190873e9b0313846484d6b89be38d2685d0051f912eb615982b511d122766858bad08b22272685c465089622aa4cec59120d1236e46d8d0b05620adc4ce4957891a255a6b0c2b51219138e27284e2857b049c15e4d558b5a1eaa69fc2b521f92ce611d8b3882eb05d46b8470580361c12271c4e31921343e005827f20e1324607f8c909a170ad446d4cd7a1fa1f9c4ab4ccd8bb6147c2224ccba176320483887aa9983373419c8e2a997b11b45a04b2d965a112c22c88a2996732cc5f6846b116132ce2288ccc995b0f446274c538aa2314a49bc61f126d325e6e48528992303dc0184c778386411a633cdc12021314e2ab8c3296330ad485446c38f961b0a49ac0e70201247e49a891f1271094e1298e1d16313136590849b12792ef607e8b3495232a4442b4b51880a12746854b4f861638aa5a5c2b71a7d2d1624d8aca926f0abc69f480b96ca2d8451c85ef101624dc0558b5316c6250c2c58b91091e2d1a59bc63b1f6524de4058936965718e4863480b81fa202a49bca990562250a405cb651f0e2cd20d1c1a3165624da207c40f10162d3a595c499091e2caa538cb37144a2cdc5388a7c966f2a6415d8a38855707b41554b33836a080258dc5e50c491a166aa8008890b07b434242ab871e100c09382ab09092b1e24a8b90952311645484a1f880a1f1a4dfc5df12591bf637e8d9a935f049c7d04935891e126c58d491f891a24d2405c40f0b062d32404c169023102c605880c10335201e850880702423942403d0a11b311fee7b989be8fef2d1443f8459166d))))) (q (q (q (ReplayFast.packedGroup 6 0xafe1f48d42848f1194578820d869e091c10680fd0f4617bc1f386070e5a1cbc15f861b0bc61f9c2c481670e8a104a3f3c3e7057e186c4078835091e059c2c186b68f4703f4123834f0bde186c1f3882d102a34742c48a8910dd09662f1825908aa223c3f388a484b321e43f3887e841b091c1a785ef07ce0834303872d0df2096420280fd0f46208480a47a3857e17bc30d83e712b21e8c0b342bf856a0acc4074259848e0d3c2f783e701fa216415f8895103a096215fc34f048e03f442c83e70bde186c15f858902ce1e8c80b85df1b311e8e303872f0e5a178c209c41321fa123c4484413903e1f9c40c42bf8c36203c41c858516ce059a12cc88311510836123834f105a08344384247869e17bc30d83e708b211b4235824704b20654209849d0f461eb416389bb01fa0afc48f8b908f470d3c22c824704b20f9c2f786070e6a19bc397861b0bc603f442c87a30b122e44409817f091e1f145f1481392c61f9c3a289468f47186c4f388e313da123c628441387ce186c55887ad139a2a4c19482c7133e121c0b382b50566239a12cc24708d611b422c834f0bde186c1f38259093a104c1638ae0882717bc2f189b115e62bec303872f01fa24942478d6c84b3186c1f389b31ad6162424384a518de2e42123c46d069e17bc30d83e70bc6181c39686f901fa091c12c8e2b061631fc4bc89150dca25644a6843084b303f42f783e70826181c39a866f08b20d3c12c89eb12ce05fc3e28bee84b3181412385ef07ce0962123c0fd0bde0f9c20986070e5a11ac2368459069e178c40987a3048e27023d1c61b07ce1b944ac87a3122a2e1c52947a38bde181c396861b18960c2c38a84870f46059c15a88e69027186c4f488b912ca1e8c2478bde882711ac2368459069e17bc1f385e30c0e1cb437c841301fa25ec715830b18fe2c32209cadf15ea1b9407e8ae718de43f4494434f8bde0f9c1a7885b0826242c2cc88930c0e1cb43558f991026227c2c188629217104c42d834f112620ac44f8585118d227e2f783e70c0e1cb430d8b191145224e42d88768827181448c841290430c2c63f88c6903b186c30285851722123c3fb84551149104e42d88c7082617bc1f3890c8827181448c885b069e17bc30d83e710ee2074202841310420ad444981670b0a34347094893890e353c44f48219042119c40b44138bde181c396861b0bc61b94209882b056a2e4487e8892903b186c45c8585103a0ad45c88495091e22ca40ec82108a2207242dc85b08ca11b459a83e71256065442d891108ca0d3c48585ef0c0e1cb42f182b521fa0fa45b8492b84ee216e302885b12331e145728d551e45216e23689790bde0f9c49586070e5a1be448885e310b60ad487e89191c561b941858c7f1731246622c8bf107ce24442f7890d8c0a09666b082591e45216e2f783e71256181c39686f9032a244422c834f0c36216c4868e2b0dca0c2c6928c7f1609216e2f783e70c0e1cb437c8911069e24641a7885a925711b44958d4915c124ae236897907ce17bc1a78459122224ac303872d0df2178c54390fd150638ac372830b18fe2ba2541c91108b217bc1f38af71ac2096c5414a8787ce24ac303872d0df20ac454189199c560c2c63f8918925724945a7892a9223244449dc46508d62f0a488c46b08da11641a785ef07ce178c54381950c0e1cb448887451a922c7469f893a92232d242f7861b12222ac43728d2902ce121c5c38d4d0e29244615a8910950f11ac2368459069e17bc1f38af5150e2b7a6a4c32915c92a1e3728d4915ce161c30d8a871721225640e8455102d104e2c2858711290d3e30280fd1ae6104c59688a3069e118444644139ae617bc1f386070e5a03f430d85e31146231c26b8c4b1b32104c6ba4d998c0a3c8a1a7c785069e3c8a6b9cd7307ce065423280fd155935ce6b98876869f03e41a74d7381fa09de2328af0832b17bc303872b0d460ab412d82bb04ee047c0ca4d6b95ea0b1c56f4b4f969e312a6b0c6070e5a186c2f184d718961a3c666c30b199935463b082688e9306044d946e98dd21d22688c17f125d342e12489ec99c309344d8485b88b2216a666c3fd12591fb62b78c810fd91bc637881cc991b342c0804c518b0635425a5c5d318a12c164a68166869f174c628834f0ec11e963c2859901f21e924bdc61b1362249457b8b4b091e2bca497c92f030e25ea572c0f701fe1cc2550c7850b322b946cc4823904634446468b048e13032438449cf89ba35aa4bcc6051015245e2e78ccc8d3b0ab434e47cd8bda375a043c0c9010d18862df86208e7f009c3e642378b0608da190c3210e7d015e27280568e83158c3a042fd85fa3a720b6c0df02d9227631590248643137c19047438bca273a38bc61f0e8519162c88644872b160c1ca4709807a1c22310c6210e2d1f3600c87cc8fb3227485b47318f0a1f622becc710afa1cc2411c92b1046061c4bc46e980921ba2476c8ed056e0abc48b48d985622362476c9a7056223b242dcce11ac2216a42ac855056a0ab4409485990b22a8422c8d1d902a0adc4164c6f98de24a2550c9b1056e249242ac81505622152543c92905622a1a42dcce11505216615982b5101e1164471444b90b2112c232885a90b3216422c8aa098b70ab455640918b360244111433d8d2e012419e4be98bc21a5c20d902e979b) (q (ReplayFast.packedGroup 6 0xbac2b7840516c207cc07f80f704ce04fc3e384df89be07ba27cc41f0c62140226fc23f213d0836661820c863f13fc173c4e109be016215cc149077d08f61e883f8841b059407e8898835b1294253833482cb320411e81ad041a1124173829702ca00ac08b825f053a216420d802b022e0064820832f09c213f404e86290bc217a415c83e716c90ae618f8a390572222c4a08b3f164a271c0828a42857302ac2f186070e5a1cbc2a287fb178e13e211ec1ad05ce0a7422484f5118106b61068165035a0b9c14b802b003204fc14e87e3101506b6106844905ce0a5c0b2802b022e097c0178019053a15bc2b6876d0e8a138453f8501199618c418f841f123e174446087f70f0e422411e81ad057228dc4458b3f138e041437d42b9815628b454888df057228d459189c5127e0aac59e423d836e08f42984545964624fc59090fc89f335b44a1431f989a234a106c2e702ca0a7418f84f9041a1b145b083b703e60624460420d863e13e422481650836097c820832f09c213f44e8820d122a18a42f085e91d3611b43bd824d203d13e622482e7063e0a742b7832f07e213d614e84f8863f0594017802b00320b9c09f829d063e1f8c5b088e0863f059400c82e7053a11242b7856d0eda1d1404e820d063e06b428d88e308da020c80f431f85ce0a7465586310892107c0b2802f0ade1d142b684f504be06dc36785d10a62422411e83f082cb112407f844905ce04fc07b854512120a7448c8b6103e60a5c018831f21d60fc420e816503de41ec84a491988920b9c2a2813f119d24561f3820c921304fc14e88cf0add21360e581ee8a8b1124173813f0a8a4054426485996c224244bc8a37167e0414733885903ba39f2426c2e7089204fc2a2884c921b23f40f7484d8892167649683f085cf3204336844905ce0844134884d1aaa243424e85d902ca097c648831f0b392136224884d1219092e12582e8921b1124134825f05ce19b41088c91121a112413485df122340541f846959fee1a52487d015090216b2467c32319210b9e224866d04d2176412f82e70396233c31c849d197215a42aa48cf998615b4467490d863e0fc2173c44901fe09a42ec82e70c7212747d28cb912190b9e22480ff04d20b9c31885990b3624362ef866d1986107c2b78e4919b10b9e13485d30bb2177c10e898f0efa067417348cf919e2306643833f1181242e0908e6a921325e444548ff815e443a47ecab905d523ee0248c9691f3012471a833a91cb012419d48cf853a3f5241ec8cf0b1e20f240ec81d05cd234e055893d16b62cec4e18ccb14662d7415b85f50571220e31c84d121120f4c84982ea833b02bc0ce481d91063aa481383f8833b02fc0ce46ad87e21ab4190478b8e4a3fac627421f968e3a545a4418f819e063a106c449103a230410f8c810f16234c4968407041a23863678227876a089a106c49d01fe24b420385db0ba2320414b856d0ade1db41068a7f0d9e422447188e1010608f486948e386ea0dbc39c81dd1e1d1e2e14b8fe5190213e487580f711c62d84540855915421e2a471c1ef20f6086c10388e19082115c4f744f9852e12742b7832f09f205946ab800b2052213e44183f4843f23046409071109e2134640908d043e2d84260ccbb1bed04fe14b813e87ab31640ed423d8c7208f41ea84c109a1234e6e08b608f17234c4c58bfd142629dc5d28061010a04146b1421f86460ccc13487130ec2087c3c5484f8c721274319884f0add23064608469089e22ba460c8c108ae2faa454c32f07e11bae2cb86ea906b0edc375481d853a18dc3098fd50ba217342fb881d1069227e66d8b62912b16845fa47d58faa3082449cbb1020a291a448c1b90179223e68182ec8fab1f5460b4883818642c2437c0df07ed218e194855f1ab5216e6618c4490b33f946408d84909f13e4426c9bf04d120d62b48dbd07e120867fb8d02903f160437589d0903b0a7431b86130bee17447ea849d125a331c31945279936149a40cc67f0d3e3212244cb4d16fe12245c44813891a126c4bb434f8c460d3c4ad89448fcf25842478bba8f572fc422c88c68f471e8c24d848d11c91e8e470848f13951d0e3a1849b091a243a3a1ca9b091e24222cfca8b0f921eaa2c4ca490932240a2c3c6070e5a1cbc37c874289db18845c841678c3e059a209c6f90dc613b42e4841687c3157c2cf434f8b0e335a101c0af040500fe01f8222848f186c26b84ed1a320f82106c5971956413a0cac19511a206542328bd7041a11ac2368195183e2d7c715830b093a1b9470e82c7174630e46908c2e841b11645fd8195832a214c0ca84651492091c235846d08b206541f3820d069e1624209849d058e28e2209c7ad0c3623f451888f914760ad42c384128b13116430d88fb056a292c247884f0b0625a21a7ca27144a28a424e82c6841b091c235846d08b206541f38a2b069e083451c8e2b0616178c3728e1d1bca181c625872d11fe34fc51e420d8c36297447e8a31041a161415a848708272e442f58e1d14bd0d3e22c88fb069e123c525434f856a21342c2861b12d1091e23280fd032a2922106ca5d149a28c42c28e1d0e2a3d0c52f4195832a08341a7861b07ce091c4518843056616247c78166848f21dc0cac46508da083459a83e7048e0d3c10684650bde11ac0ca8aa313ca162430d82b31722) (ReplayFast.packedGroup 6 0x2e42ab89dd08ba27e205cc9d107ce2da405c885f1142265c4c8839513292286374845d13f5217e4ef86e9132502e62f580b88ef7217c3bd845d157d1dee4e889170dd21dec12689a68ef717ac1f3877a90bf2284552439589b60e522abc2af10bd02e62ab80b891432a9c55486e91435219621886a51eb1217e4738b9090bb119442f48518dd223aa1cac5a1071e0e52420c8f5055e2362419c24d136d20a66a4856d15411fee3fd8975091a254a3fdc49b091e2e0a3ecc55f1e511e8662481fc8e2f06e4405448597422f3c5ec85a109091ba685c8d3119fd19a614f86e88c8743140e545f38306190a2f8c5f314aa17c453745f38be617d45f940b98c3e02e21f6c7e9129e283c155854107d916e62dc846b08a220ca2dcc83708b227a2293c1cd047e1222278c1cd03dd120e1f78fce87db2e343f4894f0556136c2d083ed1332149c4ea42ab8fd20aaa1f6c24d0b4216e438c871b0e161a0c4fe8cff144106660cc83ed11e106660cc8a09135627bc4fa89d509b613c20cccd3d03322e2c1268669089a1f6452a8b7709050fb6608897512a625ac48d89831202261c1f6838f0be2120a334cac914422aec54e8acf037a0e3c7924647849a30da244c19d05d512163fd8bd48907136c24241999052232c4328851116a0664420444b924626d41f389d911be163c42e80b9089511e65c68489170d111e07f8a1e8783250449882b115190aa6154894107822a32154cc110f4211ec154847887831e844a389308553191c3348717088e0f0415489451141111e4af896b088e25f2154c3c11142120c09382a914c522865f2844718090f065d88bb907822f0238bcaab156a111c560419984b6049c0cc430d891e1c5a053c30d014d0aae564898317e630345378b9b055628223fdcbcf09b61fea449c5e71142179c5dc8bd511262dbc1c78ca492af0d84113494f98822e9453b8bfd1426262c4a88c1505562b4a278c5a109e125263c2867e8e6f240452c8a6f14e602141c78736928f2c04577894589062c224a0c2b5055a246a49fc26717d11f2e01887cb01ca10fa1a7c94f12921cb4397834e8f8f24cc77787c6927b1a5c65849339a4e0304711492b808a0402494c4e719f109662368258924b03dc07f80310d2e257213bc27710ed174e0c385d29233170440548e389aa143a3f3c7e70932238a48bcfe31439239e2f585ef1489217630e861f10ba116455745d382fe239a125c24b0ba5216654782b11265213e42789b7109e216237fc3130dfe1f7a48ac8a308ba230a244cd2b091124362c58a1492132424091811f1afd24266d081211cad238e245897691c332740908c6291bf255c4de48d3823a3a1a462c6cf044d223e60088d7020a29ea410c0ff104120e64478f7706de37e2125c24b0b1620e2447c37506ce37ea445cd15077d1f063928feb1c8502663e08098905f3a0c23e8e4c8a13030c68445078a12141c79c479d905e1e7461842bb95862c2c15d8a6491072f6c6798bd690b30ad4478479d8b1616445d2430d8f3a2f241868311172d1e76187831116dd07b63c081ed0f39213e15b82b3126120be2c6858b172d13ae2758822904316b45e6481d8bba177c6aa84f89017179468b4805a1ee302a3fdc95f17722aac5b784f117611fde0918ece8fc73a4c46b46af922e1b0a2e9c24b107d0bb66118c1909563002130c8f3142a281c72f89ac8497163c2c988c4841b12ac5bc41ab91de23a447681ab11d5039e64080e682271c9422040e78cda044c073804b01ce43fc106811304c218dc12542618fc6044a125c29b07e10836073826904be09842e985df0422044c073820d0e060fc43fb835700b106662d086ae8227039c87f866d01ce09a42e985df022618e41068c7d05d20bb412581990ff6015442747fb8ade15520c4c56f0311044e33681128fd32ca43f4891a8fef1f741e884bb111e0fe4316862f01b20efa089c0e710422072073c2970226039c3fb819704e21e6c59582c3208600ca3cdc15302aa08cc81a826c83132d840f9416b84ce1b6a073c1130f361fdc0c48b2b02d6065c1de80e7203631aa3fbc29d02261f8e07e8bd28f8f0f4c1fa479b82260a5c1f88197094218e459584d102f20f4c84944ff9ffa1c0c01680c689bf16a40ed43d9913e076a1dac2b7010a36c21b9c5fd1ff63402113c3b506e6089a198c853037a2332089c20d02261e6c26f80550b2e1d142eb85cd0baa31242808331020203941ec800b09eb40ac86144df82260a5c10687e3041a044c3cd84f504ce18e409f82eb2166273c27f84fd20b218a42028bbf09bd13d6089820d052e1e6c27a829d0ada137482c85010c621f8c44144f5841a13d4715479b82260a742b78b6103e618e43cd8fa5052e1f1c62487f720aa202c10082070a891fde2b7863912191f1e0c4820d076e38aa3cdc29d022618e414b820d0f3631243e387e38332444c1c9880507e91f1e2b7890c8f37099c14e856f16c207cc089813f052e083407b8dcd1c56287c362c6c51099020e10383770105151641789e308c62102089c29d07e2044c3a28bd282270a745e985450c4e099c09f8297041a03dc07f8a1f0f363aa425d81131f8a10f23cdc20d0a8a189c07b80ff04ce04fc50f829d0ade0fc414b81ef20f607340e58135018600bc1d2879a8edb00b419d4545853a2f4c410820d053a))) (q (q (ReplayFast.packedGroup 6 0xab42c6814e82cb080c10e4055813205943d385d50c0a2b942ee85cf09ba1384107884b00aa19b40cc846508ba20ca107c59918ba19a44258211052a039408080451b9d07ae5788bd717a22f6c12a853c82cb02642cc820f01ce35243ec821d03d6059211bcd5f04b2119444b882b10ce08dc46a42599abe2ab45b8896117b608de30f82b11f55083e30280990092166410785d50bba173c26e894909c220a4072819518ba212c1088294841f181404c87851dd6083c2af8c81046e1d146aa841b032a355c542800b0d9614fc12742378cd2312482c85ff1142415c1d9800b042340ac09a420f81323bac30280490f0a15b4414837b0cd2312408080e500262cb20ccc21117a105960b28465134a234411b88d482cb26945eb823717b502660b280fd013206646ad855f1ee906660b280fd03320c9c7ba419982ca083c12e80f301f202642ff84dd01fa06646408be9176a1e4481c420f8132059407e819501ce066659680b98abe218204cc60501722e2c0b280fd013219b414484a70b2e16e482682e6813302e40b280fd0c0a0f9c0cc82e70b7214040ca80e701e6083c0cb8d6f07de026205cc165017203cc07c866d01fa181412c85b917160a261448bf9029f26946a1814e84b313dc45d867e817306640ca80e7065a059418e876101e619fc19380fd07ce083c0cb8047113a02e2107cde51b1220c41e6820f0aae1ba42bd88828173181412c82a901720f32154c4a1032e35bc25a804709910966301893c82cb0aac26e81650bfe096416e82a91c7d0b7612c8f748557059433688db04b20f9c5c58289134a17ac3f38b90829f17ac0a742898d6e11944f0425982ca19b43a2825d04b20a2426e8d5b0a02157c314862d0c6232143e3833e8513059433682590e8a27445c588db07ce178c1448e2b20ea351c5c88431107617ac35e9079161d0a260b2866d0e8a27445c588db07ce3ebc3f5425982ca0ca481b83230e8a097412c85ff09ba0dac81c8be884b30594194903706461d14336825d07ce096430084050d420a24717903885130ccc1918c85103213dc45d425997163ebc4e888db1722181c48f872f04b10986575817f112d08465248bdb0dd22f5a0b2c1990c0a0f9c0b28745032a039c6828de50b72175402a86070e5a2e2c2f1828913a610c472889a90b121ba42484199842206520b3ca4908ca214a0b2c16504c20664629828912b2059c16e82aa85130a24722891c85bb039c2438d5f0e2a0c2c70e86b91b1d0aae155861f172217042f7880b0372266a155ca23135a17bc0dc84ec82cf2564474894d158a059c535419992b2314c1558d47129a2eb45be8d5f0bde181c39a866f0e561a8c39686f911b638ac18584f303320b740e890648557236c155861f12b22e442e085ef148228ac4818a6b0e02266a155c95911b62b145478a23123a2a7c4d685510e0217bc2e38b90855318643148c9684c30594130819501ce09d430f82891abe31241f08de513a2053a144c2af056223ca0a7c14f172109d6556846510cd09860b28405032a039c07b832901fe19fc27c4199951e219c48e8b93135905960cc816504be080404d8fe504c106665968165032a039c2ef825f179a32ca0b2c1650332039400b809d00560804130c98d1752285c4479003010a38620cccb2d01ee05960cc82610552026c08b8101051218640b2827485530984596427585960a7c13a4289931a2ea450b888f05120a9a13ac77b201a3d5a130c11702660aa41308274854f021470b427595ae263460c888f0512049c72342618332045c09982a91e4603fc3e48dd901ce03fc1f6826112b237641558b7d129a1d0c4a8825b0a92181c396872b0d561a8c153827503d606ec0db88211a8d0fb66ec83ed04c323bc3e9872d0c46300c13043ed92b237641558b7d0f4625343a189510a921114303872d0e66120c33c86930372093469981e5054a31a2155cdd917162e442a887aa85530664791886301cd0a2661a81b9142d06ae78e8ef503a6376a0cccf2303320aac4ac8479184e2e2c14481ab10920fb442d41998556180c22582a91892045c0cc42a9896e0b2c0ca8a0f201a0bb46a082a8889703fc791867f01ce0ca428086290c5a178429385ad0b4a07fc81e848885570aac2258c490202072c020856703dd112e79182ab01fe191c24e8567184e07cc7a042ab9e46045c1558c49033338d40e5836b089627443f4885b0be212144a7889303310aae791863901ce1c344568821203a35f440f81bb0e6e20f442d85f10ff6253c62c82ab09b6143c341871b1e251c363868c4904011c3679180e703d6026c30180ff115a0ca4410867f0a024074017858100ca07fc1b580c31c861c3439bc7e911de210442888ec8e1b20f442d85f10ff6253c62c82ab0f52136c38686831c7a143c4cc8737147d20f65c58dd90fd72e444a887eb0f451ade35b8583107902b60568e6c917702cc05480b5016e32247e781ee88f32e1c23c81b90f45212e6248dcf1096080e101853e90772e442f5883a9143165c26e88fb0a01217e057853e9097087410d8599008a3232323c483190116e62cb864709f90a262dc8288890b12145ea4833917a22ec45f86e910951d2e3bc874a8ef73ab45898ead10650e3e5cb8c09071e30b2323ccef0ad9155e2c78646872b11ac81640b987ce2e2c5b489d10ef6) (ReplayFast.packedGroup 6 0x7f42b480e7053e183c4b985d10b3907f66408fe504ce15a4073829f042a07f42e8853907f6089c0cf821f096e27240d58823111a06e48504215990215a4624884c83fb24b448841ab9d66369c0f08edc81a3095c681408d811a02ee07e8448813b3c347b281dd1c050236046903701ce0a7c04e86350c1a1ab4015884c813b027482c8597193102760739037065e10741f886331266331c1e983f5015e13c2046c0e7053e099c7f28c81013a023407e8ca701e60c7c07c82e70c161cc428085e10a7218c43b980d121120fc405d866b1a4e030c28481fc81a3272444f83f10b52320405d81cb042a03442848a7104021d940d5421589a212a42bd408d81ce0a7c04e8c811fca1624778860b06c20fc43a285970c660eec6e785dd01190276316860d0a0502364e4887b01ce227c2d4819f190203fc375809d096e087c04682151dbd16267f2826701ce0a7c31a8ef10c1616b42c485431b9d162631a85ad01ce169429c8c81013617742c441fd83fa16e22eece351fba2ccc2e3c2cb0b7320e43a68c950a45162631a85ad0b52227c2c489c88b5b165c7d14589813616222d2c49d0dd61f1a2c4ce351fba2ccc1658a710eca3d522c3c7f300c2047c8508e53214515ee64089c9011a15263f982158246047c85090a3042a358a046c887110a21f443f8889011a21e2093c87f102e152409388568abf1d2c77e455784aa342a2a4c845110221a442b85f3102d14f61329006890b174424245279e5e0f2479941ed83da1ffa287c567184e07ca286c55d0c2113e62cc8d38895b18dc1d042cf895a0b3a27bc5fb0c6a1842276c58f18c2392a23cc17f12c90a8623c82a089c3309c2b3877b09b5111e07b844689b716a462c8f6a899310041e644938bca2672248c61f1359122644583f083eb07d41b544858bb6177c63343bf869632bc1df430f89d22c7c189830e890706d410e442d8256144c3cb42cf859e1ee220ac195072b15440b3830905a20e52101c2031c150e5607383e9085a1cac396830901fa18143638d89072a17bc12d89371716120c20a8a0c89071be44f290cf17ad11e663a82c2885b181c2f7842c872b0e5442e8aa288a30e0c20f442d94ca3624233845114721b9452b44178b261c5a184c30903290cce7be850d1e790c262748c530282039c18485ef1bb21b941f48d8886130c240a080e706661b946594333861210b42c2861b0666188c2c286070e5a179420b896108ca20aa216c14101ce10b4372845591a211645fd442d8af62f5a20bcacb04e9100e1f480e686672e444b78961158e2f0a184c0e707d20502130cb0b056a25fa0a0c09902822e641308309013205042f18981118e302c562817f06190c2604c87f884c3059c04c8b0d028305042418479028105960b2822283330c4c20b4141833205040b385e3153e2554130830d1709053e2f186bd0d7e053c21842bd8cde1f120a0c2bd1a8e115419982bd0b22007c1a784030616059c00f9075033e097404c85e3171610b45c8847b0bd2198c6598405083e050431583a9190a1c4c1848edb0f1e36940e98ebb20260a14289811309cd10b64bf846b10550af622a83331026164400f8403061638ac2f18b8b085a2e442e185ed1ba22adc15e8bfa885b24744b6861f0fdd0cce2c88455003e0ccc4a584030626382a199c4550b22007c2f18b8b0666170c1468d5f080610b418986ed155a25844d78bd689070ad4156891c88f3059c42c445582ce0652201c5e30b0e17042df8624861f0c3c598408d88060232225c32f121d0fb612e8b4a87c300b45aa426389ca098a02dc40700b50f163a0880085633dbc528413d856204f20afc15f07890f3624b864483cf10140f34247802a22ea11bc1b9069d06662c88e0882cf02646298167033203f448a80fd127506660b380e70cda02642f18d47046e0f84303872d03322e9c4aa8a9f1c762b2a0ccc09902ce08dc33680e707c2181c0cc872d1a8e178c2c883cd08d625fc5658ac28333306c23588c682cf19b404c8c53048e03f40cc85ef02cd066604c8c53048e03f40cc834316e1066604c80e718a619b412380fd07da181c39686f91716178c225846503322f5c5248aad01e6135c12d868f07fa2eec2018bb30bfa4332225c8a321e623421f6c09918a6091c1d9c0fd1dcd091e073866d01320ecc11b8b9507c2178c30382470e5a255454f8de717090f866f28e1d1bb1091e24e85e30c0e1cb439586f9079a0f841238c4b061638ac22c8a5704b62ada1f0cc131312379c56843cd90562d1443342378cda059c2f78236876719b404c85e314d626044a685ef186638ec3e9872d15962b121a7c62112322e421a1c465112d0cfe19f845908aa223219fccbd11610cce2f18607069e2e4218ec0c320310b760e182948557101419186a106660c8c40c426384c636320d9c5ff207a0e7c10081ff00ca2ccc0d980c30f06438c21b87f485533e9c005428989261e52033c55f00cd09de647877684b306f45e842118af229c41a18768841f3c1479581d11ead053e2df873a813302643c280550f4a0b9c3d3814f0706039a101c45d0ed5053e04c878500aa0b9c3d387a501fa18140ca825d0e2603e4168814f0abe17fc39083371132175c3da82fb03d5053e04c805505a203f40a741eb8c02178422082810015053e5c581eb04ee119443388d5112e)) (q (ReplayFast.packedGroup 6 0x3cca01dc4a306c633ec796904d202a17442ed85df080a03ac24281171cd600ec0068dc500820e241c080511e6a1854797852d084e22ac29b88ae801b0d941d3841100721dfc327865120a211fc18b800d08ee109425b8f3280770d8c67d8c81195a3cbc01d908081a30344372836302520ae67ef8f3281a3128c1b182b9075e3cc41c98f330c7e3a5c23e88b310fe119c22788b5114a12b406842b98c5a340c1e782b91fed0d8e1b18eb90792371448583d98e26444a1e4c363071b43c475c436381ba048c1abc09f1b89037606e8f1f1b8a077477242f780923b8a09cc137027204c474b42d985b23a5a16dc2db1d2d0bbe024803085d7226c0c1881a85cb09340dc8684817b09340dc854d01790b0614e85b701cd0a9674890e081c314a429683df01c10a8e0bb857084df17dc3074181830238120d6c5d90baa17342eb8599035a0ee411142418f3609c2049c0931b9d071e68f90d4835b140431485e0823710ec21e840d030901d60d6890880a717ac7138a0080a319fc8814007803601ac00380510756002a028c01b005a00bc1c6879106c60d9c1624007803601ac31382ef005a00bc12080512202072c28b8ab9038e146c1608d590a0a0bdc1618007046202fc16b8075216a29c480d805311fa2a5c11940518c4e00b401782a300a2410c856868d04620b0480d8a7104660bac1528185143209bc1364051854641c42ea85cd005a00bc17b889f0a0a14c41a0835706020d8c00582cb20564124172811b05860b04676805084832d8c2ea85cd03e609046e482f70a52336a120c1c7058609042da82f68757039c165434f8bee359a173c5f70a19076e2d48b4119be15ac2638b5916a62d9430387330c7a320444f88e30376076a170c29900290b762ef85d105b90b7e00f8b648593080c3f14181925e06046888b06852737d423e8d9084af007c1a74253900a2fc2123c11f024236a210cc7d901cd08562f3842a842317942ca86f90cf210c43df83ab04310806165800a8357414436e842f079216cc62b416d82da06ac41641ff9d4639ec2118e78817702ec0ff820103a21d2c2138d78840336dc2138d7683ff1de40ee81d7196906ae12a8249107d05b6126824910e902ee2af84271cc2372c6bd409d83563f94133860d0c16005414e83890596027429188d503fe22c405d816c83ff1c943c3416d9d4a39d204ec2cb0ac202740b689090af211342d3416d84ae390c437829b1fae080204ec5610ac63f442c0816d013a0b2c484844d0af105b60ff837f02da08061658201089a169c104ce7f0f3d080616580b70af239d40908dde813b16a416588830b4e02720ffc1490a660a6c1dd85a906fe05b40ff820915d907fe0be816d041207fc1008623006e2b8a104c2cb089a220c2d38e7f1f050806165857911c207fc10088951e1a3cfc0e98e0284032be41708ab283ff2fbc5fb8b75175e0ffc1e641fd90da229a0d5c2670c1600542b185610429049e12682551371005607380150596002c1c68fe5190209b41188363084e15e2046c08d1e163d8c0ee8e00811b02346ef81e11df102ee12a8876816f155c6708afa811b077c0f18db2802b02ec6408fe5002a039c14f808d015202cc0cd8027016a071c05982c918da07bc2ae80b70b0e1d443a9875f18f61d3a05bc0790eae15243ba408d9902099c073829f002a17dc046860f0c5a18bc31a8cbf016e138c49285e1005e106c46281aa816f0054073829f0bee183c31a887a811b039c14f80151fca099c2fb860d011a03dc07f87c90bc202dc09380e7190217dc07b80ff0f92178420d86ef080e1b3c1f883bd12e6171c5d5907b1a25049e073829f002a099c7f2860d011a17dc07b80ff0f92178405b86ef01ee03fc3e485e1080e106420d8c8101ce049c26886cf03fa25cc1de866b0b8e02fc0ff41fd8bc2106407387c6824f02c4379835b0526037c3d981ff0b8d02de64080e7016e067c53884bf0596242409340b7880e106407f8c8101ce1f1c4b986cf0f32272453882cb016e242444640b78de605b40ff86fb192a3a8443e408d81ce0a7c30680151fca099c43d855d0bee1b6c71a8c490a663204073808d016e127c7e5863304021b3c1de85c6835b32543a640b78db6320407387c71c6a31243188fdd0a32150c0b285dc811b312464080e714e202dc046849f1f9618cc4e48201077a082464a8888811b039c25f80b7165e29c40558c4904a6023431985811f6a09544898b2305be222205bc86915b2113456d408d84a62cbc0558631172a05947da824913910056073801519020b2c005838d046208441b14015811a091c04680e7053e005405b80a90c1a15a465383f4802b0234013801518e602dc05482470ad2112c1fa408d83fa023417380e7053e06b413380fd0db60cd430483b7124d0b9e04682e7190215a44ab42e7990215a407385a9113e076c6d58a7105ce3e121ddd07b04350b9e78681df1ec907f604682e703f90cbe31a8fa4863f005c3b642e781ce0a7c2b4903711f2107417388ff09e10b9e2b490370e8e0edc362421f8ab2151c2a98c24842b38d4624892883570b2c25b819f043e29c40d58f091ef213ac7c041fd811a07f464085691c6a0d7c1138c49039615a42d483d883fb023464082670ad2039c14f81fd0c6a182425b8539044e0b2c538821f1e123e040f08dfe83fb) (ReplayFast.packedGroup 6 0x3cb400080c9026e130c1b180dd006a01dc797836f1baa194432a9099095e062c0c881571e663cac1e987e51e2a021c78f407786f2315201ac035019233ec1d383b701123f1c32f8f33095e0642038c04d010200042508124809b01746e2800d1e5a04dc00081431d2e01c473582290842032402684c306c6132c7dc8f331e620e1c0af847d1e5e08943ad83d1032501c61b1815b09963ccc5b5867120b6425c23e8fb91e6101760068fbb1e59003600680c901960e346e2405187a2200a006c13701ba0034735805100ba00f674b803d0002130c1b1837500e21c246ea83a71e6219541e784af0ffa3ae4265911304521804183839d087501460068e6b026e0144797836700ee0e9c1d48d3b1e6101de01e836301ba01c402ec1f71b8901460a18eb9001a39ac01e81370002130c1b18051074e022432f84af031605640ab8f331e5610e40ba405182863ae403d803d026e0004261836301ba017404486590cbe19cc257818b014a05640ab8f331e560f741ce87e504863cc43c6834c801b00342108427084a3cbc79983dd007a04dc00084c306c601dc1d3805080ef0f74000803d026e130c1b1805d00a3022432f84af120a036c75c400d800200f409b80510daa197c00680891e5e0e9c02ec3a9073a3cc2028c1370002130c1b18fef095e339c4828e9702863ae2006c2f106ce00f426183631ba60d241a2906d1e66141405283cb1e62132c79b8eb90d0e3c7c1058ce51e2900061b180dd013e0d940008f2d001a014409b805d074e0ec4719803d00e237141c081f71e5e39ac21380770112197432c90230356339c16d8f3280ef027c1b1836500a204dc02e83a7001a0ec471980011e5a00f40388dc507023cbc06e81f71cd6109c05080cb0b463ae436a81431fde0a8a038cdd501921c1a02ec1090019014600680dd00a20ec429f405181ba0d5c719800d079e0004796809f06ca01441bf8f2f05e203241b180dd1dca0fdc1d3807103720c62028c05d0aa9003606e80d103ee155406e80d103ee3714798809f06ca0d8c1bf8f2f001a38cc0d3842108460142006cf31013e0dfc79783c300023cb406e80d103ee371401c804d00ee0d9403c800d026e05240a38eb91d2e033c3bf8a1102a6193c799867507a605dc11280c4801b011400681a501a33cc40008f2d013e0d941b18e6b01a20dfc1c48f2f1b8a109c01c81a720da38cc36a86d71fde195c673877f1d2e051475c40d181a201042aa40d19cd6034421084251e6600341cb87bc81a339ac79880011e5a027c1b283630aaa0e04797906d0da21b5484c8fef19ce3a5c06881370286051c75c8e33007a032c29740d186c6027c1b283811e5e41b436a8fef19ce3a5c00689348003027c1b28363070a0de46e28f2f000239ac21380d11e62069c8368e330daa43ac7f78147054503466e28f2f1cd6109c0a881088003037400083af01a1000604f83d91d720de479783851b8a0d941b18f31000205bc0d48137028e03ec7198f33034e0f4c3f841a982de0d8c8758e33034e108421185711e65000600680e50092040406e809f07063cd400883d91d723a5c0a983791e5e3cc41e183851b8a033c1b28363026e03ec79983d302ee031411287f1000103ee21180fb0321063601d8dc4825315bc5b08f34813f00345e9809f01ba110a04fc60501ba04a41d0862d0c5e18dc03684211e66027c796836301ba33ec01c8375029a3ae42448ea9008a05240c6414d898a2bfc3bf4129801a21ea04fc00d10f6108404f8f2f025237140a8814c82e70694735415186c60ee41d78e33070e3cc20a6c09f1e5e0dbc006836301ba40bc17d8f31070e41b471986d501ae05842578eb9026e06441f98f328253012406e806881f7418c836409f801a03ec6398049013d03ee006804905f20cdc34d84a7039e0be46c1409f85f23542036c06d1b8900ee06e809e801b0374006803b1e5a04a479882f301f61b341f98f331e5e10441b18367084611c45a081e71d7103ee01d81291e6203ec1b28f2d05e610441b184210e2a0534719803d07520c5c36485750dba195c8368dd51e5e0e046e24129801a042606e80d081f70d8c25b82b881c71dc4799403b801a037401d80d1879e0fda01dc03b070a37141b2800d01ba36b479784111e62034479983d307ed034617a8363084611c41c38eb901ae38ca01dc3f1001b33ec01d80d11e5e20d41e8805b0946037467d8f2d202a17442ed85df080a184c656839b020e1e1c6e28d051e6a0ac4008800d1ff206a47998fe701c500362e88613080a39ac07d8109001a3ae2084c1291e66038e176841504a5034602d83a708220d8c11e8eb9064a3cb480a836705e2101423880d11e660f8c25c815102f205cc0bb828b1d2e39ac0718427021219c433b847f0aee0c5420a8472864b08f475c841106c60ee41d78e331e620bd41928fbb1b8a0dbc1c38471084201421c3c36f034d0c961d78f31047a3ae420880dd1cd60c941b68f3506de0e1c6e24325884e0bd41b1847120da3ccc36a83d3097a3fbc0b982a399ce3a5a11ec03b19f620d411e41a7834e375211ec3631e5a405420281290c7e08a47998e971cd610947408dd281a31b3c79783671682109c2118e6b00a30a8c799403b8c5a104406e80d11d7200ec7dd8325075e37147988051047a3cba028c36301ba0dbc17a84710886)))) (q (q (q (ReplayFast.packedGroup 6 0x31e3c4806904ba180420284410c920be41ee900f0672005c810821d0476338c0bc83e4802f1014642859f01ea005a01fc78900d209743008405021e0894024803f011e1a5c19c8031036a31c48758220811f023c17d80c6844b101411282358c56107a112c0fd1c560574300840503d625cc073863a83d7120c0b2408fa0e231e4005406984ba01a464285990f123602034c62b058e175464781ad0b320974202841f0646355c005806900be07ac140827f06b2192467181790f12415c2a1808f04ee07ec6be40698016101401a805fa0e23f040344035801617540f582810599005e00b810f0c02387c1bd822513b610341be805f006a143c29e4225844a19b483a4225802e043c3008e1f06f60df4206805f0cda00d40cf82710a79005e016801701ee23920a1c8230a9a0602012c2470285005e00b806b081a043c132802d004a00ac3008c911ffe387c3e583e107ba2a141d281ad2071082e26a853b082d07de2fe8a4e83cf1f3460041d99cca108c7314185830a1b4a05dc1cd0175073e404907f09a106ae2b18766830b0f7438885611fc1050e6c281231cb5025e3ef85c90285025604a8135012d03be0c280ef19ed069e2588222829f175c860892c800f001c810409f81321eac22a8b2d196610540d383e7029e0cfc0d584590ec6027c07e829710a906ae07e8c2a829f161430d8b91029e17b445880fd0cda25b457684cd10ee116457e41a99766125c5bc41a7965a03f40d384591056123c22c88b6834f25b42478be6834b03f4109419992fe25b4255897682e72054408882702e620920c8c4d5022d063e5b1824d1c9d063615a86b30999062e6d181211cb105de3f980bb03f905ce12a8e5482df05bc0b9417582ea05dc75b81df1d7905de0ea81d11d9505d67578eab03b23ad20b9c80f105a060c41b416f8ba61d2446e416385d621aa0a3c5f904ce0a6436d814706e615a20afcdaf06ea3bea09dc2b30b2619e409d8c5e82b3268c4ae41578b22125c189841282a7007c303412584aa049203bc5830a8201da0a8c2ad10c90536830905e828f174420282e10c25050e24b8198819b126c066413984d61052068c0ef01a104de2728c7680e305dc038412986520aaa020c0410c8d044e2058112824b16342de40cd8b2a033208bc4970dfd042e1b285448213184407dc2991dfe276c00a40ed8b1a0a22074c59b05a224ac11140e38b52316426d8f1103a23d22053c335014e31647c540dd8aba3ca206dc66d072900ee2b1803a81a7157413740d184fa045a065c98d142e02145d440c981322d92052c3210675028658b8c230306263204fc0ff104200bc6a8400d81b20032043c1bd00010206321800080f738044698ed280ef168412a85ca80e310d48414035817200d2036c1ef046a016a01ac06d007600d2036d0d10b52016e02d806d1c2a0774788406d83c6077c6df405b9ed637ac0f08f02809b026462c84de80870964524403b8bf200ec02180e51c3d010e096862d009a140c27e832d008602a433f404d8076276c096862d009a0e2c196832707a60fdc054867f09f9013601d812d0c5a341c27e403d88be148a01dc12d0c5a0de4281403581323162006c3bd0f661dca000c03d1e5e00d40008cfb00b6003424e8e2b083e17442ef840707361e1c2aa400d807639ac01a8f2d001a33546e28375009a01c475c405b807a3cbc1e8803b1cd600d4796800d0002130c1b186550966016c036835b084238ac66a8dc506ea11d40068001007a3cbc1ad8c7d00aa04a2036c03d1e5e00d40068001060624b471a405b807a3cbc1bf83810aa900ee01e8f2f19f6016c01680e901d600ec2aa805d87a20dfc345405b806a3cb406e805b06ca0dd4036405b80ba3a5c03b818d1d7200d4796800d0002130c1b180dd009a195425787fd1c6601e4022853f0202016c4b8826880ef000403b84cb1e6501de02e8e9706c603745b58fef0caa0d5c038c00d00020d8c06e8cfb1baa38cc26786f51f4a14fa02ec63f00ba3ccc0b18425007a3cbc01a8f2d0002130c1b180dd1d720d1c6e28039009a0534327865520a212bc085818f04d60b540ca405d801a333a026c0390efd00f601a8f2d001a0004261836306ce00f4208849d083e03ac0268e6b084e423c37390510356339c16c8f32809b000401e849d006a107c0758e2b08223cb4178836706c608a475c847101c500f6006803d1c6601140b9804d000200d47968367084e01741f48b4080bb040c02680dd001a00f471986f50b360d040008cfb1f8e10f201ec04d006a3cb41b38341001a0004261836307d200f47358427168210f425a84cb02623ae402e8e96809b0374006853f1c660d0400084c306c600f47358427009a149c2658eb900ba333c74b405d9c621ff201ec0351e5a0d9c006800106c633546e28dd50c9e1b746e98f33099605dc0768eb9027200f2026c00d006a3cb41b3800109860d8c21386df0daa12cc0a08474801b00d4796800d1c66052475c81471d2e054c000813709860d8c0268dc50072033c0c586890ca60dd4031404d801a38cc02280dd0dee00347198045000203747978727006a3cb40068e3302923ae40a38e9702a604dc00084c306c6037478f80d303161a248428dd31e660f4c1fa83891e0d00d601a8fbb1b8900d677281dd1e3d00360388e97009a3ae402e8dc5001a) (ReplayFast.packedGroup 6 0x39c016808381860c741ac85ae805b0be481b80331c220d7426e802c8067337412e80e720e2053414a831d006501ae00682f919ba0974073808300d6043c07887930696178418e800a80d740dc17c8cdd00d610dc0478c828107003404180e500d5020e0068019021e020c38782f906ba09742ed85d50a4a024681b81ee81070be40248fea8033003417c8113005640dc17c8cdd04ba00640358437011e1782035c7930182045200cc02705f20974035801901fa039c05886f3033e0d741ad8fb7029e2efa00cc02b176a03a417c802700320cec5da85970036312482a814b077e1c7c1ac8263207a015a035c06b0e3a006417c8cdd04ba43742f0841b0676026414c8be90056039c04880e90ef501ae17c8cdd04ba039c041835d03860a44019806a8107006417c8cdd04ba039c1eb831d00160a5414781c30105024600c82f919ba097407382c300be178403580c1063a0b3c16e808385320d7c46b8c8501320cea035c02b004e006417c8cdd04ba0d741ad81c3143e0a4419d82990132235a02fd0a31b3900b607b831e803700ac00c80a51769003612e800d005e00a4016801b06020c0c182805f0016024202fc00d060a0c0c00d802d005200bc12e806b0106017c048c7d70b3e0d82041c301005e097414184f50e49015e1ae9021010500363898cdd04ba039c1e886cf0e3e320406c8033001a020c02b80b5038a438c21b810f1aa61474018824507ea0244599408384ba146428d843721c5015e06c83d107f202543678e2b0e261c7c06c80e707a23204019800d00ae0a6412e862d0c62042c0628111096a19f487184d105ba1abc0c987a1008a020a085ce2b00fa01e404140958e261b3c06c83d105320254062880d08c211b43ae8e2b0eb1025638986cf0e3e039c1e88c810066003412e80b30222438c0e1851f0a4a3844361843301ce03e4391813302f5015e1e8825d0f661e24062811121c6070c28f86c3008a015a006c71301b20034073812b0e3e025402c82630e7a411425384a11d1502561e880e702561c4c04a827f0e3e3204367803319ba09742238c970a2207ba04ac71301b2039c140827f19020a6407c86a71e2e015202bc7b30445015646b81ef00aa15ba006c3d101ce04ac13f871f19021b3c019825d0216003402280590d862ce404a400d87a21c7c14c801900ae0034655410b8e3e14540f74033874a40846c58281058609b4085823302b62f84019410b828a05c4120803281b332041e880d90216093c810410b8216320438f86cf01ce097436590e3086e01740f7410b81b202bc0548c810e3e1b3c389829904ba070c28d851f0d86007407c8eed0f42020e041810a810f16640d682a8806b04a460c815d02be021c4fb88b714b606f45818129183200d45a38eff024a301c6058119177600fc2298be682bf296c0de8b03181e304c03b8c16810f296c0de8129010e3062094c129180e11ac45b41298132302c09480db160504a604c8c0b182e0a3408c82550fa62eec39a80fd0cde04a2092c0dd024904a60af8976806b0d943f088b71f2611b42348457177630646038be7198618d42028c7d1b9a38ac58181e91816034c1918c17181e3ee412a8abd055a395452d869f006a04a20f4cc7d13b638ac31a84e9053217e46ee81471ffa080208ccb8b182e09542c5811903d225da08ccc170a9a304c12a8119157a224416889f683d30ad485486bd02bf133445b4125810e27da08ccc17170a34d42c5812481f7163c0c190f503e9021e5818c17010e301c2c78249116e061c07d8445033e33446698d2281f70acc1248087180e2dec35e858f01fa2eec10985e7171610c2043c24901f6021c30b40fb84920a6452d80fb181e01dc60940fb916e163c77f80fb168e14cc2ae8061181606e40f486910df23204279830b02bd021e63e8087181e157460581b91ded021e3898be7116e296c0828087023239ca0dec26b040a306416081fb037a303a102c26b072a026460541fb853a0b040404119823202fc1e341ed837a214a065c187178501fe6a480fd019612043c0876f0fb61eec0f6807e81970ca407e8d4901fe03dc33f874510c629fc2d48c59142e311c065824d1c810286050819f0ef63b220fac6bd0f8907ae2f386d8836f0abc276419d856e082a092c54d0626104c38c8124827f0674116413b8b0638b207ac5e519d5031e0dc80c681c7038c20a8593040a06e433688db088a095a071c0fd01b608145fc8415003e084c2c98236818f04ec83c4069983a06f4530403f81fa00fc18d86e5002e10141c183791f7643ac1f6814104d203dc70e87030776173c2fc829f027e32440db81fb19d20f5201fc7150c62414a00bc0fd007e19b4372825d080a0504063841f21760c2c38980e300d231b400b40e38c0218a40b2821d1aae07ec005904b050210fa034c15d18221b94034825d0c02321426985a918b2159c613879d03ea1fec7c883c116360e3a063c03f0dca180420286310c5607aa01fc06904ba1804202803f0c52166c64280c72026038c27386971c560fc2071c03f04ba18a46368446818f00fc2cd862900d2097420280c7151633041f840c780d200fc0ae859b098e159407e814101c500fe07f80f50f12324401f825d018e321407a811389ca1c7a01fc03f0c0232a207ac25d018e00fc3008112818f00fc06384050469)) (q (ReplayFast.packedGroup 6 0x2ada054c2cb0152148c22985788153067c05440a78596067c15d80a7015341d476840a79fbe434448440a58dca0fa425b40a18bea09e204fc08f07d2027c20a86e50e8a22e204fc3e90dca235c6118453180102467428ed1023a37fa047c15d0dca0fa4048866d01fa027c25b808e812b3acc746847d1d6102461f483eb01fa03fc7e7815d0cda067c31d897320ea09c2047c2ed0141021e04c84150c0a039c00d829f118e2d843f640838bee18d408440459dfe011203ec469003501e60dc8210802b002c00a406d8622006a032c1b920650156005801500aa38aa02cc26b0329015e03f800a80ab0b843068146803701f44a180e715c2016402a806516c601e45a9801b0c6a015c64090710c66121c44680ab00310166073800b14e2039c005805505c2015c00d85f90106268444680e700fa12fc02c80ab03462cd42f3806d14fa2a54483807902fe103c34c406d81ce01f425f806d011e021a036c0e700fa01640558b4315ba24e403c817f00da2d4a047c07d01ce2b841cc8942810f01f400580e7144a23dc517817f0279020e2eb84ff040101f600580e70036015c02a8fd114e20b2c64082308037002c0738ae1003601f45a985e514722d8c12a858b21ae2a6200dc1a5003501f6032807980ae41f402a401b96920b5403280550156250c0c1801b16a603745b189c9031e03ec0cf8cd08037060c00d8495015601b65b1806b996e19bc07a406580b22d6200dc2b5003501660058a3916be2d8c073807715c1015e5b180e700ae0954570405780ae1664073800b14e22d4c2f2859b0b02006c5938a9921aa125c5de891e80af272402b8b5301ce063c0dc800b14e20b2c77c40578b2e0fc402a8b6301ce063c0058a71059601142d48cdb1ec901565b280c9001625e2029c61d091e10c2026c20917ea211c2838332808b157431a89db05c20b9a019cf81098a3b4a017c49f035a1f42016c09f005a002c07e86e5028100b60058153003e026401682030b8617041f484651dce045c44b402d8132080c15f866d17b62f2c578802d055a09d2016c2550b16007c0a985bf0bc61e52013c0e313fd004e0938ecc8017002c3898299002603242b7401b81ce2b8200cc58b0bca09540c6401380260064640801b004e07bc62e8e390392166c42f40278036004c00c815d00164104624801703b5006e0058013003205747d88c8101fa1e945a9801b0e7e07bc0dd8c5d0b36227c2d480a71f16014c187401b8026006c640800b004e176c2e7889f00d9009e00c87a504ba03e4005801302ba31b400d87d703b5004e00d825d00320574636801301fa03e43e180270fae2262013c5ff03860384131401380320574013801317a5009e005801902ba09745b2814100361c1463685ff1902009c5df8c91038613946ae40278b36088c022810101d604d40f782390ef9006e640815d00160b7c0f9401982ba002c073818f16ca007c04c8f0116a606e44e4401382ba005c460400d837230d2005cc810e26002c14c8013001a089c00c80271956039c316863100363782013c00b001a089c00987130532039c655862d0c621ce400dc56f013232e43bd401980160034389829906ce089c0738cab0ade166404c877b0e72378a009cc810c521c4c14c800b001a0b5c1628369195607ca005c013001a097400c85ff00361374389829905020a140058a850d2e02645f4841b11f6024c40680590366098a00dc0190bfe40dc009825d01ce006c01390710092039436d841b0bc210b42cf402780360a642b7400b8baa43041ed800a803700641d6800d026e17fc81b801304ba2d840c484c1050a14ac67480b5004d006600c8569206e087c009800d00360a14260401b803215a40484019a06e004c00c801b0e260a14026401b853213dc07286ac80271c4c14c80130ada004c3898299001a09742ff801b005a438c0e18513005d009e34b8026805f012412e856f18da233c0438fc9192624f2016c29901ce17fc13f856f063a13745f08530804f324436d401b801a1c4c009802701e6097407e80490bfe0a6481b801b0d2e1b6c04c880d00b21e0c0328262803709742eb82a10036438a013c0490bfe0a6481b80e7004e23e4080809909ba3f243bd82c2804f01242ff825d01ee106c00d829502560a842cf401b8bfe09740e1839f0a261e4486185e0802740dc006825d002617fc09b801b03e61a5c013903701ce012477180fd192201f403c80a90166066c10380250e9d009e34b8f290db6352c648859b0f11006e009825d0022006c7948049004e23e407b841b21d6415c2cf40279e5203f407980e90669006e00f80130bfe1c4c14c903701ce2d843bd8cbf09ba0b0c2cb893e80271c4c14c800d04ba039c00d812b050609fc013873f113201240094027805a32a4013402d81fa039c095804901ee19fc17f85d501ce40dc2638d4b076e1c8c0128054804f03f487590371f72362c17e85e080370244389825d050e00b40e48027005e06c400d841b0bc23ee4005402d8e260a1c024800d0532097405a80c30382430400986971922226200ec7af039100660ae856c801b01ac00c800d05f2039c016801d02560bba00ec00d05f2039c12e8cdd003201ac047808306ba40dc019829500ae147c00e82f905ee0d72047c02d05f240dc0198cdd04ba01243c5402d85f21b3c17c8cdd04ba) (ReplayFast.packedGroup 6 0xa600885f91bba00c4047802901fe367c38a862f06fe04b2018c031002217e46ee840500aa0be404281a080ab330c00880310bf237743ee8201080a1c5431783a1025a099c392805c806300442fc8ddd080a0d540fb835900621c54317862b074204b4133868a806300442fc8ddd06b210141aa80f701fe00a466182cb21822db40598c65087e12f41fd805518f900a601887ad078a17e46618011080a03fc07b8ddd009235942f0825f103a00a42b940858182432467840318f5a0f142fc834f01a6157426e862d0c4e24fc27d40178f12120c01840118022005c1e2800a802f015c008c15d0cda002400b80fd02ba042400b815d001a00d42f2800b01fa101400b80ff02ba04ac04780f101ee1874214867b010a320c269880b00221ec408740858c56013c045871480b705042de404b856602c2017c05b07de02142cc802f009602d427c8164816b16640b0822280b715b4042859901d616a40d3805a801b003401340858ace03ac2d4804100b50196200811680930e7410040478a66054c02385f707f605e407e8049008e054c1bc808f0a6617dc1fd8b57002233a42718cfc809301241e98533008e054c2fb83fb1f8501260248533008e054c2fb83fb0022019417c908d080a04b43e58fbf1d52189c6a990c880cb14cc02381530bee3eec1fd80b5006a0214032869509460edc4f9819e810b3ee42bf4065810a039c299804702a617dc1fd8064810b02d47dd80351f720214062815f1dae11f474740c59b0e11f46d240b58a66011c0a985f707f63aa409840859b4e057c76c4065904604fc0c04047808e0ca4073800b02e214cc14f8146808f00242a68153002214cc5b0838506f2011c01f80d9010a077c0f089a3026e3f9408a8065020a35ea042c153070a0de402380fd007e03640088533134604dc7f2811500ca201c082813d03b1011e04780c7070a00241858047016a06e404280fd0189021606680850dc2199c1da81e31ad105c605481790a9a00220b3c09900b20214013415382a605e40b8816682f30ca4454417182820ca40b8415382a60ca40b381718a9a15046144167986614ec61e41578a66309c1fd85fb02ae29b42a68a6682af150429d8a6882a714cc0a989db05c2185a0a9c1530221051e7dd907102ce004430b8115028e055c6f883d105f242340d08ff51b9a10140b8871d08721f2c7dc8d53006a37cc010829282e310146e684cb099e2d446a987ca82cf185c08a8fbb1bee006c3fb8f710996133c846800b16a1018e1b2806281c70d9407140dd86ca037206dc36501b5006e1b7801a82bf0dc400d415b86ea006a0abc36d00350186030801a82a7151c00d414f8aa6006a0a6c4630035052e1b3801a828f0ddc00d414588b6006a0a0c559003504fe2a5801a813b0a6404e413d899604fa03fc3c500fd04e62a082e4826b002c074412b806a123c02c4129884e3a1a093c423084a09ea092cf5f1d4e11f47b0411d9d9641ac75b850b17e9046626681148013002461a40578012015a006c009001901fe004807e822b002446b41138012079a088c009187d043e0048c3a821b0024270410b80120f02084c009109d0406004879c81f7002444740f980121dea079c0091c4103c60048a0481d7002462c40e980124032072c0091821038e004846e81bb002423940db801211d206cc00917f903260048b6e818f00245d240c58012262a05ac009142502c60048b1681530024623409980122ea204bc00915ad02260048c00810f0024611407980122f72032c00914ed0166004898c809f0024622402d801229ea013c009142d007e1f48b36801302640048ee7018a0ecc004c009028203f420a8009004e0d0c016872d0dc61be400f8096804f00245b880270cda316c5784027805a1cbc2f1804f006900260138415003e00b439686f90cda00242c2861b0bc6021c047870b18fe0c2c1f482130862135c2be805908ba098202cc415003e00b439686f90cda1c2c2c2800909ae31fc185857d010e023c53a4027810e002416883e9082a19b4016872f010e023c1098b8b1312310c0548b108013036c01380e30162009c07184c30011009e5fc84e90bc6021c248802709861054016872d0926275c0478213140610c2013c0870012023c7c440098012009c07e802d0e66192c396855100b22bc40ab8aea80b3154402c8ba702ae2f6a02cc0591f36275a02ccbf902ae2edc4f2801300f1009e2a880fd17f2009c39686071f1217042df8059082d009e0138605053e2fe42f180590862004c68d4059827236ea013c593121900260138087016a021c18480c70012237406483e912410026063805917f223cc184802d0e6a19bc39986930e5a19e437c801f0b2606e43df8def001241e412480650f6e18842778211042e079401c80cf0112136411786610219031e184802d0e6a19bc396801f01b2031c18480dd0932279206ec491010e00b43968bf909d2178c21883e912b10366578849913720326016872d126e2a3a062c141011e021a05ac08f028102c61f4808681570dfc21e404b80822cac6b7817901ce065c661804b2166100c358816711ae171411f8f168153179435440a784aa0a92052cd9508fa381a04fceff17e9021e0058086811f027c66180a507d2023c3728fe501fa0f1401a80a70152066412987d5095641d42f2858b061a))) (q (q (ReplayFast.packedGroup 6 0x2902062c0c5000101b6022806d01d5044607e809e820f003400881070d76101c20f403f830e117c05440138372004a014c029007d009e0148026802700a40094083805236d2004c0830011043e0c28008821b00a40b9410b805205ba01dc03b001104260148e8882030cbc00440fb805207f204ec09d001103e601482ba81eb00a42bc40f380522fe2078c029104501ce014807281db00a437940eb80521d52074c0290ed1039e014852281cb00a43a640dda0fa002206cc02910d903561fd800881a7276c00440d19fa20022066ceff0011032e096800881930e8c00440c78c1e0022062c60d0011030e31a8008817b182c00440b98c12002205bc5fb001102d62fc8008816717dc00440b180522baa057c02915f902a60148af0814300a4165409f8052067a04cc02910e1025e0148876812700a4439408b8aba0022044c5610011021e2b18008810b00a44dc4081805220b203ec029145501e60148b1480eb00a4586406f80522c3a033c02916150076809801c80c700a40a1405d8012276c04f405b8052148202cc02900620b2a02bc063159a037202ac14d00fa2f0a027c011002b005400040498012000417088c3002205345e140438b1a016a005c0290062292457880431786002c451869d1559010e014800900622924005842115e20ad4000801511463bfc0828043008a09cc34086bf21c22f6a022c0290b4d007e00485990c6a00040d580148017002c2478034801701245e58009176600ec005800900522ecc01d8af1056a0eac2d38bdb04aa050487086c10c96007c02288830b75007e014801f033e3b02024c02915e22f6c45180350c3a006201ec009005217e42eb8201009207e421d402f9c1e383423e8d968053330c00440018e2600240008cc3059500060148001039a00bc1074001801200f40178561005206bc02a8000807b0eac640802f1bf900a60048cc30596030c057802907f2002405f802f0052013c2fb82c10ac233d43088f6d007a18b47ab816d03c6069c6f640559eda0754782404f8012013c31b82e8809f00a405f8cf5007a0cc4040403f90ee095446a403d805e434401f402f8012330c017803182ba0022017c029057600bc2bc8011007a169a017c0290576114c291401b8036052c0ad8dfa803737e400d8f768053002431a8ca2804f082405b8124803f2bc40658162801b0024243862f19860044251849d094a00d430e80270c1e17442fb84b7033e007c0068b571a6e41d4014802f006212ac46d8b0b183627fc15e80f480633b7476485b51dbd00be610845311a900a630e8afd17ea2ffc5c08bf113e22de45f685e50a6a0944076401380263c02013c0090c5e328c0138389005100b60048cc3002500a60048cc3094a12740cf80270c5e0e8c25180110c56106401680ad16ae35c484f8f17005100b6004860b0c5e009c1d180110c5600b40688d710182390a016c009094600d41ce84a5004e106400f809b1986182c315849d033e18bc1d1801102ba099c07b80ff096e390c3e080c10a1206d409780750a4605b40924027801218bc0138613002217ec7f285f71986129424e819f0946320437883610e3a00a60048cc3033e05da00fc41d083e18c480a80d50a86088a006c009078a0fc2004c01f00220024006878500fe2b946aa801504d1003600f800900fe015c00680f9053e00a4664402780220052004c01f01fa009c0168059001a042c08080090bca04ac072847b0cde0454006817f01e60b8a016c00d016100a60068134804f009c004801f011e053a013c027003e023c2b74027801a007c0478011001603a416580151ed90036336800d022a007c008808908a6021a006c01f002218e4073849d039e03f4089807f0012023c08a80fb005a003405480410a861534013804f003e0044044809704b600a401786a50142074c6bd402f89ae179437c8c9f199a31fa014c1d103ba086c8808d78804f35dc730821b03ae440472e400d803e03f402c80e7011e026403f809b004e0034153401f803e02a40738079005215042a681110012045405c844d011100a602a80790bce00a4013802f006202a202ac01f01ce015407580b9011201e4226811480ab00a400480a9004e093404b8891009d00c607281b7012d00be00f821308060172014c02f005201e404c801f04320024054854d0062012e200803480630f34027402f803e00bc1644029803e039c1f482c8803f02a403c801f0256179c027810b02761af402c80b101e6046200fc029006202a400f80790132025c0588055004e125c2f3804b009e04ec35e87c502fa039410a864103d6199c1288db913fa04442ff80270016003403381151a46021a02ac0b1012e039415684970bce0154662401f812e02a4018800b00de03ac2d482d101f20434696801e80df002c682800905a2013c05e8026803f165c00f4031812e00c405840558a6615343d28008806300b4018805500bb0174064848b00690176246803480ab0b2c0748029053e34bc07990d480630b2c074802900620b4407c81c680630b2c07482130062024c14f83e90ade2d847b6403181f2009c326804e805302a42c1804e802300a4018801101ce0b2c0748115053e32040308dec807f43240374031802210141aa8029007e023c088807f0012159c61380fd013600c40958027033a0162018c1671915) (ReplayFast.packedGroup 6 0x15e02a8867055a013c0048533014d00be017805580da32040278061029a00cc12a8dde80a30534463404f803e053446a40038006027201fc003007d007600e80c88003000c000404d80060cf2023c01d194d01160018c488083000c022403b803a0a6a01cc01d019500ce00180a8805f000c451402b80062f42013c003149100960018bd6803f000c5ed401d818a0022009c0870011001e009800680130024018801d20f6039c050801f0962086c028401f8062002407380a10119007686881ee802f00c435a4015800602a412a8bda8017000c005401180ee30ba006ca6500ce01dc60f4009802a00c40068011002e034c00480d5003e1734080800301a6028400e80250bce1134057805d01ea2dcc6a28a57156e06a40a840258006028402285a911063e1200ec0030a9a150400e844d1789005e00180170152117c03340178062003400b8ac301f20ab40128a6517da095437e40258076006e0018bc30bce084c0188a650f9e436200bc003042600340c3845f176e005c01d8aad17960ab403540178062000c5d98aad0d3a2922008c00d00220054018801701a60334016801b02ae007408280311fca3984012804100bd009687881e11af500762a0805c80373f9473e811f02423b2c8788de8802f004400b808500ea00b40934017802200b4001801b1796179400b401b8bce005c22f8c1a802f000c10980310b16153478081b91336435c4d6401580060052008c0030022005600a80d300a9004e12680e48023000c01d801101521134057401181e600ec018802d0022266c4f880e50dfa26b2008c03b002200ec00b8fe50025005e001844d1491004e00180a1020a39d422680448023295c55b864d17f5003601880a1000e4344046400795aa01e2001c0310006130c0888003000e004432d4007809e00340478003098602840088007002e004c22880ad006a101c20484ab06d604945ff8255015d005e0038003002203d42558034800f013c00180a100223f9400380e7009e028400180111fca001c22980f4800f005c0038090802f130c00884111da2001c6ff80cf00260e0c7bc8fe50072006c02b4013801a004c06380330ba2011c20f4007801a004c1c483851e8e031a001c011002a000c07c80070026004400b80c70ba23f944968047070a009407340178006004407a8013019203e424e8007022a0074228838900e2343c05f80ba800f000c07c849d002203d400980070226013420f85d1080e031c02080fd01da1e1c05d4003802200540068011002e004c0648bf5011e0284208800307060dfc1c4845117da00d42038fe507de0dac015890900e6132c06b80fd004e03b41dd8d371f2e038c37386dd105e04840528dc7005e06fc701402b802e00444584003801a004c0088411018e174420f8fe5009a011c1c2807b1d0e380476980e3019e0554373805720a2000a00bc0a10022005c0278fe50037023c008801b06fe16ac104401b801a004c06385d1083e0de402381291ef9005e0508011093a005c08a801d0036011c0158383002900ae0088f7d1fca04a200dc49d0142005c08a801d002600444968fe50ba2031c68780bf0056006c1c480ba8057004c064801b9902006a00ec0130022423408784071259005e00384cb022600ac1044013809e03140098017071603fc7e640178022030c027808f0b56189c044832b0636005c04080f70836178427287c91fd60b4a00bc031002e03dc027832b0c4e022420d80c501fa0c6c02680111fca004c061801d005a07fc06c8062802f01fc027831b0656189c044862d01ee106c00b407f8026013c062862d034e0e2a031c11d1d89004e009802b87a2041a009c04f011e030c1a982d3009e0d4c1a88007011e01fc0188627018a030c04480110172138c05e802b04be178401a84b70722106c07e809b002641ec0998063012a02640ef8ec31d8e38a48578ebe813312dc76e854f0131018e03182070215004e003817500c603c4009810a817b013c3178158817300c406280890c5a138c10e907b01c102de3c78dae813b039c022845f01f1013600384bb0099000604e8000816740fc000409f817a0002044c0b9000102061338000809b013c1c1808f010202dc7de80110452001c2d480fd01da0734026408181aa0422036c0310755014671b8842800f0204044804f01be020404483930166001c028803102360052003c0810112027c1e88d0300da00c408083ab000d01b604080891fe6022c01680dd00620eac036815b1bbd03760168001010202247f982c3013e144404580b3006200541d580ef02d6378473b8f5b0242039a04fc08101120e4c059809f0062046a04fc0810112005204cc20d171d020605980c70186027c04082d10211020604080b3018e030c0884081823202a405980c701ba03ec04080790256117c04c412b849a049e0dc854d1e01020622f8080823302cc06380c301ba084c0be811913ca0acc83c86bd17962f6c4f081b90a9a317a08cc0b3018e030c07d821302fa03cc05980c701ba04642f3802d024d046622f824a81bb18b406e40fb8166031c061821302fa2f0c2f380fb023227fc1248c210b1e049e5c58b9e82330acc4ff40fb8166031c061806681b302bc07d80d908f1045606184d082270044404404d81420132005c00b12c1013602680e901ea049c65040838106)) (q (ReplayFast.packedGroup 5 0x446194001800a23540028003000214ec26a802f0016117c61083e9000d00160018001000a00c4006801304aa162c00585e508be0024007801b1585003e01783e912aa0ad4266803500a61af2004c00b0a7613540224005805e002c29d84d5012e117c03383e9006a019405840018006000400480050062025c006c85300ee2342002c00f024600140188033004e01dc01240058062117c006853b09aa00c4068804b022e0014058807d0b3604e40424005800a00542cd80f2802b00c4520807717450026001853b09aa00c4000800f00f2007c53c8665142a00ec003c03500ca2e9a001c001187a004c614854d000601bc01588cd001e048c00282b3141600ec01a8c3909922e72002c54d04aa162c01b4003802600ac0378c29119a261424c8c3d0ab60062000c0070002130c01880031bbe00a400380050059001e0178001098600c400e8dab2052016c003803f0fe5001e017801d006236ac02440058002130c01880170006377c0178005002e00042618031000608c400e8009013e41dc023809304aa2322002c0170002130c018800308be00546ef4001805e00c400e8001016a0014003801701f208c483b8dc700d2377c12a8066800f00c40508005118600c407c802c800b00bc00080390a6600c400e8043000e00141f480230042005c02880bf018212d42d8822b07060dfc01a804f1b42377c6c98df91bfe1ca46fd4023805e00c401e80390a6602d400e8f171b5641cc6bf83fd009a0102002c0010086001c02a802f00b200746bf8d7b000a008a02ac16900a300c4864404f80620104200804d802600c407480eb0322020a003c02f003a013c02680050146004c01780390062007407480eb09aa014400380e5037202da028c013006203ac02080390a66040404180458096045a002c013006206ec0e580e901d6011400281491dda0392026c02f0026047c08180b500620fa486d8081009a010407580830626062a027c10300b200b6017804f006200744848db303a2371c0e5804502923bb4016404f8062377c059805e808700bc000842101b61b9c828804280932334023c03103da00a46e14043805e02d4018801d0142039c11880431afe41dc1988dc6808700bc01880e7014200e4210810319ce364c05584b52149000601880090142010c0738000808700c405080090002010422680f4800308c40004013802600be018802f00820534073402f80aa025c02a8867009e095415690e10d82192c0218897009e0024028856900aa219c156802f0bce187c0368c81046200c4023810d093207c402b80490202210a02bc145005d0146027802f0012022c02b858b00a1) (ReplayFast.packedGroup 0 0x21a200bc00e80030002004c0188a6b00ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27935 : (runProg 6 (evenMask 217) (s27935,get4 s27935 0) p27935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h74 h76 h82 h84 h88 h90 h93 h94 h104 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s27935 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5299 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R (R Z5816 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z6854,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z247,(R Z4842 u76 76),Z247,Z247⟩,⟨Z1373,(R Z5511 u93 93),Z1373,Z1373⟩,⟨Z2316,(R Z6064 u28 28),Z2316,Z2316⟩,⟨Z3456,Z7258,Z3456,Z3456⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4964,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u65 Z1698 65),(R Z5630 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2611 u82 82) u122 122),Z6424,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3783,(R (R Z7520 u82 82) u88 88),Z3783,Z3783⟩⟩,⟨⟨Z771,(R (R Z5046 u63 63) u127 127),Z771,Z771⟩,⟨(R u104 Z1851 104),(R (R Z5729 u109 109) u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2772,Z6757,Z2772,Z2772⟩,⟨Z4248,Z7794,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4744 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5429 u93 93),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2189,(R (R (R Z5851 u63 63) u120 120) u127 127),Z2189,Z2189⟩,⟨(R u62 Z3181 62),Z6919,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4866 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1450,(R Z5542 u93 93),Z1450,Z1450⟩,⟨(R u126 Z2390 126),Z6204,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3534,(R Z7332 u88 88),Z3534,Z3534⟩⟩,⟨⟨(R u44 Z555 44),Z4980,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1744,(R Z5659 u117 117),Z1744,Z1744⟩,⟨Z2656,(R Z6500 u88 88),Z2656,Z2656⟩,⟨Z3832,(R Z7579 u88 88),Z3832,Z3832⟩⟩,⟨⟨Z808,(R (R Z5227 u93 93) u109 109),Z808,Z808⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5748 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2826,Z6784,Z2826,Z2826⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4782 u76 76),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u71 Z1174 71),(R (R Z5463 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2239 u108 108),(R (R Z5869 u117 117) u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3320,(R Z6991 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z331 71),(R Z4887 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1574,(R Z5570 u93 93),Z1574,Z1574⟩,⟨(R (R Z2453 u109 109) u127 127),Z6268,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3617,(R Z7435 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R Z678 u10 10),Z5000,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1765,(R (R Z5679 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u20 Z2673 20),Z6589,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3876,Z7605,Z3876,Z3876⟩⟩,⟨⟨Z954,Z5252,Z954,Z954⟩,⟨Z1977,Z5772,Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z6806,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5491 u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u44 Z2256 44),(R Z5992 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3378,(R (R Z7204 u82 82) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z387,Z4926,Z387,Z387⟩,⟨(R Z1630 u64 64),(R (R Z5597 u63 63) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u121 Z2542 121),Z6348,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3679,(R Z7489 u82 82),Z3679,Z3679⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5020 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1816,(R Z5705 u120 120),Z1816,Z1816⟩,⟨Z2700,Z6712,Z2700,Z2700⟩,⟨(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7702 u88 88),(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩,⟨⟨(R u20 Z986 20),(R Z5274 u120 120),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2023 71),(R (R Z5792 u109 109) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6831 u88 88),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4728 u63 63) u120 120) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1078,Z5305,Z1078,Z1078⟩,⟨(R u121 Z2119 121),(R Z5826 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3104,Z6860,Z3104,Z3104⟩⟩,⟨⟨Z269,(R (R Z4846 u76 76) u120 120),Z269,Z269⟩,⟨Z1384,(R Z5515 u93 93),Z1384,Z1384⟩,⟨(R u62 Z2351 62),Z6092,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3471,Z7276,Z3471,Z3471⟩⟩,⟨⟨Z515,(R Z4968 u93 93),Z515,Z515⟩,⟨(R u65 Z1704 65),Z5636,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z6452 u88 88),Z2620,Z2620⟩,⟨Z3801,(R Z7536 u82 82),Z3801,Z3801⟩⟩,⟨⟨Z779,(R (R (R Z5053 u63 63) u117 117) u127 127),Z779,Z779⟩,⟨(R u104 Z1863 104),Z5733,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u62 Z2781 62),(R Z6765 u82 82),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z4348,Z7801,Z4348,Z4348⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4749 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1135 7),Z5436,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2200,(R (R Z5856 u63 63) u127 127),Z2200,Z2200⟩,⟨(R u126 Z3197 126),(R Z6935 u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4870 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1470,(R (R Z5548 u93 93) u120 120),Z1470,Z1470⟩,⟨Z2401,Z6224,Z2401,Z2401⟩,⟨Z3589,Z7367,Z3589,Z3589⟩⟩,⟨⟨Z620,Z4984,Z620,Z620⟩,⟨Z1752,Z5663,Z1752,Z1752⟩,⟨Z2661,(R Z6524 u88 88),Z2661,Z2661⟩,⟨Z3854,(R Z7586 u88 88),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5232 u93 93) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1931,(R (R Z5752 u63 63) u127 127),Z1931,Z1931⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6791,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4464⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4804 u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u20 Z1193 20),(R (R Z5472 u63 63) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u44 Z2244 44),Z5902,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3328,Z7175,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4895 u76 76) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1600 u93 93),(R Z5579 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u104 Z2488 104),Z6292,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3632,(R Z7441 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u74 Z689 74),(R Z5004 u109 109),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1789,(R (R Z5692 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2677,Z6600,Z2677,Z2677⟩,⟨Z3881,Z7632,Z3881,Z3881⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5257 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),Z5777,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z6810,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4826 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5496 u120 120),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u44 Z2260 44),Z6004,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3386,(R Z7216 u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4931,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5602,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2560,(R (R Z6364 u28 28) u82 82),Z2560,Z2560⟩,⟨Z3729,(R Z7494 u82 82),Z3729,Z3729⟩⟩,⟨⟨(R u71 Z736 71),(R Z5026 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1821,Z5710,Z1821,Z1821⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6717 u82 82),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z4100,(R Z7715 u88 88),Z4100,Z4100⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z5278,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u104 Z2067 104),Z5796,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3018,(R Z6837 u88 88),Z3018,Z3018⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4736 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1086,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1086,Z1086⟩,⟨Z2136,(R (R Z5833 u109 109) u117 117),Z2136,Z2136⟩,⟨(R Z3119 u122 122),Z6867,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z292,(R (R Z4851 u76 76) u109 109),Z292,Z292⟩,⟨Z1391,(R Z5523 u93 93),Z1391,Z1391⟩,⟨(R u62 Z2360 62),Z6176,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3509,(R Z7308 u82 82),Z3509,Z3509⟩⟩,⟨⟨Z538,(R Z4972 u93 93),Z538,Z538⟩,⟨Z1726,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1726,Z1726⟩,⟨Z2642,Z6468,Z2642,Z2642⟩,⟨Z3823,(R Z7566 u82 82),Z3823,Z3823⟩⟩,⟨⟨Z787,Z5211,Z787,Z787⟩,⟨Z1885,Z5738,Z1885,Z1885⟩,⟨(R u62 Z2789 62),(R Z6769 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R (R Z4366 u63 63) u127 127),Z7842,(R (R Z4366 u63 63) u127 127),(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4774 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1145 7),Z5447,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2208,(R Z5860 u120 120),Z2208,Z2208⟩,⟨(R u126 Z3207 126),(R Z6957 u82 82),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1510 62),(R Z5552 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2426 u63 63),(R Z6240 u82 82),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3595,(R Z7405 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4989,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1757,Z5667,Z1757,Z1757⟩,⟨Z2665,(R Z6536 u28 28),Z2665,Z2665⟩,⟨Z3861,(R Z7591 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z853 65),Z5238,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1954 104),Z5759,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6796 u28 28) u82 82),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4811 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1197,Z5476,Z1197,Z1197⟩,⟨(R u44 Z2248 44),Z5956,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3352,(R Z7188 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1604 u127 127),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2503 u108 108),(R Z6305 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3644,Z7458,Z3644,Z3644⟩⟩,⟨⟨Z705,(R Z5009 u120 120),Z705,Z705⟩,⟨Z1794,Z5696,Z1794,Z1794⟩,⟨(R u20 Z2681 20),Z6644,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨(R Z3992 u76 76),(R Z7641 u88 88),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩,⟨⟨(R u20 Z971 20),(R Z5264 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5782 u63 63) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2956 121),Z6816,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4832 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1360,(R (R Z5502 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u44 Z2264 44),Z6028,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3424,(R Z7227 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z428 65),Z4935,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1663 1),(R (R Z5616 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R Z6380 u82 82),Z2585,Z2585⟩,⟨Z3739,(R Z7503 u82 82),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z745 71),(R Z5030 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1828,(R (R Z5716 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2722,Z6722,Z2722,Z2722⟩,⟨(R (R Z4120 u63 63) u127 127),(R Z7752 u28 28),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨Z1041,(R (R Z5284 u63 63) u127 127),Z1041,Z1041⟩,⟨(R (R u104 Z2077 104) u120 120),(R (R Z5806 u63 63) u127 127),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u57 Z3032 57),(R Z6841 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4740 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,(R Z5419 u93 93),Z1102,Z1102⟩,⟨(R u74 Z2169 74),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3124,Z6905,Z3124,Z3124⟩⟩,⟨⟨Z296,(R Z4859 u76 76),Z296,Z296⟩,⟨(R u90 Z1424 90),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2367 62),(R Z6192 u88 88),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3522,Z7323,Z3522,Z3522⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4976 u93 93) u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1735,Z5653,Z1735,Z1735⟩,⟨Z2647,Z6492,Z2647,Z2647⟩,⟨Z3827,Z7572,Z3827,Z3827⟩⟩,⟨⟨Z804,Z5220,Z804,Z804⟩,⟨Z1895,(R (R Z5742 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u126 Z2816 126),(R Z6779 u82 82),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4778 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1167 71),(R (R Z5453 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2233,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2233,Z2233⟩,⟨(R u126 Z3306 126),Z6976,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4883 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1553,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1553,Z1553⟩,⟨(R Z2449 u109 109),(R Z6252 u88 88),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3613,(R Z7413 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z654,(R Z4994 u109 109),Z654,Z654⟩,⟨Z1761,Z5673,Z1761,Z1761⟩,⟨Z2669,(R Z6568 u28 28),Z2669,Z2669⟩,⟨Z3868,Z7598,Z3868,Z3868⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5246 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 Z1963 104),(R Z5766 u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2900 u64 64),(R Z6800 u82 82),(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4816 u76 76) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,(R Z5486 u109 109),Z1235,Z1235⟩,⟨(R u44 Z2252 44),(R Z5976 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3372,Z7194,Z3372,Z3372⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4922,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1609,Z5588,Z1609,Z1609⟩,⟨(R u57 Z2516 57),Z6316,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3661,Z7471,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z714 7),Z5014,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1808,(R (R Z5701 u63 63) u127 127),Z1808,Z1808⟩,⟨(R u20 Z2685 20),Z6668,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨(R Z4012 u76 76),(R (R Z7695 u28 28) u88 88),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R u20 Z977 20),Z5268,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2018 71),(R Z5786 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),Z6822,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4640 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4838 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5507 u63 63) u120 120) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2304,(R Z6048 u82 82),Z2304,Z2304⟩,⟨Z3443,(R Z7241 u88 88),Z3443,Z3443⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4955,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u65 Z1689 65),(R Z5621 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,(R Z6408 u88 88),Z2598,Z2598⟩,⟨Z3776,(R (R Z7513 u82 82) u88 88),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z751 71),Z5036,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1845 104),(R (R Z5724 u63 63) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2735,Z6751,Z2735,Z2735⟩,⟨Z4218,Z7773,Z4218,Z4218⟩⟩,⟨⟨Z1049,Z5293,Z1049,Z1049⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5812 u117 117),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u121 Z3047 121),Z6848,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5300 u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R Z5818 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u127 127),Z6855,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z265,(R Z4843 u76 76),Z265,Z265⟩,⟨Z1374,(R Z5512 u93 93),Z1374,Z1374⟩,⟨Z2318,Z6068,Z2318,Z2318⟩,⟨Z3458,Z7259,Z3458,Z3458⟩⟩,⟨⟨Z493,(R (R Z4965 u63 63) u127 127),Z493,Z493⟩,⟨(R u65 Z1700 65),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2612 u82 82) u122 122),Z6428,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3784,(R (R Z7521 u82 82) u88 88),Z3784,Z3784⟩⟩,⟨⟨Z774,Z5049,Z774,Z774⟩,⟨(R u104 Z1856 104),(R Z5730 u109 109),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u62 Z2774 62),Z6761,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨(R (R Z4252 u63 63) u127 127),Z7795,(R (R Z4252 u63 63) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4745 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u44 Z2194 44),(R (R Z5852 u63 63) u127 127),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u62 Z3193 62),Z6920,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1459,(R Z5544 u93 93),Z1459,Z1459⟩,⟨(R u126 Z2391 126),Z6208,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3572,(R Z7333 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u44 Z564 44),Z4981,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1746,(R Z5660 u120 120),Z1746,Z1746⟩,⟨Z2658,(R Z6504 u88 88),Z2658,Z2658⟩,⟨Z3833,(R Z7581 u88 88),Z3833,Z3833⟩⟩,⟨⟨(R Z809 u76 76),(R Z5229 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2828,Z6785,Z2828,Z2828⟩,Z4432⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1175 71),Z5464,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2240 u108 108),(R (R (R (R Z5870 u63 63) u117 117) u120 120) u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3322,Z7016,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1577 u63 63),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,Z6272,Z2454,Z2454⟩,⟨Z3618,(R Z7436 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z5001 u63 63) u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1773,(R Z5682 u109 109),Z1773,Z1773⟩,⟨Z2674,Z6592,Z2674,Z2674⟩,⟨Z3877,Z7615,Z3877,Z3877⟩⟩,⟨⟨Z958,(R Z5254 u117 117),Z958,Z958⟩,⟨(R u7 Z1990 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z6807 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4823 u76 76) u93 93) u120 120),Z163,Z163⟩,⟨(R u121 Z1276 121),Z5492,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2257 44),Z5993,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3382,(R Z7208 u82 82),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),Z4928,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5598,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6352 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,(R (R Z7490 u82 82) u88 88),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z723 7),(R Z5021 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1817,(R (R (R Z5706 u63 63) u120 120) u127 127),Z1817,Z1817⟩,⟨Z2706,Z6714,Z2706,Z2706⟩,⟨(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7703 u88 88),(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨(R u20 Z989 20),Z5275,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 Z2057 104),(R (R Z5793 u109 109) u120 120),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6832 u88 88),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4664 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4730 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,(R (R Z5306 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3106,Z6861,Z3106,Z3106⟩⟩,⟨⟨Z270,(R Z4847 u76 76),Z270,Z270⟩,⟨Z1388,(R (R Z5517 u93 93) u117 117),Z1388,Z1388⟩,⟨(R u62 Z2354 62),Z6095,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3472,Z7277,Z3472,Z3472⟩⟩,⟨⟨Z518,(R Z4969 u93 93),Z518,Z518⟩,⟨Z1712,(R (R Z5637 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2623,(R Z6456 u28 28),Z2623,Z2623⟩,⟨Z3803,(R Z7537 u82 82),Z3803,Z3803⟩⟩,⟨⟨Z780,(R Z5054 u120 120),Z780,Z780⟩,⟨(R Z1868 u108 108),(R Z5734 u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 Z2783 62),Z6766,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨(R Z4356 u117 117),Z7817,(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1137 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2202,(R (R Z5857 u117 117) u120 120),Z2202,Z2202⟩,⟨(R u126 Z3198 126),Z6944,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4871 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1472,(R Z5549 u93 93),Z1472,Z1472⟩,⟨Z2402,Z6228,Z2402,Z2402⟩,⟨Z3591,(R Z7398 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z621,Z4985,Z621,Z621⟩,⟨Z1753,(R Z5664 u109 109),Z1753,Z1753⟩,⟨Z2662,(R Z6528 u88 88),Z2662,Z2662⟩,⟨Z3858,(R Z7588 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z823 1),(R Z5233 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1942,Z5754,Z1942,Z1942⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6793 u82 82),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z4806 u76 76),Z88,Z88⟩,⟨(R u20 Z1194 20),(R Z5473 u109 109),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u44 Z2245 44),Z5906,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3335,(R Z7178 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z336 7),(R Z4896 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u104 Z2489 104),(R Z6296 u82 82),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3633,(R Z7442 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u74 Z691 74),Z5005,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1790,Z5693,Z1790,Z1790⟩,⟨Z2678,Z6604,Z2678,Z2678⟩,⟨Z3907,(R Z7634 u88 88),Z3907,Z3907⟩⟩,⟨⟨(R Z967 u84 84),(R Z5260 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2948 57),Z6811,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4614⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4828 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1341,(R (R Z5498 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u44 Z2261 44),Z6008,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3388,(R Z7217 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4932,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5607 u63 63) u127 127),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2576,(R Z6368 u82 82),Z2576,Z2576⟩,⟨Z3732,(R Z7499 u82 82),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z739 71),Z5027,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨(R Z2716 u84 84),Z6718,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R Z4108 u117 117),(R Z7732 u88 88),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z1023,Z5279,Z1023,Z1023⟩,⟨(R u104 Z2069 104),Z5800,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z3020 57),(R Z6838 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4680 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4737 u76 76) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1087,(R Z5310 u120 120),Z1087,Z1087⟩,⟨(R u44 Z2138 44),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6868,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z293,(R Z4852 u76 76),Z293,Z293⟩,⟨Z1392,(R Z5525 u93 93),Z1392,Z1392⟩,⟨(R u62 Z2362 62),(R Z6180 u82 82),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3512,(R (R Z7309 u82 82) u88 88),Z3512,Z3512⟩⟩,⟨⟨(R Z540 u76 76),(R Z4973 u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1729,(R Z5650 u120 120),Z1729,Z1729⟩,⟨Z2643,Z6472,Z2643,Z2643⟩,⟨Z3824,(R Z7567 u88 88),Z3824,Z3824⟩⟩,⟨⟨Z788,Z5212,Z788,Z788⟩,⟨Z1888,(R Z5739 u117 117),Z1888,Z1888⟩,⟨(R u62 Z2790 62),Z6770,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R (R Z4368 u63 63) u127 127),Z7852,(R (R Z4368 u63 63) u127 127),(R (R Z4368 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z35,(R Z4775 u76 76),Z35,Z35⟩,⟨(R u7 Z1146 7),(R Z5450 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2226,(R (R (R Z5861 u63 63) u120 120) u127 127),Z2226,Z2226⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6961 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4876 u76 76) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 Z1515 62),(R (R Z5555 u93 93) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2427 u63 63),Z6244,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3596,(R Z7408 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4990 u63 63) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1758,Z5670,Z1758,Z1758⟩,⟨Z2666,(R Z6544 u28 28),Z2666,Z2666⟩,⟨Z3862,(R Z7594 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z854 65),Z5240,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,(R (R Z5760 u63 63) u127 127),Z1957,Z1957⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6797 u82 82),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4516⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z1199 20),(R Z5478 u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u44 Z2249 44),Z5964,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3353,(R Z7191 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4901 u76 76) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5584 u93 93) u120 120),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2507,(R Z6307 u88 88),Z2507,Z2507⟩,⟨Z3645,Z7459,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z707 7),Z5010,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1797,(R (R Z5697 u63 63) u127 127),Z1797,Z1797⟩,⟨(R u20 Z2682 20),Z6648,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7650 u28 28),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨(R u20 Z973 20),(R Z5265 u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5783 u117 117) u120 120),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2957 121),Z6817,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4628 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4833 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1362 u28 28),(R Z5504 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2266 44),Z6036,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3425,(R (R Z7238 u28 28) u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4936 u63 63) u127 127),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u1 Z1666 1),(R Z5617 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2586,(R Z6392 u82 82),Z2586,Z2586⟩,⟨Z3754,(R Z7510 u82 82),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5033 u109 109) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1832 44),Z5719,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2723,Z6724,Z2723,Z2723⟩,⟨(R Z4197 u93 93),(R Z7757 u28 28),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩,⟨⟨Z1044,(R (R Z5288 u109 109) u117 117),Z1044,Z1044⟩,⟨(R u104 Z2078 104),Z5809,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z3033 57),(R Z6842 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4741 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z5421 u93 93),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u74 Z2171 74),(R (R Z5842 u63 63) u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6906 u88 88),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z297,(R Z4861 u76 76),Z297,Z297⟩,⟨Z1427,(R (R Z5534 u93 93) u109 109),Z1427,Z1427⟩,⟨(R u62 Z2368 62),(R Z6196 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3524,Z7325,Z3524,Z3524⟩⟩,⟨⟨Z545,(R Z4977 u93 93),Z545,Z545⟩,⟨Z1740,(R Z5655 u109 109),Z1740,Z1740⟩,⟨Z2649,(R (R Z6495 u28 28) u88 88),Z2649,Z2649⟩,⟨Z3828,Z7575,Z3828,Z3828⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5221 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1897,Z5745,Z1897,Z1897⟩,⟨(R u126 Z2818 126),Z6780,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4412 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4779 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),Z5457,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2236 u108 108),(R Z5866 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6980,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4884 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1554,(R (R Z5564 u93 93) u109 109),Z1554,Z1554⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6256 u28 28),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3614,Z7417,Z3614,Z3614⟩⟩,⟨⟨Z667,Z4995,Z667,Z667⟩,⟨Z1762,(R Z5676 u117 117),Z1762,Z1762⟩,⟨(R u20 Z2670 20),Z6572,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3873,Z7602,Z3873,Z3873⟩⟩,⟨⟨Z917,Z5247,Z917,Z917⟩,⟨(R u104 Z1965 104),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2903 u40 40) u64 64),(R Z6803 u82 82),(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩,Z4548⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4817 u76 76) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2253 44),Z5980,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3373,Z7200,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z365 71),(R Z4923 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1614,Z5589,Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z6324,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z7477,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z716 7),(R Z5017 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1813,(R (R Z5702 u117 117) u120 120),Z1813,Z1813⟩,⟨(R u20 Z2686 20),Z6672,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨(R (R Z4020 u76 76) u109 109),(R Z7697 u88 88),(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨(R u20 Z980 20),Z5270,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2019 71),(R (R (R Z5787 u63 63) u120 120) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z6828,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4839 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1366 u28 28),(R (R Z5508 u63 63) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2308,Z6052,Z2308,Z2308⟩,⟨Z3445,(R Z7245 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R u74 Z484 74),Z4957,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u65 Z1692 65),(R Z5622 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u122 122),(R Z6412 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3778,(R (R Z7514 u82 82) u88 88),Z3778,Z3778⟩⟩,⟨⟨Z754,(R Z5039 u120 120),Z754,Z754⟩,⟨Z1847,(R Z5725 u109 109),Z1847,Z1847⟩,⟨Z2740,(R Z6753 u88 88),Z2740,Z2740⟩,⟨(R Z4224 u109 109),Z7779,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩,⟨⟨Z1050,(R Z5294 u117 117),Z1050,Z1050⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R (R Z5813 u63 63) u117 117) u127 127),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u121 Z3048 121),Z6849,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4708 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4724 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,Z5301,Z1076,Z1076⟩,⟨(R u121 Z2112 121),(R Z5821 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z6856,Z3071,Z3071⟩⟩,⟨⟨Z267,(R Z4844 u76 76),Z267,Z267⟩,⟨Z1375,(R (R Z5513 u93 93) u109 109),Z1375,Z1375⟩,⟨Z2320,Z6076,Z2320,Z2320⟩,⟨Z3469,Z7262,Z3469,Z3469⟩⟩,⟨⟨Z503,(R Z4966 u93 93),Z503,Z503⟩,⟨(R u65 Z1701 65),Z5632,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6440,Z2613,Z2613⟩,⟨Z3787,(R (R Z7522 u28 28) u82 82),Z3787,Z3787⟩⟩,⟨⟨Z775,(R (R Z5050 u63 63) u127 127),Z775,Z775⟩,⟨(R u104 Z1857 104),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 Z2777 62),Z6762,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z4328,Z7796,Z4328,Z4328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4746 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,Z5431,Z1129,Z1129⟩,⟨(R u44 Z2196 44),(R Z5854 u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6921 u88 88),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4868 u76 76) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1461,(R Z5546 u93 93),Z1461,Z1461⟩,⟨(R u126 Z2393 126),Z6209,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3574,(R (R Z7343 u28 28) u88 88),Z3574,Z3574⟩⟩,⟨⟨Z599,Z4982,Z599,Z599⟩,⟨Z1749,Z5661,Z1749,Z1749⟩,⟨Z2659,(R Z6508 u88 88),Z2659,Z2659⟩,⟨Z3835,(R Z7582 u88 88),Z3835,Z3835⟩⟩,⟨⟨(R Z810 u76 76),(R Z5230 u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5750 u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2848,Z6787,Z2848,Z2848⟩,Z4434⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4801 u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1177 u88 88),Z5468,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2241,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2241,Z2241⟩,⟨Z3324,Z7026,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4891 u76 76) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1578 u63 63),(R (R (R Z5576 u63 63) u93 93) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u44 Z2461 44),Z6284,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3619,(R Z7437 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z680,Z5002,Z680,Z680⟩,⟨Z1787,(R Z5685 u109 109),Z1787,Z1787⟩,⟨(R u20 Z2675 20),Z6595,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3878,Z7630,Z3878,Z3878⟩⟩,⟨⟨Z961,(R Z5255 u120 120),Z961,Z961⟩,⟨(R u7 Z1992 7),Z5774,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R Z6808 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4824 u76 76) u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R (R Z5493 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2258 44),Z5996,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3384,(R Z7212 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4929 u109 109),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1638,(R Z5600 u109 109),Z1638,Z1638⟩,⟨(R u121 Z2548 121),(R Z6356 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R (R Z7491 u28 28) u82 82),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z725 7),Z5022,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,(R (R Z5707 u63 63) u127 127),Z1818,Z1818⟩,⟨(R Z2713 u120 120),Z6715,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z4064,(R Z7704 u88 88),Z4064,Z4064⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5276 u63 63) u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u104 Z2058 104),(R Z5794 u109 109),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6833 u88 88),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4670 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4732 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1081,(R (R Z5307 u117 117) u120 120),Z1081,Z1081⟩,⟨(R u121 Z2125 121),(R Z5830 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3115,Z6863,Z3115,Z3115⟩⟩,⟨⟨Z271,(R (R (R Z4848 u63 63) u76 76) u127 127),Z271,Z271⟩,⟨Z1389,(R Z5519 u93 93),Z1389,Z1389⟩,⟨(R u62 Z2356 62),Z6100,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3501,(R Z7293 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z519,(R Z4970 u93 93),Z519,Z519⟩,⟨Z1723,(R (R Z5642 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2632,Z6460,Z2632,Z2632⟩,⟨Z3805,(R Z7538 u82 82),Z3805,Z3805⟩⟩,⟨⟨Z782,(R (R Z5056 u63 63) u127 127),Z782,Z782⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R u62 Z2786 62),Z6767,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨(R Z4360 u120 120),Z7830,(R Z4360 u120 120),(R Z4360 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4771 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),Z5445,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2206,(R Z5858 u117 117),Z2206,Z2206⟩,⟨(R u126 Z3201 126),(R Z6947 u82 82),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4873 u76 76) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 Z1504 62),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2423,Z6232,Z2423,Z2423⟩,⟨Z3593,(R Z7399 u82 82),Z3593,Z3593⟩⟩,⟨⟨Z625,(R Z4987 u117 117),Z625,Z625⟩,⟨Z1754,Z5665,Z1754,Z1754⟩,⟨Z2663,(R Z6532 u88 88),Z2663,Z2663⟩,⟨Z3859,(R Z7589 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1950 u40 40),Z5756,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6794 u82 82),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4484 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4807 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1195 20),Z5474,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u44 Z2246 44),(R Z5910 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3341,Z7179,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5581 u93 93) u117 117) u120 120),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u104 Z2495 104),Z6300,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3641,(R Z7444 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u74 Z696 74),Z5006,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1791,(R Z5694 u117 117),Z1791,Z1791⟩,⟨(R u20 Z2679 20),Z6628,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3966,(R Z7636 u88 88),Z3966,Z3966⟩⟩,⟨⟨(R Z968 u84 84),Z5261,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5780 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6812,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4829 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1353,(R Z5500 u120 120),Z1353,Z1353⟩,⟨(R u44 Z2262 44),Z6020,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3390,Z7220,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),(R Z4933 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1658 u88 88) u94 94),(R Z5609 u109 109),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨Z2581,(R Z6372 u82 82),Z2581,Z2581⟩,⟨Z3733,(R Z7500 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5028 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u44 Z1826 44),(R Z5713 u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6719,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4112 u120 120),(R Z7739 u28 28),(R Z4112 u120 120),(R Z4112 u120 120)⟩⟩,⟨⟨Z1032,(R Z5282 u120 120),Z1032,Z1032⟩,⟨(R u104 Z2071 104),(R (R Z5801 u63 63) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3021 57),(R Z6839 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4684 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4738 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R (R (R Z5311 u63 63) u120 120) u127 127),Z1088,Z1088⟩,⟨Z2141,(R (R Z5835 u109 109) u120 120),Z2141,Z2141⟩,⟨(R (R Z3121 u108 108) u122 122),Z6883,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z294,(R Z4853 u76 76),Z294,Z294⟩,⟨Z1393,(R Z5527 u93 93),Z1393,Z1393⟩,⟨(R u62 Z2364 62),Z6184,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3515,Z7320,Z3515,Z3515⟩⟩,⟨⟨(R Z541 u76 76),(R Z4974 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1733,(R (R (R Z5651 u63 63) u120 120) u127 127),Z1733,Z1733⟩,⟨Z2645,Z6484,Z2645,Z2645⟩,⟨Z3825,(R Z7568 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z799,(R Z5214 u109 109),Z799,Z799⟩,⟨Z1893,(R Z5740 u120 120),Z1893,Z1893⟩,⟨(R u62 Z2792 62),Z6771,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4369 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4776 u76 76) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),(R Z5451 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2228,(R (R Z5862 u63 63) u127 127),Z2228,Z2228⟩,⟨(R u126 Z3302 126),(R Z6971 u88 88),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4881 u76 76) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 Z1516 62),(R Z5557 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2434,Z6245,Z2434,Z2434⟩,⟨Z3608,(R Z7409 u82 82),Z3608,Z3608⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4991,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1759,(R (R Z5671 u63 63) u127 127),Z1759,Z1759⟩,⟨Z2667,(R Z6548 u28 28),Z2667,Z2667⟩,⟨Z3864,(R Z7595 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u65 Z856 65),Z5241,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1961 104),(R Z5761 u109 109),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2885,(R Z6798 u82 82),Z2885,Z2885⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4813 u76 76) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z1200 20),Z5479,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u44 Z2250 44),Z5968,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3355,(R Z7192 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z4902 u63 63) u76 76) u120 120) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1606,(R (R (R (R Z5585 u63 63) u93 93) u120 120) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z6308 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,Z7466,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5011 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1799,(R Z5699 u120 120),Z1799,Z1799⟩,⟨Z2683,Z6652,Z2683,Z2683⟩,⟨(R Z4000 u76 76),Z7659,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨(R u20 Z974 20),Z5266,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5784 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2958 121),(R Z6818 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4835 u76 76) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2267 44),Z6040,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3427,(R Z7239 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u74 Z473 74),(R Z4952 u93 93),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u1 Z1672 1),Z5618,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2587,(R Z6400 u82 82),Z2587,Z2587⟩,⟨Z3756,(R Z7511 u82 82),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z748 71),(R Z5034 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1833 44),(R Z5722 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2731,Z6748,Z2731,Z2731⟩,⟨Z4208,(R Z7768 u28 28),Z4208,Z4208⟩⟩,⟨⟨Z1046,(R Z5290 u109 109),Z1046,Z1046⟩,⟨(R (R u104 Z2079 104) u120 120),(R (R Z5810 u63 63) u127 127),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u57 Z3034 57),(R Z6845 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4742 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z5424 u93 93),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u74 Z2180 74),(R Z5844 u120 120),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6915,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z298,(R Z4863 u76 76),Z298,Z298⟩,⟨(R u90 Z1433 90),(R Z5540 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2386 126),Z6197,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,Z7326,Z3525,Z3525⟩⟩,⟨⟨Z551,(R (R (R Z4978 u63 63) u93 93) u127 127),Z551,Z551⟩,⟨Z1741,Z5656,Z1741,Z1741⟩,⟨Z2651,(R (R Z6496 u28 28) u88 88),Z2651,Z2651⟩,⟨Z3829,Z7577,Z3829,Z3829⟩⟩,⟨⟨(R Z806 u76 76),(R Z5222 u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1919 u109 109),(R (R Z5746 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6782 u88 88),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4780 u76 76) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),Z5458,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2237 u108 108),(R (R (R Z5867 u63 63) u120 120) u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3318,(R Z6983 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4885 u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1555,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1555,Z1555⟩,⟨(R (R Z2451 u109 109) u127 127),Z6260,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3615,Z7421,Z3615,Z3615⟩⟩,⟨⟨(R Z675 u10 10),(R Z4998 u117 117),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1763,(R Z5677 u120 120),Z1763,Z1763⟩,⟨Z2671,Z6576,Z2671,Z2671⟩,⟨Z3874,Z7603,Z3874,Z3874⟩⟩,⟨⟨(R u20 Z926 20),Z5248,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1966 104),Z5769,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2904 u40 40) u64 64),(R Z6804 u82 82),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩,(R Z4560 u109 109)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4818 u76 76) u93 93) u109 109),Z141,Z141⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5488,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u44 Z2254 44),Z5984,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3375,(R Z7202 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4924,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5590 u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z6328,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3666,Z7486,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z719 7),(R Z5018 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,(R Z5703 u117 117),Z1814,Z1814⟩,⟨Z2694,Z6704,Z2694,Z2694⟩,⟨(R Z4024 u76 76),(R Z7698 u88 88),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨(R u20 Z982 20),Z5272,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2021 71),(R (R Z5788 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),(R (R Z6829 u28 28) u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4645 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4840 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1370,(R Z5509 u93 93),Z1370,Z1370⟩,⟨Z2310,Z6056,Z2310,Z2310⟩,⟨Z3446,(R Z7246 u88 88),Z3446,Z3446⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4959,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u65 Z1694 65),(R (R Z5624 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2608 u82 82) u122 122),Z6416,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3780,(R (R Z7515 u82 82) u88 88),Z3780,Z3780⟩⟩,⟨⟨Z758,Z5040,Z758,Z758⟩,⟨Z1848,(R Z5726 u109 109),Z1848,Z1848⟩,⟨Z2741,(R Z6754 u28 28),Z2741,Z2741⟩,⟨(R Z4240 u117 117),Z7780,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R Z1072 u117 117),Z5296,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,(R Z5814 u120 120),Z2083,Z2083⟩,⟨(R u121 Z3058 121),Z6850,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4712 u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4726 u63 63) u120 120) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1077,(R (R Z5302 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6857,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z268,(R (R Z4845 u76 76) u117 117),Z268,Z268⟩,⟨Z1376,(R Z5514 u93 93),Z1376,Z1376⟩,⟨Z2348,Z6080,Z2348,Z2348⟩,⟨Z3470,Z7263,Z3470,Z3470⟩⟩,⟨⟨Z514,(R Z4967 u93 93),Z514,Z514⟩,⟨(R u65 Z1703 65),(R Z5635 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6448,Z2619,Z2619⟩,⟨Z3789,(R (R Z7529 u28 28) u82 82),Z3789,Z3789⟩⟩,⟨⟨Z777,(R Z5052 u117 117),Z777,Z777⟩,⟨Z1860,Z5732,Z1860,Z1860⟩,⟨(R u62 Z2780 62),Z6764,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R Z4340 u109 109),Z7800,(R Z4340 u109 109),(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4748 u76 76) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1132 7),Z5434,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2198 44),Z5855,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3195 126),(R Z6922 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4869 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1469,(R (R Z5547 u93 93) u117 117),Z1469,Z1469⟩,⟨(R u126 Z2394 126),Z6212,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3575,(R Z7344 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z609,(R Z4983 u109 109),Z609,Z609⟩,⟨Z1750,(R (R Z5662 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2660,(R Z6512 u88 88),Z2660,Z2660⟩,⟨Z3837,(R Z7585 u88 88),Z3837,Z3837⟩⟩,⟨⟨Z811,(R (R Z5231 u93 93) u117 117),Z811,Z811⟩,⟨Z1924,(R (R (R Z5751 u63 63) u120 120) u127 127),Z1924,Z1924⟩,⟨(R Z2850 u63 63),Z6790,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4440 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4803 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1187 20),Z5471,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u44 Z2243 44),(R (R (R Z5872 u63 63) u120 120) u127 127),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3325,(R Z7174 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z334,(R (R (R Z4893 u63 63) u76 76) u127 127),Z334,Z334⟩,⟨(R Z1579 u63 63),(R (R Z5577 u93 93) u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u104 Z2482 104),Z6288,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3620,(R Z7438 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u74 Z683 74),Z5003,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1788,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1788,Z1788⟩,⟨(R u20 Z2676 20),Z6596,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3879,Z7631,Z3879,Z3879⟩⟩,⟨⟨(R Z964 u84 84),Z5256,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5776 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),Z6809,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4598⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5494,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u44 Z2259 44),Z6000,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3385,(R Z7213 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4930,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5601,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2556 u117 117),(R (R Z6360 u82 82) u88 88),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3725,(R Z7492 u82 82),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z733 71),Z5023,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u44 Z1820 44),(R Z5709 u109 109),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6716,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z4069,(R Z7705 u88 88),Z4069,Z4069⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z5277 u109 109),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u104 Z2061 104),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6836 u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4672 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4734 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,(R Z5308 u117 117),Z1082,Z1082⟩,⟨(R Z2131 u109 109),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6866,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z287,(R Z4850 u76 76),Z287,Z287⟩,⟨Z1390,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1390,Z1390⟩,⟨(R u62 Z2358 62),Z6172,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3505,Z7300,Z3505,Z3505⟩⟩,⟨⟨Z535,(R (R Z4971 u93 93) u109 109),Z535,Z535⟩,⟨Z1724,(R (R Z5646 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2635,Z6464,Z2635,Z2635⟩,⟨Z3806,(R Z7539 u82 82),Z3806,Z3806⟩⟩,⟨⟨Z783,(R Z5208 u93 93),Z783,Z783⟩,⟨Z1879,(R (R Z5737 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u62 Z2787 62),(R Z6768 u88 88),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z4364,Z7831,Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4772 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1143 7),(R Z5446 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2207,Z2207⟩,⟨(R u126 Z3202 126),(R Z6950 u82 82),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4874 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1509 62),(R (R Z5551 u93 93) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2425 u63 63),Z6236,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3594,(R (R Z7400 u82 82) u88 88),Z3594,Z3594⟩⟩,⟨⟨(R Z646 u93 93),(R Z4988 u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1755,Z5666,Z1755,Z1755⟩,⟨Z2664,(R Z6533 u28 28),Z2664,Z2664⟩,⟨Z3860,(R Z7590 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z851 65),Z5235,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1951 104),(R Z5758 u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6795 u82 82) u88 88),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4488⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4810 u76 76) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1196,Z5475,Z1196,Z1196⟩,⟨(R u44 Z2247 44),Z5930,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3351,Z7185,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5582 u93 93) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u104 Z2500 104),Z6304,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3642,(R Z7451 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z702 u94 94),(R Z5008 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1793,(R Z5695 u120 120),Z1793,Z1793⟩,⟨Z2680,Z6632,Z2680,Z2680⟩,⟨(R Z3984 u76 76),(R Z7637 u88 88),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z969,Z5262,Z969,Z969⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5781,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2955 121),Z6815,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,(R (R Z4830 u76 76) u109 109),Z194,Z194⟩,⟨Z1358,Z5501,Z1358,Z1358⟩,⟨(R u44 Z2263 44),Z6024,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3422,Z7224,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z427 65),(R Z4934 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1659,Z5615,Z1659,Z1659⟩,⟨Z2582,(R Z6376 u82 82),Z2582,Z2582⟩,⟨Z3738,(R (R Z7501 u82 82) u88 88),Z3738,Z3738⟩⟩,⟨⟨(R u71 Z742 71),(R Z5029 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1827 44),Z5715,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6720 u88 88),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z4116,(R Z7741 u28 28),Z4116,Z4116⟩⟩,⟨⟨Z1038,Z5283,Z1038,Z1038⟩,⟨(R u104 Z2074 104),(R Z5804 u120 120),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3022 57),(R Z6840 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4739 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,(R (R Z5312 u63 63) u127 127),Z1098,Z1098⟩,⟨(R Z2161 u10 10),(R (R (R (R Z5836 u63 63) u109 109) u120 120) u127 127),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6903 u82 82),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z295,(R (R (R Z4858 u63 63) u76 76) u127 127),Z295,Z295⟩,⟨(R u90 Z1421 90),(R (R Z5529 u93 93) u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2365 62),Z6188,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3519,(R Z7322 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4975 u93 93) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1734,(R (R Z5652 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2646,Z6488,Z2646,Z2646⟩,⟨Z3826,Z7569,Z3826,Z3826⟩⟩,⟨⟨Z800,(R Z5218 u117 117),Z800,Z800⟩,⟨Z1894,Z5741,Z1894,Z1894⟩,⟨(R u126 Z2815 126),Z6772,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4777 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1149 7),Z5452,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2230,(R (R Z5863 u117 117) u120 120),Z2230,Z2230⟩,⟨(R u126 Z3303 126),Z6973,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 Z1520 62),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6248,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3610,(R Z7412 u88 88),Z3610,Z3610⟩⟩,⟨⟨Z652,Z4992,Z652,Z652⟩,⟨Z1760,(R Z5672 u109 109),Z1760,Z1760⟩,⟨Z2668,(R Z6560 u28 28),Z2668,Z2668⟩,⟨Z3866,(R Z7596 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R Z859 u82 82),Z5245,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u104 Z1962 104),(R (R Z5764 u109 109) u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2899 u40 40) u64 64),(R Z6799 u82 82),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4814 u76 76) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z1201 20),(R (R Z5480 u63 63) u127 127),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u44 Z2251 44),Z5972,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3359,Z7193,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1608,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1608,Z1608⟩,⟨(R u57 Z2512 57),(R Z6312 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,Z7468,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z713 7),(R Z5013 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,Z5700,Z1805,Z1805⟩,⟨(R u20 Z2684 20),Z6664,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨(R Z4004 u76 76),(R (R Z7688 u28 28) u88 88),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z5267 u63 63) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2016 71),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),Z6820,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5506 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2299,Z6044,Z2299,Z2299⟩,⟨Z3430,(R Z7240 u88 88),Z3430,Z3430⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4954,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u1 Z1674 1),Z5619,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2589,Z6404,Z2589,Z2589⟩,⟨Z3763,(R (R (R Z7512 u28 28) u82 82) u88 88),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1838 44),Z5723,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2732,(R Z6750 u82 82),Z2732,Z2732⟩,⟨Z4216,Z7769,Z4216,Z4216⟩⟩,⟨⟨Z1047,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1047,Z1047⟩,⟨(R (R u104 Z2080 104) u120 120),(R (R Z5811 u117 117) u120 120),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u121 Z3046 121),(R Z6846 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4700 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4743 u76 76) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5427 u93 93) u117 117),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6918 u82 82),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4865 u76 76) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5541 u63 63) u93 93) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2388 126),Z6200,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3528,Z7329,Z3528,Z3528⟩⟩,⟨⟨(R u44 Z553 44),Z4979,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1743,Z5658,Z1743,Z1743⟩,⟨Z2655,(R Z6497 u88 88),Z2655,Z2655⟩,⟨Z3830,(R (R Z7578 u28 28) u88 88),Z3830,Z3830⟩⟩,⟨⟨(R Z807 u76 76),(R Z5223 u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1920 u117 117),(R (R Z5747 u117 117) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,(R Z6783 u28 28),Z2825,Z2825⟩,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4781 u76 76) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),Z5462,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2238 u108 108),(R (R Z5868 u63 63) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3319,(R Z6990 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4886 u76 76) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1556,(R Z5567 u93 93),Z1556,Z1556⟩,⟨(R Z2452 u127 127),Z6264,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3616,(R Z7423 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R Z677 u10 10),(R Z4999 u120 120),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1764,Z5678,Z1764,Z1764⟩,⟨Z2672,Z6580,Z2672,Z2672⟩,⟨Z3875,Z7604,Z3875,Z3875⟩⟩,⟨⟨Z943,Z5249,Z943,Z943⟩,⟨Z1975,(R Z5771 u120 120),Z1975,Z1975⟩,⟨(R u57 Z2938 57),(R Z6805 u82 82),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4564⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4819 u76 76) u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5489,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u44 Z2255 44),(R Z5988 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3376,(R Z7203 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4925,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5591,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2541 121),Z6340,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,Z7487,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z720 7),Z5019,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1815,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1815,Z1815⟩,⟨Z2695,Z6708,Z2695,Z2695⟩,⟨(R Z4028 u76 76),(R Z7699 u88 88),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨(R u20 Z983 20),(R Z5273 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2022 71),(R Z5789 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z6830 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4841 u76 76) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1372,(R Z5510 u93 93),Z1372,Z1372⟩,⟨Z2313,(R Z6060 u88 88),Z2313,Z2313⟩,⟨Z3451,(R Z7248 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4960,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u65 Z1695 65),(R (R Z5628 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2610 u82 82) u122 122),Z6420,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3782,(R (R Z7516 u82 82) u88 88),Z3782,Z3782⟩⟩,⟨⟨Z770,(R (R Z5041 u63 63) u127 127),Z770,Z770⟩,⟨(R u104 Z1850 104),(R Z5727 u109 109),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2744,Z6755,Z2744,Z2744⟩,⟨(R Z4244 u120 120),Z7781,(R Z4244 u120 120),(R Z4244 u120 120)⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5297 u63 63) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),(R (R (R Z5815 u63 63) u120 120) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z6853,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4716 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27935 ok27935)
