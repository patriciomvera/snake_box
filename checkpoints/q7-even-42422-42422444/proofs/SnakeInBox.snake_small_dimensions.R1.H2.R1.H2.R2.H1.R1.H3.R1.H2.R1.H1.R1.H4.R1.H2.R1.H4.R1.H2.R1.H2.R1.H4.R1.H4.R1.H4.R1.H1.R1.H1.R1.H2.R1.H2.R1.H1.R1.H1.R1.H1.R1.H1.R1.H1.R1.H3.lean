import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34568 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 7674737335355692335136) (lf 90117)) (node (lf 7084274890716363292816) (lf 1008926172627337306) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13490495683) (lf 7896125292435443646508) (lf 13490495683) (lf 13490495683)) (node (lf 6913024035) (lf 6493992579054663139336) (lf 6913024035) (lf 6913024035))) (node (node (lf 1663115) (lf 3252619) (lf 111062083518506) (lf 1663115)) (node (lf 6862972516324592599178) (lf 9150359763266782461976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410282221763) (lf 8265042167208377647162) (lf 120410282221763) (lf 120410282221763)) (node (lf 1062978719843958954) (lf 84671790792716) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14161240211) (lf 100064886702120) (lf 15973810286) (lf 14161240211)) (node (lf 106114751766673) (lf 9150359765465805717532) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 9150548940839411433544) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 10737680404) (lf 811059) (lf 811059))) (node (node (lf 8043618172539944263818) (lf 954865384644313146) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276715) (lf 1080966172666970152) (lf 105015911276715) (lf 105015911276715)) (node (lf 999917328870719638) (lf 9150639029324633423974) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162391) (lf 6051252716781923729434) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3473749) (lf 96768029491236) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1080990363735162982) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 8855419034664868462636) (lf 56630687883331) (lf 56630687883331)) (node (lf 15637979301) (lf 7674638242969750470664) (lf 15637979301) (lf 15637979301))) (node (node (lf 7527046286980976582794) (lf 3539325) (lf 15570698288) (lf 7527046286980976582794)) (node (lf 130304007577771) (lf 8855301930079440338968) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 8855446063959214129210) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 6494019602851450667020) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447049751) (lf 136347495235591) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466515) (lf 8855301932278463594524) (lf 1466515) (lf 1466515)) (node (lf 123709085524113) (lf 8043744298613848326220) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307161204) (lf 936859778536783892) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 120957017759898) (lf 1008911878976176192) (lf 120957017759898) (lf 120957017759898)) (node (lf 11732412989545260630046) (lf 1053952271081603112) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 990912328639266970) (lf 936839989810561062) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211553) (lf 7010528444612839030810) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 96768163708966) (lf 11074084997)) (node (lf 30239724216359) (lf 7379400274593406222360) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489772093574) (lf 7527172402059630149686) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143526599) (lf 1044943974328483848) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 837753102634795032) (lf 15973417070) (lf 1695919)) (node (lf 7449485359) (lf 9150503878454858579992) (lf 7449485359) (lf 7449485359)) (node (lf 121509793800333) (lf 8265060184905422045248) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 7305793435686459179020) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143619768329) (lf 1116987273641295879) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 8855401011470265925660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430150867) (lf 8265123246295321624660) (lf 14430150867) (lf 14430150867)) (node (lf 15973728446) (lf 1044923084546768918) (lf 15973728446) (lf 15973728446))) (node (node (lf 12819112095) (lf 1053952273028038728) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 981902372551442472) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690034719) (lf 6051162634893771505672) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244331) (lf 108861986488346) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 122056931524646) (lf 79790579942186610048679940)) (node (lf 1333091880732508168) (lf 963853888912687128) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 128106595131529) (lf 8634040096878999814198) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 909804095509004300) (lf 16175145161) (lf 16175145161))) (node (node (lf 14026940557) (lf 85771235426332) (lf 15570862148) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 8855491081263790243864) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731143) (lf 9150566950839874437184) (lf 7449731143) (lf 7449731143)) (node (lf 132507057856721) (lf 10066509844) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 1008906381418037302) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 900814488306286632) (lf 16711622839) (lf 16711622839)) (node (lf 120960574963908) (lf 9150621006130030886998) (lf 120960574963908) (lf 120960574963908)) (node (lf 3293449) (lf 7305793441184017317910) (lf 3293449) (lf 3293449))) (node (node (lf 88521357631641) (lf 1008922871206674439) (lf 88521357631641) (lf 88521357631641)) (node (lf 13624713411) (lf 9150422824656682041388) (lf 13624713411) (lf 13624713411)) (node (lf 193520556818512) (lf 828744803935240200) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522871) (lf 93469226123296) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 114359947362336) (lf 155659)) (node (lf 8265006124671624741008) (lf 1080983766396960858) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13758963909) (lf 8633995055385167888428) (lf 13758963909) (lf 13758963909)) (node (lf 1859747) (lf 6272640657369000624136) (lf 1859747) (lf 1859747))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 12349472816) (lf 80999653353768227677749252)) (node (lf 8633913991695749628042) (lf 8855256894083166552088) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206509461699) (lf 8855355991966666555450) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726093) (lf 7010483400919983849484) (lf 15906726093) (lf 15906726093))) (node (node (lf 46731190542357) (lf 109960491499560) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446912544912) (lf 8855256896282189807644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573325) (lf 8855446071655795523656) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 127554489204756) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 1053944576715079738) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454634) (lf 954868679756480552) (lf 104466155454634) (lf 104466155454634)) (node (lf 1558297154224275482) (lf 675616917771436044) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293463) (lf 7010483408616565243930) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3408215) (lf 127555698196516) (lf 1597587)) (node (lf 1315073083908046852) (lf 1080992562758418538) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 98531217821735768226848774) (lf 9150593961442522431532) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127558517031076) (lf 855785093397463048) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 1187975) (lf 9060024331) (lf 936856486981271620) (lf 1187975)) (node (lf 130304007577765) (lf 7896107267041817853976) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 8855491099955487916090) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194347) (lf 93467883945996) (lf 16175194347) (lf 16175194347))) (node (node (lf 84023517546408279781031942) (lf 819749699509993516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824099) (lf 8265042150715703230492) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 8265123241897275113548) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712007864) (lf 15972810772) (lf 16712007864) (lf 16712007864))) (node (node (lf 2214846491) (lf 1053947875249963072) (lf 2214846491) (lf 2214846491)) (node (lf 12953575599) (lf 963882476215304232) (lf 12953575599) (lf 12953575599)) (node (lf 14832853197) (lf 909823889604427824) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 828759098794573850) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 936849888703545382) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 8264843990133075312664) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071984270166999238) (lf 8191291192222633558024) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 2214731789) (lf 918817895927611416) (lf 7674737351848366751806) (lf 2214731789)) (node (lf 7449468967) (lf 8855392002071987912728) (lf 7449468967) (lf 7449468967)) (node (lf 8707800064226900869260) (lf 8043735284817523802176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856716849) (lf 108861046964236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1261021641035644936) (lf 837769595309211702) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015777091751) (lf 8486511165991677591580) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698602707) (lf 8634085149367948017748) (lf 14698602707) (lf 14698602707)) (node (lf 3227907) (lf 91269531746326) (lf 3227907) (lf 3227907))) (node (node (lf 14966579355) (lf 1117002667811340360) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 1080983764853276712) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321431) (lf 7453115184498247565320) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 6125057710773940551712) (lf 3391789) (lf 3391789)))) (node (node (node (lf 684626317392527492) (lf 3408241) (lf 7305703380186586021930) (lf 684626317392527492)) (node (lf 58827831894059) (lf 1053925882802274328) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560226109437932765320) (lf 8855419040162426601526) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 5903633720499123699724) (lf 1925227) (lf 1925227))) (node (node (lf 11879587985) (lf 864776899690758172) (lf 114362497499206) (lf 11879587985)) (node (lf 26941055115281) (lf 900805692213231644) (lf 26941055115281) (lf 26941055115281)) (node (lf 16040730831) (lf 9150620994035402981440) (lf 16040730831) (lf 16040730831)) (node (lf 1085498367919587536) (lf 855768595756695572) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 50031738740763) (lf 1053942377423388726) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526425) (lf 981879282806915112) (lf 12953526425) (lf 12953526425)) (node (lf 14765695172) (lf 8855446081551400173658) (lf 14765695172) (lf 14765695172)) (node (lf 3260685) (lf 7674737329858134196246) (lf 3260685) (lf 3260685))) (node (node (lf 123705863954585) (lf 1035944471588290644) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161600707) (lf 8043645201829859950636) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 5903651732698609958920) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473723) (lf 96767761055776) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 6272640672762163413028) (lf 1106053)) (node (lf 2886000675) (lf 1117012563684425818) (lf 2886000675) (lf 2886000675)) (node (lf 14295867589) (lf 8486457131592242069548) (lf 14295867589) (lf 14295867589)) (node (lf 15772442819) (lf 7305658325498614562824) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293082253) (lf 3187075) (lf 7674737344151785357360) (lf 95118293082253)) (node (lf 24741897609229) (lf 8855274908481676066840) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 9150539925943575281722) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177901) (lf 87970325725196) (lf 16175177901) (lf 16175177901))) (node (node (lf 83418980732527781374738436) (lf 117656804573224) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080969475564880016) (lf 8855274910680699322396) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 132506252353743) (lf 8855491107652069310536) (lf 132506252353743) (lf 132506252353743)) (node (lf 958549) (lf 11811553300) (lf 958549) (lf 958549))) (node (node (lf 1279039888305635348) (lf 1116994971498381370) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855786745484361882) (lf 1080969471201902632) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350219) (lf 765696606900404250) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162395) (lf 1044923084815204378) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 15570599972) (lf 1409359877)) (node (lf 1351843) (lf 1117024658043895920) (lf 1351843) (lf 1351843)) (node (lf 118211393167559) (lf 9150666019036560490540) (lf 118211393167559) (lf 118211393167559)) (node (lf 61029808136231) (lf 12349145096) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302667) (lf 126452897726475) (lf 127556637884486) (lf 1302667)) (node (lf 1062946280693907620) (lf 8633977029991542095896) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871749) (lf 8043681241621995257920) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192058063) (lf 7453277316283856453644) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 6715326495144419672198) (lf 900814492534374444) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1507506) (lf 7822338307344378200092) (lf 1507506) (lf 1507506)) (node (lf 8855446076609772716176) (lf 8634085144969901506636) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3113076) (lf 6493947550754970746902) (lf 3113076) (lf 3113076))) (node (node (lf 2080595991) (lf 1116998268757737483) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 1080976068271767592) (lf 12819325087) (lf 12819325087)) (node (lf 15101304989) (lf 127555160940592) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 855785094605422618) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3408231) (lf 7674728331454972461094) (lf 188423)) (node (lf 1035927981061849222) (lf 9150287705672744402968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1477224663142154248) (lf 8855355989767643299894) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1071983720075411622) (lf 130851011411976) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288473609) (lf 1008889888475185176) (lf 114361960628286) (lf 3288473609)) (node (lf 12819243183) (lf 8855419023669752184856) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 9150539929242110165056) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792661942320) (lf 122055186694156) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 101715094462601) (lf 900819990092513334) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841239) (lf 8855473069064303984668) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 8855491114249139077204) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 7305703369191469744150) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 981896878281670732) (lf 1318945) (lf 1318945)) (node (lf 106115624272048) (lf 1117015860944044072) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610245099679) (lf 693629111150739464) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178801) (lf 6494001599448057430048) (lf 3178801) (lf 3178801)))) (node (node (node (lf 900803498022609030) (lf 3506545) (lf 936849888971980842) (lf 900803498022609030)) (node (lf 102816082665643) (lf 7084324427007554584600) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 8855473083357955145782) (lf 1663051) (lf 1663051)) (node (lf 1630363545428901930) (lf 82472767504396) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1204243) (lf 954848891969896476) (lf 130855172161606) (lf 1204243)) (node (lf 62126769446953) (lf 6715389547731715719196) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966972615) (lf 7822338331533634011208) (lf 14966972615) (lf 14966972615)) (node (lf 1085497268139327664) (lf 738678302235164692) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 120407194837147) (lf 1080963973643681803) (lf 120407194837147) (lf 120407194837147)) (node (lf 1116998273120780440) (lf 1116987273641295912) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12618104422856248672326) (lf 8855491117547673960538) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244303) (lf 7674755344256643710998) (lf 3244303) (lf 3244303))) (node (node (lf 123705863938201) (lf 981902375571374166) (lf 123705863938201) (lf 123705863938201)) (node (lf 8338874188302428700867) (lf 7527172396562072010796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958095056) (lf 84671522357256) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309887) (lf 891813892027105312) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 6494019616045590200356) (lf 1597573)) (node (lf 12013854883) (lf 1117015861950873696) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 8634040091381441675308) (lf 1630279) (lf 1630279)) (node (lf 15906660517) (lf 6494019600652427411464) (lf 15906660517) (lf 15906660517))) (node (node (lf 112711552966797) (lf 3416479) (lf 111062486171696) (lf 112711552966797)) (node (lf 1351104630041640972) (lf 7822284261949826400280) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1679437) (lf 8855419042361449857082) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7453232280287582666764) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 123154362794024) (lf 30238650343447) (lf 30238650343447)) (node (lf 11289668611578869858322) (lf 7896071240443822080028) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132506252353741) (lf 8265096220299510841420) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798679) (lf 909834881834975252) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397517) (lf 954868683179196480) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211743) (lf 963880277192015912) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066907) (lf 936836691275677728) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 7674593216869081333786) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 7453250308979743342630) (lf 2483134469)) (node (lf 1351813) (lf 6346382606463792283672) (lf 1351813) (lf 1351813)) (node (lf 127008023109831) (lf 9150422830154240180278) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777123) (lf 7674728314962298044424) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433735) (lf 83572212170776) (lf 13960151120) (lf 1433735)) (node (lf 1433647) (lf 8043699234030272217112) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 9150485886046581620800) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411994831) (lf 909828289194442764) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7896026205551422750854) (lf 981879285827190828) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 7896161312436369653788) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933443) (lf 9150621000632472748108) (lf 5704933443) (lf 5704933443)) (node (lf 1949918) (lf 7674539171474529533974) (lf 1949918) (lf 1949918))) (node (node (lf 6375596055) (lf 963880280480464968) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 1008922871206674472) (lf 1581121) (lf 1581121)) (node (lf 8265136760400524181660) (lf 13959602256) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3457321) (lf 104463939911706) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1237127) (lf 3391851) (lf 1044943976341749798) (lf 1237127)) (node (lf 22542605918217) (lf 864774695634141208) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 8634031089679745056822) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 765688905285664780) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5436219409) (lf 1080947482513244184) (lf 111063828348996) (lf 5436219409)) (node (lf 16040452267) (lf 8855446045267516456984) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 9150548936441364922432) (lf 5302214727) (lf 5302214727)) (node (lf 132507192107185) (lf 747680004065902612) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101165808427158) (lf 963870384875814966) (lf 101165808427158) (lf 101165808427158)) (node (lf 855785096552431766) (lf 9150666010240467468316) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1531287650685304852) (lf 8855419057754612645974) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3178761) (lf 936849887629803542) (lf 3178761) (lf 3178761))) (node (node (lf 53328528744465) (lf 1117004866834595916) (lf 53328528744465) (lf 53328528744465)) (node (lf 1597507) (lf 1117024657037197352) (lf 1597507) (lf 1597507)) (node (lf 14967038111) (lf 127552475791368) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 1044926383752790048) (lf 3359031) (lf 3359031)))) (node (node (node (lf 614411) (lf 3424627) (lf 7453340383171314171946) (lf 614411)) (node (lf 129205167038635) (lf 8043555118842196099096) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829040083011) (lf 9150666024534118629430) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407411765419) (lf 828747003226963980) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403111059) (lf 1080949681804935196) (lf 122059750096976) (lf 10403111059)) (node (lf 91882494649641645491159056) (lf 7527046286976412385308) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53331750412361) (lf 9150503904843137646664) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 855771894291628052) (lf 974947) (lf 974947))) (node (node (lf 102815008776339) (lf 864793392365174842) (lf 102815008776339) (lf 102815008776339)) (node (lf 1414164371814629418) (lf 1080963973643681832) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060220809414) (lf 8855491120846208843872) (lf 122060220809414) (lf 122060220809414)) (node (lf 3178773) (lf 1044949472826228758) (lf 3178773) (lf 3178773))) (node (node (lf 106113677861009) (lf 1080981567642140758) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412128323) (lf 8633977040986658373676) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709823778976) (lf 828750301493461000) (lf 123709823778976) (lf 123709823778976)) (node (lf 3440961) (lf 7305766425083811184672) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 108862389141536) (lf 155653)) (node (lf 8264866511433774596240) (lf 1035947770391609434) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13758931139) (lf 8043699245025388494892) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 828752500516749320) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3375481) (lf 15570649130) (lf 1155085)) (node (lf 8633859947400709554314) (lf 7379517368183718068248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206375243971) (lf 8855337977568157040698) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071985919098699946) (lf 6051252709085342334988) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 945853788618670227) (lf 102263909990440) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132504104607917) (lf 7084369465202851627036) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 8855419050058031251528) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 127554086502420) (lf 679987) (lf 679987))) (node (node (lf 8043618171440365453450) (lf 963872583899070522) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276699) (lf 1116994970222805032) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 9150666050922397696102) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 6125039693076896153626) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3490133) (lf 1044931881579446308) (lf 1335435)) (node (lf 1351717) (lf 1117019160485757030) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 9150566939844758159404) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906414757) (lf 96766150443016) (lf 15906414757) (lf 15906414757))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 12752191550) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 9150449835259330035736) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104516) (lf 9150593969139103825978) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13503521126143398363182) (lf 828755799320117260) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 84022336846697872777953286) (lf 136348502523944) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550856883) (lf 9150449837458353291292) (lf 12550856883) (lf 12550856883)) (node (lf 132505178546321) (lf 8265105227498765598796) (lf 132505178546321) (lf 132505178546321)) (node (lf 206716307161204) (lf 13556596756) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990879889489084556) (lf 1035933476472012864) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691405495) (lf 1080973869248479272) (lf 106115691405495) (lf 106115691405495)) (node (lf 999919527894007962) (lf 909820591069544490) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244321) (lf 7453250302382673575962) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 1044931881713664038) (lf 13221568645)) (node (lf 56628540153895) (lf 7526974227183351070744) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 7896107283534492270646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526567) (lf 7674755336560062316552) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7600842271574581133446) (lf 837753102903230488) (lf 130857454469230) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 8043735262827291246616) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 8633995066380284166208) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 107761535320076) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143619751945) (lf 1116987274648551468) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512780695877238806) (lf 9150548916650155622428) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698586323) (lf 8855419056655101018196) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 6272631657866327261206) (lf 3162371) (lf 3162371))) (node (node (lf 14966595743) (lf 1053952273296474184) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 1080981565829988392) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105784551419033653416149022) (lf 6272523563778688778248) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 7674755346455666966554) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 15570616358) (lf 79791760533807327459983364)) (node (lf 1333091880732491784) (lf 981868287690604568) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 128107132035209) (lf 8855401025763917086774) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016073) (lf 936825693675880460) (lf 16712016073) (lf 16712016073))) (node (node (lf 10805715081) (lf 819740903148535836) (lf 130855037943876) (lf 10805715081)) (node (lf 1450033) (lf 9150638986443679940632) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 8634085138372831739968) (lf 14027448523) (lf 14027448523)) (node (lf 132507057856689) (lf 738675003700232212) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437673631771) (lf 1035927978913873974) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115288719513) (lf 918828887084204072) (lf 106115288719513) (lf 106115288719513)) (node (lf 14765695186) (lf 8855491115348650704982) (lf 14765695186) (lf 14765695186)) (node (lf 3178765) (lf 7453367393773962166294) (lf 3178765) (lf 3178765))) (node (node (lf 106113677910173) (lf 1008922873824018516) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 7379562415175108132908) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818464) (lf 82472499068936) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359035) (lf 828759099197227040) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 122056528871456) (lf 286739)) (node (lf 8265006124671490523280) (lf 1080983764853276683) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14295834821) (lf 9150503889449974857772) (lf 14295834821) (lf 14295834821)) (node (lf 15772475619) (lf 6494001586253917896712) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 127555698294832) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 9150404799263056248856) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 9150503897146556252218) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726061) (lf 7231844329804901122060) (lf 15906726061) (lf 15906726061))) (node (node (lf 46730922074117) (lf 112159246352424) (lf 46730922074117) (lf 46730922074117)) (node (lf 1080969475564880044) (lf 9150404801462079504412) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178595533) (lf 9150593976835685220424) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 792726996127137812) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 1080966174210916410) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454618) (lf 981890277923356712) (lf 104466155454618) (lf 104466155454618)) (node (lf 1558297154224209946) (lf 909809595953266710) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326231) (lf 7231844337501482516506) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3424599) (lf 7674737337554715590692) (lf 1597603)) (node (lf 1315075282931302404) (lf 1117021359509012586) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 98531217821735768159698950) (lf 9150620983040286703660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757540286628) (lf 882806691161735176) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 1302673) (lf 100064618266635) (lf 13154844740) (lf 1302673)) (node (lf 130304007577741) (lf 8043681219631762702360) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 9150639005135377612858) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507192090831) (lf 1044928581433901068) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 100615985488019) (lf 837764098019508268) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824083) (lf 8633977032190565351452) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 8634058123372137234508) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2039992) (lf 5903651740395191353366) (lf 2039992) (lf 2039992))) (node (node (lf 2214846487) (lf 1080969472745799744) (lf 2214846487) (lf 2214846487)) (node (lf 12953575583) (lf 981896874993221672) (lf 12953575583) (lf 12953575583)) (node (lf 14832853149) (lf 936845487368699952) (lf 14832853149) (lf 14832853149)) (node (lf 3309861) (lf 7305703371390492999706) (lf 3309861) (lf 3309861)))) (node (node (node (lf 882795696314450053) (lf 3514795) (lf 12349390886) (lf 882795696314450053)) (node (lf 88859811084653856798556166) (lf 8486204919017992585240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 8043699250522946633782) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071984270166999206) (lf 1044949471886704648) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288473613) (lf 954846692946640920) (lf 108864402407486) (lf 3288473613)) (node (lf 7449600047) (lf 9150539907251877609496) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898132620) (lf 8265096213702441074752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317723713616) (lf 1044943974596919308) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1261025489527685128) (lf 837769595577647158) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015777091735) (lf 8634085118581622439964) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134467) (lf 8855446078252865290324) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 7453250300183650320406) (lf 3260675) (lf 3260675))) (node (node (lf 12819095703) (lf 1117002668079775816) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 1117012562409111592) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321423) (lf 7674476113383164837896) (lf 15101321423) (lf 15101321423)) (node (lf 3440941) (lf 6493992592248802672672) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7379382255801213173892) (lf 3441009) (lf 96768432144426) (lf 7379382255801213173892)) (node (lf 58827831861283) (lf 1080947480969150488) (lf 58827831861283) (lf 58827831861283)) (node (lf 1044945627757707400) (lf 9150566945342316298294) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 61030076604459) (lf 7231799293808627335180) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027071633) (lf 900805696441352220) (lf 1044949476047454278) (lf 14027071633)) (node (lf 62125695672361) (lf 1008892084880736284) (lf 62125695672361) (lf 62125695672361)) (node (lf 13893198023) (lf 8855491103254022799424) (lf 13893198023) (lf 13893198023)) (node (lf 1085498367919587504) (lf 882790193923571732) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85231410240267290920763402) (lf 1053942375476805643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 1008900880973791272) (lf 16711688377) (lf 16711688377)) (node (lf 1761367) (lf 9150593986731289870426) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 108861718052886) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454623) (lf 1080980467862077524) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 8265006130714777223212) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212065) (lf 6272586614173472079880) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506491) (lf 1044931881311010848) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 828753601907441700) (lf 1138821)) (node (lf 11208532131) (lf 1035951068658057312) (lf 11208532131) (lf 11208532131)) (node (lf 13758931077) (lf 8634031084182186917932) (lf 13758931077) (lf 13758931077)) (node (lf 15772442787) (lf 7674593206973476683784) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479126669) (lf 3219847) (lf 108863462883376) (lf 112710479126669)) (node (lf 26941055082509) (lf 9150422813661565763608) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 8855401027962940342330) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1941709) (lf 90169349013516) (lf 1941709) (lf 1941709))) (node (node (lf 10182981044251920580612) (lf 117657073008680) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1080969475564863632) (lf 9150422815860589019164) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085556937) (lf 9150639012831959007304) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 127555160375316) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279039888305635340) (lf 900825487650652224) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564735) (lf 1116998268757737512) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 891797396467007514) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244315) (lf 6272640667264605274138) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 6494019617145101828134) (lf 2483101701)) (node (lf 11611185285) (lf 1117024657037197323) (lf 11611185285) (lf 11611185285)) (node (lf 127007486189767) (lf 8264979114614571089974) (lf 127007486189767) (lf 127007486189767)) (node (lf 65427854647335) (lf 127555697967112) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433739) (lf 702645113813434392) (lf 936859785516154954) (lf 1433739)) (node (lf 1062946280693907596) (lf 8855337958876459368472) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 112713566560397) (lf 8265042170506912530496) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194319) (lf 96766418878476) (lf 16175194319) (lf 16175194319))) (node (node (lf 7895918115861830975622) (lf 900814492802809900) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1458340) (lf 7896125283639350624284) (lf 1458340) (lf 1458340)) (node (lf 1728595) (lf 8855446073854818779212) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 828747003898052630) (lf 1941725) (lf 1941725))) (node (node (lf 4228112411) (lf 1116998270033264704) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 1117004865827602472) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1071953476190060592) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 936849887898239002) (lf 3326247) (lf 3326247)))) (node (node (node (lf 319495) (lf 3424615) (lf 107763280150566) (lf 319495)) (node (lf 1035927981531652230) (lf 774702701744554008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1477224663142137864) (lf 9150503894947532996662) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175145191) (lf 675616911396077580) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435957257) (lf 1008889888743620632) (lf 15570812990) (lf 5435957257)) (node (lf 16040468655) (lf 9150566928849641881624) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 8043744292016778559552) (lf 5436465223) (lf 5436465223)) (node (lf 202317723467824) (lf 15570403340) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 101715631349897) (lf 918834388602028086) (lf 101715631349897) (lf 101715631349897)) (node (lf 855785096552530086) (lf 9150620974244193681436) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8043744303020015894674) (lf 9150639019429028773972) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3514795) (lf 96767089967126) (lf 3514795) (lf 3514795))) (node (node (lf 35736342732825) (lf 1008918475777507404) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624272032) (lf 1117019159478976552) (lf 106115624272032) (lf 106115624272032)) (node (lf 14967070927) (lf 720650709317615624) (lf 14967070927) (lf 14967070927)) (node (lf 3244337) (lf 828753601639006240) (lf 3244337) (lf 3244337)))) (node (node (node (lf 106507) (lf 3539313) (lf 12349423658) (lf 106507)) (node (lf 129204361732267) (lf 7379472332187444281368) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033081294923) (lf 9150620988537844842550) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630361895557480490) (lf 6051225687487578062860) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1543675923) (lf 963856091224653852) (lf 122059347443786) (lf 1543675923)) (node (lf 62125695639569) (lf 6862963500321660567580) (lf 62125695639569) (lf 62125695639569)) (node (lf 16040714439) (lf 7896125307828606435400) (lf 16040714439) (lf 16040714439)) (node (lf 974965) (lf 747685501624123412) (lf 974965) (lf 974965))) (node (node (lf 102814874558611) (lf 1080963975456096310) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 900819985864507432) (lf 1531963) (lf 1531963)) (node (lf 12618104422856248672278) (lf 9150639022727563657306) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260687) (lf 111060741341206) (lf 3260687) (lf 3260687))) (node (node (lf 106113677893777) (lf 1008923973335646294) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 7822320301741961707564) (lf 1613893) (lf 1613893)) (node (lf 123709958095008) (lf 6051252706886319079432) (lf 123709958095008) (lf 123709958095008)) (node (lf 3350935) (lf 909828290536620064) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 7010528450110397169700) (lf 1204359)) (node (lf 15235080355) (lf 1117015860944044043) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 8855401020266358947884) (lf 47833655337027) (lf 47833655337027)) (node (lf 15235326117) (lf 7010528434717234380808) (lf 15235326117) (lf 15235326117))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 114361021104176) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 8043645190834743672856) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388921925) (lf 9150566947541339553850) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929895) (lf 91268860657676) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 47830836387863) (lf 126452897726504) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499315) (lf 8043645193033766928412) (lf 1499315) (lf 1499315)) (node (lf 123709085556881) (lf 8634031101774372962380) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 936856480001851412) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506840682651) (lf 963875882433953856) (lf 121506840682651) (lf 121506840682651)) (node (lf 34638576148527) (lf 981894675969933352) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253867210) (lf 10738376736) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440925) (lf 91269800181786) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 1044928583178731558) (lf 4630618117)) (node (lf 1368103) (lf 6715317487938654404632) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 8633941017687197483062) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777095) (lf 107761266884616) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695879) (lf 774702707851493400) (lf 127557308973136) (lf 1695879)) (node (lf 3288719403) (lf 8265060162915189489688) (lf 3288719403) (lf 3288719403)) (node (lf 114912724033677) (lf 7822338327135587500096) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994799) (lf 936849886958714892) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1253401) (lf 1053936879865249836) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 8265096193911231774748) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933395) (lf 9150639015030982262860) (lf 5704933395) (lf 5704933395)) (node (lf 1949886) (lf 828750302432985110) (lf 1949886) (lf 1949886))) (node (node (lf 6375858207) (lf 981894678989979720) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 1053958868151468072) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 630578715964833800) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 7305793443383040573466) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1368199) (lf 3441003) (lf 111061815083046) (lf 1368199)) (node (lf 26940786663433) (lf 900803493189976088) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 8855392018564662329398) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 855760899175251980) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731940489) (lf 1116976279532273688) (lf 114362363281476) (lf 9731940489)) (node (lf 12819226791) (lf 9150593950447406153752) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 8265123235300205346880) (lf 6375989323) (lf 6375989323)) (node (lf 132507192074449) (lf 765694402843820052) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101165338640520) (lf 981884783385329718) (lf 101165338640520) (lf 101165338640520)) (node (lf 855784546461073558) (lf 819749693805658152) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12544308434414017740820) (lf 9150566962934502342742) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211529) (lf 12349259798) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293657) (lf 1117004867103031372) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 8633895976193365557292) (lf 4765294659) (lf 4765294659)) (node (lf 8265145767599913156766) (lf 5682272789415183171592) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408183) (lf 6494019613846566944800) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1155211) (lf 3473779) (lf 7674737340853250474026) (lf 1155211)) (node (lf 129204361715875) (lf 8264916047727113371672) (lf 129204361715875) (lf 129204361715875)) (node (lf 58829979623499) (lf 8265006138411358617658) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690250) (lf 7010456379322219577356) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12013723795) (lf 1116978478555529244) (lf 15570960464) (lf 12013723795)) (node (lf 106114751783085) (lf 7822194192156302082076) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 8043735289215570313288) (lf 53331750395977) (lf 53331750395977)) (node (lf 974931) (lf 882793492458504212) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 900822189115768890) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629402) (lf 1116992771199516712) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060220809366) (lf 9150639026026098540640) (lf 122060220809366) (lf 122060220809366)) (node (lf 3195157) (lf 122055857782806) (lf 3195157) (lf 3195157))) (node (node (lf 123705863905425) (lf 1117010364392734806) (lf 123705863905425) (lf 123705863905425)) (node (lf 46734412161093) (lf 8855337969871575646252) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 87970057289736) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 104464342564896) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 1044943975939096608) (lf 286725)) (node (lf 8265006124671624773784) (lf 1053962168632688730) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14295802051) (lf 8265060173910305767468) (lf 14295802051) (lf 14295802051)) (node (lf 1925347) (lf 90169080578056) (lf 1925347) (lf 1925347))) (node (node (lf 42334217707533) (lf 3408249) (lf 891813893100847152) (lf 42334217707533)) (node (lf 8633913991695816810634) (lf 8264961083723387158552) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314784459) (lf 9150485882748046737466) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177963) (lf 6125039685380314759180) (lf 16175177963) (lf 16175177963))) (node (node (lf 46730922074131) (lf 105562176487464) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030833297) (lf 8264961085922410414108) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750363153) (lf 9150566955237920948296) (lf 53331750363153) (lf 53331750363153)) (node (lf 13651122103079349665842) (lf 765703198936973332) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 8043618172539877081226) (lf 981886982677020730) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 900825483422728232) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 9150666053121420951658) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 6272613645666841002010) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3539285) (lf 936849888569327652) (lf 1597579)) (node (lf 24741763391523) (lf 1117019160754192486) (lf 24741763391523) (lf 24741763391523)) (node (lf 98530627489893313900199942) (lf 8634085127377715462188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129757943185604) (lf 8191147077034557440008) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 81605370723245044590002182) (lf 83571943604235) (lf 891820490707484740) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 7527172385566955733016) (lf 130303739125925) (lf 130303739125925)) (node (lf 1495239061920104460) (lf 8855473085556978401338) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13503516619794991923246) (lf 7010528436916257636364) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84023517438318590189256710) (lf 136347495235595) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388643) (lf 7527172387765978988572) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353681) (lf 8855401037858544992332) (lf 132506252353681) (lf 132506252353681)) (node (lf 25233924212) (lf 13959299092) (lf 25233924212) (lf 25233924212))) (node (node (lf 120956816408716) (lf 1035933476740448320) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953575611) (lf 1117002666804314152) (lf 12953575611) (lf 12953575611)) (node (lf 15101305051) (lf 101166881873968) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 93468823470106) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 8781442903887011250214) (lf 11074117765)) (node (lf 30239724199971) (lf 7822122132363240767512) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646665) (lf 8633977046484216512566) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 111059801817096) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187857) (lf 864774700399067160) (lf 7305793463174249873470) (lf 1187857)) (node (lf 4228243499) (lf 8265096191712208519192) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898132676) (lf 9150503900445091135552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855513644349823500462) (lf 7453376395475658784780) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330320810210796666888) (lf 1116987273641295883) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11437512784544503480342) (lf 8855419025868775440412) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14295916739) (lf 9150566961834990714964) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 828753600967917590) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 1080973870792310856) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 1117010363385823272) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195735) (lf 6493884492663606050824) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326251) (lf 111061009776666) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 828759099868315690) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 1008889885857480728) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 9150548930943806783542) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803273) (lf 9395404812) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11879456905) (lf 819740903416971292) (lf 111063962566726) (lf 11879456905)) (node (lf 26941189365801) (lf 9150666008041444212760) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448519) (lf 8855446067257749012544) (lf 14027448519) (lf 14027448519)) (node (lf 132507057660081) (lf 747682203089190932) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 32437539397651) (lf 1035927979182309430) (lf 32437539397651) (lf 32437539397651)) (node (lf 136902151184567) (lf 954857684640038952) (lf 136902151184567) (lf 136902151184567)) (node (lf 14295908548) (lf 9150639020528540401750) (lf 14295908548) (lf 14295908548)) (node (lf 3195149) (lf 7674728322658879438870) (lf 3195149) (lf 3195149))) (node (node (lf 123705863954589) (lf 1008922871206674443) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 7527136367765052981292) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457250336) (lf 8191029983444245594120) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391803) (lf 7305703374689027883040) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 15570567200) (lf 548899)) (node (lf 2617548835) (lf 1080983766665396314) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 8043735273822407524396) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007363) (lf 828753600028393480) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 7305766433879904206896) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 7379535382582227583000) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 8265096210403906191418) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974509) (lf 7305631306099873546252) (lf 1974509) (lf 1974509))) (node (node (lf 46731190509573) (lf 116557292929064) (lf 46731190509573) (lf 46731190509573)) (node (lf 1080961229026328720) (lf 7379535384781250838556) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709085573321) (lf 8855473093253559795784) (lf 123709085573321) (lf 123709085573321)) (node (lf 15168323762) (lf 855777391849848852) (lf 15168323762) (lf 15168323762))) (node (node (lf 15944730714125) (lf 1080966174479351866) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 1008911876090232872) (lf 104466155389082) (lf 104466155389082)) (node (lf 1558295504352788506) (lf 10067288086) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424537) (lf 7305631313796454940698) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 108862657576996) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 1117021359777448042) (lf 11611185315) (lf 11611185315)) (node (lf 118210990497987) (lf 8855491092258906521644) (lf 118210990497987) (lf 118210990497987)) (node (lf 129757942939812) (lf 891813890416492552) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1433745) (lf 109960223064075) (lf 936857586492899398) (lf 1433745)) (node (lf 130303739076749) (lf 8265042148516679974936) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 9150666026733141884986) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090799) (lf 828759097855049740) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118208171532435) (lf 864785695515344940) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416606373) (lf 8855337961075482624028) (lf 12416606373) (lf 12416606373)) (node (lf 8855446076609906966672) (lf 8855419052257054507084) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712007864) (lf 6125012669280108625942) (lf 16712007864) (lf 16712007864))) (node (node (lf 4228128799) (lf 1116998268757737479) (lf 4228128799) (lf 4228128799)) (node (lf 12819325111) (lf 1008918473160097832) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 11812118576) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 96767358402586) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3539297) (lf 127555698212902) (lf 1105927)) (node (lf 819750800901554310) (lf 8633778871607937433624) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 8486421108292781178934) (lf 44535120437257) (lf 44535120437257)) (node (lf 1044962122311188646) (lf 122054918258696) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5435957261) (lf 963853892201398296) (lf 1044943977952362558) (lf 5435957261)) (node (lf 11879702699) (lf 9150548914451132366872) (lf 11879702699) (lf 11879702699)) (node (lf 8707854107422429315212) (lf 8634031095177303195712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317723713584) (lf 8781559983183671934988) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1261025489527668744) (lf 864791193073483830) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101717107859607) (lf 8855446047466539712540) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 9150593983432754987092) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 7674611229068567592982) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 954875280248963148) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 1053965465221333032) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321375) (lf 76974940848136) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 7305649331493499338784) (lf 3457325) (lf 3457325)))) (node (node (node (lf 900799099506311300) (lf 3457393) (lf 1044931881982099498) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 1116976278524985368) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044949476249747592) (lf 9150593966940080570422) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1630363545429098570) (lf 7453160222693544607756) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14027202705) (lf 900805696709787676) (lf 122059079008326) (lf 14027202705)) (node (lf 62126769446957) (lf 1080949679992406044) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 9150639008433912496192) (lf 14966972619) (lf 14966972619)) (node (lf 1085498367919390896) (lf 891797393312530452) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 87421711769747) (lf 1053942377691824182) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622809) (lf 1035922479140667432) (lf 16711622809) (lf 16711622809)) (node (lf 52232641372183) (lf 8855473103149164445786) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 8191246163922941165590) (lf 3162383) (lf 3162383))) (node (node (lf 88521223381137) (lf 1117009264881107028) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161633475) (lf 8633941012189639344172) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 828747002958528520) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522875) (lf 8781442900588476366880) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 91270471270436) (lf 1204357)) (node (lf 11476967587) (lf 1053965467436007520) (lf 11476967587) (lf 11476967587)) (node (lf 14295801989) (lf 8855392013067104190508) (lf 14295801989) (lf 14295801989)) (node (lf 15638225093) (lf 91268592222216) (lf 15638225093) (lf 15638225093))) (node (node (lf 112711552868493) (lf 3375485) (lf 1044943977012838448) (lf 112711552868493)) (node (lf 1351106279510458404) (lf 7379562404179991855128) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058123378647646346) (lf 9150548933142830039098) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941677) (lf 6272640659568023879692) (lf 1941677) (lf 1941677))) (node (node (lf 10182981046451145187332) (lf 119855827861544) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1466419) (lf 7379562406379015110684) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 9150666034429723279432) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147479) (lf 1507348) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279038238836817932) (lf 918839886160166976) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244535) (lf 918844280247222312) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733373595) (lf 792721503199559712) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 6494001596149522546714) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 828755801064947750) (lf 4630585349)) (node (lf 1417381) (lf 1117024658312331376) (lf 1417381) (lf 1417381)) (node (lf 127008023060679) (lf 8633913996089433210934) (lf 127008023060679) (lf 127008023060679)) (node (lf 13208400242012121219142) (lf 104462731952136) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695883) (lf 702645114081869848) (lf 13557497930) (lf 1695883)) (node (lf 1062944631225090188) (lf 9150485864056349065240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793849485) (lf 8633977051981774651456) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194287) (lf 1044931879968833548) (lf 16175194287) (lf 16175194287))) (node (node (lf 7896026202252887867526) (lf 918828891043889196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1507492) (lf 8855355975473992138780) (lf 1507492) (lf 1507492)) (node (lf 5839167571) (lf 9150593979034708475980) (lf 5839167571) (lf 5839167571)) (node (lf 1933532) (lf 7010456384819777716246) (lf 1933532) (lf 1933532))) (node (node (lf 6375596059) (lf 918844284206678088) (lf 6375596059) (lf 6375596059)) (node (lf 12819292319) (lf 963886874261880872) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1507445) (lf 14832803997) (lf 14832803997)) (node (lf 3408169) (lf 12349292570) (lf 3408169) (lf 3408169)))) (node (node (node (lf 581639) (lf 3457383) (lf 7674737338654227218470) (lf 581639)) (node (lf 8486322024707295297670) (lf 819738698689347608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 8043735279319965663286) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016103) (lf 738667307118788620) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288604689) (lf 1035911486239457304) (lf 108864805060676) (lf 3288604689)) (node (lf 11745452199) (lf 8486511163792654336024) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 8486466149786613104704) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107241) (lf 693636807732150292) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 828750302635278472) (lf 918834388870463542) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855785096552530070) (lf 8855491083462813499420) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1744981) (lf 9150666041026793046100) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 1044931880639922198) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777241) (lf 1080976069815566412) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115624206496) (lf 1080992560946429992) (lf 106115624206496) (lf 106115624206496)) (node (lf 14967070879) (lf 101164196724744) (lf 14967070879) (lf 14967070879)) (node (lf 3309873) (lf 7305658338692754096160) (lf 3309873) (lf 3309873)))) (node (node (node (lf 221195) (lf 3359091) (lf 999900283755282474) (lf 221195)) (node (lf 102815948431523) (lf 7527046284777389129752) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829174317131) (lf 8855491097756464660534) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407411962059) (lf 6125012663782550487052) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812111379) (lf 981870490002604060) (lf 15570911306) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 7084324429206577840156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16040845519) (lf 8486421118188385828936) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 765699900402040852) (lf 958563) (lf 958563))) (node (node (lf 120407060603027) (lf 1116992772206690358) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115755) (lf 1035927976698888232) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976631495) (lf 9150666044325327929434) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293455) (lf 1044946174291296278) (lf 3293455) (lf 3293455))) (node (node (lf 123705863938193) (lf 1035945571099918422) (lf 123705863938193) (lf 123705863938193)) (node (lf 42336097181763) (lf 8265042159511796252716) (lf 42336097181763) (lf 42336097181763)) (node (lf 1013431976714698912) (lf 6125039683181291503624) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375425) (lf 936849888300892192) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 93469494558756) (lf 1335431)) (node (lf 12013887651) (lf 1117015862219309152) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 9150548925446248644652) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709701) (lf 93467615510536) (lf 15906709701) (lf 15906709701))) (node (node (lf 7526974222789667537028) (lf 3473789) (lf 1044949474571059248) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 8265006119719660945432) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 8486511182484352008250) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929871) (lf 8191102043237306908684) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 47832447000599) (lf 128651921014824) (lf 47832447000599) (lf 47832447000599)) (node (lf 1532083) (lf 8486367050803601473564) (lf 1532083) (lf 1532083)) (node (lf 132505178579089) (lf 8855392030659290234956) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986667575) (lf 13153894420) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682637) (lf 981890280943468608) (lf 121506840682637) (lf 121506840682637)) (node (lf 96111964126363120197550110) (lf 1008916274136809512) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253867162) (lf 1071944680097038368) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522845) (lf 6494019610548032061466) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 828759099599880230) (lf 4630683653)) (node (lf 30239321546787) (lf 6862891440528599253016) (lf 30239321546787) (lf 30239321546787)) (node (lf 8486430125394151096454) (lf 8855301946572114755638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 1044942874816839688) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433759) (lf 819738704125280280) (lf 14899675230) (lf 1433759)) (node (lf 3288719399) (lf 8633995044390051610648) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301325) (lf 7896125303430559924288) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943823) (lf 12349177868) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143619768341) (lf 1080958477629521964) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437260579116744491030) (lf 8486457122796149047324) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107619411) (lf 9150666036628746534988) (lf 6107619411) (lf 6107619411)) (node (lf 1818814) (lf 7305631311597431685142) (lf 1818814) (lf 1818814))) (node (node (lf 10805829787) (lf 981894679258415176) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 1080980466318344232) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034775) (lf 5682227753418909384712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 107762474844186) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1630343) (lf 3457387) (lf 1044946175365038118) (lf 1630343)) (node (lf 26940786647049) (lf 918817891967893528) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 9150539923744552026166) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 882782497342128140) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715085) (lf 1116976279800709144) (lf 1044949475913236548) (lf 10805715085)) (node (lf 16040452263) (lf 8634112137980363456536) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 8486484164185122619456) (lf 7449731147) (lf 7449731147)) (node (lf 132507192074417) (lf 101165136265236) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 828750302635278472) (lf 981884783653765174) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526455) (lf 837764092583575592) (lf 12953526455) (lf 12953526455)) (node (lf 1531287650685190164) (lf 9150593984532266614870) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3227913) (lf 104463671476246) (lf 3227913) (lf 3227913))) (node (node (lf 87045020344130017658339344) (lf 963886877550231636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 9150404810258172526636) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 5903633718300100444168) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 828755800662294560) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1269899) (lf 3506547) (lf 108863060230186) (lf 1269899)) (node (lf 129205167055019) (lf 8633850929201975492632) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813212455107) (lf 8855301948771138011194) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071986469458690218) (lf 7231817308207136849932) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14161207443) (lf 1116978478823964700) (lf 130855843250256) (lf 14161207443)) (node (lf 132503030849709) (lf 7895981168451274506268) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418185) (lf 8855392028460266979400) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 891800691847462932) (lf 974899) (lf 974899))) (node (node (lf 6862900449933387776138) (lf 900822189384204346) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814563866) (lf 900822184887795752) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 118211594469526) (lf 9150666047623862812768) (lf 118211594469526) (lf 118211594469526)) (node (lf 3227925) (lf 15570485270) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454617) (lf 1117010364661170262) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734412128261) (lf 9150485875051465343020) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181492323) (lf 1044923083607244808) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 7305793446681575456800) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 111061412429856) (lf 548869)) (node (lf 8265006124671624773776) (lf 1080983764853276679) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747322053) (lf 8486421102795223040044) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859779) (lf 1044925282630533128) (lf 1859779) (lf 1859779))) (node (node (lf 42334217805837) (lf 3424633) (lf 936849889374634032) (lf 42334217805837)) (node (lf 8633913990596238000266) (lf 8633895965198249279512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410416439491) (lf 8265060181606887161914) (lf 120410416439491) (lf 120410416439491)) (node (lf 1941739) (lf 6272613637970259607564) (lf 1941739) (lf 1941739))) (node (node (lf 46731190509587) (lf 109960223064104) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607889) (lf 8633895967397272535068) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912858317001) (lf 8634085142770878251080) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 11140382740) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 1008908580441292858) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 918839882200645672) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275530) (lf 936823497136144392) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277079) (lf 828750302701420570) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3359063) (lf 12349374500) (lf 1335443)) (node (lf 10773096719422698307588) (lf 1080992562489983082) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217785703672605851654) (lf 8855446056262632734764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757943185572) (lf 1044931879700398088) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 1187979) (lf 85770966892555) (lf 909834889216999492) (lf 1187979)) (node (lf 97318390243469) (lf 7822320290746845429784) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920055308) (lf 9150620990736868098106) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192090855) (lf 7453250294686092181516) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84023517546408279848181766) (lf 136348770959400) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388627) (lf 7822320292945868685340) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609906966728) (lf 9150548943038434689100) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2040040) (lf 1900564) (lf 2040040) (lf 2040040))) (node (node (lf 120957017759884) (lf 1053947874981527616) (lf 120957017759884) (lf 120957017759884)) (node (lf 12953575607) (lf 954875276826345512) (lf 12953575607) (lf 12953575607)) (node (lf 14832853205) (lf 855780694075883568) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 1044928582373425178) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 909828290939273254) (lf 13221601413)) (node (lf 56628540137507) (lf 7895909108658213191704) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453701) (lf 8855337975369133785142) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 114358336749576) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 900803497418096664) (lf 107764890763326) (lf 1140957193)) (node (lf 4228243495) (lf 8634031073187070640152) (lf 4228243495) (lf 4228243495)) (node (lf 8117504253868195217548) (lf 7896161332227578953792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 7674737324360576057356) (lf 1974385) (lf 1974385))) (node (node (lf 1261025489527685140) (lf 1116987274916986924) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101717107957911) (lf 9150566931048665137180) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 8486511196778003169364) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 7674593214670058078230) (lf 3195139) (lf 3195139))) (node (node (lf 12819095707) (lf 1080973871060746312) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 1008926169741606952) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321435) (lf 7231754255613330292744) (lf 15101321435) (lf 15101321435)) (node (lf 3375405) (lf 15570518042) (lf 3375405) (lf 3375405)))) (node (node (node (lf 110511187435657) (lf 3375473) (lf 7010555475006696325162) (lf 110511187435657)) (node (lf 58827831877675) (lf 1035911484024356888) (lf 58827831877675) (lf 58827831877675)) (node (lf 936859236700815496) (lf 8634058111277509328950) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1117024664621465800) (lf 5682272791614206427148) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 14026940553) (lf 837755301926486044) (lf 1044946177512521798) (lf 14026940553)) (node (lf 35737416605737) (lf 864776894657396764) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966989007) (lf 9150593972437638709312) (lf 14966989007) (lf 14966989007)) (node (lf 132506789224625) (lf 765696601867108372) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738724379) (lf 1053942375476805639) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614297241) (lf 963864884028997672) (lf 136901614297241) (lf 136901614297241)) (node (lf 120960574963908) (lf 9150666042126304673878) (lf 120960574963908) (lf 120960574963908)) (node (lf 3244301) (lf 107762206408726) (lf 3244301) (lf 3244301))) (node (node (lf 106113677910169) (lf 1008922874092453972) (lf 106113677910169) (lf 106113677910169)) (node (lf 13624729795) (lf 7822284272944942678060) (lf 13624729795) (lf 13624729795)) (node (lf 193520556703776) (lf 1044917586049024008) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440955) (lf 7453277327278972731424) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 130852622024736) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1117012563415990362) (lf 2885984291) (lf 2885984291)) (node (lf 13490495621) (lf 8265096202707324796972) (lf 13490495621) (lf 13490495621)) (node (lf 15504007331) (lf 7231871349203642138632) (lf 15504007331) (lf 15504007331))) (node (node (lf 95117487743109) (lf 3539321) (lf 107763951239216) (lf 95117487743109)) (node (lf 26941055131661) (lf 8264979098121896673304) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 8855392020763685584954) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177933) (lf 7453205258689818394636) (lf 16175177933) (lf 16175177933))) (node (node (lf 10182728842672787832836) (lf 116557561364520) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8855301943827497320592) (lf 8264979100320919928860) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178595529) (lf 9150620998433449492552) (lf 132505178595529) (lf 132505178595529)) (node (lf 991349) (lf 11408850964) (lf 991349) (lf 991349))) (node (node (lf 18143888187405) (lf 1116994971229945914) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816283967642) (lf 1053947873035026472) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610379350227) (lf 747682208390889498) (lf 122610379350227) (lf 122610379350227)) (node (lf 3522841) (lf 87971265249306) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3539287) (lf 114360215797796) (lf 872488965)) (node (lf 11611185315) (lf 1117024657037197319) (lf 11611185315) (lf 11611185315)) (node (lf 127007083520195) (lf 9150638997438796218412) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892455) (lf 936849886690279432) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 117656804573195) (lf 13289062470) (lf 1695889)) (node (lf 792728653582860428) (lf 8486403077401597247512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849541) (lf 7527172407557188288576) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 7305703363693911605260) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782145171) (lf 864785695783780396) (lf 118209782145171) (lf 118209782145171)) (node (lf 12349489316) (lf 9150485866255372320796) (lf 12349489316) (lf 12349489316)) (node (lf 8855446076609906933904) (lf 9150566957436944203852) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712007864) (lf 6272586621870053474326) (lf 16712007864) (lf 16712007864))) (node (node (lf 6375612447) (lf 1116998269764829248) (lf 6375612447) (lf 6375612447)) (node (lf 12819325103) (lf 1053954470104891432) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 999895882152001584) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 8191147086930162090010) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 3359079) (lf 7305793449980110340134) (lf 73735)) (node (lf 1035923583015338118) (lf 8855139800492854706200) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1477224663142154308) (lf 8633995060882726027318) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1071984270166769830) (lf 15570370568) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 2214731785) (lf 981868290710913048) (lf 111063425695806) (lf 2214731785)) (node (lf 11879702695) (lf 8265123213309972791320) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898083468) (lf 8855392024062220468288) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792661942320) (lf 114358605185036) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 101715631349911) (lf 864791193341919286) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642841255) (lf 9150593952646429409308) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 9150621005030519259220) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 93468555034646) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 963882479503720524) (lf 14966841503) (lf 14966841503)) (node (lf 869299194036617376) (lf 1080987063388209192) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14967070935) (lf 1044912088490803208) (lf 14967070935) (lf 14967070935)) (node (lf 3522861) (lf 90170691190816) (lf 3522861) (lf 3522861)))) (node (node (node (lf 900803497552822404) (lf 3482023) (lf 909828291207708714) (lf 900803497552822404)) (node (lf 90068884478223274941366282) (lf 6715389545532692463640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249731208) (lf 8634112154473037873206) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1630363545429098538) (lf 7674521151578461880332) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7674638256168252833928) (lf 918820095219302428) (lf 15570878534) (lf 7674638256168252833928)) (node (lf 62125695672337) (lf 1116978477548240924) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714443) (lf 9150666030031676768320) (lf 16040714443) (lf 16040714443)) (node (lf 1085498367650955440) (lf 10334978068) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 102815008792731) (lf 1080963975187660854) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184537) (lf 1053936877918584872) (lf 136902151184537) (lf 136902151184537)) (node (lf 65426780905495) (lf 9150621008329054142554) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211535) (lf 1044943975268007958) (lf 3211535) (lf 3211535))) (node (node (lf 106113677893785) (lf 1117009265149542484) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235375299) (lf 9150449846254446313516) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 7010456377123196321800) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162431) (lf 855785095008075808) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1044926384021225508) (lf 1335429)) (node (lf 11476983971) (lf 1117015860944044039) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 9150539918246993887276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638225061) (lf 1044926382142177288) (lf 15638225061) (lf 15638225061))) (node (node (lf 112710479093893) (lf 3391869) (lf 7674755358550294872112) (lf 112710479093893)) (node (lf 1351106279510458380) (lf 7527136356769936703512) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058124478159274122) (lf 8265123232001670463546) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906480301) (lf 6494001588452941152268) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 119856096297000) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 7527136358968959959068) (lf 3959873587) (lf 3959873587)) (node (lf 114912724066449) (lf 8043735291414593568844) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147447) (lf 12751192084) (lf 8121147447) (lf 8121147447))) (node (node (lf 1279039888305586188) (lf 918839886428602432) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244527) (lf 954873077803057192) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245066955) (lf 101165808132128) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 828753601236353050) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 7010528451209908797478) (lf 1409392645)) (node (lf 11611185285) (lf 702645107438092312) (lf 11611185285) (lf 11611185285)) (node (lf 127008023044291) (lf 8855274924974350483510) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219110) (lf 7453367386077380771848) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302663) (lf 83571943735320) (lf 127556906319946) (lf 1302663)) (node (lf 1062946280693858444) (lf 7822338305145354944536) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301381) (lf 8855337980866691924032) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943847) (lf 882806691430170636) (lf 16040943847) (lf 16040943847))) (node (node (lf 7896026205551489900678) (lf 954857688062918700) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 9150503880653881835548) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 8855473095452583051340) (lf 6107603027) (lf 6107603027)) (node (lf 16040845503) (lf 7305604289999667413014) (lf 16040845503) (lf 16040845503))) (node (node (lf 4228112407) (lf 918844284475113544) (lf 4228112407) (lf 4228112407)) (node (lf 7084410014100092207262) (lf 981901273039798312) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832738461) (lf 936859781019861066) (lf 14832738461) (lf 14832738461)) (node (lf 3424553) (lf 7674701303260138422298) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122439) (lf 3359083) (lf 108862791794726) (lf 1122439)) (node (lf 26940786663461) (lf 837753097467265048) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 8265096208204882935862) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 747674506507747340) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436088337) (lf 1053925884748972056) (lf 1044943978355015748) (lf 5436088337)) (node (lf 12819226795) (lf 8634085116382599184408) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 8634040102376557953088) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107217) (lf 720658405899026452) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87971199107208) (lf 954863185621057590) (lf 87971199107208) (lf 87971199107208)) (node (lf 828762948696850582) (lf 9150638988642703196188) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1531287650685304900) (lf 8265123247394833252438) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3383707) (lf 855785094336987158) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293661) (lf 1080976070084001868) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115221553312) (lf 1117021358502264872) (lf 106115221553312) (lf 106115221553312)) (node (lf 14967038159) (lf 9126969352) (lf 14967038159) (lf 14967038159)) (node (lf 3277107) (lf 91270202834976) (lf 3277107) (lf 3277107)))) (node (node (node (lf 352267) (lf 3391859) (lf 127555698245674) (lf 352267)) (node (lf 129204227498147) (lf 7822194189957278826520) (lf 129204227498147) (lf 129204227498147)) (node (lf 50032947060803) (lf 9150639002936354357302) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411962027) (lf 6272586616372495335436) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812127763) (lf 1035913685531148316) (lf 1071984268219891786) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 7379472334386467536924) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1712209) (lf 8855355999663247949896) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 101165807435796) (lf 958547) (lf 958547))) (node (node (lf 120409073885339) (lf 1116992772475125814) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 1053942375476805672) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631447) (lf 9150621011627589025888) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326223) (lf 114359276273686) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454621) (lf 1080981567373705302) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734143692867) (lf 8486403088396713525292) (lf 46734143692867) (lf 46734143692867)) (node (lf 123709957996704) (lf 6493974564656153624584) (lf 123709957996704) (lf 123709957996704)) (node (lf 3408193) (lf 12349341728) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 828759099465662500) (lf 1597575)) (node (lf 15235113123) (lf 1080990363466727526) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 8265123224305089069100) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906709669) (lf 828759097586614280) (lf 15906709669) (lf 15906709669))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 122057602613296) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 8633941001194523066392) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 8634085135074296856634) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929839) (lf 1044926382410612748) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47832446984211) (lf 131950455947304) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466531) (lf 8633941003393546321948) (lf 1466531) (lf 1466531)) (node (lf 132506252353737) (lf 9150539935839179931724) (lf 132506252353737) (lf 132506252353737)) (node (lf 206716307161204) (lf 13288128532) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 87971467575436) (lf 981890281211904064) (lf 87971467575436) (lf 87971467575436)) (node (lf 11732417495893935505438) (lf 1035937872303685672) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999920078253801626) (lf 792724801734443046) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178785) (lf 828755800259641370) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 7453277330577507614758) (lf 9463472261)) (node (lf 56627600613411) (lf 7084252369413516525592) (lf 56627600613411) (lf 56627600613411)) (node (lf 8486466154191170060422) (lf 9150449851752004452406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 108860778528776) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695903) (lf 819738704393715736) (lf 1900728) (lf 1695903)) (node (lf 4228259887) (lf 8855355973274968883224) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323533) (lf 8043699256020504772672) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 104463000387596) (lf 16040943791) (lf 16040943791))) (node (node (lf 13745439023113) (lf 1080958477897957420) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 9150539909450900865052) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839151123) (lf 9150548947436481200212) (lf 5839151123) (lf 5839151123)) (node (lf 15973728446) (lf 87970996813846) (lf 15973728446) (lf 15973728446))) (node (node (lf 10805829783) (lf 1008916276754251848) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028256) (lf 1117009263874179112) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034767) (lf 5903588682303826657288) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195179) (lf 7674737332057157451802) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926082057) (lf 3162479) (lf 114360350015526) (lf 40134926082057)) (node (lf 1333091880732508196) (lf 954846689523728408) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912455598217) (lf 8486466144289054965814) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712081641) (lf 891789696731086860) (lf 16712081641) (lf 16712081641))) (node (node (lf 11879456909) (lf 85770966990876) (lf 122058944790596) (lf 11879456909)) (node (lf 16040583343) (lf 9150620972045170425880) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 8855419045659984740416) (lf 6375989319) (lf 6375989319)) (node (lf 132507191877809) (lf 855766396733407252) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101165808427144) (lf 1008906381149601846) (lf 101165808427144) (lf 101165808427144)) (node (lf 12416639129) (lf 864785690750451752) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 8855473100950141190230) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260681) (lf 1044939577221431318) (lf 3260681) (lf 3260681))) (node (node (lf 87046200935750735069642768) (lf 981901276059746388) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 8264979109117012951084) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 6493929528659879837704) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473719) (lf 7305676353091263610912) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1400971) (lf 3539315) (lf 1044943976610185258) (lf 1400971)) (node (lf 129205167022243) (lf 8855211858086892765208) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509478091) (lf 9150449853951027707962) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071986469458493610) (lf 7305604284502109274124) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013756563) (lf 100064618266664) (lf 15571075166) (lf 12013756563)) (node (lf 132504104607919) (lf 8264916049926136627228) (lf 132504104607919) (lf 132504104607919)) (node (lf 44535388905489) (lf 9150539933640156676168) (lf 44535388905489) (lf 44535388905489)) (node (lf 811091) (lf 909815090625380372) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 918836587893719098) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414162721943142426) (lf 1008908577555300392) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122060220711062) (lf 8855491124144743727206) (lf 122060220711062) (lf 122060220711062)) (node (lf 3277077) (lf 130851950936086) (lf 3277077) (lf 3277077))) (node (node (lf 123708011454609) (lf 1008926172358901850) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953832472922519257092) (lf 7822338316140471222316) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6913024067) (lf 6272631650169745866760) (lf 6913024067) (lf 6913024067)) (node (lf 3522881) (lf 107762877497376) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p34568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4966354873e8fe320f43f85177808245da3c8c8910f21495e03980cb052600e4044525581e604f4091525380fa07249255251837e030a927c4350af944b603f912c8ee7015c020806c814b1dcc052524d8082457a925c0ed2493139c0614d218ada34823bfc8610efd491e4028758a48b21cc40087ff0789124e0408492a48703a410147d5814a1f5409244978102125a3b0c33b0ec148f691e8496a48300bc046523f8eba1f0291ec01f0185479e8f380a48eef1ddc052523b809e05040925239880618aa3b6c76d014947968f2824a90ef226443b8704a3fb1b9c18851ef809e096401980608fa71d743e947b18282033c12d82bd0ec3013c3b0883d0f620924005800523dd1d8602787610f1247f291bc6e7061948d61458308a4671e143c951f3801e02948f987468f8720f43e152318dba4532407c7f3101d48be36e83108edf1dbc052522d85a61ba2915c031009e033c0c480630ef71dec0875229a42e0f12913c4012275481690281dca3f3084c8fc5225809e031c044806324471d743b3426d86ee09b2910c53d0b7a16228eec05b23b9487e03b826ca43b097c3dc888aa4370b9c1e247e591321f9290cc7c3107a1daa406c07b01be0a9c4065217910e1fe290ac2cf04991c8639092138e62221444c88968f7321bc3dc47238e1e14dc39147538ea6208a8eec2cf23b9484629885e290672264419520f8d32192a3fac2f107791f8e3f188a30fe9221e44488868eeb1dd4052481d91322072906c3bd0eaf1d5c3f1520b83ee0f523bdc77b11261d6a904c4e901851d1606d8744a40f01640e5834b02611ef644887bca40b1e8c3aec8810eb947fe029825b23fd480e0a081dca403228c3f151ff806201823b2c8930ec944be3828731225e21d2406c04501351efe03b8053042247fc13787af0f5b224c3df474d8352062c052808b0eda22443b1474580f600fc04d40078f5a1ec43a2874d0eb2203400347718ee20292003c00700c920264408808a3ff084412551fd80c2000c091515b8082456a17bc2f701491e1e3c380a48f0b22043c247d58f0a22043b847878ee61e1c09142f78eea0bdc3a687d4800f001c213478191221e028fdc0510066033c0a0806123c302948f08758a3f30b6c02d834904991e564308794a3db47b43d651f78362048a8fac8910f5901a602b8068900b224440251f391261dba3cfc79f03bd479e8f38774830301f40c051f181560c228f7c12300c21e048f6c8910eb147ae0ee87a1821e1e848f4c8930ef5478e03f91e2a2d302048b451e784921d343d84859913221628f2c7b1014a1d343ba51e385ae0a120c2c07d01f206128f0c8910ed9477e02d82db23bb084c126406f80ae01ba8edc05b05b6084c127486d8d9a1d463a8886c88bf010c22f51d980fa06123f0c6af0e75101e20385b30ac11d563aa87e08437086410d870ca3af04741218f48a3ab197439347238ab2208c39187538ea622328e9c1d50bc51fd63fa83bea3a3024c26751cf8e261c7a0c8c16703211d3e443874f0ff20ef28e6c0eb040d472e38c841f0ae146e618d83308bcb1cc42f291b9112d47261b0872aa38f0d9439547578eae1fd28e2c5410ac5470e1df834123831fd43ecc8a30fb146fe18e836d066146f6121905ea377178440e91b99132210a8dbc541236b16d42b151b386d20cc28d8c31d066146be2d48734a35b04741a0487990f21c128d5c51d0dd920c63cd881f9112207a3ccc83111461e628d4c0eb07ad469e02f8de2a34b20e442587eaa347206c8d0c8a31061196632c8726a33f03a4184519d8cca1c9a8cdc74f0fba0d028ccc81b104f228c413519787160e341948282a32b0c1c17f80c2a32716dc04981f50345464610f82d90505463e38e811d0ae5463616b8280a3170b5414151898b661a4c20884c4a30f1a242d484850989461638f91838bc214c644388891089149e29380af0a61460638885350aad45fe00a8029082d45f61c5838f22f701fc10a82d7050545e61d2838aa2ef015c0728068a2eb16bc102820303820f428a5c3e722951fbe04084eb07ce125a3e8c0ab015e15f42ed439f857e0bdc1cf87d111221fba8b9c0af017e080a8b8c57d22c1202e405878790c21e1a8b7c31d065d45b605a80bb005945ae02e84eb087545a62768496a2cf16bc26551658e0e15ea8b1c4e722c3070c2ed515f81c6015c0a98068a2bb16bc267420b815202dc1034205841602ac102515b80ae118c03651598d2e1cd28abc4e70a5d45561889153817a081a8a8c05701ca01b28a7c05708c201b28a6c0e9079a0c428a5c08109d6123a8a4c5ef0e69451e2f48734a28b070c10185eb0e69450604083e12281450e272805d08aa0f7c21e445f80ae039c22f806ca28312a4271848ea27f152c2a6870b22760cba89ec731077a225c44c87f6a27708e4118802ca2731a5c89bc5b70e6944d623d91338b0e44c63988831225f228c44a512d85b20a12895c217050144a623d8670a24f0a54892c7310f9a21bc44e51238d2e44862d78734a23f11ec2c6511d8202068288dc50d0a42030a88cc70f0e2a1c8a88bc3670e554456080817ea2271c1c326864905ba0932392c70f0e49444638787170e45443e2a285470059443617686d2a2170c5c1ca8378a21316f429e8586a20f0bb414a51058486097a38fc70f0e3d440e27e85031a69) (ReplayFast.packedGroup 6 0x1f9a9a0c6050cf54cfe2d484850b354cf60bb859ca67714c438f53398c1200b299bc823111a1c7a99ac81f0ab14cce442871ea6631824303802ca65f215c43f532d8a86166a995c6990e714ca62d28734a64f16bc92a53258d6a030a991c71f242f485c1df41e583ea0794061532185da0a5a98fc2df0d894c76362931b85be1cf298cc4e90be14c5e18183d4a62b09e433e5313846a4c4618e8332a61f205c41b530d863a0e22985c3030dd94c2610a8282a60f0c741d2873d0e760e2416c84f50d894c1638f888710b54c0e9109301a5fa20d297fc7e725fb221c38f52fb89de1b1297cc5370b194bde03d80dd01854bd62d485a08faf18dc42a87d6a5e7011c04e515d8926125c1f0915ca53703ac94d48078eca201a923c427248e013a924c1c301d64922978c60b0cf54bbe2d881a6a5db424c766c449211d3b1676686311d894bae16883c723f94ba601f809ca5cf0b4c36f84e90d894b9603e85cb0b8e030c00d817ea5c7071407c817ca5c31a5c26652df8b32445296ec0ff063a05f28a7c0e50086453a96dc13306be04e296cc1b70676048a96bc5490b4a17142cd52d5819a00ec250808ca51b1a1c94652d382fa0604080859aa3ff0c34060852a8c27184c8ff46418c821c32968c6df06214b3e2db809ea59b17242f84347868e4b2e1f583e90e194b2625e819d01394b1e1f28416a58b067439a52c389ca10f2960c85f106a161a95fc6b30e714af602e80c2a3db08348f791ed04914aee18d832ea3fb03b48fe52b988ae10f295bc0590396030a95ac5ed04114ace2e4873ca563073409852af8d121a02956d1c107794aae3449136a5531af439c52a78c0a1892952c68525471aa433f52a185a61b74186529f897a1cd2928c05924a14a763728734a53717b41035299839e0eda94bc5b30e69489634787348f2705ac9128792a52b1c24198524b85a2073c92552938d1e44da948c541080d4a3e1ed8424a4c7072c02c9262a51b181434047798ef2043a945d1a110821782944c5b30ac54a1e272843aa50b4a0444a528389ca14a244ac0dd11294a063708734a4ff0dec93ed20110fd1de63c087788f3f1db43cf527b8fda1c123d0c7a103bd49e61ef8442a4ef0c741c74f239e4604fc7b9527589e60f7c21e5241a48204c2939c04100d149c61db82df0e7149be1ed8426a4db1394221526b8ffe1cc2934c51f0de1496e28a86f0a4ab1a2439a524181f60cc291dc693226d1e46416887483bb03dc0d487670ec61da43c287910f4a048c0b581dd066e0dcc1dc83b6a45702243b392258efa043a8fdc1a9031200c490251e581c212ec04f517581d6080a8aac7311f8b1ffc1df48a38b5e081a1f2c3e507c61c32156c045055a130c04f48a1876e0b7c44fc5c90e71227644b88490bc1226e075852891330fec2ab48958a5e496c295489386ee3f12448c05323c91d36064874c800f01540034889835647ea136c07704d9220607a922a90f301cc912486f8b6e45d2432c0e922a9218e0d5925490c306ac91d47b183561ec23dfc0732481019616187be809f013c0324061809e0182031c04f00c505ae03a816a8493014c124408d80e60232137c07704dd109e02a8426811301cc044442580aa1092215c055085510a602a84288497014c125412980a204a2092c0510249049e028812682470144091408b80e6022a2aec7110ab9156e388855a8ab31c442ac45578e22155a42fc88910f1214e44488529057222441548139112204a3eec8890fb91ede44487b68f1b22243c6484b913222523e4c8990f911d2644087488f5322043d4477d91021df23b6c8910ed91d0e44887429003224442f47ff90021ffa3f6c8010fd91f3e40087ce8f7720043dd479d90021e723c7c8010f1d212642588489073212c41c482d909620b2411c84b10452066425881890bb21bc42e485590de215240bc86f102d205643788148e97228c3a548579146215a427c8a3109d1fce3f98864907f1fcc41f483d907a218a3d5c83d0f550c6643083188f4b21843d2474791261d1a3d3c8930f4d1cc64508730912f227c3984895912e1cc243fc8950e6121f644e873090f7226c398470590fe1c1243ac87d0e091f5e43d87048e9721d438243198fae0c62007c74b001d1d263a4800e8e8f1d1c00747438e86003a902c0cf009e4812933c04f035203440a1825b0062062490251f781ee01448fb526581b600fc034521580b648528c8c07f2321462e03f918aa31b01fc8c6448f8102123a051c07b0145027e03d809e849b016c12644918102124224ac0810929095602d825484a3016c128424f80b6093a129c05b04a50a2603f8288850301fc140428380fe0a0a142c07f050944ae03f912a850f01fc143443d80ba10f2098c059026104de02c81368273016409c406b80ae01aa038c05700e1027603d809c813701ec04d40a180f6028209ac059026904ce02c813280db015c036511580fa44520bfc07d02fd05f603e817c830701f40c1443f80ba10fa220c05d088110ee02e843aa2d70f9c8b55151808245428adc0e722b5498e16f9208a4c31e8c0ee525f80b206fc0a78130a40b481403051ff8c2200b23bdc0d10ef647fa3e6c86f0f99497606891fea4b712fc8a44eff8d261cd2747ce8f031606247304e8f9d1e063477f51638bda458a1d0c7890fe20e82221c05d0885)) (q (ReplayFast.packedGroup 6 0x2c40108139072602cc053807b00fe01f49598ee7061e081c7d68fa51d023e3c14783bb125d3b9e0588021072604c4501c0b3014e0c344d2494fa82225e4058802111263be4774940b07261ccc098894f134a0e4c0588021027201fc03e93e10e764a8c36e8a03125225b44ae826702ce3e9a501c023016602c4010813907261f8412a93e100fe4fdc1bb8167122e40ec50149a587a2053c1ea49a180f601fc03e8e771f0a063c773494fa82225e405880210272224c77c8ee928160e4c399870f014e4f84959873b0fc24a8c8e1820713421a640b3894f072a26a44d29405125d253e03f807d1252253c4b681d704ce3e12a08cef9281f1ccc03f807b281b08d415a540ba76623929d5d3ab0e3d4de632b9378a80b17f4133932fa65e19ba774c89312f2045c7749404a077090c81d5405a80a2392a03c73300f601fc18182b2a7e321f43a886ce9dd325e47748021016204c49f8813927c2045c387884b0e621f6c3f6837b02ce501c4ae53f186d24fc29f0c08100fa4f82951c08100fe4a8aa04c7090665501e38b83409dd3224c05980b1076e3ba4472894f0e1e212c3fb83bf03a2396aa01c3bd28031fe49fdc8870e493ba63878979022e0c5c38b834110961f6a72dc07b00fa396c774519b822e466a9bbc3930e793be605880210272265c4498979022e4ddc4ae88f5062e3be41c994029df33be478793f7a8124fea787c07b00fe0ddc754818d1e1d3be603d93f71d133c5c0c68ebe9cb7396c77c818d1d114fde03e8fb8a38725e444988f512ba1c5c18b8117016602c403d83b7133e0e548e183411cb60dec9f1c7e50fb54dde05880210272224c4bc80b326ee0edc9f192b30162029c1039406a7c71c5c18b811727c623a41ca9400a7c700840b393e327f53ba67748f88a6ef00844498979022e01ec03e937724be4f7c9fb540980424f8e92f93e2a7ef2394a02839327ed4dde449897926ee501e472816727f54dde05880210262045c1b49376a7f701ec03e93fb1ddd4dde9bb9405862e500e38b940186821c7c9ffc755111d4ff68a883d6a337059c1bd919b0fcd4fee7c7818f1d0149fe0b3927ea7f317242f953f58a5e132a4cbc08100fa15242d04985805e018c91187be912725e401080b10262045c9fa8985132e224c01080b1026202cc03d807d076e07bc0cf4893912607bc1e9499780f601f439981a49127020403d807f00fa0cc439a819f0e1216dc2d581d10d024fe48e18997133e224c4d453f9810201fc03e895512ba25b4449c47b2102224c86749a193420e544b053f780fe01f47da907306ee428a8e1c717062e0e548e153f580f601f40a7819e930b00840588131027246dc4bc898503a207bc92f872b12ee27bc4d9871127e70e548aa498580f601f40cf497f8ea615624bcc02112f2239c03d807d033e497c03d807d034a1ccc2db85ab12fe2614198808100fe1c24340898908f642d29f8c31506614fbe05980a706194fb63a8887ca66b4cd443d53eba6c6155a9f4cfb51d7a062c7fb497992f24f8a9f3c6a90dd94f8e03d807d27bd261e387872092f300840588131029e04e40598369076e25e49f181d7130d3ba6774818f1cf5396e0c4818b1cb54f8e03d93e31e024f960c68e90a7c701f47c753e18a92173c2d14987a566261a9efcf151f6a063475e53dd85aa085c12753db808e027a9ecc26710fe48041bc421d843a087c38653d7a21216f441988430bc54f56109824ea7a702ac29653d181da14b295cc3df25714f3e07483cd06114f3616381bb0ee14f2e06580d51b7d4f260e3838502f94f1e0e080c2a78b03a40e180c2a78742ac22690b8a78313cc22053bf859a0a749dec21505014eee0e082d107960eda939c0e324e54ee6020806aa76f4404831863121dd4eb602c93aca67b152499e53b5a742030c03e838e9cbb127424d8e5ca57b4af41b853b38e1e484e9099110a7630bb489e53ab8d9a4e9e3a8888aa57b4e9c18e93ab274e070410482010b621cac1c7807d02e6497c95e4f299e463ca409f8f7f0cd63d3a794cf0f0cd63ca29d7c6830d12123a95ec3af0b921ce42f8857f09d24af29d5c1c1041208042d8807f0b921ce42f8926327564eb602e857ea757070410493a10b9215fc1a2c4f30e710cf619e86fd06894ea614793a8a46703d409f9232a753022490c921ea74f07041db88a1015a08229d2c1b101ee05aa9d1c849112d4e8603f82d701854e7e3f7914b0d1219f29cec2db04994e6e2d581a4a73303fc8ec47d580a21f52919c1b102d648cc092523fa47e487a9cbc211243d4e56024802ca72718343865391838a03e409c538f89e211029b9c4eb26e54e361c2918ca7170aac189c0df013d0c2e18980ad06154e261d1832307114e1e2db8099034d4e1629a8558a70716c42f953818b5a1cd29bfc5ad0ac14df632f8728a6f715242ce4195906206529bcc4090c494dde1c983d2880f150c20353758d0a1cd29b9c3e708794dc634686f0a6df21f49b6c7510da54dae070809ea6d3011c259936787c2105a9b2c7090c554d8e4118896a6c30db4395535f86d21caa9aec5a70a86158a9adc5430acd4d6611a8332a6af1984312535586d20cd29a9c87f10ae19c29a8c40b269f15042b2534d881615a29a5c51f0bf14d2643e885d0ce54d1e38386270c4a01241f18416a68b10443155343903e) (ReplayFast.packedGroup 6 0x1a0a47cc26720ed239e9ec88e18d32224e1c9873a861f09541b5830f11c2239c44988f892531a3c7d148f9a76624a2449c89305c60f1c47c870f1096252e43486cd125f1a6439d492b80f601fc34a940c91f302cc011824d079a0f1c72a897300f601f40cf88f91207268472d8377125d224e03d807f1125239e470892b04aa0dac187894b1c12239c38b80b300f601fc011807d049a240c38f888b0f721d4470d82230d2a0acc17183c7079a097c72d892f0676394c0c4818d1cd1395603d807f06063b9a70dce0911ce020403d807f055e0ad417183c7079a0c0c34589a1125e26344c48e8f0cd61b32704c07b00fe01f40cf81a5079a274639982b291c30dac18788e1133f4ecc4a5496180f601f44aac5b50349243e03d807d1e71240603d807d273523d62d28e5891df16b48e2483d8d461dd641e877491cb3bc40c58e5488ef11cc23b91f291c30dac187825512c224044aa88e511c2268447080b30046093400983cd0792457c4878f0f1c352396040807f251a02cc011824d0162029c03d8369133e27441e683c90406243c2d285af1d0e23bc47280871d42370c12d8e9491cb020403f88e51e6a23d26f5c70f27b1267e0538013133d25967338e75067639ea497c07b00fa24bc72d495592020dac18782670e66020403f8e870cfe1adc4c387170e26259248bc11d12270424770490184aa0dac1878081002601fc7cc83cd0792457c4808fc3121f02cc011824d00fe01f47978f931f3a3e846f5833b1d492406009915f07920f344b080b30046093403f8fb703fa3bd44aa8eab12023b54704825d20652406040807d11c2240445c8167122e4b5c2d0859f11d2244c29985bb1f12243a76ac25904ae3862755c0b30046093403f901120323b7c6ff8ea584b624024aacef50e6a004c8af83c9079a02cc011824d00f601fc77f861f0d1a386c7528eab00f601fc03e818d010e3b54782833b12a93a8603d807f1d4206347854ea580fe238447c82eb20d9386e03d807f1e1a419c81b8ea51c36063412d88e09f87099c9468e869f6f02c40538369040527464d0940a91df23bc0b389d09f631c2c1994fa78d1a1cd27d2c2671b213e8e040807b0a32132a7ccc25506d60c3c4b0940b13423bd61338f431d0f4ecc4b64e59810201f42e3859e934301fc4d08e590316063477a4e59934201ec03f8e5903123a1a7c2d2ff06f1258603d807d12c23ce62d881f70345258603d807d12c23ce42db81a492c302cc011824d0e1e01ec03e8def0b56067c0e883c91e86258450ac8971092178c500c5bb0e792586040807f12c2280479a8a149e87020403f928c9e731c3c90989549dbf406c7a1833b20213b6e23d85869daf16f47bd48e9810201f42d388e89dab3b6c72983c91dbd394e76a8e5303163b5a76dcedb06ee3b524fec71d23590c3e12a80b1014e26441878f8511fa059c50889fd0b4a169c50e89ef06d22374101810903aa3c024fec99104aa0c3c7c288fd02ce28444bb808100fa265c2cf85a113fa16ec299854313de3ce47c4c71d023a04242b991990ab13e164bb80b3004609346f7807b00fe01f43998f85128e0acc1e6819e9f0b16ac50885b713b6020403d807f00fa067c94683c9145a3cd6133847b1e6a41e27a5c5370ab13ce61b488dc9e6b3d2c19d903891d3150c2d0430f861e23f44bb80b50166029c03d807f004601f412688e9128e37bc39985b70b62501c15989db143a28d429683c70a023edc7cc833b1e7137be03d807d0349267e1b4806891d3020403d807f00fa069494685b70b5628b44ed8a1104ce11ec7d1430f810201fc03e830f11d24a3451682671f420f244d0497984ce3e4a187c947061e23a61b480b3004609341c9818712ee01ec03e88e9079a24be497833b1daa3cac0c78e6691d3249c053801300d22374058807d07aa080c95989fd023a3cb46ed825b1e610c3e053807b002601fc03e836911ba0c3c449c69505650c3e1e383cd1e6a01a47c481411bdd09560588021026223a41b480b112f2224c1878255004204e49f0872b11fa25dc508831702ce0dec3f6899f0de61cc24cfc97904aa224c18780b1004204e439588fd12ee0c5c9f0919b1421253e2dd858891d30954187889312f200840588131027202cc1db894f11d20db447e495d8cbe1c9a31cc6390e19253e39588fd00fa4f8450881671f6123a60a78e5a84ab0c3c4bc8021016204c412a936111d124be03d807d1f063b940c78e7491d325dc1ca89b284ab25e40588021027204c4187894f125e224c47481670726020403f935f12ee0c5c959873b133e09544ae89471b22099c77cd28d14593ba643e87510d95364603f807d06fe364493e495d946a287405a80a7010201f44ae8a2d0e6a1a5c4ed852d08f614047e1495d8d161cd212ac69912ee0c5c059807b00fe008c3f086a904aa289451685fd12ba280c4a38ee78d220aca501c26706fe19bc4d2c85d0fd1257603f807d0db20c0c4ae499f81620084187813126be25e44bb8393129e24bc44988e902ce02cc03f802300fa1ccc4d2940f133e1f8412a8a2512bb249c4ae82431f25267e058802102620e4ca078a0290db21b443e495d8166029c4a3830d04ce4a8c51648e991ca23f41ca935f11d1253e01080b127c204e2497ca1112ba0e54395836f133d0c3e44989791dd2502ca08894f1e1e))) (q (q (ReplayFast.packedGroup 6 0x320c4b98c890a3617d40e881e503f62c444cb8a9092e71bec76f493f812a4acc44f82df0e2e0eb44b983b112de1c4c63886c101861c3c0b185c90ab6275c58481e50bea24fc28d8c5093af025438787170e264acc44f81630b9209ac2ad88ef075a316c16f8973076225bc63886c1018630f41c986fb127e314428d85f503a207ec544899782120efc2ac881f0ff124fe44f8c1b0d321be47db887f10ae3e822adc6990b5e16942ad83ad183631447db8c688ab71a646528c8919321adc7db8ca884d73cbc1d28c3684d317c49d6911a82c70254959889f05be1724389871702c6306c1da826b1442287c6bf86bd0ab609a45a8455b812a4acc389826b132e35b41c986fd0e1e49fa135c09525661c5c389889f02c6306c1da899707261bf438786b71ae209ac93f8b5484d74acc44f82df0d821adc5138a290b9209a62d881e5192617d20b1c99706e60254959889f05be1a642e487130e2e1c3c0b18c7112e625bc63486c11f6e31442d78269038217ca134c5af076e030c0b2c1ff0a3617d20b1c997012a4acc44f82df0d320e4c38986fd0df61be438783b5127e16b42d785b1168a349459a89d70d8227e45038a0d141634b406180c50e6221fc44b87ed10ae208c1bc837b0cda09ac134816302ca11e423a87710e920ff4086855a93f316bc2d88b350dfa49fa4ebcd6d1f6e34da49fc095113e172498c809525661bf4387839327b2265c44f869913f224fc5068fb722b2275a4fcc0952566172444f82df132e0ed44fc85f1012a4acc44f82df0e1e1a6469280c30b92356607585f29a4b27547db8a089927030c0f280e125dd2d166a18fb71a392cd65a28fb7166927e62f8851b275a030a4cbc373012a227c2e485a5132e15244fc937a983731c435b8c7493f34b5c27789f8968313bc33a83ef092127e6959889f05be17249fc857b275a079497140958e261c5438b8c631abe02546ac85c70e7a1ce41c983ad0d321adc6498d630b4a1c3c37e86f90e6221fc3f6885706f619b40b084710b3d025638987151abe1c5c63186fd0df61c3c04a839307660ed41d68c93183616ec2e5873713f2182c398887f0fda46841bc858704ca11c434149f993f227dc0618b411925306e4fc89f70e721a6436086b70186358c37e86f927b2306c7db8d250d2e3e927dbc6f908f621f442e866c9683358c89a8d2516820dec3f5c7eb1072162204ac7150df21bec37e87170e26357c4fc89f718c61c3c39e873b0b7617342e586990d861adc0618fb719260c8c6b1858313f227dc1c4838b04ca058404a8d25223e44a47d1c85d106d0256061851b1f860a0c04a86971f453f0e061802702fe079404992ee9f6f358c89a8d251f4a1a5c60d8b4114053e9628d8d630b062d045018c1b012a3e8e8ae9166968305840b3919316813e8644f869918e231a435b92d718ea11c4336479980b2015c0fe8156832716243cc81928dab1cec36a87269f331abc39c4f938a821c327b2c46b24da11ba79cc5b10be93cd61af91b89e5f0e9c39e4f0f8e660682786c48509993c2e3018f0a9d43189c312804926cd3a3e04384a790fa205c2534e8786420cca73cc69b0bfa19b2737c69701320aca72cc401081e00b26c8c0470145289649587e8933f090c8264955881611aa3f4c7e91d0e267c4c848f983fa0f4a3f4c30f0e561fa2449c10927091fa63f4890f1d1e3824187894711fa224c2d788f91cb2284247cc947121e23f418b8167264e3e94516489380f601f44ed808711ea23e450847e99c123a1c1878e8f062e1fa444988e91422251c03d807d144a255447e4a2593b601ec03e808711f3059c73c48938b66224c92a8a2c9127251c13385b311d2284403d807d1b22059c0d288fc8fd3382474389471d1e0c5c18789ef0e221fa4737889310fa217447c8a2d04ce4f641c98e53144a1cec34c866f0bf61a4c51a8a1d016a029c75093790a5d3c2e32b86249d43020403d807f09923c2c20485031395394e38d85fd225d23e6040807f0d121a042fd860b225e1c6c51248939c123a1c3f489471d1e0c3c040807b0d1e224c26585a90b6e284447e81671ca63cd2449c68f13de39bc4a3808100fe23e49468a2d1126155c1f992950c49224e13383171042206c42e92011d42224c1bc4ea18d32099c786866e9cdf020403e85330a6e4bd450848f9928e02cc040807f00461b6c33f8a2d04ce093403f89270ca6289412190348fd33824743830f016a029c75088f90a5a19847048e87128e3a3c47c80b5014e14b472d8a2d04ce276c4f78711062e3cbc3f48e6f05c6449a737c68d0dd51fa6133830f0d321b7c7878299010e23f41e883930e6e0de473787e9142221748944f359cb628b2797c30f0d1a088c77cc6270e120cba47cc30f1c123a1c4a38ea1143a020403f8ef9146a4a3433088f914593c3e38891249e1b17f43578a249df3276c040807f0a023be4785c26720e13a864ed89ef143a02d4053802500263a844e54f058d8a1ce2737c08100fa16ac2cf4e6b9e0a39bc24d8e6a9e0b127424f8f649deb1b6c297489d8a02227276fc3fb27d53b5618683d69d571c2c1984ea5a746178a750c529082e13ec1fd90a89d1f38244bb8e87861e1caa494c5af125139ee0fe81589cd307f41eb4e5b8d0a4a8a729c3171f49386e43a88230aad3826387884b110a1c924d0c60b0d6e) (ReplayFast.packedGroup 6 0x43544ea80bb016e176c2d488b093ab017402d90570c4240b412c890a91631cd4349868d13a9002600488a90856017402c88b1027e3daa458c42b1113017478f486182823b82135c05d00b23cf409f8efc801322a421584fb0a0a0024135844d00ba4352135c05d21de15ac310826a89f316a4458426b80ba016c02c805700223dac82b8f1f02ae40b401880f3041a09648f787590eb61e043b287a7024a4b6411381b121960a2c7e083c904d6082c7648187011500262b5844d085613e4282811f00ba236c392888d1092178c877800921a9049e2a092888013016402e8f6b0356016c82b801d0c4240b412c803323de08343ac875b0f021e9c4308127044e002407b833b051622247e090cb05864e3483e48a9885614ee02b805d1c7d10ae27c8503023e112c22388a914621c94442888d103a21246b18d6d13d646042ae85570bc614ec29c8537141235fc09e842b11b135fe4fb805900ae173c6f2442b827611140d581250f16203c215862f0ccd35b628188a909f62754223844b00ae104471d4d638896329602b8e4e9153112c02b8e4f088e112c02b88a91c7522c605b801b226e05fa454c6210ca6112c27c85050a06047c02b8d711c0a015c02d8e1500b2378c4548737194a22c4511883d0e4a06ac90848a980b6015c70a820d00b2378c0268e350e7606dc19d82c70dba388c12b88a923cd20f602d80571c2a01347288ca5059220f26afc5a70e6934b66548dd31b76062c6e84ca9995236fc0c68de89953063c0c48dbc98372d54716400d9836257a002c00d000a491a647c36d0e5132263468624987b0c0c1eb4c1b8a0625ba210c42112192d56225844d2149287e3ac880508490d961b287288ccb0dac39446598d2a1cd208fc9e90cb24d8408f84f7017202dc054805d00b2015c1048d2d143e22dc47f8907191230f423686651e7e402c188891f06763fa43648ffb0e6e403a50fcd2d016e4d840548209143e196402c87271836231c5aa8c8e983702e405480590cca19741888c1b1912096c7a981411fd1306e05480b90622016c4628b451abe236250fc65926c202e405b80a900b6015c70a872b0e4e0dac1048dfb16aa199432e83111c460d845a28c1b143e30f232cd361023e1cac1b58361016e02a4104805b00b2015c6b18de31c2a37ec65486589ac7017402d844b1ada415c32ccd630cb22d126b8c05d00ae393422590ec9adb017402c844b1ed605048014d6391a2140c46c4d5f85e24102696c3611315287e50f82f11345047e395836d023d349612b82591c45329602e80571ca218c471f42f58fa60bd2123c05d00b23ddc874833b0c62434439b90fc823f27a408f872b194a016c1b08d25048e417c83188d1118a02dc054820900b63f5c0eb88b3116e02ec05c91fd20820b9c17888bb11b246749c38528848f22dc05c80a9168a096c32c83112142091c84d4d25917a017402d805900ae378c7238e1506762d1471a82470e6e193a652c0b713d202a4104805900ae32946f18dfb195304f46eb4ca5816e02a41048059194a05040a18ee0994b0164647cf3f027e3c02644c05b00b2015c70a8f4902823f5a4f4c36b0e55108e02e80590a8215f2210c9e90486255a123c0bb0152196432e852e823f1cac1b580591ef643e464c80b70152047c104900b0282016c83080b9194a22da08fc05d21da016c83080591ef643e46478c990e5602e40268367194a22a447f8121023e322439c87271612197422e909f1236437c15e80d1048e108c210803523e5322602e90ed191e322432c8907083e246a652c25b21fe47f484f4b45916e2d1445e4c9980ae3932647c05b20c2016402e857f12221cac39e8c8f19321c9c39c80b90152096c917909e9933016402e857f078e2444649c25b213d323e393873d0e72016402e857f0e56015c72487b30db64bac32e89f71c4a24444fa82f10486266c1b28958991302ec054852f21f131f609e8de098d331a4638c14102863b72634cef7027e3cea62dc0bb015214bc347852890df02a405d852f0a521b9c43792809837306c1218c3d9232076c4824c3784ae389a60dc95f03b625325aac9bf118e076c4c94b5180ba016c357864e968b090c46a4b35896e1cd2588c7350b6a16dc20b4b09817202a496843ef87de37f2548c29d06112a261d283d4945316ac39a4a2780b601641d6832306b5288646589e303b62662506c8d5118e107c4664a0b916e244408e88fe940f016c02b8e0d207a097480949f984b6096480f49d784b622da4cbc695046a26369b2832e9317016c02c897386360d5a49fc05d00b62246301864c8f231c643c891ca8f8b14d48e585e1104e21023d9c0bb01523bd23d6c05b00b20e9c1ac4007800e092a3cbd1c1077d1dd6144832307151dbe2d581a68ed300fc06d806a8d4313cc21e455b8c161a0a1f7cfeb04b63f62179c4b305df0f8424742bb8b3247620b5c21b0499002e1bb828f05de05ac001800b05750bbe3cb87950f861da4136800501110aee15d93a884df0f241c4426b81ba066404d426987de1c320b1c0db00d9019603c866b0422058c448824b00ca1ecc17787f30d41058e0b1826f0f8a1eb43f9876f05e61a820b1c2eb05d21dd435040958e261c5c37d870f012a4acc44f85c907260b7c0b1826b0ab623bc49f8ca5131a262c61b8c7d191e1b041da80c304d2)) (q (ReplayFast.packedGroup 6 0x412c3d08863035603cc85a84d907ba0fd220dc057111201640aa88a50eb21e043ad81af089600c402d804d1fea3d648248863035603cc092841b083a0fd61fa874689f306e42b6812487eb09143b6439d9c2e06be02e90af035e14ec02e839d21260fd4444853b0062017427c813f1ada39fc12d925d0eb61e9c310902d041a08a2088c0a9003e004404e8417030e04423d0c01f002212a48a0935d082d1d8605d80a900224b2494243f580ba43bc0d7853b00ba1d841fa478985da0f123b0c445017602a476f9149073a111462d87610792017422280bb016e02a439a91490a5216dc101813b25da034402e805b00b23dac82b90cb04b60af47db4761888a02ec0549149055614a21cec39d017241c46b643f7a1ae1134875439d80ba0e7487783cd017248c48fe84450176017400f80111cfe0fd420b935d0c421854247902d0cf6096448e890b122a11ec87243f5a1aa1134874439d879a0aae39a826b816e02a42db88a2835f14ec444805d00b606bc7f88fd507ee3f94135839d05560fd41538fcd04b202a4008809d00ba111405d8735121616c4294891909f640021fac39d0556017439a84bd09820fd21cec05d017202a4008809b013e16dc80287350dc60c32135c05d04d600c474680c7073a1d843b380890516017402c8f3d00b63f5405c80a906120da41ae83c7117a0cec7fc476180ba3a3406380591e7a03cc02d8fd504d61d743c291ef25b23f347fc90050c424bac1facffd089a40021cec05d1d1a031c02c8f3d01e6016c7ea826b006202e405b80a90036061c4ea817d06e61e847fc81b7058e0cec96c87610f1209643f88fcd073a0ee4184828b053a0fd47ef47a1803602dc0be8373017202a402e83c727923f7c91a83f580b601747ea82110586031c039804d243e1f043e1875d0e921dac8f787bf1f9a0fd480286211ff90fde29d81af00ba016c7ea825b04d6015c02c8157116d04462aa8110835f06bc004853b07ee22240a180cf006213e407981ab0f4100262ee800889f3017402c8f6a835f06bc02e90e8897f16d420b43f7835e14ec4448143019e02dc054805d00b6016400d8011030e063c0c483f720aa3da47638fbf0356026c0be828b06e612fc406829f205641ec8f7820d058648fa25fc01b016e05f41b9805900ba3da402d9055212212fc92e825b0ec21d6486487bd27924e5c83d43f79112061c29d844d07ee063c02e8ec90152004404e809b0d2e02dc00d91af02fd12fe02e801b057a0b1c161908d279241a21fbc189030e0174054801113aa3eec04e84c1047b130c39a41dda4ba0af48f041af83ba06ac02c805d035e3db40d48f370a7622240a18057088a08f48a385e921c6055c83681a7116508f602c805d088a02ec054852918b614bc7b784f92501077629d88890286033c0188445017602dc054805d003612fc294852f093239fc7d090950b6616dc2d484b702fe275445388f103ba0fdc11e876701163b2c3738eaf04b6237a11ec143019e00c402e8059009a1d74030925d047a3dbc3738f50847b1e140798863047a1d220eec0b9016e017402c8ec11ec23eec04580f303ba1d9c862878525b1425624c805d25024a740a180311d964254045922324b93e8605d80a9088a316c94f8528897f14ec44490ed0f4643f43ae805d00b6415c25f814300ae111405d80a900b249740ab88b322be16c47d0515f817202a402e93870a3212ec18692eca1fb14ec444814300b2015c97790e302ae22ca876c5dd0a7622240a180cf03be438e44484bf031e017476444bf8312061c05b801b21c605fc0548011013a12fc25685af0136451c2cd870b26b1438e02e8fc08013177c004408b831e022a852c07704221d1a045c0c901153e9600f80110b5a3e9283ec7070acd41e635b8650a0e31b8c8a6506d817602a425f8fa19f4214aa833c05d00b6193281dd137040540de05d80a91dbf1b8476f408d852602326decdbd0e6940d636e8e42a067099c88547538ea61c9280dc05d00b21c1c2c04e2d8e16160270bc449215522264448445003e004470b85af0b5a105c71650198ea6155a70bce171112111405d80a90a5212dc716c05d00ae375c78f84491e3922be26f804d037215b4457800381a2096c15e876d0faa1d6400180609113015c6eb8e17088a22242248ffb1e39385e02e8e171c5a3c7a6f0c05d1bc242bc22590b8994b403c652501188924382807c44b21f53f6605d80b9015243843738fd90a553fee39a8feb817602a425c868d0a553f668ac830c9f87266417689ea9f6f06dc3b04fa58b5e105a7d0c01126d63e3634887349ef71adc39d4e43817202a41884dcb9c86127c6e54ef5803e004434984169dbf1a4c2954edd803e004477f84169c4b38948174e498892112c22280bb0152016c87090db20a614bc3738e491d9939fe02e805b20ad392612d89189c5b112c7924e2584b2246270bc0571bad37960e881569bc3015c7184dd38c06189a6e8c7070af930de61b8e169b7f199c301862a9b7b02e405486e30d2a0c323a6c0750e9936ee86d87b321c535fe6bf825904ba417c37390409aff4054817825b0dce40826b6c05d21dd358e62d87349413460c3924a07889242a2215c9f9140d002602e842b001242ba4eac9d51f1a063474649d5831e062473f4009801222a46b8850309f610ac02e90ef089a) (q (ReplayFast.packedGroup 6 0x4fc0d7805700b201cc0ab808b014a17a44528449088a016c026841d01b2414c7ec8fff1d9a033c0d581dc81b306bc0068889000204fc02b805900e6055c04580a5088a3fac8a340c9831e062474040a5888a06bc22490df1fd60fd2045c5bb0ada4eb4466407380e600342f693ad0bde2224000813f035e1124222805b20a6437c7ec88af1d9901ce00685ef088a3fea006c889000204fc0d7839d001a01cc2dd856d275a00244664073835e003422280010892222409f844b006203cc1ce80b70152016c02c8057023e236c0ab8073194a417c86d80a5040e022c0c38dbd0ef6426a052c05b20be0f3484d825b1245022e05b80a9003e0044103826b097d01ce08f8445089202ec054852918b61cd402d826b096e0f241b19053218e0cec4ba400d835e01cc0008445017602a400685291c9212dc29786c7093222c2039c445017602a40068529093206bc0008889027e112c02d804d0e4a223442480732022418c3d0841b21ea3b4c26c83dd048a179a039c0bb01521114006852f0d8e2224000813f035e112c224805b0dce01cc76690531b76497415e84e10c621d6440086a280e706bc0008725111a212422280bb015200342978889027e112c02d805900ae18846bf88b702ae07442f3400d800206bc225844900ba016465290db001a15fc2dd8a0900b6417c3108e24801b06bc000844b0892436c02d905f194a00342b6856f0e3e22344248621205e09642f08918801b2224000813f035e112c02c805713e623343928157111a074442485e680130db44fd4001911203cc0d7844500b2015c29d80011bf6055c0d5800909a6107426c8e47119a049472284230f061e8446587651c760fec01e88c9011612b46e640098a76015c44480590002055c4528dfb00b638541ce81af088a003419d8e35001201cc727400980ae01640ab8dfb035e11147238447001238ec4688fa50bf101ce0d5805b00ae385407980bb015201349758e23057a035405287d50f4a15b464c80730a5e1ecc363883c80e702e405b80a900ae17740ef818703124b946f8400d914a06ac02b805b1c2a03cc22280b9015201344318783001a1e1c06b80c901aa391c6e68e23083638ec1ed803d214a393c70e86e7053e0c32006c05b00ae385415e82c70592388c71a8e51078e2c2481a8ca4800314ec1ce81af1112111402b8583194a391c22384d31c760aac0068fa5047a036400081b709fe38d2000c0f300ae013409187870f0601cc03c800123d2373472284b30221036602b80b901b2141471144ff89fe003402b85831c8e02dc00d81b9036235c46f88a270b8e476227fc23d088a015c0d785831c8e111c71d800d1f4a14ec26980b9016e02a445e88ab03e21d842f892e51c461cdc6f881b109fd08f62228057035e160c72384471c7600347d284d300b6385405c80b701520cec71a85f10e6e08f49728df100ea1d840d884ff1c451d862228057035e160c72384471c7600347d2839d194a1d1e05c8505a0e21cd227fc0571ca20364364883c847b14ec02b85831c8e06bc02d8e15067638d40068445088e38ec7d285f10b921cdc02e81f1141a1cd43288ef502431c1c2b1400d873a06bc2c18ca505562224079853b00ae391c2698747088e38ec05d80b9016e02a40268207030e1d840068e35047a13fc19b83b706e6048405287d50f2a15ac2b68c99274a45840bb8df0824302dc02b8889073a03cc29d81af0b06391c26984471c761d1c27f80a9040e11140dc81b1024222a46f889f3033646dc76e44ff873a06bc2c18ca500ae391c2238e3b111203cc29d84d30e8e08f405b80a9040e1d8410482ab009a1e1c0dc88a906be257a155c05b00ae385405c82bd0592388c9188e50847b015c28284ff019a274c6e6826b0479003602b80b701521d1c103876100b638540268393058e0cec0db800d0f0e141427f82ab13a51d8603980751b9a06646f8474780b6015c70a804d079a0f247118e35057a036419d81b70f0e22941b188aa8b0714ec1ce81af111211142c1876106d21d1a3b0c1af0152222429d8583088a02ec294826b1ac51d6e1e285e70b8721243fe458381e602dc0548057003600442ee85ed275a39340dc84df0ada13e4466878b03e220fc47985c30b0605fc6f8818d0b0a373472284ad013914ee02b81af1112111409d813d1bf614ec71d84471c8e393c3a3903722911d1e05d80b7015214a462d903a8a77015c444813d1bf604ec02d8e15073a111405b80a9003e004429d8e470e8e080c10483c91c6a0cec588800d888a016c02c87331dea1a342b1800d0e160d6a3a3c4451f4a06bc02b8889027a37ec29d8ca50c3a1cd229dcfeb22923fac05d80a908550e764448057073a14ec09f8e308a7701647ad442b966a14a2122c03700e603cc0d5808b01921d9c3b187850e921db41228122873b015c1ce8e3088373fac05d80a9097614a41facfa50e690e7685f839d019e034406381af089611141fa90871d5a1d847f143f5873a031c0d78449088a02ec0548de10dce14ac75e84bb21550e766f081af089242ac4448031073a018422290bf07ea188421543f59fd602ec05486e7166a14aa1ced0bf1bc20e741fa80591eb6015c0d7844500b2056c43785ed275a42f42b688cc87eb1d643c0875b111200c40d7844500b6016402b804d02aa229420d8ff71eb6) (ReplayFast.packedGroup 6 0x26e603e8023216d26d60759076853f1d9c14f84150816101420885b5063a37bc199823123ce47bc0e88001136a27044df89bb238a11ec9eb89b8853f16d42a1829f02ee16842769182a0d3124c2769068a44717f434d866ea43f1784420858aa42307040d051e187160e3403f91e0a3f716ec71251f580fa01fc1c651efa3c200b40b990b6a3db02bc2ed51e98b7a359a8f3cdef034e06849ed8173015200b28f0c329065600b20f6c1ed034e036c0ab41a38412068a8cbc38d00fe465a8e8c0c1015e0c32786c7ef09263c342c051c3874a0f4a8d6c1a1034a037410451a5a23e488469351a39b0a0bb46174f619ec213328cdc2cd0505465e1d29197071a466616c873aa1870c8c1d690c306b5464e06085daa3230e2433b870ca31721fc8d0911ea30710448afc3e1092144262de928b22111cb632a872c8ecf16d42b443a383e60f521b1c3a306460d6c3b38363026540ae312902b0c5944ae326864b21fb13cc21d4e818d263a02862c32307120e2c124816f02e64312876c323075a0e2a872c323075a0e22871c84b0fee0f1286fc7130e2e31ba4f9c9f30e3d20d641a882b231d435e1f084948ae315c4864c82b1069431e0988580a18b0d6c3b383670265430e1248388a16f0e3c1c582d7050542963479296a12b1a3430186530c494246173913c92bf257c141508d8d224c2a843c53720f714d46ad50778b6e47427f1cfe30925257e304895e9933326441d50718a6e4012836c0dd01353ff62d78ffca0d313bc39c504987621cf281dc62d0c4e104c99c5037a45a1bc281ac1db014940ae384917ca0231ffc90d500f817a0802802c71127d54006412878f02993ff628c85f09ff70474412878f028d3fe621a85789feb145432d86e89fd73f8c2484fe5808a028a134c3ed04d13f8e06080af06122c227efc62b0c4e198420b4fd9808a02727eac1d722a93f3617182b09f8b038404e4fbf87260ef27ddc6030ca6189a584c4e316113ee627184909f6f0eb439e4fa5a6c615727d0c3e709d612427c4c465008611b27b6c001137d3da62de8ea49ec3125c27184ce9eb3075c5264f51a676178a79ec0011391264e00089929e7300044e04f37a34a0dfa786c0bf02611c8638a87209deb0b341444edf8a061b2a28bc51701853b762a5802c9d9b48a438f4ecb89ee1b2a763c6030ca11e963d286f50dee19cc757cfa30b191e9643f934923421e92746c713260a39e2744c7070af13a062048f0a9cff071407c817e9c9303ac2974e25874a1cf270bc503014937862fe93489b7703b41884d7f80d2119a6b8c1d716ad35b6016832b1ac715343864ca58a6e4be48d1855699331ffc1de4c5ba78638c2420d1a110812c460848722961313bc37644f989f20572506c01d01720a22504d26b078114c6298872493e714c42f34635883e18d24ebd3372709216e42f885b0ce5257e10a862a923313dc37648d19f8a2092458d3370aad22be204862a846f104c11b862a91571454330840908d122a60de80c2914f1c041bf48a38fca442a444c1d70149220600088ea857f075c677400b857e002a43cc05327991d66074875887eb13dc1fa42278d16089a046c039011921be80890ee90c716a4786483f83e24e0a41ec5351f11200607692368ffb1a3c92d47f1828647ea136c2c504d91f560a188808f8700bc43c429f8b4e0a7a3e0c0d127951efe2d5933c8f7b070c94d47b380a2218a3d7c68726810aee0e482ba82c700fc0b147a983924b7a33bc67723211e9e16a912a8f4b1bfc2c647a18b3a1c2c1c7479589ea1e1616c80c28f0714042f0478183ee3ce214fc177053d1dee32a87268edb084c126476786460d4a3b2c3a70e751d8e43486cc8ec30b3c1294759879a081a3a3c21304a11a8e96592c28d43181434386268c1f4ebc33e45838da64e9c392400581a200122b7c70b06ad14ee1e492bc8a0b0f3411e44ff863a0e2a27cc15f026d138607080a0800f13bc16c86790d8900160028006897f15242e78578895b173c9bd442ba16e430c3359076883b3a247dc40c981924f947c7441b8b5a158a1fbc0ed01d217da1fac44b07ed0e763018648858f393c80790ee8577040415d42ab81b64ba214fc5430b3909ae307802c849718ec3504249842e462a123c6890c22120c33d424586121a44188423d81d208041048309062208a62d88f8c844f09e415840f7841a092411487a70f5d01d603a80f7036247ca0efc07100de02bc00c843a835f02a400892cf0135000605d80a900b211140d7800103be11242258f671eee3fac2158001035e2224222805903be11247b3805708963ddc20d8e71044e055c79f818f02864bbc4594227888a077c02c844b1eee11247b38feb2291077e02c80571bc507762db81a6824b1d9c3d4822682470c6c19941138d264482088c1250f0647a408940d98a6e155a039c53700e502969d185e6811712f49404073903a155a006c5530e19000644480f3073a06bc222805b00b2015c0008449089604fc0068073194a417c86d8fa50116055c3a3909b01a2497412d82bd0eb21e048fa8621205e47b4106824b09f2091c87c408b888a00340d780010896112403990db1f4a3294444839d017217e404585052135022e02d905f027e275a039c00d1112000409f81af00b2015c03981570116029406c85c91199036600688890002))))) (q (q (q (ReplayFast.packedGroup 6 0x140418592ff184219c418c8b8b0a4e01bc1b18cb0847f2b443888d42801f003c11f83a526162f5c6c28c2f1a760bac280873b1c4a1a642dd86cf10e321c42f0423f863a0a7c11f8d53185e33b438891a30666088c53ad13d12e3305489346718e2240d211fc31d25fe0a7c8df830b047e19c46098d1b17762b1c66688e1952e14040ed93791b2a2adc6d546718e2219c42808c09175e330c9bc8abc8ce31c443388a7d170e2a7a338c30b0ce22fb45b7884783b60bc42f38847109a1d443ff86cf11c20f0a338c711206a2e3c1758319171e149c0378cb506c7017c710423f9aa230b46758ae117aa1c449bc400f863a4bfc4dc829f001e0d8c8d99197074a0584986826504924c2c11f86711a3e2b044ec8c530a6e40644b88a750e1a1cec71282d909ea15d436286570c9929d669391a50b7a20d24b8cac11766149c0378cf90a06017c7234671a32e058423d850123f6487a11fcd3d08f608fc6aa8fa3246d08fe4978670801f0a7c0078a7512e2305c5f38bff20d246fc23d8a7706162d940ed82f11fce08fc55bc0eb041202fc296497194ea003c18e829f12e22adc6688d1f05da11ec199917d02c21e94132930d07260ef489e87f70dee2b26419911e956f41a48df8ab715320c2c54b847b0a0236a466f88e1227925c653a800f063a4bfc14f897119a2347c176847b0a0233445df830b27064de24b8d06906160c6454b813b0a4e01bc11f8cf1174e017c2818d8712e12a5e17682eb171129d6007831d15922a5c53a8bef181614041998b7122fa0bc45f24a75a37e29d4936831914e52a5e5648711001e0c7454b8c07198a0bb439883330f9e088c89e9107182b0e4c132930c980f0c742808be306662e4c8be82eb17cb058491b936d106d2f8e2808711170f0bb49b74a97a0d20c6418591bf0e22149c3bd8b87180e2a5a5c3d26d047e0bb454a4ac9801e0c7497f89b915922e1c605894308f6140480c9109272e30725c3cb8717661c44280903517252e1e388831d25fe26e41759379061633144d7847b0a0240648848cd90e1a152c24a909895930c7497f906915922e1c5b1926d06322d825c3c319061604ec293806f170e2fc45f2805f0a060bc47104b87a4da08fc1788be295930c74185906925fe0c6409d87110a4e01bc4b88ac9172a2e1c281903495931c449368501206a2e124b8c2eb047e4de4657805f0a06388211fc47b0a02425a007c29f001e355468e8c15199e41a48df847b15920c2c5de81db05ce486c6d4926a801f0c7497f89b9001e46fc1998a31244e08c480c85bd23de4d246b3400f801e34f46188cef047e2f62007c00f0633198c393423f85ce33ea007c77b047e003c559926d157d08fe5d1926d1761003e18e92ff00de34c429b87111a6e003c34c87390e7616ec1d782532262161c23d8cf718a2017c1218e14801f17f4388887b1a6214dc388831d25fe26e41b9881f1e96042c082833304624e6c80c91ef0e1a0f642a5800f0e321c6c631400f90a6217c31b8053047e090c18c8971001d4e6e00089c49a6f34dc9368d0c885b152c21683f0a72f1c342a6854b1a6744ec1994cdf85da4fc265fcbab18062ae49bc8cbe98430bb41758b8a95a330845e48ad126f2337a67dc71119f5309e3888d3319ca2f3c61382e719f721fc89e91a1072633ec91b53898cc240aa945d28b0b0d4e0e6d493411b554de60ed9011a0221cc2913c5370e2244d469e502b863a26e497f90190d1a40ac96492270c4d4d9e2768492a44f05cc913536385d61b329abc5330e194d262a5870ca683138c249533d8a024cee175858299f7058427f4c559a8a332468b870f242633ec79a8c54a6730c7497f89b90aae0fcc3128f3920314c2e18e836b06614c16176886c9a0f197c68352ff84720cca8ddc68d268e0ccc386860722751cbe1fd84fb237603621b7c36f0e5d21c64248870a31f14f42de918e99f733ec56184fb2069301e43f8857109621a4603847b0a0239e4886936f05e22db2603d2ff17e23b7c60352ff85da443436685030d3633d297cc3fb200948d623d8e789dbf1a6c76f50c585da1b32861c3f3200935e620786289a630c8c1d690c321ca3edc39d90c50cee48d2433c84f10cd301660282eb1759341e6128d311af22f34175866326de13f468352e585da4b92974c2130c994b961758b8ca32f0e948cb52df89da12424afc38f07160b5c4af52d187f64602967c60325094b263469356a0571984346922920560ca41958e58a57b1acc28786e8a547192494fc2dd04991d0e3a1880307fd4a6e3018628a52f43b40b088971072491c2dd8fb6a50b10d43244fbb8d1a3eea93fc5bb0e7149b629b83fb09f611ec2ab88178946205c410525d82c2067a92dc4fb23090d8e876816f02e60d8a923c5370b11460e69a91831ad6447c6bd523f8342069406e809e994b11ec65252378a6e447a4afc95f050615de00b802b082d0d8e9c482490646430c797876506c648dc2eb857705b248bc3625237875a0c8c7db873b0d6619dc2ed92358aee1c32918ccb107f632fa914d22922fa189a917c6030e194066304860723dd1efe2e787be9163406439247038e061bf445847ef8fde15e2916c2eb26dd48a63848609216d479e17383bca30735ac29b8d4ca0ef01ec04080a7016a4fd24e0c5352009231e00088c6937743ec80685df21fd) (ReplayFast.packedGroup 6 0x3e240344cb398762a7c08e8cd6996300044984c9998ee359408e8ae298c70f7c21f4c558a2214949da4c51874a0e22625c51f08d930b608e8f5a984f14dc29a8cd2984b0e941ea86d90e7530862e48f98907f172441f92b28c6b1a6c31a4c1f83ee16c42fc453b83e214ea41fc5b10e5620fc2f981f50a75269e29a8b69134d30560078c118b621cd20b7c3b102de0e2a606c3af180f1ad439d4c05a2621622601c5370a7a34fa600c3af23320e225ffc51b0a12030a5facfa3223d2fce387872097d74d9c7864be9a32a0f5a2c5c66d1f46162a306c70d04d718341354be782ee0e2a5f2c11d1e752f8e3e487f697ab152c9c94bcd8d5e3e64375924b0dd12f1e2eb873897770c741b149a78e3a04744d3858889474c3c2514baf8e7a2e9e4f185da971713c439c4b89810248f25c3c2e717712da60b081a095c314040524ad18b7a4a2a563c13f1ea52ae692286d2956f047402f814b0bce29de3c7884c94eb0bb4886829f0779289e1768a21a762252e42583931295281607181a693ff17f438d869b0c6f090c31b49e38e76277e27a873c93a7176c78249b98486367a4d3d0c90ae510c62eb84310afd145e2778269092d141e283851692bf3e8c336494f88621b1249dc5bd0bc520d629e85bd106a488249cd2cb088519c62808670926b090c820481985b20a0a3d2ca9b0bc11d4e38893348e070fcc96445df87f6436c86c849d1d85129616e816a801f003c0bb831d14ed003e91d800e853f1d443fd423f8e2a4c0a039c0bf0a51003e14f831d0666088c118823f00e6003c6a48c2519c62f3438885de801f0a7c007831d12be0ccc118823f00e6058425289e3181e350468c8ccb17722b1c23d82e71a9a1e943878265227a0e4c98644a5853e003c18e895f066608c411f807302e64bfc4dc8711094a27fc80c913b158e35ac39093491aad129618e829f12be0ccc0b9816112ba1c4418e92ff13722adc69a89d3203244ec39093491a4508fe1d2823f261901ce18e800f053e0ccc11184a500e633346098bbb126a0b9c6a9870f14e901ce252800f053e01cc6958a05158e289a039c711094a003c14f87030ea614dc0078c09185e2064330872500e62fe240cc31d13724bfc49d8ae08ea70a7c00784a50e221c0c18e895f0666088c0b0875315a2330a3a9c29f001e129438887030a6e206467687530cc21c9465a8073910a0fec0394753934e1a34815875326712066388831d0666088c4a785df17ad1c0e8df8ac71276247446b9379134d1296007829f0e0624d425289df27123152252c935094a0a7c5ff847b182e0c744af81611032194c330872518222fcc44285fd09f621643368a9b243d206618e89b925fe0a7c49b90190d1a40ac75090f4894b24d414f831d0666088c2528d1f19762e9c38785df85ce29d2252c935053e0c744af8161094a382466844a588f61e94132930d0726129438786f7177e447c1738c98894b212c43f8897227a1fdc8d08819051e0efc2c585df094924d614f831d1f4e257c0cd91bf158e02a405c890d119624dc510899906120b9c6ca93788e071c44007829f126a24e43818b691a5e300c5d5921326f2312c79a8ab896d3003c14f8a26916314d44584703853e003c388893512720c7497f89b919c2267480c8b690ca619843928cdd246222142fe87130e064d5c43b4b69863a0a7c4dc899d25fe4064346902b15874d1c3864abd883e43ba513c31d0666289c33086170e22212c44287251a0a0fec9ab9004944f1c445618a0f144e484c4ad4939a37e2b1c4678939122a4de44ce4935863a003c14f895f0666088c0b9816125fe26e455e895d16d22b446058935203244ec3928885106648849a48c0096d30c74007829f12be0ccc0b9816125fe26e46628995203244ec3928885106648849a48cbc95c34064007868d0c4a0fcc4584ad18e22212c43f87b5110a468492385bb1f323edc3928bb31a72314c1739104958f197c561c31d12be05cc4dc902b23752af618e800f053e257c0b08ab78e2244c491b495f8d1a257c330922895371a6493f4a7d89fa4cea53cc54b227529de8be8332929f1c3c18e92ff1372484c43d929712d24bf480c8715272e3182497c50126dd2386178858286c70dc4198400f9c120a7c0078363232e0e949858161261a35ec6b58d352306099441b885d125e44a21b1c00f053e23841b18d490e22341c3934363853e0d8c5e38c1f1a8234a46b48cdb05d61c4489e873107261f3c986873b04ca1a6414b8cdf093a4d4a470cd7d18523534673871105da212c43f87f72342460c0b08fbf09fd0d8e18e92ff13720a7c834830b06c623844f18c0f1a32332c80c8a9708f61c346d4913d0a660e4c500913491c30a7c1b187110a6e23846608c0510fe44f48d0839309fe1cf40b0894e91c311ec14f8363061623845f58b6b05e20c642938bf509fa425a470c47b053e0d8c18592e514ee238422284fd0a4e425a53bc5370e22212c89a87f70b764ddc1de48e1863232ca1b1cc271a95003e18e800f074a0d8c98648478bb61cfa1b1c333046208fe8cc8282801f003c14f823f1a5e308c6a28d7517c6338211fc29f237e0c2c11f8363181a345c5db8ac311c233221b1d1bf0e2232fc388829f237e08fc280836315362e1c53c4363853e46fc11f850106c62fa44238b6886c70a7c8df831d047e)) (q (ReplayFast.packedGroup 6 0x388c722811b058211cc3bb86a58fe61a9269bc89f1a6d4c8e361873a9a830b7c93186c5086a15fa513ca271c1231da513d323144d2a1e178913c944f289c0f2896d12d22a1c6a09433a566227c1d583a909d2030c07683d6a85b4b9c39f4d418e5634dea168c769623172ca0d4a87950e1cac63b8a2703ca25a461d8b110a22149428f90bf0db61b9c44f8d411a6e1c9439c888f16ee17343ff91e709f24e845ed915b02c60abaa17cf990d5e1f84329924b0dd52c463958c770e1e4fb461d8a2709ee31d458886d2a66731d4886915917b5289e5439333144e227c0f285f70b9a0564a14c139284f0c841985333950e289c44f8c6106da4c665f98c76944f289c9b08c76944f289c9598c6103ca17e42fb85a50b5a16c42d785bb18ce31645838c4f0a7a4c6440e883301b215642c485870312126c80453198e2a4cca513c1e50e6e17da36ac1c105be17c4075920883cb07945138b0683cb1b5439e873905be50a44b6896926320792588c2f116ed289e36a873d03821ce416f8a27285225b44b48b11150e07ec98c80c29623061c09d94350401289e36a94270e791b5636a8c770b9250b236ac72b0daa0dac61d438d8e760b64600838d01fe05fa36ad4290e6a1b5439394290c3a15a236ac6d518ea31643888b11144e1a545ed532386da2a1a588d4290e691b56a14896d12d250bc62c93230b8e17242e685cb18ce3184a19873b0fc21ad49928c6f03ca07ec38c8b07150e2c4463b86d50e6950cea178c592646172c38881d112da25a4a195323a85225b44b49436a1bf437c99154378e721cf495f82df0382030ca1ac0eb0be150bea17895d18ed50ce1c9943122aa30eaa18c1ff284150be477942d97e63182a15c2ed07814c963599324a85317ac39e9429284f0f24a1354298b5a316438881d1187650a41c99154a85317ac39e542792d225b40ff94210b961ce43609426906314dc084855910620642a13c72b18ee437c4c35425a8421cec39e83d328470f449e2c2d3278950861d583a90185507e0ff83d4a83b171c2fa541b89d21ce2a0cc1d70bc5505e78a8e31027e3d6aa0ac2b7056a0bec1445413808601baa08c047033d503e33e87a70ca150369b6830c834701f403d81a2899b01ec04084cca81701f404085a090df21bc7275407825e3742a02d0bd0ada42ba9fbc3950779036e06d809ea7eb181c20286248017032c00553eb8c5a189c3038416a7cb07dc97753d78bfa33a2935c68d0c0a3a8493553cd89c614a280cc41520314f2e304822f0c4d4f260de91d89bc311ec6f04fdf8c123f7a9d7c02d02e647829d4c54b07e14e9e8188e4f04b2418a9d2c2b5056e0bf414453a38472460a9c9c31b27254e6e356936d0dd94dee133829498fb17149bd4c6998d237e463e8dd4a52f10142a28566a4cf0854933526ba37649aa7efc68d1fbd068e05380b10345407604092969d53073c1c54e939d2641ac759829120413a4e749828d05263aa2749ce93051e40729cbc0a701660c229c4c0a901720c229c1c4910c0e3a829a9c26726a5336e0ba8cdaa6ef1524386530f81824c3a9b6c2cd05a619f29abc2cd050101ce0558072a67307140994d1b8642346a8f8c0bd23e14c3e0578308a61708541435303879213fa97ec1c501f204c2972c5290dd94b7e0e391d8992739346499060a0b7416c722825b21314a5e1f0802c96130f84584848ea4ff125430383e10c5549ae93587ae8e9b12743a6526b8d1a181486c8fdf802e00ac7ef526781820a02430d2311e0221846eb52459772090c6a3523d86060ada918cfbd1bc6050c79f4fbd827a04fc6fd4f1d9ffe414c71d908f1e3a499c7de522986060ac41ea82d70511489e1f6848e9dbb01640e580fd1dba04e290fc35706a6072c09951a5a34a29e66b18a78a42738c4844825b209547ee16d824e833306640af51ef89e210f28f2cced04ce31fa8dfd00d1c9e42847be87b120c546ee302868d0f5e1a0410a90d8a34b0c6c38651a3891a1eba68cc5ab0aa205d468c92df0b4134662d58d190b3a12440ba916ca0f7300c83d8d44a05705c42ce4f178de240ac3754d319a623c5a8c1d0970661459e192870ca2bb425c386501390ae19ba701c3df212d34ae346828721b21eba4fccd2b1c0627e4809513586ae44c607e870ca1b31a043568280a19350243135097863e0c840165019880a3c32192c325203140d602391e49c43152468c4d2b9c4234aa815c4e90a514066193802c9f7f139c2944fa38002241a164c2dd049d019616480648007014c0014f8983b63e2268ecd1d23593e2627d85e69ebb0cd4199831b06e13c367438333063e00b2710c25d04ae38320f0c17103c2068270fce332116096c826416d82da067a6c3c54d064e1c326b4c5b5221e158a6abc1a7034a07848ec4d51846a0ada6a1cc9b221631aa698cd311eb935068518d37a1120eec7fb4d31827e38d2695d03d13f2387a694c0af017e0822691c6550c9934760e181a09a3747640cf4d198b56166a68bc209033d341e07d857c99f713f49b74cdd89f6337266fcdab26dd336e2a8859c8f430b4c18841778c0a1a2c13c867d19b605dc2d587a10e6e0e3266dd23b19b533761fd90da99b7181434582790cfa1a04277848f07c2334e11a862a999f459c8ae847d22d1330629b8c04997f4e440ab4cbd8afa4ac42bc4cbb88da) (q (ReplayFast.packedGroup 6 0x4f7a228c2eb14f61cd42d985a9158a2b3c29b855707e6334a20cc6030e1a0c5432a8adb14ca226446993c515b2195c39288830fb2222c3a88815155a13f42c188e10d962a7434c87650e762a141c983a90e2e05ac19f8ec704b610642284a7d955a1a543498a7b14fa2aea9e2c6af0ca61a34a1786e88c8b1914a0344f589ea4f12811c6b70e71405e2ec873c9d5313d427692f09bbb07247544c378d6e192a227c44f102203625bbc24316ed130e96284c30d2a4f6a0d8c1b1186e381a0d8c1b104b6096481141b1a02e097482141a9836206a46ee536b8e2a16f48c240db8b4a16c40bf403f807e036a906c04526d53b6e29e8edaa1ef1a4c316505d8b6a159a73ac18f031239d23bbc1ad01ae1dda4efc9df0d893e4616c82889f171c6c12189be9de713942204eefa2160e549064ee5a8421cf26accd590be13a2e388884a9cfb4174873863121ed397e72f818d03123a2a72fce7d031e3e2a72bcee51cbd1eae3d58e569ddb3994777818b1e013b9677e818b1dd91eae772818b1de504960c7818d1f21023601c8293024a02323b5c7ab0ed550f612d8e9ea79700cc9e5543b84b63d22638cc711c6150e67a981411c4550de10e8280a5a7071c1c292d2a86b13b41775433843a4632a0ec7370ca14f2e12e8060a68b1cd425c9344a6b70a841865345a53a03b42955339805e018a621c7170e2a310a999c0ab017e14aa98dc0fd0271457e271915e86f70c5c1bd5319839205f298ac1cd026d2d26693811d18a5292e5a48a4b03b62c72975c6030caa189a10bc21705aa09328f0c76d008202b40345197a35a06fc0d040f981f24ce2035c137026a02ac00a806aa2d313ac1f38442988b1a1c62250df8d220ac22cec5a50b8e167286ec2dd04a53ebe0e581369f570b8c3694fa58b4e12b27c7c1fd0b9250cc2fb42f581a20bd40274f6d8d5e1922798d0010ab938863c788249bfb1ce42e78d4189da123a69bc70b0af5348e887856099b70d748dc4c7d86ba4aea3f7d1690fdd31d6024901c98df173c71040a583aa0292633cb9f17421a6c5d14c6180b2478407c802c800b0af40024c59837a05f226cc21b04a110968d8918c850b13641ee8424843f0a14140821f0cf5313e7d58f310ada3eba622c6050cf930ee35486ea986b1aa433e4811903a2042415c60b10552ffe8c08b110bcd2f6e02e80590afe256229fc0f30a7e15ca4b7c1672441254e4b7850112a52dde18b833e96230fcc583c4f708cd2af622490dc944f102c9644a1980ba01642a485cf0b01284e09f813d1bf925fe4bf871e937f0c5c1ca833e92db1aa43d7496b8d220c0c37549698cb62d4244cc89912d2195c7b64969927e22624b3c60300ba016c6914899913228640008319137d226650988638e26261a415c68b26291fce32b864e8f3b0d743d6478788163c2a37dc35f066108de34b82368daf1a4c9a2408d81960232368c68910c5146e2d28c7c8a2716ac66d45098d2a4f2a264c5a726b511de03c8476898f01443c3447389921ccc26343018e223e920f2c30105f6030a0cbc5a52839046e239811b144e07944b689690bf217dc2d285ad0b6216bc2dd85c90b9a172c6338c59160e313c63080c30a7a04242ac881b104a46843ce85890b0e05840b38c350a1230ec0e99009093a065a284c3a507aa0c048cb44738236289c0f280bd0a36171c63385090e6e0b4c2fc85b1071a30d41ea84731875142628d85c718ce0304056811b144e07944b689690e7650841d78c3b186a17e4239c5ad0b62316458382c183a620c208dc11b189e144c28c8c4518ea0b0463086d7187611cc435887310561ffc284851b0b76171c633853d239631bc361873b16ee0e4c3fa451ba6361ce2284c11b189e146463a896912da2ffc2e686d718761cf41c9847310e61ffc27b8a27077e29d40e98bdb160e1a5c60844738da21b5c61d8473144e046c627851918ea146c28485af09ee07944b689690e561c9c2f992eb0b8e17348868c6701864e845ed83af1cde30d40c08b0703a6059c7c746d18dae30ec08d8c4f0a2631141608c610a3231d428d850909ee07944b689690e761cf434c85cd01861b0c63784410da2107c80183bb21951b5e513811b189e144c62282c118c2146c284813b12da25a4a10873b0e7a173406186c318de11045bb8071083e017c71f44738236313c1608c610a3231d428d85090b5e13dc0f2896d12d231dc88c888b0ea21b4c171847328420f52239cc7718c244644458751266630ea160c11b189e16bc0f293f8823713dc513813b12da2c4408d92b30b92227c16f82c1188a11cc63a86c50dae31dc39587270c7615fc2bc854d240d1b5e44f86990d9621a4435881d110e1c7c47786fb11323162239c96d1622046c44f92b30726172451389690a4a3e6436d86d7284230ec3938c7721be074c6088b0682372c4463084730a3e311408d86db0d5e31bc2208abc88e731842398b110932289c09d852b0156039c09b81e510c2289a239c31926310b06290851f256617246a0411b8236227c63093190e7217a49408726823734dc18c8a270276227c39c85cd026e2c4424c81e5023618bc6308c450a56110420f80e7200638fc0a08f6a82371ce4513813b113e173409b84991622171c2498c6712da25a439d924b18c225ac4b38c6f23aa31142958b77018a039c02f91a71ca2) (ReplayFast.packedGroup 6 0x91a6f9cdf31bea37dc12c8fd09beb097412b8df49be73f2c6f9825b1f9152a6020806e8c534cc431454a78d1609e415a54a58a021b2aa51c0db0e6952863479120a93f08e4988549d8d521cea90ec71f05e24872a4dc69106061bc2a4cd4090c51525e38592fe9af3180c32b8d78a92b09941bc5493886a2242a48c233262150ae0fd85f6853f0bb4a15829f0d99523e0849334a91b30c461485011815522e0e491d8a9131c2c1aa5487859219f2a42c30307a1520e818844d1c7d128e23d84a31db51bfea2a86ff018552060769156a8ff0c849ac547d8816159438392c8a8f71a5431554798d323112a3bc68b0cf551d622f91770de13fb600a923e9fcf12149574fdb84660cca63ac1d305da3f9c7f6866b1fb526d604d80ad01c2461c14144cb815226d40758c75099551ce070809a99831c4466047c78d3617f43e353c785be4f1a89bc0df008a027c89b880c9a4316146905471859e477466d8308a7b712cc9ed546f815a0932a36c3df08754826295920922b1517e166945e95230b34548546b99b64772027c44b009d1e8636e87a0a4df134c223926ea8d31814315445787be115a904c52b0b5e14ba142c0ed241104a6094880b0509519e321870c8ee3135c1658770a4130b4c904528f888e4a3aa32c21d0511518e30586790c95518639986f0a79703449e544298ada10a2a2fc29d0619110e2798442a4a3072c09c442781d249421eec3dd084d1376965843c80cb1374032513181f644c2a2ec05701ca030a9cac3e52729516e0e68132a2bf118c038404f81a6013a003c2d909de19e40038491092600ac2ca8f8d0505160e2768582895312a48af54598cae515e34a8dbe88af115c12540918122069a901c0c3264a4afc27386eca06340c471d844b21b540c622384491c8d40ae18b93d89e43097481840cf819e480a78dc4af0e69398e2d5902a9cbb397478d4e619cc23c8424f8e629cc3128424d8e60858b01dc16254558b964afa4c2c0c7130941360df81bd020540a6814904d04b238caa1ec38f038e0e22789c1e90bed3c262f7889a9d6b07a42f94dcf9d6a50f46e74b8d8392164c0c04ae79e122e340ed81d515cd2e365c681d315d53c265328a5903ae28da6eccf131bb2096c784534b81fe05f2356c68526da1ab43754e3d8896111c71e4043808601b2941c4af0b2250d222ac4551eaf1a3430186af1eae192222ac6030d5e115432450e38b6207c49a54eb1810e3ac27b6c7071ed9404e1338eed85da3bba266c6930999156629b81090ab1262613389889d4f1a349c04989810201ec03f807d010e3a9c73b847b02ce2622064c0c91dd913362d9841109993fd62d6934c812b02544c34fef91ba287447489ef0162029c4d9820903b601ec03e819f1e02042447e4f818162029c03d807d1a2d257e23d895f0b0d115605390950d1a1ba43758455250612dc94e44c78d1e3fd2162c2c5098d3d5e05a80250d5e227c374851f0875156e040807f0ab53bc638486488f8f4dec13390130f8d3b9e900910a9dc701ec03f8ee69d0b3fbc0a08f5691cb23947714e839d063e040c68ef09caf01ec03e819f0162029c1b682090b6237ba700c1d721c537163499077081213326e1c18d1d0937066ff8a2493ab275472b428d9b8638046e0828d1b89380614782911c0149de05980b10fd20eda70cc80f0eed37fe03f807d24ed370e6e18dff05263862a29c5490b4540ee349903aa0fb1a4c31246d78b66104483e86d6a63300a42a792f52632166a113c279044e514615a944f81be0272117c609045e1b5aa26c5cf0e71512e387886ca8932b6c2808ac0a773038c9dc54479caa1fa256ac23b15a920160fb85f290072014401544589764bcaa21c5d7257d1bfe29286fea88313d437451298a461bc2757c16302ad1bfe0fd85f88b17162c23d91290dfe3aba2c5c47b0b1518de38d8636a87f43743b086eaa85f0d849be5423838638928c8c3a513c61cf4a11873a870f0e1c3d49190a847508c8e154078c164f0e35b867c9f9b0e5488583bd04ca3f32907c1cf0bb5374e1788cd3872a44f2567cd071979275e38a89d694fb168c971858084330b6c8ef824d04320cba469c2db02d5160e1f68597092d11461d283d0869f0dac185421b8e1a194410d82db069e093220cc2db069205aa11dca65083208ec3938ada8477226446993c515b2160c20c86030d26374c1118725110a222c40e87b90ea2114412f86cd0476483a2c1c5831493382456d4765863e0cba2c1c3191576226446993c515b22ab427e87651492160c56d4a498eca2aec44c88d3278a2b6455684fd0a4e106484e872906d6163c18547659132234c9e28ad9083229941758a7b0b1f1a5411a8dd28833226446993c515b2180c32b8655155a299456d8a7d0e4a2214445881d10661d4420c85330eca114455d873509fa1b2c34c87390b76163c567858708e211ec9788ad68ecb195456d889911a64f1456c86570e4a222c3a88aad0eca2aec40ac4fd0da51d9620c870b0caa2b6c532889911a64f1456c865714fa2ab4392888b0f72221440e91af0e6a2b3c2d98ac5066603641118263089a160a20cc65515b6299444c88d3278a2b64301865714fa1c9444587b9110a207438684191576114439a8aad0b662b142d485b7159e292406c83f30c56088c1318321065a0c749e18183097a)))) (q (q (ReplayFast.packedGroup 6 0xcdc17b93dd073a190c79387b30f16203c877862f00fe202421483e10cf2459c2c190fe85ef0bdc9ea844508b254c4028839d0c5e0cdc0e881170082084c02b84090636433403480a7272a03c496a880b23f246e2405c0d703563c9c09e87b3101641fa866c35f02b141fe404907f219a439c26882c49013134ca97439d88b20e7217bc44508b254c4028804100ef02b479a806880a3035c0d580510426085c8ee824d23be1d1c05682b905ba18bc85090ef2106434c88084d300ee0eec364877105ee2024145828f2a5e4f6c769553188be43eaa97c3dd21e90d360a8834d23c136ee6dd80c1299154b62fc81c30be154ae2fe869b12bd1b5639e86d50be554a626092f2a8cf02fc2474de98a4a1bb26edc41f13a906a60d48de90356376a1a9c7a723c60d4a96ac4ef05920bbc2a89466a51f15440814807a51e201c96a479580fe1e529a5c1c707064d2a002c44b0009549e05580bf0a5d54061e883d703f24f1aa37d50122c948aea37806ca3ef15242bd40cb806e032c14780f5031a48aa27ac73b09ea1cf24b9c1c107960b444b983b68ef303cc3bc91f6aa47548c0cf5525833e069c2d592de81ff4d2c07f80b70b52120484b55238ede0612a64c0ed0a5d3cbe79783a706ba5322a90c2bb171a158a336c53d02ce19b2a8fd4c70ca11e4629e85bd0f21547635084090ccd5366a6c83beaa37199c0e2551983aa20c2a8bc167094d4ab61ca92ad1f1554563cb8f8aaa27129c9f1d3e31f1550660a78204a66b14dc99a47e3872a1f8c253536da6da36ea9fdc3df068a10f23cdc65b036506460ea819127f61e6a978c6b725e121069238841283154460e09016aa1f038c3b9550d8a062222a85c5c90e7a4fe4a84c1c12971541e1ca87eaaa0b2bbc1788b58aa071c24383812f020554068f78dd08fd7059c29b87eb06f553de02e846d132552268a592270af915bea4482db0add002e0c6800aa9db356410085f2a2bf039c8af54bf81ba0802253c39506f50c0674588430e220fec27d83010bce063c2534a1394263d02a41c1d71d495116281875aa74b076c0e98b0e9eb315242e784ad25c615ea5a5c73d038e52e256bcf5919c62d2c0e98ad6a6732b6455081d7149d0afe6be82bf16b12ca65208b1503b62ca25a0cb410b3543e6354944ca1e71c2ca3243458bae0d1207dc0fb24a1183e35b860e9da343cc87c8ed11c9a261624e89848b4338e42d040ff81fe060a2b8c53d0ae23b6a251c5bd09f6128a98cc0eb29d94ad695594f68853137c21444558ca6115272bc36b1cad3d5e3298f568903120498c40cf8356033a5a8c1c3256914ee013853a83672d443f0400b8366002a947c4d3251d4a9e34b91aea47b1a34a5f4c378c1630da063c0c72671437e18190de986b1a1461a52298d2248f20b2c5af02c9071634392a6830b07140c2519981c2511253cc31b14f10e361d7838ca26b1a4491450d98e221c8270dc7111c350c9e19391349a331a1486c4bcd8d224e9203ac05100e914ee00a8d1883eb07d429d4b5196a22f32032c3a92331014e0298064a7371a149cd41e18b5607823c2c67b0d0213cc3c2513781ba4bca86ac2a7226d42b62d785f8a06340c4a4190d49837306c85654ff8b5a17c2a7ec70920313d667ac81d503b62c7a7accf59153d1c0e29987070e06155a3adc1d70eb54cb62e785a7097e3e8499654fb89ee1b4aa7cc39513f953de89c800e9ff3042478047a59096140c42187a51dd116663858e250b3245e23a1c6010e853a3e1f98e8e929f1cf47fc85790752253aa7ad20106f553ce38d8b76a9e30c1c894531b87262dda894c68d0cc244a2930c7cd053514fe29a87150e3e3d444428883111a20744138849270a46042b9853f0bc200f40d5813d021e035c3be9260a4f311bc93c846c93fb0c5c4fe4c05a636158a5b4c1671809162629b8b690b11523e388948ea9df04244bf48058b6220127d5cfab07ad53b627493c6a9d704244eb505984864162a41d48321d153a62e3873886cb19541b24e859ab214ac2f84e638bf2117c0ab4e299d0a38a22e8c5d11cc5449604391250535539e11a8f5ca9cb10249645441a8821bc2a71c0e90411538632f8f458d1a189a706c2db0e7505067e98f450282383295dc3612575537e31087269a6718143864bf58e1615142a38d328cdb11ec5fa866ca9bb059c1bd54dba9921cf28d2c31b234953668e0833e9573075c55c54698d0e51a2a4ac73b0cfa0e4ca4a4877862e21daa6bc5cf0a924cfaa6ac86b10a618da902c84b10a126d60a081ab24091b6636c87348da318147f3869328d21b4410a8045054626d2a69d421202e4c92a68c63d21b9533e2e594cd8d821ce2a65c40921ed53261e983d109ea1cea701c05d1c0538e60be81830392166a71bce39093a38da7b1ce6b1ec5531e965843aa98b0b6c94c500f815a403aa61c0dd0141133e26785a9092e11caa60c369065d52fe3308626a97b03948bb93bf152252ee1b491b0a97349c439e4a1f89c6123a027c04f09a6287aa5bc045034952d60e08207015a0edaa59c0a70162081a4d2c26724450de633789a506f152c63488d5ea95f4cc4a56c23528f552ae11a8f0ca0334b2c21f4fd1846a3f2e39990191f934d9419947578aa2153c89d42f38d020ad427782f287830e548858757078137de27e8ab89beb00ac140828705b2) (ReplayFast.packedGroup 6 0x24d608f87170e3e222c44187510fb253ec08f840700ba015c23684670c4224447c593111305197602e805b27561a6476345898e2e017402c80570afe16242dd805900ae379444c4631823e4ecc318811f00061974452c36d114a238605c80a900b6248c1888934914b28c420387b185e2248a32ec631023e000c32e836d14451976388893f0cba390c5188923080e0bc402d805920823d4c19d8a868e43147c2ee463180b2015c2ee851f0416055a2eec05d00ae1984236411f823e25641ac8bf312e90d661b68002823f047c2b583588b1307c40ab411f823e129e02b805902ad047e44c81d1094e2f6c2dd811f12ea137e29885e2894f000c0e88899094e0db44ba44a780ba015c88c8885111a2074424893b12b64d745ff895686b3137c4ac40038e562414001880311b6232c38784230e422332001c72b0006241440188da80072414318840700b6016400188030bba0d6444c80b700b6016402b801b1a42233488c88a5110a223c3f2881d0ffe162445991b1118205f41de9385031237b42538f970f623cca2c4c8991a42233488c8885106616c42c485f509ee147c46c88e1116d16262d885bb0b8e162446745dd920a200c0018899080e07442ee88a51a422332452d2172231177602d805906b30e4c1ac88bd072a46c446044df8b922f6a001c98b100626544bf85dd080e241405b80a900ba016c02c8057114a082445e8f3b1fe23f4c6fc871722220cec7a8888f09be06e43ff80030785265648281d1118a264e9d988bc92ff241405c80b700b2015c4bf81d102aa22f48d88f5b076e15ca4bfd119110a20748c083f3111a2124318805d00ae2c1c2f3494d9432283a496c3951c51241602c8057282d231602c805702b91c0e755905c8c63262c0008951017202dc31891b1076d18c602c8f5b0ae7428c02d833b2095101e4c98703134623144d787130ae626ac48280b901520c44203805d00b6015c4fc8235125a0bac842903d0c624eaa462c4070e551c0e32b8573080e02e4054805b00ae24141888e1e8be3016c02b89f88ae715cc4d18969132515ce2b9894d080e262a2b9c993080e016c4828661133d101e4c98407135615cc8ce89ae8ae7264c20389ab0cc2264c20389ab12d2268c2b98899239e22344248885103a017402c805729ee11ac27b83f3081626648c087030bc2266c2dd857a8ae7264c20389ab00ae147c33094f6880f241420380b90d8e02a418885f100b6015c6494407999226bc588899b0e2a1c7c4418827110a20742f88993080e171c4ce85731fea26622b9c53d0e2a017402c805712fe46042b983f308ce17b40ab8fbd1189101e6648b110be202ec05b88990bb626bc4cd87150e3e22344248783132a221440e899300b2015c2038abd1bcb37947a84b11999226bc2f8899300ba015c50c899d275a172444c842313321c94442888d103a212406c8b110bc133262f8811f1992266c690c5c9275933264c991d51346016c02c836106da25348eb88c48be3264c2f88319135d2cce02e805b0c1641e22f8c5f11346264c32b85f1127e268a598c6311ed517c654d85f0957b266c05b85dd01520824462805900ae266491893848be316ec2f893ad133517c63178abd0e261c7c4458751110a20742dd8b310be22262598c6c7017202ec36285bb294a16f44ca899d267e150c4cc918107e63b2c8c34abd8b76017402c857f157a266a3a1c5ff0e852af602e8059157917c602e899300b215fc4cd87130e3e222c3a88885103a015c36584f708ce17c41f985ad2302266255ed0f10ada3dfa12ec25d1c2925ce1d291f52321239638a871712b10fd61fa8e4b157a43aa454d15112e60552404cbd117ae2f145d28bcb09462eca252c7090e1619342528ef08f170da48dc91b1100628943c5480380ae20223c5d35523661c2c2b2804906421e2c401480f8cf61a0416c943690170b5c87943f587ea38f4720480980b2056a401c40500591ece38585648f170c7c8d9476d820248fa364c6090426189a33cc3b5202d190ea6994210e75165e0e787388aa31544472458380fa22a22a8ce83031e062473943ff833e003c8ec43db8aa23d4a01dc4a10076111c1ed926f10060ffa028c04100a2084c9158f35295113b62cb84ed244d1546849908f213e426484d8fad09363482094c56d0251153e17382f11861117e06680d71d2111662d6856887bb47ec164873a80a30f743a38f3500a110a629e8cc887bb014479a8213049a477c991439d8e1a0d362a8854f00590c9686086c921110bde63c8cef072a32b215cc3ed27250146192804100d202b49ea80e700a20bdc15c91f90e750c9615c91f9008201a405693d50c7a1cea03cce6b1ec601e473642f78c8e119215cd1b923c101e62508f7080a31184028407796622cdc86c8b3280ab2f645b882ed1725014622f805100aa3de422f834d21750156028805505ba1db48dc834d1ef90156020821300ee0c94222845900a20bdc3a3805508b23bc419840558e8e18bc109824d0572477c2698055249a0d347a08f751ebe01e470c83dc864b084c192839d042e093406083e108510e76109804100ef0e7403b442988123114248432587c2010402b8213203a020416e876d064a102496a42f79ede0d34858405180a2403492690be80ef01dc12742c5836e0b12028c459088a010402b953100a2)) (q (ReplayFast.packedGroup 6 0x235439d800307260e9432e45fb8006017402d86510e7617ec1d28877118118de88888830fb2222c42a888510661c5c69088cd0c6e2ccc46b8edb2756232417585af22b222ea31bc337016e016c00d88d5168a27fc31b88d70e020cfc1c986870e6a528c2d884ff1f3622cc0b388c08e9f236439c869900061cf41e48ecb0bed06c619b85bb03621d2e9d988da8cbb2ddc46045ed91b216ec45d82eb26564eaa0d8d3ad0361082e1058003027602a402e8057045207dc2f6914508da08f630e846684170cdc19c8003100a4eb49d989fb023a08f42d685f3079a016402b820b1bc516261e688608ae7042476c43398cba2414690858911b24444441888b0ea21c5c387833700ba016c02c88cd0cc61d3c46585351eb6412c85783390ae62d142b6874b217a17eca0e474f800616b42fc84f71f55198e001805b00b2015c9098f5b079615ca32ec58900b2015ca0b88da8c630e9427f45dd8a6a386a2e1c08705351626001805900ae07f40ae44218f3a000a203c31d18a10e662fd805d00b6286480d8a0f0b7614dc23d895f0d3239f2146c9ed230203644a689fa848b16e439a423d91f625d42b589ed0362018c46d41b1800602dc02b81fd06d213e2031c059122d00262dd91d28007000c00480b9016e016402b81b110c208f4031805900ae388c042cac71e21018e042840705ce0bc403180090cc61984a73893c8453016402b88608363000c00480b70152016402b81b1041221820d8c0630012000405c80b70152006c00881b1048a390c8fe8229047a23ac2fc85af01b602740644245810a002402b82450362000c0008407016e02a471182f1138a08a410088eb03a637ea122c003010a082c09f8f11010a016c12d8f068417016c02c943b1ea506c60018085080e02e4054805900ae0c2465882e728723fa405b80a9001208040d885b1196202a405c83090006002405d805900ae007c008801d1eba259c6088fa70d261a1c04f849105061b1479c8f29051906c62d880630c3e1cd2031c003010a02e4054805b00ae082c1848dd9036202a405c808504160c241228001080e0bc4173893100c624f2105c003017200241cc80b7047a082c781805900ae284a105c4070006076c44c81d304161a44608806311010e66105869100060214000840700b6015c12292690de245241f781d3182223aa105c003010a000405c80a900ba016c02b83110d2a082c4e28dd9048a0d7c1f7914908d90d7e02c8057027a050c6f3435987de063c6e74245800602140048407016e02a402d8057113208240ed83ee8417101c04282f100b6015c05c80a90622376400181b180b2015c713813f1ea9000e0048003118e0c641b8805b00b20c6c1ad839329ce002404288c70632236c3878407212222ea08fc69b218904563858566818f027c0cf40858002021406380cd9236195c48340c7927e246c042c8630002021448386631245021643187271245018e02e8057189501362dd93ac806f017402d805916623d22004c00306be000c0008009006e0db44e440378002002401b8951009a0004483840719621c5c05c801d0e3e223c3ff91e707260e544bd930d293a0a0a026c001001200dc4a88717080e1a4438f8885111e1f943ff82351f9a4c444bd4037801200044e28407000200244a8813b120e444417888851116223c3e487b90ea21ffc01b931127ee25ea01bc40705e20004456804d044608d41318cb10536431488691e7019a031c1cc875d0ee1002608f80090362088c1ac870f0e2e08d401b80630816082c2534063880e017402d890d13d6091490e93ab08421a643f94037815202e4184813b0002101c02e805b00b2015c00888ab0cc251f44e6809f121a24dc6e78dd905ce00dc0428087022a1dfc3af80631bbe382c19d913c86b300242e183590cc216244f645c38012000c2ee811f0b12195c33186311445082e3b384590415162602e805712a906c625381b1016e02a410385890b8518c645280028b87170c004811f080e27ac00181d1121a0bc41e287f9110e44442eec36d13d9170e20381b10012170c478811f06b227b438b805b00ae243439088990416075c6f982e31d99170e0d880b70152016402b8157040e16267d8841a8363002400181b106da0ccc4f6870b236906c60d88009023e101c98883330e1646d44c09111072a1d3a122cfc3126d06c60d88009080e0ccc38591b5121a0b9c49b41b185c602e405b81b10d220ac49888a0d076e52720d8c009080e0ccc38591b5121a0bc44f54009823e4ecc00481b10006101c1b687b1146106c61ac800905c6101c49182e71286198402d8057046a06c2004c00906b218c408f805900ae17740ab85c31246061c09d8001017202a402d80570b124e24122828b12d2288c96282431d361f0c70a45dd80120d6408f86310b86248c02e805900ae27ec2bf90e302ae02ec02e805912d2286451191710e160ccc11185dd0ff21edc88245dd83a2101c1e1921b07260e544a1898f0d221cd40cd84fe8b871c5c25381d103e2226438f888d1092179c27b85dc80130024318811f017202a41888589880e017402d805900ae055c0e881f11132424c8208f530ada0cec2f185c30785002602e80590b1200246e883590cba288c32b90668cbb16241ac88e1023d002600480028b13047c38b86310b1227dc49a865d13e9) (q (ReplayFast.packedGroup 6 0x4d0c1bd445d872a3f52211c2651145108618b8e5287c70b5c10f829128650276952809d18690e660ff85f686bf000434286a90dd2018c72d87392496527219fc2910e190ca60008f2e85534e643864291a44e13b4954428da296086a136c5c90daa227a11ec32904fe0e22114c0a31b220114a34420f8b5212147f392d30b3d036e2d280da83630c7438641af8cce189a0c8c6671d41057635487388283000430940db8002171c47a86d529d103362e791f681770bb45b040b98d6e20aa05bc1d700b902a635f873a80bb01743c4409d8c223502044c26528f1018e3428c3a80bb1fec3a890c480b709d42db809900b60f8c1f692e080b700049d78385034901669e481a680af00e4148820f01124864136404d8ada201a01bd1310265007e71b8dc6800711248284001800600041b5872b000100462fe86348003000419f88b70022000c02c80570b12505a00ec2350d2a3be200dc36911f100460008fa3003a000449180110006007c01b835d06d223fc45b9111110a223440e8849113213dc02e805708d60fcc00d805900ae15742f381d1246100de000805900ae200ca0b88b6803f226427b805900ae117400f8229006e22dc0ae81d113e500de44c805900ae31c44f9401f9132000c1ae81b10e3e2234424801f099224549b585e1009a244200fc00306ba06c438f888d1092221440e889906d222dc02c8057121a05044888a0b0bce4e140a18de2803b00044918003002213dc00e805b088a147c031891f116e24141ae81b10e3e222c3a886cb0d32033401b889f141500767d1801d1a42244200ec05d00ae4464442881d08d60fcc8c0801b88162432008c05d00ae016c23681af0006064402d8445000202ec05c80b70152007c00d8011003a03343308113121608f439985b101b6169404e8915091e0a349468d510c620a02146c91f123a11ec746423d80ba015c11e87348453262c0d841af867e000402d819100ba015c233840b121a0fcc0a088b11221050648681410a6e286448a4141913210840d88003035e05041eb41b18e2e23fa0d7ca1908421c9447f88b7122a221438b87230212207441988df0aae06bc2dd8587248e3d448c2816103a2126c0d085b7121506be0018a19016e006c39e8e250bf60f248ec9525035e06820c8c0011245016e7d1800180b63cf4000805b08424ecc4a8414183a23d442dd85fb0661018e3cc800280b7016c5f9805b0ad6108419f82a90362226405d80b700b2236c4ba811d00c6283c2ed8ed680c7236c2d385ab13da018c47d405b832227ec19f88db036222642118a1913da283c02d88fb09be54644c7405b832227ec21189ed1432283c29b833f11b606c444c842112ea0aa4399805b00b2015c2db89d90452208440d881d0ea246843ec88430c6e0a344b48a23048605041cc871b0b760d7a1ccc0030b0e178423d8a2b293a1aa41e3891886bf000c712873d2636263a146c9d9113217c451842298322276419f88db036222644fd842313da2864507842112ea0aa439980bb0152016c02c8057051a3d2c1f98f0b1446090c114852d14621404709813f1e8d08a605d801f1432123c4ec842313da198496481c5073228aa0c8c421067e264c19f82a90362226400180bb016e02a402c8057003600442f682290b6616d4211809d040605fc4f885db11e638940ea89830322059c654813f1e5508a60d888990bda108415480030176016c02c8057003e129c2db848f0452256447289f1139e27748888723110a2234918881d1092505c0e880d9079a179c24d905a84530aa425385b703622264210822912ae256c298835f0b7618dc0018e250bf61cf400d9525035f4d640d7435f8bc2178c4a9896912c61c4c391866106bd08a6888888d109208a431bc00303a2178c2dd85fb0e7a0f2419845f18f062a6ca5244a783620cfc05b80a9094d17b619f82a9036202dc05485ab094f080c114433f867e000a08ac11506650e6e9ae85da86730ccc385856285530aa42b4840b055302a40d880b706720e6c101800306d2016c02b84a70e6a18dc05c80a905521a3418644a780b6015c2f88dbd20510e6e0d8839b113202ec054805d00b2015c253886111b6232c466871511620fcc235846709ee4a04296918526d6233c95385ec8cbb16f45b4439b87364eb22fdc05d00b238b21cdc00319b616ec19c81b10006137c2fd836900b201742be870b0006016c02b88c50e6a53041cd86378c3e387a2fdca19113202dc05482030bf60e4c31b88b31196230445e87eb119d18de31b93b311f627b44c787eb141d18de471894912ae25d44ad8109032117ee00180b901521cec1ea86d90cb20c3226fc0b7003628640bf863100050ce6001833909be17ec3d6866312e917ee26f81b1113227b43888003067207441e48a1489bf000c19c81d1036217ec1e488990e7a16ec26f45fb866a016c02b92130737000c39a80b901520f2c154873b0db20c3219cc00306720cfe1b488028673108419c82290e950ce602c805712ea22f44ab833912b248c44eb433980061cd405c80b70152006c50c81a123b23094544935b080d090618b824107360cfa0d8c721000606c41ae898b036306c47048974841714dca4741b180060ce41b48339041606c469088d911b62334888870f0e2e221444588830ea21f643a785c7119e14f431b86990bf6) (ReplayFast.packedGroup 6 0x4f94563873501220ab2189c5c517fd0a9e15383128ebb04043ce83e980560fa43ae4d79826a151c20d4d6d886a2b3c1984923886a152449184ad0b9e16a42c09453026200a42484d69847235e26acc4a5085e222a6abc5c925660f242fb4d518f521c326a0c1ff1a474c8c0614d21872640aa638c50d18e2324a664c1fd02bd32c6a1683d49953143429088b70bc617349918782994b139ca0d4c93a5664c7c44f4c718a4210d495985c9113e498c2bf4509886a142430192a329250bd615e82f48657072c39e41798656153409681790205280e2fe8a029093510c32180ab03e6212262fd1c308a2508c92147ab8f5639d46e18f828ffb0f441e981e30f591456346851529961024a7287fd101a181c26745d18ba2173ca5c4c5596ee261a625c21517b52dde3898b7698771c2418f8321184b20ac9644c0d9f4212a42354c07a6960cc25ffc5d10a92144c8634acf8e162b3a5fac1cf039615fa5f4c16719491bbe1d486b18a1e1bbc1e387ad04321ac25edc31f06652f06974875c974f10cc2ed49ab89c226aa42dc31710b52dde38a871718bd2cc60438b309463169451849cf939e0ac25b4c43b018209325a2c415080a00b25a0c5b5252e0ce42b185470f392cce2e3934b0e792cc60848e6482e324d40b885c729712c4634991ae960f15343ce4165a56617240b288b6958f307c81a93e4957b0c5c4af4a9b83f2212253cc95523261cf2518c7070b8e2d04a744a2b880641f2511cc45251a286635e848e93070eb487293dd130511b62ed93d308d928560f2941e942701140d348918c0622441ef912a941f4f541ad4a0d86961cf216ec9550e760b741ad4a0b8766301a2fac5c90be927ee06c9181178127e61c991e693ef1a546a849f5825600da4f9c12f139127c624d8b9493db4f448d4852c93d74f74a4349dfa4ca49cc0cf49dd815e49e24ecc46f0f7a055a4ebc0732399273e7ec82b2939b0a0c16680ad1e2d27263ce8607111d05660ad950f02b125ae4b5949b11c252124e2c60728dd26be28e850b0185081e05780bf040d04ce8728249026524c61da89309357364401f846e9347175439e405180a211aa2c1c4e90dbe148c2c183d4933f078c2d58171034117462a485d0933b1dc4386499b8a861c32287c50f0a46030a4ccc0f909fd265639985e90dd1264e1ef90fc931f0fdc29294611ab1262e39986ea8d631ac4219864e91f31394a6347758f0623e4061439183f62322191c535291d04ce19183ad1f6e0d6c2e680f902660e44013877493070c8c1c580f906b5260636080c2864f0c9c90f497f8a9618324bdce4f274e3c8490a90a0864b0c9485c49758a3242b24b9c48d0cf51aee97e857a8d731ae435d80c2830b06840b1818502ad257e133895e92d3087414343e38d521a141f1949c92cf176ca5c409d8d52527439c81cf076e0b5c04e4963860e46aa42dc26710b5257e23d853d02ce3cdc2c646ff8b5a256c60686fe92b7173475a495982ce08fa1b1c36308350f8e1f1809c92af059c41a495593be1cea4a9cc43130d2546385937e929b169c7ac49499c122ad24a1c0ad22a524fe35b8740927b02bc05f82008943175c061449b927a128424e849b1d6d128685384a11d71007e00f8dcb093612846e4493d9d7642cc24f90a892770e9c93b88b6926f173448b4935a5be4764498c5cd0e79248e2eb94cc80b301640d2491f8d7e030a48ec3b326451e5e1ca81db0f2e27f248dc0991aad24661338eee922f1b143a0491581f2465a488c03706b506e6383870b2a3d04a60dc80f3025124360e39210921746d41b1c70b06c51b5636a8738920f02fc3624905a5fa3df2321d4430c8523fe1d291f507aa0e8c0f188ab0e7523ee1d28ba71c4923e60ff85f891eb037c05048f383ae4042000c0011a451e5600087948b0700042c148f1800250921cec00107390d36000834c91d700044b946d580021b52472c0012a0113d600084f48f0b00043c248e380022fd2470c0012631237e00094da91b70004a2048d9800252aa46bc0011fa118a600086288eaf00043ab48d5800252ba135c00104d51836000860c919f00047e548cd8002457237fc0010dfd190e0008642919700049ca428580020a12464c001278d231e0009202918b000499848c1800235b245ec0011dc922ee00093c483cb00040f248b780025082459c001286122c60008f8e915b00048c148ab80024c92452c0012039228e0008a78913300049d1488f80024692446c0011ad1222e0009096910f000462a488180023c32283c0010a0d21260008be89083000481d482b80023962403c0012741200e00093b48fe7000497b47c3800249223d8c00124a51eb600091948f3b000489d4799800244fa061c00101851e0e000911a805b000401647718002443a3aec00122251d3e0eb8f688e972164428472180021c82391c3ad25651c862e492b3113e0ec4992852528551c06000831d288617249598c0d07623154a1593b48db346c498882a521ca0dc2365c31d0cc70ec46ee873c84db0004136463783a60f1231ac611269118c62d484ac8c27227c2e492cd09d23a122fdc1d715c117c616b949c8bdb0d2c7d745e38002533c77245e18b7a21022cfd3970dd51626384831f293a463461a453185123e4416b873a832b1564084819489bf182ca0744a78d124f0a1bdc1670ab2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198c63b892306f520f6a678ca90bf254b41e48d408cc7114c4f48bd715c63594516832918ee04745ab8d85107a354c3318d79108a36041218f490ec23d4c72582eb185d211651689508cc7114c4f48ae316ae3594516832918ee20f46a98663153d20f608e8a2d0212224c41e88250b761e3c0a381d103aa35ec42285f70a1a148445b873f07aa0b4c3624a9f95c63594516832915ae31da53bd4cf1952237c45985f886f72d5c5718a2d18be237c65583930752301c1bd8d730b9e513497d9452924731dc5ab8ae3145a317c46f8cab07260eac603837b124635ca331c45313d20d743318c7692a3102c32b8d690f0e4a6c3998e9e8cc72d5c4a88cab063a0e942038663198e4c4447d82a51abd25465718d7b1aca255c9ae8d72908b28b46548e250e7a065c655839314ed204e46f873704351e3600d83691cd20b44a6783ab28ba179a229d35f16ae36141b48dcf17ae30bc17590891e2a46c419883350642203475e93df031e31647fb412586aa04943c584528bcf0da4664445386d24d7c5ab8d530bce07f473484530035179e3888d131b0a35ec28190b90a4e08dc617936f05d62f5a229c335180e20349f4414ba156316c8ad8ef31c621124857412586aa27a45718b571a2625441ae8bd700be052c7278769295201c47938ed3066602ac07192dd0249052e63b8bd71a262b8c6c28a2d153e354c0a58d7b0b5a4e0430f81148297017c28181d50bce21143c688130296114c08e83f3269e359254fc05f06ae34ec349814d224235ea1abc4fd06ad254685f8a9f171e16b439a861f0c3a25441974b8f96ae2b8c70c8d5295af1aec6164a9f9a262d5c5718d851af6140c0ea90b913523fda53bc37b1ae526a68b98e4890231ee43ef414d8a06075402f81090bce29dc0a6435586aa33b22aed4d52949133629390b886ab0c649b08a9f099a32d46758b1f06aa330c27e8b8f00be0d5c66691c911de2e3c54f8cb31af23df48d3915f1eed0d5e1fd810908a620442ae4355899a26a41aa86d7082208c411c877126fd0d5626685af135209b454f8b1f199a042465a8b8f00be335c9c288250f1e052408b8cb306c20c6c394835506ae19548fd801700de3752266ccb519d6338c28184cd171e2ce411b8ccd17da1c4491644cd996a33ac67185030a4e13341b690b8899b2b5c1029008897f31bc9b984be845f16ac32c4001a6ba1b5c26684110b661a4c94b8f61008a0004117809b015e038424b918892eb16bc4ba8519181254b4a5f4c098a32333c7fe47bf8e261c5466a45d18f7e17423cdc7150f352fe66048c1318324b445fc4e9f84620002613c24326222fd6111825e8f374cdc61347218d221e6a11bc2350d2e0ccc11b8709247108de11a892b0666220438482368e0303641f98fc8855b195c15641cb8b921c040588f130a3e072a380c5c90e0252e20e5d45518424acc2e4872124e2072c26e8bf49d37090c74f4793a2fa05ec462870c836b42fc85c86e7211103d629b8f4b01b248dc23d8587007a03d40da87929d1b186c386403f83e216c4977803f03413a161908170984f08d46134e838c060e7259ec3330e120c8418f862b0806104c01643519f220d4439d403f807e32fa59cc6d7099a16cc20882310472000208ad297022a105444049f993f24c323a2c74508cd2c9e59c8b3d083e2c9a6e7c2351256265c1978401081e222a613d18107e6373a214cc270851235e46b892b046a373c9ac9297082a222a73ec5150b7121061c0879d108139ce0f88e73034e06849c88eae9ceb1a4c6df90f69ce716c40f881a703424e440ab8e6d022600fa736c92b046a51fc9ac8709063e20aca3d4e6b801e323272cce03159d392e11a840b1b9d390e0e98b209c830bac8444e3d886e32f271bc3711c5b08d419a45098cae14224b0c667217d1c0e3818961080a2262714c2b51dea0ada70cc1091e29382e202888a9bf3477c10b930c9bdb16bc28c92b30b9217d4a8892709bcf16c413644a18bb212826f2c6952191377e08e8b4c9ba31a347d392ff0b6e4faa5a6cf7d026e01ac0df8b059e4e393c0a1900c818f04dc9c880ab037e031a581cb0516052c8659081db1699373e74388d528f61c247ed48d992561a549fa862d082a23624e2c6031389258e347896292770e9449d4dcba7f6318a420c38110812d4632b92ce968325845a04a2b8b6a0ce222ac4551175202e7ab88ba890316a4240453b81d62d42265c0290a750e063038a2a86a30e0440540fb86a203ea179c2f30cf9024e04984ca9b934254a2c4425842a10921c6c0bd0719228e38388a2809f112c02742278d16089a261c0dd098531868fa8c6091c73d0c47148d79256235a46ac92b11a9004638c80109133226419a4b05960a076c51d46bba84e04d20e5d2b30b9222840e58d36895b15242e786bb0959370e3848dc311150c4e96b8fa106252cce3858b330b391036206937e933b09ac4ce4dc7827e3df26e1c4370ca12d2e2a185c7169616723eacfc71e4e40343ea8e4e998f4c345dbc4ff0e7a0e1e1c3873a90070ec41d78802885310a46634bb5aa121cf2206c40d13f71dc420d4883a6821192413c8851106207441389fb14be2ee45db918f1769175e39d85d7116d1db6399876d0e1936f629a8877110917162de889c86c708c45ed42ada9264a7c96740918b6a0d8c19c845903ee) (ReplayFast.packedGroup 6 0x1ac030896b06d625f41ea85ed10c218843e086530d1a1bb49e089b7a06225223e0c06b00c225ac1b5897d07aa47e42f688610c421b1c1dc808b1292194c77982f9005e37ec7118e3b1bc637346eb87c1007a06ac0c780f323d5022e0458fc492fb01844b5836b19b601ac1e386dd0dce25f443093150e7d25f63108653129240c49c7873e92d70cc418a806b23620f4c9a5839307ae2034030894f18d230f439580c914a2293451e8deb147121c61b4887107a524ce24385a2922739544b548f9896e4b1a327c6df11f2193a215d29d0dbe10ac454c4ab279901861b48061104b244c19a41e794023852030c369066a0da445483d703ce46e4604402fa5da0af4030802f104922a61b4946b237246c419883211152304c1e948ed938626dc4be893311da26244de4a01a0a6113482f404d851e01323e9c4ab1f710be654f8e1481a3385482b844b20bd0186068825b05f21f4c030444786d2280419a40038006111a5c7cb8f1e4d01ae03583b91c12049260cc36919b6057c609c1e7181350a40ad48a9a4a222a25f6d1dd23be0f425e0c3b90249105e20b852707be0b1a5c7c13f16992dd612d90a080d738240354b55874a331a521c0c91e3a290452283fb14852b5e39e8e8322c12ade976825b153f414c2249056940f02b405e820294030da448949cb8d26100c4c6452f8a4e14bc420494fa3721aea272c4e52991248e965916d298d200611a88010f66030408994c89227543c9fe44479c26383c2238e1090e30cc407d81548007000c226844b209d000e001905490ab00c40178e64909b3874728866b1c8921160248334904b00d476145f3879a4d1427385f290370f1c39f430f86ba37fc18748178e0e2f0201dca81183a00ec5ee47b381da47fa229cc1b08a6281c717478f86ba2204988830e8a5f029c05a852e890352a419a444fa952504c1abc7b306650c9606080af22e63b5210fc70907e105169c793c10e7101ae10f814513d201ac6808b2f19fe2ad4084835706ba0c94624811d1dc10d5e67f8ab51c322cba192c1371f5e4c5405e80ab017e07ac1ea85f724120c32191c11d1789052669f811d18b901ae0a4814513d20d5c1ae83250c5e533c06d85e700d61204089844f169a1e3c08e832280d7044c249806b089e1e3c01d832396862f141918d268077047401d478f96162dec1918c528bcf3ebc0efd3150e7900ee7b984d5234e1da4a0981df22be39c47b38f6b00763dda26acbb308f62f2a227cacd15822b4c27e83fb25a211ec40b406b959634fc5df8c5d1a3e351402f811d08f63dcc0358e44864b199c1b1811304a2036c240844f20c62d341928c651ac2090c5e24325823a0c94585444f959a2b7c5608ad3083e13f41fd844e89032b2c69f8ddf18b90d5e0a289e912c2533c06d8cdb11d60d8c7168113050e1fa4249907311e2237c85a81ff0cd60f5c860873707ed05264f48ae516b2359c6aa8109112620943c7835706ba05221abcd5515ca38645ac414998f22f6408e805f02910c96449882110aa00446268b750647017c1ab414d909e206a0a2c32306ba0dac0a28d01165e33fc6858ab51892075444981091ff505161b5832506ba12040a283d505c6179c0a6836b06ba211456d8b4f17a21354449810900be20943c78148908b140c50084308bcf2cfc5658d4d03aa179a0a2c35d06d60c940e885e7029a198c56d8b4f17a21354449810900be38840a246638e22385a2f3cacb1a9a34fc62e8bbf0a062ada240c32507260f242f683a50902179c0a6cacd1aba2d0c0a68bc48bcf179c5a78a5116162bbc281811d1eee469c8af8b4c8bcf14d42f38adb09aa244a2f3c7110a0602943888a9315161d4c43f8e17031253d2240cb3f159635340ea8d9b1c2d0c965ec8d151afa2b945ac8d671aaa017c0ea81092002224a191c5e7064a0c8c1e980e904060e9e0e1873c8647179c39583ab074e0f2c09b8ff71eb6198c2408b2f19fe0c8c55a4663959a35740ea8b428903135428190b909025204272940489ab2b6c08e8c6c864b0f441eb908907520eac8b982030902038c85c83251c621cdc36290bf217a18bc31e863b09aa484c8258005215d179e3958ae5146a359c19486bb185a31e210fc21f06d239a42f39151066913c61338c16843f4d7c1b494bb09e242e410f8d0b169e28746518d7d2206237c6038fb51622059c6b5421f99b652ec1b48db5043e140c2808c851396312467c831711be08dc1c993d917f913c66528480843f52ec1b48d1516b228d465688df180e3ed40b38d75043e2c4485c84fb1a79087e1b4852709021a4c11b80c109c613a410f90b5218219ac8394481a99239241eb421b8ca2086c8ee870b065d114e5aa84471c5510c643886d286ab13c421d84810bb504961aa812506f7198c9a88008828f363c425400988a627a41bd835d0cc628b400488451af500264f48d5308a627a45718b5703aa04241bd86630862045c0a38f010f1e0f2442680090e7910c65ab80cd1ae65464655831d1c4a45e498387a9249d0dee4f48a2d0652198c1bd88ef06f6114c33189e9145a10c446f83ab248110c66c292911a7635ec280854116ae317c99684310af632aca908d7313da059c7d9437b99b6114c4f48a2d0cc60dec422c89f0b924acc638894f075617dc2a68131086222ca1bdc9e9145a0ca422989e91aa6)) (q (ReplayFast.packedGroup 6 0x3ac27f87b124b103ae9de8c4481ab01ac03086a900d6018434280d523864efa06ad2950cf9022e030806b011606a4075408b80d601843548c1900c201ac0458bdb01aa06a41ea85ed07260dac63e86e104ba311413283332622218418a8a6114da295c38a8f8483530184035808b17b60c0c36e8c4526224d5a06ac685187a0f5c197916f0dba4d5c06a408b80d6018404581a9079a03ae35493750d0a1bb4075914911521eba0d4c08b183201ac0308685035246c403580610dba4efc62241a987a2070437293e6811701ac03086a918320184035864103520f542f6886123f24dd434283b9188a1bb410a8235047218843d7938d011612ac52141a998320184035864106d60d749ba86dd0dce0f1c62293bf0c4206a427f886102c21ebc238916b0b2a40c45558ab5154e14dc2c68c432601190634283d70dba46c419893bf01ab1c2433e406b81aa01ac16cc6a100c10356035931100c227a4333863900d651a434380d526d20b6415b86b709bd0b66035806128d20cd434383c70e6a4a0c39e40d580c227a434392f10ccd01ae030806b1bfe0c7406a864f19b646c498181c505b245ac63187af0eba190216cc06b0c9e035416c91b100c2336c3328687260606f437283ed858e0fb43b4cb8f1c9d193e06a80610c9e45ac0e289930f5d193e035831d01aa0b6466d86650c9e06a44308a89078e0e24a2f80ed058e0fb2327d1c300d51776388912481ab01ac11a85dd01aa0f2466340d580c217741b586670c7201ac1b481a906ba218406a83ec8c7345ac31d87ae87db254c55a40d580d617741b481a906ba37e430f862100c240c440080d4835317b44cc40d5a0620dac3338369063a0ee406a83d50e6a0e1494683ed0b2a12ac50f40d590c23c7406a8ab7089228dc8018fc103123c7a06ac8610352378c6eb8e231bf637c4079803d01aa06248f545dda36201aa16cd4bb00d70184035864f0bba0da411882350c0a1a1c31c828105b2281c33d93271d4119fe074940c8c9f01ac0308231046a18e49ab918d07a918e60e286870c0a4a3478d8ea08bbb01ac85f41178cfa19fc040814080d7018408b89e90cce08c411a85dd079201ac99182808bbb045c4f4861f046a08c403086050cce177435b867d231a0f421f6d28d188a0fb431c45dd80c203a49df82352542311208bc061022e17743338363046a0f548c6806a8bbb0dac1eb411780c24efc4f481168367090c3d541178cce01ae35b8c4480c301ac08b806103661da49148bdb18fa1204038836b06664c44055830701c64b7414383d501923a4c1c98a3916022bc457e8af30e2e1c7c9ff89fc836706cc08b806b28123d120d9c117262217740d9811717b631f4035828713d2193c1e6897d04ba1a347dd8fa70f823a4c06e83332a524d924bec65304a117760d9811717b601ac32785dd063a2a2417f83c705060e22370d215273a0f522eec6e100c2193c1b581b3022e2f6c63e806b050e1a347dd825112fa0f5437685ed04de177412e8b7316fa296c5d08b9916c2099c08e8f4e84bb09746928e0504b6408212ed04104ba40522eecbdb04a240c406887d307e60ccc43083151a4a29b45338a6114be29a45bb85fd0bb925f6327806b129f1b741e3873a903329b45338a5714c229a45328a5514c61c3c3c8c5fd062e1e423e0c7c116de17f45b647d39c0a40bc225902c8dc301ac37383d5074a045c0308bdb00d61b9c1ea864f0bda1b840d982871f924664749833310c24d2c0648a388f832dc45b38b5d16b62d943878b771b7a1c7a029c6e700a629bc1218a528c9f045c19a41b380c2045c5ed806b21be1a4491481b31f1a193c84693111f21193e37291490c9d06ce035811717b644d41d29316822f0184a54806b022e06cc3e083cd26e21f04196830f022e06cc030806b0fa61a3411c8c890dca1c1c82688c48fa71a347d386e5229212dc03947c1836642fa137d0fd27820f7c84a41b380d61a343e987c1065a01ac11a81b3022e1bb41b1894f103209ba4a7c06b0fa606cc376894f27821f04030823513d21884818861704720d8c1ae94d10e6a0cb4187811703a24c2c4de80ab03d606fc0e1809b129201345008085235e25f24dec06b0dda4f0403083630e6a04dc4de89c314030e742dc49c383fe22aa4ded03100c2074408991af22e6281c8b089490fe60134042897d96fa2e6c5748831172d01367238e231c76378c6e68e1d1c7e0134726408592d6096c042496b9e0e04fc7a4494f8ca601aa3e9c1170f820f24030806b0dc21b6c07581aa8f8301ac346806b00c2045c0d983d103821f044a786ed19b6505c5f692130d661abc52d84410c4240c23e0c6e10dcb45248ba41b3822e0184035830707961b8c36e81aba28a1cfa08bc06b0356045c9b8806b00c225ac1b581ab022e0f542f68861065a06cc779894910de01247d3894911f221ba0d9c96b061e06ac0d98fa700d506ce03587330365193e25e8072822f06ac0308cdb022e193c4b5806b035601841b586e50d1a1ba49e082c712911b96035896b078e1f82327c96b078e01ac181830728e206ac030836b065a336c37286df253a193c3e091470e7d1f0677986df078e0c1c3e0886f1292045e5a6811710c11f0625b8fbf0e7d06ae11c87c080a71b1c36d9281250e1f4c17c802f1bf6388c6f18e1d1ca239140d580528f83) (ReplayFast.packedGroup 6 0xda4a54806f00e2058c988801503e6039401dd52507a900be4f48061247600bc01d90be805f018401e8b41005e00ec087804900e6188c6088417046a0d743b480e0821f018401e803b1bca2b1c0308073007a2d048bf8c7d026a00ec2bb802f030e0ee4293810f18c60b1c4bd8f7d21de0fb42b68b98821f018401e8b4118fa15dc01d8333094a22441ef8b68807700ec01e8621066900ee030923b0075033e711909b0896424a063c0390526495c3b5822a811708f4007403b807a00bc30e806100e62d04608866722fe00ec045806100e60d7409a830f0295022e0708ab5154e1e6c554403b80c201cc1ae802f168200f48bf81350c3a30442938621061e061c39a85ab262200cc430803b079a130c4fb4033877203547238f77205e3c9401980f3021e1df43bf87a30ebe033c9e59009079a426a01dd17f026a15dc333862f0c4218741f9886103c60f340f984c30116435c1438e93018e1c9401d8c2e818f221440e8bf9018e017c12e94d11099031e4138b5a811718e435c84de807b336c030923b00c200f403980c7005e022c60f88a88117149c0458804818f00bc03081a910de3bcc943858f253600a41c0920d27ca14ba01ec06100e6336c01e407386d207bc0af403d80c248ec063806100e6307c01e86bb132e00bca0b80e0818f00f40398c5a807b018491d802f0cce0c3c0308073183e00f406386590e6a038430f8333064204d40a5c86103c60f240f9932313021cea063c03d005e199c187806100e6307c3998dbf046a08e4118832d018e038443083c90e761b0456b40e1954a2acc55a8aad14b64cf4539403d805e199c0308073183e061c1dc90310c7618fc0f380e10e6a187c1998321026a00f41e4873a807b218406a90db1c8e3ddc792902f201200f412c89b481c3199c818863b0e6636fc1968b8b298d01ce030802f01c22014273811300e50386030802f2476149a045c4e700e714ac07093e480a7345467c85011a1500be01789e900a60f7c87e8b8b0875014e7d3802f00c21ccc2da85ab0b6e15dc02982350606437c58488ff00ca25b4144405380c216d401785b722fe15dc0a585b10e66336c17f81351176014c039862117da0d7c4e6808b26e21ba418386b3116e1ff2045c08b060e1b7c7df873f079631a436f842b276e2b72045c98b07ae23841e84073866a014e030814b0b6a00bc2db917f19b604d42d885ab00a618841af808b10c20be4163903500e60ffa045c5b10b6e1ccc1e6808a80a701842da80531e8a1c246e8405380c200bc66d82ff0296253c02943ed974a2e645ce853f172d014e39985b50b5616c42db857711760fb430a825122fe04d458486ed11fe097468c8d2b0f823a4c0ce88611032014a1f6c61504a240d436d86e7228223fc12e867b1a563a4c3e0402f805e3e9a0a5c1ef10e100be03085b10b6e16d4399909506ae08d411c802f0cca07146449347001e1c2430394fd19b6511c8d9879d10de031c081c10305f2066c430402f86ae4254399865f19b600bc1f6826f1de611049c786ed017e1cfc1e584f9026e31a40a582f887db01841ab823519b60bfc11c802f115a185c2db85ab19b60bfc198870b07e2237c2128c3509264d9c95f402f80c2197c1ab823519b60bfc11c8231212a16dc3998369018e014c017826f1de64e3c40d86ec80a716c42da81870772014c1f683cd078e1b74430873f154e2ad45568aa90b7614fa1f6c7330dda0be443081e303e622aa029c5ab0db60be4029886085f32ad45f98aa8805f42543a385b70b5640c436d86e7241a23fc01780538792458c39f402fa0621b9c36d82f90d8e0ee443083d52a4a00bc8c680291c3a37347118c45051e014a1abc7331f91022e0f98f1680c301843c5844f0d563e9c04580610f621d74355836b06ba1e2c39984050f1e0fb403087b10abe022c1ab832d0f160d74355875d26ba16b42d98733080a0c3c3ce8235046201cc09b810303020d7c4e6840691f31b84503824c8f631d7435580610aca1c1c644478fa50e43f4374475d81160c3c030835704621884353435781161d743d88356864729b41918b7a86af0d5c03046ab8d5608c404586ab0ebb00ac00b878e8e2b22dc65846ab80c2022c18786ab0eba1ec402487710e2a0d743c58411083622a6293876921f620065598aa50a022ab23d8c06101160c3c7438b448aa3154412c87aa8ebb1aac030808b082a0c3c3b884110e2a0d743c5841b0a4e1da406a90fa8e2b105431084050f1d1aae355949900c21aac045830f06d636fc39981148d57022c18780610d4f08e4075464f908a02041f088ac8c83112c76440d581aa2b6427e8aba8937085ca688c44889b0bac0b38c4e888f126c69d42ff9bfe1fa2045c08b06690b665408c2317ba2f846148c1d12ae2c020d4d0e11c9e113487d408b80c238b40458049080a22b466d91b10fd103ae3b8856481ab13ec2818abe81170184035ceab0ac901860358061011652a4a0994688117111c035c08b05b2022c030806b26ea1a1406a80eb079a262c37886ab1e1212dc0e240eb81aa022c8d8806b122601840d4937481ab022c60c806100d64dd434280d507ae262c1ea86f1065a1a9c2f691f91de62184075886f14b6393c5ba906281d7012447c40d581160184035830305fe03541e386a901d506a60e2926b095e46ea075c6850dd2))) (q (q (ReplayFast.packedGroup 6 0x9ae002802f197a10dc716823905fe00b210cc1c32171080e21b84a482f310dc3ce403399b600ca0a5c3310e1615e2096c26b0ca103864228e02806700cc045c307005e0c0c17f86428067336c00283d7006607e401791b1288e190a019c00507a20f5c0e08203014e0ca400283d107ae070410180a7005e00cc4228e59066100ce017800507a20f5c0e08a07248245cc44d87f30432484c066948918b627c2005c6411d9d0016005923b0009002e0178369061e00140058033079a0d748db917f0a5e4c441998acf1c06011ca08876f2a4647640e48d36806700bc1b5830f000a002c26a808b0f66307c019408b846a515c6f24033805e0d741b58369061e001400583cd09aa149c1e38187011604b439981a703424e2c97e8a1310c200cc070412d825a1c24196862a825b0ccc97f8231054e113ca918667138a1892045c31d293e003c045835f2a35002e005830f005e14bc0058005061e0da41ae802f145645fc9888333159e0f7c70180470076497c69b91ef005e0da40028a2b06ba0c3c005833322fe4c445678e03008e00ec0f983c903c610e4691404b9e4e371c727400b800a0da41ae802f001607dc2d8920b1822068432c890d0d0e012c0968c1e80974c4419983132731002e0028179061e0da41b5835d005e149c025832d047208c411a844f0cce06a40e280e109f2003c14383c903e63c9c727809f027e2414005404b800a0dac1b48179061e0d74017946929324c4419986670e160c8418f8dc9159e25a431f8439086e092c016804b02960f5417081e30fe505e6187802f1f4e0d5c47f8643065a08d40f984170c2e27149b8920d2a4504b690693e4809f452c0148cbc807b2fac0148494800b00141e383cd061e0da41ae802f007a013c0968285096221041c0869302262c44209836306421cd422790c9046a10ac16381790a721f520bcc54d261a05e4630919b0afe1f443ca87ae896312c478d428589722cd2096c04f007a00141e3830f005e21041c08b11038a43dc83e854d101a27143f7812d08e60a1439d42cf977e2dc45988bb282d70b3c0b5404f861e00bc273852f009d14e697e8b8d0afd10ae1ef9275087a1ba48e8404f8856139c01e8005078e0f341b4835d005e0ee435090c90e661a546c8833326221c2c190831f159e4d5c7d08e39009d10ae273803d000a0c3c017842b0e664324297c32d0c36105a269c4d3165d139e00283c7005e4acc01e84e7035200bc1878369293208d400283cd06d6135427c44e7805e0c3c01e9499065a08c411c844f046a071400284e70f664b9c7d38c890a222654303843d1d11139e00280ed005e0c3c321852689ab0c1c321404f809e3f1c4bd900d0fe23c9a215c5f3253a149a01ec30f005e10ac01e44d399f233fc55a8b3117f900f6002835d06660f1c1b4836b005e2b3c01e86670c761cea0a1c5511a5900f656783211f7600f41ef92b923de02fc0988d36821f13545eb4057903a1562027cdf11c6a391c6e68e1d1c0a37ec22f818b00ad00f63718fc8800b139c01e810f065a0c3c1b4836b06ba00bc2b58143047208c409383810226113c77f8a0722e623e421e852f13520b1c72790a11e4e418c87790fb0062096c2698005009e18cc5d28b9714b62ba429c94ee8a5f4dc44d784b70f8606fc8b2907c8287139c087832d061e0da41b5835d005e08e4118844f0e8e393c8508f27201a418c0a1825b09f7382453644e7805e0c3c087842b865a106630b84178e1a4d24583422ba40e15fa088c6050d0e1e12005d0a11f8e420c8698f2700163b4a01ec111007a08ac017403d805e044401e8d5687db2e944318b9e807b0444087802f065a08e41878231089e00f420b83ed113e13a4649441791de18143438ac2807b00bc187810f065a08e411882350146113c088836b0cce00f433383ed8a4a190a1afc60b06bd0d661ac8dd88223043c196830f06d200bc08883ed082e0f245039173113608e41189371089e10aa20bc36b06d210641f68111021e00bc11c823509ce149c27c8417035113e658280e089cf1a349b88fa707aa1bac27485b90e6e4e0ca2983a525c6033222bc231089f180c1af442b8d8a1cea20cc02f0a82043c1968e8d269e00ba202c6170e190fb6087832d061e0dac01782390462185c1f6835f0cce3e9c9bb85b887db043c30b832d1f2600ba11ec9d51a5a112472f8e65047a062c77541118222043c19683ed04724b1c0e243ed8222043c196830f06d600bc11c82310c0a1a1c1af86670e6a43e42dc435f9ac625fc0164111821e0cb401785411a6503ce07981108513398472e8f18847b3bec2248efc821f043c089810f005e08f419987091e8a0a24313423d86d20dac1ae802f047a199c1998acf0c76043c44f802e85131ccc309423d9f761a34a04862b06662b3c22b91430dd908ae1e492b2821f043c349830f1679079e3478735096e1bc422b86ec822b233c08a41c3838613ec2818bb083872f3c27e8bac821f0ccc18f832126220da41b5835d005e079c503917324be23e469b825d0b76070c3f989f705023a4c5ad8b6b16c62dc40878b6083cf00bc1ae836b06d20ccc19083d502971c2c1e49207083234dc430825d0b7629b452a8a5d14ca296c087c71724b501ce2b080498e6618aa01ec0ef0c8500be01e802f00c20cd48a883d703de4ee201ec02f00c2) (ReplayFast.packedGroup 6 0x53e458945d79b0a34f463c8d6718622d646ba8abd1959174e34d866c8b674b1c46a4581961631ac6398c77010e11ec76244e7a562139a2bed12d23c61cea2b1c3b712a901260248d1c8ac3099c1e0455f95262b945408a8b1546404c5714551816602d447e88dd1366251c5168a350d8a31d229fd03109a514e664992b30b9202fc938452f99460e54636417182e21672187d3b1061e4552296c5010eb514ae8c78c288a3b3ba4982948c8a3332b45728cef18f2359c3cb8d7c81530a048c680a88a17463427cc6770e7513ce39887cf0fda4c845f0910b17b913c639891550ffe1e245f0839517b9055617b815489cf481c39e41df8bda077a0e4c181038e072439e44e5a31a0b5c1db802b28cd1356549839515150c3e1878a8087cb021c1f244b98d160c1c340867d00322862258c73b091f4a6439c40d581aa20021f2c16712c904fe6e68e71027e39920a0c3cb1f2500361f2800c822f1c2c40783e11666123ca1a80bf297101fe08b807f028225cc01644a58762201a244c6a90a32142ca4e920f0e71120e0a0802d04d219ec34086bf0501113e0ed844e88a71adc81194c50e750cae2e780cd065652e21f1c6a907c61ce2227c1d315fd10e60ed81d3169d10ae5f08a810f2e307215bcaa3056e2c8a213c0bd050650f21f6cc911f9a31721efc84b0e621fdc3f68fcc8673354c60b8c9118ba40cc668430f83a62c02144cd31061d01e63998338803f0a2400f813f00f10f4664d8c91134e32521bec731227a1fb41be8c7e879f074c6fb42af855e2b921e6c52b0799002e0058dcc879b54b410085f887971054705435d86ba322a1c0d2cb22da24e21afc059013e02ac8ec435d998a314c60590331a750d5e6a984f11921087e385821e869b039c296414b8c2237d40a5432f9bba3c4a189cd4d1aaa140468f430f9d7e434486789851c690c1ea2882b085ff059c59f4053a206014a170d4690d0e2294407406b86621c24385856300d61ccc327880e856f07540e98ce6855f31e408e8d66850b06fc920426ba1a238d422590ca82f30c744458df502f1086e59f8c91182e347c6a28149010e059c7334219a10e1d4a105c8f1194a11f4239420391be23c460385d312650456308802b11e2045435e848928ed045647588df11e2463435e8489022907ae49c846683cf1af45e341a98b9e51341a69453091a19d446641798e12052c4454165967e35146488d1f0cda34fa0adcd5515ca2d646ba8831195905566aa8c7916b235d43f58cac8297120c95741158c221a0a028c42f07ca014432640e596a62b7c6a7820b1add00ee5ac8d551aea32b457295191af900be8b48882800b001401783692952504c199870900761a34315403b805e0da400294a9262201bc00b8071015a058c07283330e1604b414080ab01c6005401d92dd0032039c0579413061e0dac08a94691cea124474980c915f22bdc2ef8afa825b0abc15b868b28c900be412800599b60014716802e80670cd411988ac805f00cc002802f05fe212417f80051132181c0178799036204b4002872a825b0bfc0198005113200bc3cc812d03de052a096c00507ae0bfc019800511320064014802f0f3204b4420815b066a0554153952282b70014017814b81fe2582096c2ff0066001444c802f0f320cd430f866701fe055486a952281ff00a471e408b8d36280a019ccdb0066001401780ff011608641eb81ff0c85022e04580ff825a08d40968033000a00bc39582ff01fe39a41e883d703fe07ac92091b10662301c38587090a3615f4a1980e117da0d14464939f022608e47f2852b1b86199c70f81a913e103fe019800519920bfc8e8800506620c84384870b025a46c49df8033005e03fc168934b07960c3428d80ab01da227c2e481650bea04c4399858122961a040bc86c481ff00cc959802e806700143958cdb0066052c0ad8219005e03fc0f3800507ae080c9b986430a3a03742394203805e00cc0a5800502b60f4410182199bfe3b8c3f4420384063e620adc08b029703fc01980050296056c10c83310e120384333907c843300cc0a5815b01fe0014017815f886e22620adc07f00f637fc3f489d102b5052e07f8033000a13946e083350662203419080e108e60f9c3ce40ff806600140178dc101fe057c1e8814b04071cdc4b185d682bf370407f84d5005d03fe6e080ff0cce00cc002833106422102096c005066903fe00280ff066200bc3858321197a04b40fc8642825b129438483d707a61b7410d40ff800a0cc4002803302be00bc385870906420c742528cbd046e08e4310879d01fe4ea423e8203299204b2101c81311ca1ce2096c709094a18849d484830e1632f418a91dd101a04b495081f907a60e4c22993e915ee2c345958deb165d057e017832f0e160c849aa8cbc82b737fc3f4869720ed00ce66d80050e56056c019800512c1056e1018033000a0cd48d8833123ba1c2c3848321063e09ac10c864b094a0b4c279815b02be09542134219800a0cd4198870b005e0c8418f826b23ba08e411a93ef1b864a840fc815e840700cc2938005066a080c33387471c3e08641f64203800a0cc43858335046a0bfc10188d311bd080e017800506621c2419a803306420c7c385826b047208d417f888b086e080c31093a91fca149c6e184ef050a07e44784285879e03bc0aa82df256d)) (q (ReplayFast.packedGroup 6 0x1244388877d10fa13c40c7926084332f746158be1160211ac61140eb97a22efc57780550e22380203bc36904460c2c62a82190d56184c2eb87950baa0bbc3c780770e221cc433287ed01d611ec1ae42ef847208c43b8859b0fa2149c02982ee8bab2f5c5e98b71170601543e342ef85e2427210ccc5506d2181434382ef0d7611c4214807704322d62214cce119a22c8c66c8c7f19ce10a4388865c80ef08645a38077169e2d0c601850115a108662488711210e086443f8665031246840eb858d1ad50bbe34386050d76238c2cd81c527ea0bbc9338a228b3718842b24583866608e41188223005e0da408985831c121aac30985d70f2a27ec3c7871110fa1cc442e87ed06ba1bac91a811b823632aa2c1c3330226181434384e3867e1aea254cd7519de2f646c18cad18f211ac5ac449f8486021c74b44919a8a31746a78bbf192211ae0b3951288d3054c8a48466869b430c73a40eb9ae235ea017c02f066103961028ebd20963c547fb8ae7031e2c0c1218a4a805f03940178371066603ac00294f1046208e458887570d1a3e9c3308069257a22dc93c834d181a0dec05e85d50e7e160c2d1437b91561eb44c5434d8d521fca075c0e5005e0dc4199800516221d5c075846906f645a424885ed08ca11ac271834c8923100431084a9092202bc65d437b8b360394017837106662c443ab80eb08d23154002837b0be63f942e185ed21c23df476990f5093e2d222f6c0e5005e0ccc11c82310c2e0e722e1cac115ca29b456f8a8b15b6167634d85fd0ab9166e072802f066608e4118861b0739144e50383d488d30ccc0bec239046218141ce40eb962200142e385a5265216742cd861f0c461a1c8b4880102fa00a47dc819724e611a2072c07d002601ec05380b104aa2894100806906e231a49f488b4805f0cc419980eb01ca00ba255c7fd15a5102e6bd840b15c511366178b570b8634ea1f2cb0126f62c4a0d9cd8118ee2d5c0d98bd685b305946a9421b8bfa216a072c371000a53c411c868d1f4e198403492bd01ca1f0c73e40e586e200143468661257a147c93c402f86620dc4199822301d60f940328c5501ca0b6410d802e81cb00ec16c80050be60dec0a487ef01161fc4072884b05d61a6c3b1421b86620dc43498735000a10241998239007618149468c4508e245a425584b508ce49348bb806907aa02ac2f6873703021c340a4844d019214cc5a18b470b7a44ca017c03b000a1d1c11185b91fca1cd430f86230d0e00bc2f9837b0c7e144c40287fd0436300c0b0918b0c650f96075833106e20ee419987470446044c7f283e50be6382409285d710020604408c8050436022e5288adf15262a2c569808b150120360438d38900b1bf437187190e363192400c0bd017e0eac49b47fd8ffa35121f2c33106e2044c19982310fe61afc9de82cf944609a4946425f958229445498a8b15a60f94540421b84361ff412f8bdd18562f845808c1d16e2090c08e81671e59097e1678aef16862c4c5a98b0b05d60c5c121811d04be20441a142cf859e04242ac82eb1cca208404387b91a72441462947fd979631ac6b78d5b168e15ce121811d0ae51fce3438c45277a4efc8c680ad0e7e45141ea440b9956359463b8b5712ae35ca075c33106e2001419982310472102c07545f39f5e4c542f947f197962f145bd8aef12ae2e0a3f7cbd11aee328c3f5c2eb0f8d0f261e491610e791f462058564889b2f446ae8ca31ad611345a7406580ca4ef23e1c6050f8513566d284d48f870f8c244c489186a4e6c9de47c188f63fca28dd2b30a36071c45047b38162379a08dc11b16ae545c6b947b18e76531432547a388a630da0cac167032914ae5ee8c1d0a562a020a4c7111b1a0524565479b812e0cca3cacd6f1936308c6b982ed0f8d1e3e6488c5d19a2305c6aa83571dd91e166568c3105ee4f646c2468998620abc6c282671e9d025e34485b70e161c241908179101e025c24280588efb21ec3be88968eff0034315477d903e20e43be877f167e4e145a1477f8efe4cd49c28d5a8eff34fc6a2896f1a991df6648938519291dbe5ac8cad05ee31e4a6e8d7481170c5c0b3808a85ff1c446488d4f1a7e351467f841f05fe364a0adccef16b22b940e9815a8ed71a4c384888b082618aa215c42b17dd0b066768b57195635cc6a982c115c517c62be85f1091d177e49e876a89ab1994187887f09aa1f642ef476ba01e3c123b4c5af2a151d7e2d883311d0a48fa3aecb23198a339c668830119711c9659f9071168d1b8e3718ca68e2f329c5a98d611ade31cc69c8abd1855123e354848f29391bae6538b531ade545c63946e7a2c23c12320c64125a235946328c1d20663252371cb531ac235bc69c895f185505966a785fd02c91aee340867b0d7e4ef235cd45b0e791aae51688fd1322251c4ed898914211a3e51183e1251919de773887e8ceb22fc45a8903118519b67d08bfe8ccb455427882f68beb17d4551464f8e223f52326c7110a262b2a320cc5d1aa6305c8198c908a271c446a28d530292347c23d8d8a82e3171c289870b02e118fe5728ac115be2b345698adb15c614f42de952a88572f742158c288c6734d46298d27106a34ba309cbef164630fc6628cd918fe338455e8cec8bbf074c2ef45f597de2c8c6628b3119a117ce09b873f017a241a2efcb0b1686) (q (ReplayFast.packedGroup 6 0xc8418f87090e161624350946905c2103c3334117805e0c84599811703163824355879d06ea0bfe2d692968317045c7f2802f065a088c1908b3303061624343938118aa062a08bc02f06422ccc0c18709022e382420686ab044a184c61d94550d1a0864220862b07961b8c17f821a881b00bc08b8b33081a0dd208bc7090d0e045ca34440d863e1c2c2898e090d5610341e586672931144e7a183cb28d11396118852880ef382460b871100ed135622f8cec878b1e3c3a7871107891246343825109361b2222ece0918ee33b43b18b5686eb38243558613044a0dd412b87110436190422e85d70d1a17cc7f1865c88bb0b9c22e887c84af124459f418b89aa062c10cc21917dd062e26a830b04ae0b9c2788ead1f5236940c5866489ab2efc5d9805516e2177457742db85e21352129c76104a60b6c28944db968e021c697449f848611ec0438e9889172f746158be110ee21444ff44898d1232b2243cbdd185630a42ce8c0a88f3117c6538d6118e634e46bb8267023a14047a644758bae1c5c2fe869b08be2f74614855d1815117e175869b0d9a21a4435885910a626944ff8c3888bb1d441fe86cd04ce1a6c653432386462f645d98bd116e22bbc04381d51b122b8220ec8c507390ff63e6885d052e488c40643f184a64374706402f805e0cc2114c74704523824272904b187e090c67443e187c232b463c8d55062e1c443c243e187c22fbc6748c7f0fd633b21f0c30b05e213c46d283c4858b199c18580552141095e24f8b22845308a47048bd717262f4c5e28b7b16e22e0c5df85fd0e320c5c8198711210e49ea114c605091108963e18b7082a717545ec407797ba2f845808bef08ba30a2017c22900ee1a348d7802e82a3054c4a193cf04a60972017c02f00ee08a435680db06d23824297848b0eb601dc01780db04521ab4704852f09161a341b4822502a202048b48feb005600a400c83e1090e028c294864f1f4e16540648153296a40c420e8c49072a3212112ccd117de30fc6748cd918fe3314676871104ce0c5c38d82430bfa14d4043885b0e0a386c23c84750f9e1d543f683fd05320a5c120834306fe0894174807482a300bc03b80db04521ab4704852f09160da409d82570e8e3f949858fa707e249340a880c902c22e3436881d7200e3f847eb8f011e7e366c8058357020e22247ea84db08be0cec16243f1805e0da403b80db04521ab4704852f04ae3f9435382291f4e00bc03b80db06d252cca0c8943279e0fc45c68bb487e31d5c11c8231251e168c462879d0a524e3c3de83f10c424dc212bcfdf04a21d6415581530192058436881d71fae3f3c6cd82571c011d6612e91f10eb223d4353ccbf019114a64628c2489171aa43028c450f5e1a9c24585288eb72c8c3a7cb0105ce1d3a368cc6d1aee544c65145ed9c122e4c2f68b708d5b036c1b48e0917a22e4c5778b7b17060e547ea871126ba2efa294c0ad27361ab433085288d4f4ef47ef82808c9f275c29480c901ce32fa297c68d1abd08a6017807701b608a4075c3691c124d743c780eb0e22212c4288485078a193a242ce09187e33a467789ff19d90f167048665057e075c2978a86845301dc30286870452121436886bb2a3908a6017807701b60da411486a726ba315407583c51646193ea8284f0878b0c2c3c882230e8e0f1424fccd117de3314677871105d644921e2c3c51aaa0bdc3278d7c878b0bc424f81d70eb60f141898e8b0fed1e461858790893f30a46368d77093e34d2075c0eb17251e46350849b28d2118412e46a78d0e181403b86670d421aec9ae8ea08947107c82c411b8bb61ce203bc077005e0da408d87951c12128c59c851509ca33846688c3f19d2336463f8ce7197233b4388879089cb0dd427282e70d4e1d3a28ac68d0cc24af428a474f96262c2c48c8b568d4f0b9c24887110d4e38046b58c6d08d635da353cc9b192a1d3c65146418c8232aa272cbcb17a22f142de84e48947046c01780770f2a128c2dc8fa689470da470486ab28fa128c19982310d4d1f0e5e58bd715de2f145bd8b83157a2eca251ce090c260dd41f988090f8e1f0c5a38b4f166e2d0c59784a316ad1f0e70487c28f8f326c6458c951956328c2518c848f870b9c32082671dde31b46248c5318ca128c63546418c8231da3cac68d06d21aa43e186050d4251a462287af22824e6c37693cf050247c48a780270efb04e40ab411b8226046a3b1c641195513965e58bbf15de2deca838b82823700bc03b8e0906d2139435586131d4e0dd42f9811a8cbb1b8c3a3865c8dc71a347ef927f04a2197210dcb47166e2d0c5898b5316162d5c601847b0e32086a32ec37505ce1244319865d062e190481993e30dc519766248c5318d631dc1fd8be88c8335cc2358d808c67329c61c8c9b191632ac121847b010e40fc47a8e988be71a3428f86610de240dc95e91f128ba49e21bac21916e1046e30985ed02360b9c278411b8c2617b417384910e22421c43e8731112e44f43e687ed1046046c375835d100a17f43208087225e32141ba82968bdb2f5c5df8b7b1706099c388867689cb1aa43d78c450c0a1a342729259286a18ac9de91472735160e1758cee80ef00bc1b483330446160c03b8b39031f31540c781559aea05548f48d7c831f10a407582f10432063c278cb3f16262c2c3888cd2831f) (ReplayFast.packedGroup 6 0x4c14075cb2318fe33b40758ce08243182c35b84530f46194432b86388037002400d8f990fc21abc93b81cf024200141d4865b0d61048600d80090fc23e640e783b701820e6c004801b1f321f840e783b70182531435785ad0242106c325865b0371006e004801b000a1fa44a8401ba6ba006a030cbd116f62e0c5e287971725006e030801b1c1200240a6830b1672184c2eb82f103ca4d34399878683cb149c0298cde829b2ce41124061801216b40308009299e180c0a687390e761ec4a6286570ca20bfc21d414d80122d2c2d694cf0036382434c86c3029a2ce44ad8569180a398c0fd86ab01850536704801b0afa2d2c0e4813706160dc40f2814d05b62fba0f2c0010bad053617586cd1b4a4fb209bc30b16e22f5c5c18aef00aa2f2c075c26702ce3e7200dc01b001103963f086af0cb60eac3774061800a1fa441e8a7680371adc34387af09be1e1c8b540098012079400d80611f1901ae03580eb06d25212030c3030d22001411a94f10cc227dca94862c803708a47048061043e079451280e50012448c400801b026e05345e041959cf21d2c4ff414d829a1a5411a8363265249fca0a907b0c9a020c12b802f032a17f4137820318c906565a98adf032a35ba137c317048617f43eb88770d361f6c157834284af353c6aa869b05b105366538c39162632546488cad152627fc0a688928453087c0f2800500c2002434a82351b9e0da41298363282a499412e82fb078e255210fc0e500c2087a0f2c00900c203940f2821f046e1a4411a8fdf179a0944155825d060a513c97993651fb5087e70481fc8437322c59b8d39198a11ac69741e580c2039400481e51c1207f434a8235046e082c62e8c6d161631e461f8c530e2217ea105ce0903f2082c3888cd1167e35546a6831305e22ae2105c84b10fe1fdc42892011f9a12120fccc910e2207e20fec02f17ae2f4c5bd8b83178a2efc2fe83170a6a1c4489741e581ca0184004912301b63824017811720f61c440fe845d02b217f40f28c651872080e5858c7918a6174c63541e583ca0c5c12185fd0fae217c34d87e70edd07960f28ca683fb38245eb8bd316f610845c141f9994e32ac0f2ccad036748144ff41ab84a21d1c3b2418b84860cec5438ce881d71a44002908d00d6148c0d5931680c3002403080ea80d701ac0024061846a181491e8061022a4d62075c00901d61a2c49582350c0a05e4a3486a10cce103c2008307111609dc1ce40eb81ca0024075818b031f1a2c0bc8244831703ac07280091f1a1aa42dc82350f5e12bca344179846a5474a3440fb925608d4a3486a101f6199a0b2c75506850566674927d0dd5045e12b8cd0803700140fe801b06d239a41d483ab03ca1e0c2e585f6822b1c242478273186903ae0049327125608d43029469097209cc13b80eb000a03ee2078401110103ae11a86a128d224ac9ac8321091e20ac33340e591ae0022039c073194502960eb87e28117075c15b407399ce35ac5e88b4f02ce1b42035c3a90756143c846402f805e319438c8c72805f1c6c38e8d60801300bc190831f01ca00143f48c3b1056002419682390f3a237c1d483ab00d6044c588817913a602bc04d820a80d73154039806b00123f94017832d01ca1fa446f934b01f60c843ce8005063e20ac61d870b09b20294075808b0bae045c6bd8d531a7606cc38881d115c103ae62a807300d600247f2802f01ca1fa419688df01f60eac1d483210f3a001418f882b18761c2c19286c513da1ce42ed80eb0e66187c2d0916908c903ae00287090e6a18942c8821f08b6505c2e18446814b1e2c264840b08ea03aa045c20300ce07e44384073805e03943f48009065a237c07d8e7b1c1201ac0178b3301ca00143f48c3b0bae1c2c190831f10564dfc0048fe5065a237c9a580fb044613644088bc080d70024017832d01ca1fa446f842507560ea4190879d000a1c2434386bb022a311439a848d0e6e01cc03585b880e71fa43c18398801300bc19080e5000a0c7c3f4882b18761c2c26c8709031618ac1438693011601cc62a800526aa04d400481490912170c052815924ca23d412e4159890e170c74991d127a211e2052cbd117662bbc28080a4822f11d41124073805e0c840728005063e1fa441587090e1601ca075c32314d9022e017832101ca001418f87e910561c243158693031630ec38584d9062a2ccc9bf880102720cd41b48e09001208942eb84ab100a1c5c0458c030d3617f40b2871110ea122c41185590435039601780e501d6088c19682390226045c704800105c23e9c2d48228822f3d0c0bc40eb8d260c8418f87090e16189c315841308061024452888b22da199c03e80b112524bd44b340e5805e1c2c26c8321022e03ac111832d1fca063c70483751f4e09bc2dc80e5027249444d140e5865a039461d927712ee23f44c894b3120503960ac80e484df1a3419087091abe289c3558fe30f3a0f2c10f826f271e1ce21bace0906ea0b861f08152831f03ac1118117005e0c8438485891e861a1c35d879d091a063c01780eb02a30cb403540eb822e00bc190831f0e12062c143840d01d61a347a2862b1b220cd42f6837102a201dc74991f1229e1df2075c33505c203ac1b8440d9c121c241ba868d0c560f2c47486aa86eb1c2c17085a728160f2c26442e19c12089423a845c8317))))) (q (q (q (ReplayFast.packedGroup 6 0x35ec6bb8d351ad611ec0ca410d97a62dec5c18bd7177e2f2c0878b710e3617f4388853710b502562a485cf289a1cf416f86c5068a13bc53e408f800a1a1c30287350b7215242e7870d0e7a0c7c190934b035220ac11c946880db4d440024027a566006c495927680374acc1d5889f05be00142e487831aae17dc3cc88b1050a15ea00bc01b002e00247048c79195a2d6467787691afa02940b081670c6235d200dc01700363824677401b802e002470482f718f232b45ac801b1afa3f54052871102c2059c6aa8fa51ae9006e00b80090036009c7048bd9113e23bc28d808f03920c2c89681b8804f180c35b84530f5e025432840179c12006c004806d1726005c740812719723344388876919ce140c9b7823701d5005e704806d164626cc00d8009198a005c6738501021a1d7466882ad0a12195c6b48711004e08c45f78e8f0c51043600b8e0900da26cc00d860300120504a568b9302a203ae1758bee802f38240368b93002e006c00488ef0a36023c0e4857d06162fbc17580ea80db382400b800900da0bc4086820b024e08dc1e2420b80124acc4778393224603ea086c06d05e2382400b801b0c060024086820b0a121a5411a947b1256014c0a086d326de21a443987110fca1ffc1f6420b85e20f140a8c30b0c063e4c18f82ad03c9043600d8009256623bc1c9808f01f744f4388878e80db382403680fb046e054207dc769001101b600b8e0915de249c00d860300122ecc036815117a2142411a947b174a05041808bbe80db006c00488ef011e17b200bc01b0c06382400486b708a6227c5a88c450f5e194404a80fb05ae0edc0558311021a054414093bd002e01b412e410d846a51ec25989f681f710dc35b855b0c1624fc2ba870d119a08e43b54095886e1adc6fe401b8012382400d82f71b0631e46568b5917b233bc121871b2a260c5c0b38d750a360afca6c401b803608dc704801b001203ec61f8b930d2a08d404a810d0a72082a07dce090036002407d82f10d2a08d404a8539021a082c62e8c5318da0896388892e821b08d4725866711b103ee704801b00122f4c5bd8b8315de0e5418b8695046a025429c8bd717a217f434d837903ae099415a82b101be0b8c432831114120b4c6ce409581f6006e004801b0a72382404a8c3118f232b45ec8cef057e36141738560812b002400d85391c12054404a8ce909aa2fba04ac009003614e47048151078a049c04a410788be31ca04ac01b1c12002429c815106160f144a686ab238a0bbc467401b8036382404a82f71b0631e46568bd919de0afca8a40959c12006c0048151044a1264a6b807304320bac04a8c7f19d230fc59189ad1362338418b871b04ae33443888537266a21ec9b7912f021a041c40f85030e86036212bc12700110896704801b02a20c2c04a8ce919ce2fbc61f8cc504860bac280936f02b312446cf4095803638240a882f100120254278832b00e6045c0eb87110cc9025604a800882a30c2c5e88b7b17062bbc02a8b93072a075c5048d95296a369a04ac5410c0a3d0c0a0870d02a251a200dc0090a36006c254800911de146c08b8711256607241c9889f21ba1a64185809504320bac0ac930518fe30fc5918ce10486059c7ca409596e24ec45c9401b8012006c27b80950e1e01de44f86991dd1006e2e48bb50bed0026004801b00ee3e643f086af1f1a073c0aa83b7288e01aa0aac691015a0bf416b89cf056612f437640778036002411280771c12055400d80090b1e08d40728dc907e6095c6b38d5519de0bdc15f88d12301095e12b823504e609dc178825f09e109de668875d19b214d41a6425f84be08dc29380531b722222139cbc513822efa12fcbd118da339c6a687111ba5095e5898ca3192232b463f8c8503ae198a030c06114d905569ae800900360554112c0e500090556004801b1c1201dc11281550b1e08d40728dc907e607fc11b852700a620246dc936f05e21d7203bc009003601dc8918225011f163c34a823501ca19646e485770a620ad4183808f2a51089646b801a83ff1adc31c849b1d8d039632b858e80ef448c305868b0d6e408c97893290e7613b4146401b801201dc00287e901ca01dc3f4800904ae01dc00481c9044a38240ff87e9000a006c30186571d0235a411485d701461c341f484950aa60cc419980fd06d2205c3268433079203245a38b4f1686171459b4257800a180c6b4824d84520d8c1ce42299ad2195c6ac41ff801201dc3f48005195209cc70481c90f1a179ca6781131ad208a412b836301461b0c39e824d0b9a097c06181ff07aa517443042738b8e065c0ff85e284af08a40028ca9299e1cdc45985f68453001432b8603299e1cec32588b306c61b82112c077000a002435b8120829b484c196825c824331143d78657042e518a03bc00900ee1f8493b88ba80ef006c0a68e09024217b403b83c519dd01de2f680770f1e0f141758711164630fc63f8cd919da1cc418b82670a6a1f3c3f6837f052e06343a9421f84ce41aa090c1210011080e305860f015209eca1b80270aa5053600d800901b60c2c0908e090afa072409b81b90f1e053438886990e760e4c1018a8717dd080e17593b101d506e66188cad16b236146778d7504ce059c1738f9c829b38243c78711026e05345f78bdd1ba62f820a6ce090f1e1c4409b830b05d6) (ReplayFast.packedGroup 6 0xc2c045806d00c20bc404187111b6231743c7849b1371020e178866510fe21f40e887d90ea2077436680830d321a6c2798265188a007201dce09012e0c2c01d809519de33a46738c3f172633145f782430a020bac22f936f02b233b204ac03b0012025c704803d0129025e34a9359046a39b438481ae812b022c036806100ea01cc388887f0a3a1f6434d801d803a32aa030cca718e6353c0308c2a811732b463c8bd905ee360c61891e7238253ca03ac6870c0a01cc388866510fe14740e891a124021a643d7867d08e209942798d43010614dc92e858c80e7324462e8c1706260e5453a406d96f62e0c5df8b7100c30e54027c711276100f65a080088077002400c80358b6201847394033882e07fa015c5b71bde0c8448d8096803b31dc7c58d80803300241b8801d0e064a4c0198e090d1a30447c088bb113206ac015802900320f64294848129ce0dc4718904b1fc6043414390b52426096412d907323e242fc81381b504220b0c8ec81310c42034c2688fb51eb642ac01a8074803b382400e803b001216dc1b88e8102261a4c83b8899080600f44cb80568077002400e8e0906e200ec7c08899007a146402b80e500a6133201ec79901fd00ee00485b10cb200ea00ec009006638241b88703003a1e3c2af8711007a16dc0898def1132212c4e588510446054c242866503b635f46bb8d7b13fe31b201ec03300120dc43818e09003a1e3c388855f0356043402780611f02212c3cc885112d200f424281250cca076c04a404f86e20074704805706e2007401dc37100123d7411c875e806700240199293013900ce01983710076182c35b84530ca2156c0af403b80660dc43028f430f321a1c00e88990076013c4074061a5661ecc450403386e2002403092931cb61a1435483e30066045430882690cf50186004890b06e2018430586b708a630dc2ad86510c7210bc2198033040501861b880271c12007402bc0610a320dc41858e41085500ee0bc814b113100766e786670039009e00480178d0e3042004c009002e009c02b832b0075015ea2194470c860da40558a9a8077005c22a80e10012009c01d8127002e072c11b8e09022e1c4403985ed08ba08640a0805700da23cc61f406d8e220c5c47382670cee4f5c99740578e2223cc63f403b802e002401381cb01c2382403981c92886124c03681170b721c447c685f10bda11740a0808b1c12086422e868d0cc250fc4d5803b04ce015c6398c530143378463540578436021c73b8e9502ce015a045c2190e22022c0a3831702aa239c0504155843216ec690873c828f314c1808c48828338243ad40a181161c440509483187d0286133821b014233840eb82e7078102860b3858a8117322c64d926d190901b670480170012009c0e5854109b201b405880b304aa52cc4c8897711fa0edc481406d80124d3c8e288cf0c360502013c0170012009c9f0806d01160012036c0090656009e0048017004e308403688ba804f005c0139447004e001400b8009011753c43214027804e005c00480e11c12045c0508ded040a01cc0a38e371c120dc40e4808a828f0dc463f8a931626075c0848ef6814303847048371002e00240e480272886124c050820500e616e40a38f8d011717c42f6808b0eb502860708009002e510c2498e0906e2009c44f92b30b92228486e8bb501560494050869102aa273c36f85f682ab312c29840a19c1207242f880a1021a117410c826720de3e7c75190750b0a136a092cc8b194e2e0c61c8c9b1956090c23d904681c3005c247949d0d520b5c6224027802e0024477806d129a009a036c013014e02c40598255288e52cc0348e0906e20edc4d9899112ee24b446e4027802e00242a088ef2886009c7cc87e10d5e1764469806d06e20edc6b680ad05a2038437690a51f7d03862a08733252a3e4c32880e10acd01b600287ad0cb6262c8e24027801201b4013409598da35dc69a8d6b1af630a4121847b04ce40e2013c017214a002447783710a82136400b8027007a049404a414798fe322c5898c9b1956075c3e04125803a265c30a8140812b38240398371039217c401d808b0eb62bba045c20501163e1c7ee8d9702ce0ddc7ea8ce08077382463f8be117062c4c1738632804f0f8c247949d0d5205547c64017802e001401d8e81004d015e1218d6e8077009c00b8009144a00ec1b488df075200141d5850700ae1a4c204818f131a08e44568607085a0f9c23e8b89011f019c2334057a9ae025201dc0170012289400d8253000a009c9488b110392063c02b8e090075015e0029291077238240928057011e1a6c2fe8147168e2bbc5858b3f0a6e0c5c38d82430e221f5a0a3c1470e22097c0d981f918d9097e5e88a6d2a322f2a0a3cc5d177e351412189ff02ce051c4284057994e2e0c61c8b131922326c54989ff00ae21420c7c017000a009c2048b110012289400d92910c0a063ca34814b0472222c20b42578e7a3a242bf83ab1ac604c20fccc6b2a322a2a047cd6f15be353c5a995191aed009e00b80050012009c1b182ad04a22894036808f012a14c42dc81c90cb2382408681f91b0636146ba8c3118f232b45ac824302ce25e20fcc10d03f231cc63b845f17b907e608681f902a2082c243845f05d6099c6a78b5307fa1c4443e420b9aa634ec61781b98e2206a6280922c82a3)) (q (ReplayFast.packedGroup 6 0x4c40a48091005601940398317012a00bc42580d71a7206a46c140d790a21f6c1218343055e27fc64c4095805e31b46bb8d4d1af6357429a826e81232dec5c18bbf17a62f145eb83170a6a394a045c009003216ac39a868718aa01b663785cf0cd9015e00d8e090077002400c85ab1f4e12b402b401b81b600660048019003648ec04e401b801248ec00d403385d6252a015c03317c1006e00d806d0031006e704802b0012006400d87e91682001403a803b0c0608a43868533011652346058c29184630bc23d928b221216ec60e843504ad022e00480190fd20014704801b168200ac03a803b0cae180c114808b0a2e15f40488d851a7a32b46ba826708f64202048c019000a382400d80090fd22d0401580750076180c32b808b04521a6404a82eb01ae024407a80ff105221a436794490a02314c8c781251a4d03fe42c884b0e221bd46a983570cdd03d66978d450a021c449f840919a6a35ac6a68d7b08f6024206bcc8b1946326c655850108f644240928c94812b2e0c5df810f17ae024638893528077043401d8bdd00e731e40838c768077043401d80659862121c617403b806603fc0328d851aaa360c01d8d3c80cb054410582eb08be34e41128d4e806732b4653845f195500ae1f18019000a00cc32b801b1c1200245a080f50056314c6368c5d17ba06e463c402b8122382400d800900321fa45a080f5062e00ac6058c17185225144a08c2318562a04121871b00ca079c09e406595023074295811d02ca20ba019c1c50d4210040328a2280570244704801b001200643f48b4101ea124430280d70e6603fc069802b15ca35f46c18d3d146628bc121814103ce01cc08a94f307261cf439d901700661a6435f80c3022e0e8c06f819e80e7079c17182e505d201cc3ed94f307261cec80b83a3123d01ce38d85370e22207441988771e9601cc2ff8601021604140b4809508ee161a09ec71b048614dc388831710fe1d4c802912f0fb2042c08283f90c0209041a18095027a3a920a0cd7d1ace0abc2de8f49262a4182015ce09003600245a0849101ea034c175802a824b105c199411783c607cc33f80c30d7e4112015c71101220c5c30280d70e6600aa08ac7db0fbe20743dc8bf50e0100ae43e887f0ea2480401586cc81a70c4c6aa8d4f01a60bac1218d9f1b4247449e840ff9aea34bc6a281b91ad50246704801b00122d0407a8187195a322c6538c391946324464d8be105d6090c280809108621b4c2b585bb10d221ac39e881d10661edc3ee83931e9601cc1309233067903d6492892116f62e0c5d98bbf17a229b45e58bd917a60c5c38885370e3621ec3a98ae1113a401489787dd0216041409e81d90b7e0fe4300834106861d2443c40d78d0e1cd2069c313245a3552048ccad1916328c64d8be1192a009e28082eb0b7a10c200dc00918221a5400c8009000a243c6f385b103ee382405085bb003630e46298c6b17ba31940138c7704ce11ec76d8837107621743f681a10ce60584453401b801216c47d380091c1200640fb85b1000a243c6f38091014216ec06b80d3262a009c9b3864d01ea180c32b8d6904521c341f4801a81eb0c5c83d802f01c203d407f81150bfa21dc960885108f627fc69e41159ac2269c56f40ff95c6269c6b240f5805e35bc1378d7281c335146aa8d4f1a3e54ac6a940d787a22a4a069cbbf14da2f2c4d38bc48143243c0fb87811952148428f850d0e2a24ec905873f0d7e0c3204ed1b303de0da49aa832107ae0f4ca928045054d02562dd85c10b7e22f406291f281231e2c048408b8e724a1439d8649039e2e9a00dc70d1682304400d876d0aa501d600294f11f4e1a343308c3b257a432497f837b09ca027c0f1816c80e71a1c30285370b1a1c0423886ba80db39b4002402b8d32525200cc02b0d1a00649ac8235063e04541a88de505620bf436e84b0803300240158fa70b6a115494983e31c1200646748ce118fe30fc6628cd117de33b401dc5fd0a6e11ec38d871110b50066015868d00124a4c1f18fe3003211547048fa70b6a043409d81870be201cc425887f0fb6480400e833906ba00ec036903304ce028463940738e22351468f8d5306ae11ec6d1406d98563e2c5ee403b90fe468443d881f00e900d66568c79062e1e12015c03b1c1200245a080351d02044c11b802b19de2e4c6738cd119722fbc3888503245900ae00480191c1200ec5a080351d0208dc2db802b0f1e1c4433281d1030a0772019c5d905760aa2015c009003200d42db8def046e00ec740860300561e6c2298033186d00d6004803b1682180c7048019006a01b46778ce1172633146738cd10e22022c0728695197201cc9368cec81173314280922d17dd01b67048009003200ec3018035168201b40728695046a01cc93f80830116361469e8d751afa35549368d148117149c02982f10da61d4443e87111b6e351468f847b1aa5020e5bd8b83177e1c441ef40738d6e114c978914b0ca101b67048009168201b45ec82f71aaa30c4388909080db38240048019006a2d0409d806d05e201ca03acc9b01ea32aa039c18700e601d438880fb0a3a21fc9b78665035a0b2c90080d709ae0d742808a1b142e1e7a01dc009007616dc6f78e09046e2ce40418cef19d230fc5c98bef19a2090c175845f0e2233b443e879b0f722fd2041cb39046e) (q (ReplayFast.packedGroup 6 0x1ad4423403d8d5252743d783b108fe046a01ac003046e00d201dcbcb178a16f45e84035806a0c2c004931100060c740898693046200f470490b702c2018401d80650c4a01d42a78073070a13e203acbbf15de2f2c5e285e117a101969888231063a006420240638a9e44f43888daf1a8a34fc2de8d4c80c341ec1f98409200a1c9460b8d5519a2353467f8a97288900ee66c8ce119a200ec673404380c22dc201ec0030c0a00f483e8667001246c4021837080c32f645778b93016e2f42021c605293e4c4418e870d008644543d49048808737fc18e838f071609f41d88507008600a403087af08fe45a40478802808708c41c0879d0086091a030c4430087023c017403d8006002401a830b262237e48d883710812188401e82c520c64284041854f0b0500f69888dff08061e74078840918c618841f986050462527c09d8df9063a2ddc38f90631e4e43bc8508885057a207401e83b10e1a44542998fc70aae2c9c0c681891da641b4806403d86e631848698f7d067606dc1d092d8806b2ce4001c0092626000c015c009262200246fc831d0c0608c43868019003b1adc61b812103fd006685b84272229000e004831d26b2006400493110e8e3f940328e091f4e1ccc0158fe3000616e401a8b23198a33a461f8bef0086021c1218e988007006400e80091bfe1bfc001402b801200649888fa71c1201947f28747003a1aa40308c450b72527401a8385164633146748c3f17de33646708ce7010e090c2de87ab1d3a081c8b040039c12019400493111fca1d1c1118019003a0c746ff803d23e24c3c030917d092605fc11885f322fe466c220915107120ebc443807505c600ac1fa86dd000500ae67c8c4917fa343c682849f1a25000e00180830056021c03140839856090c5ee4063853616043e58243103e353c9688d6080c3002401e93110e8e37fc34286a9188a2a44a5e852503f61ba40308621070a17cc3d7916b00c601d65978b0b01162d4a031c23d0f5631241218d0e807b4c4418e803d22fa018c1c4943d075e221c88a807e80c74c446ff821522f60a0c05686b50d1a17cc3b986ed2292018201ec03d26e900d6704806500124c441118019003a0c746ff86ff006a0b8c8f88083071e0e240b0817f072600a45118063227a01d43fb86f7168e2cdc5648b568117090c001407580c644f43fb86f70f9220cc03a829b010e136c69392211a69020e0048dff003a006437f803523e24c3c2ed9311042a05748cd4035801237fc00e80190dfe382403293111fca1d1c18e8035071e0e24a1e8161222a05fc1c9868d28fa01fc014843f13ae288c50f80831e2e039c1ac8b2f16862c2c2518b528107088c36d80630fee1f24419884b0dee01d41738db31b520a54335844c80eb30bc611911f1815018e8f383bf1602075c6144035801237fc00e80190dfe4c4410a8035050602b406086b50d1a51f4972403580124c4401a806280cb00249888fe50446006400e831d1bfe38245b88aef17962ecc5c98bc517a6021c0328bd10dfe2efc03a838f287a05fc2f9802922fe10fc5d283fb083e3b0203fc40526e101d65df8b7117662f141118dff04ca0a643e5881f25a217cc5d240658a7a075c2de819302c20e3c1c5826507260a645f183be80c313fc73f8156807b1aa434286ed1bd214442f48c45094a496201ac8e30b3500661858009063a4c4411187471fca00d41188019084e45f47048e7f02fe00a424a803d00c2153c032826500e70e241c98db1227901867048ce900c233ba01ec30b021e2dc45778bb300aa3ac200cc019007a1a1c12240198c0a002418e8018807b00d434386050c4a0074004831d1bfe4e040369347052200341c6867b02021af41c5839107621cdc01e406d801218140d8406580ca2c8c6628ce9187e2fbc0438e9a80cb01946188c791b060b9c121904280cb0bc47aa90431b62449c0c58bdc806b0024988831d0c2e08c43868035084e44548be4035801237fc18e949f262208c430b870d00ca46c43b886210c3e199c00e8035048900ee2de8cc0806b00d401d815680cb4e4476e838a80c333b461f819500873314676847b19c100f63c185f68077019c231832f0bee00bc2e58c4504fa030a01ac1e903f611a48a58110803b2eec004401b8c0a1aa419f87ae8033238c386400980322c4400e80190012006c04e85d0803b00f400480190b56006c04e801d1f1a078434a947f046a4d6473680970272379419a8dbf0e1607b4704804302ae00d401d816b0f42453476380c128d900ee1588217029900d60418b928057314c1218d38803b00ec0158e09007a006400489010b563e9c1b1830b050e007401a806d00a633bc61882f705ce03ea029c52700a6426c17880ea806b0c2c5eb8b711706015410f401d9c1207f470480651c121e3c388803510fe21f43ec884f0ea21214030801c80db08a46b48e8280c3047c0304057a96e48fa01dc009003600640f88171032e4bbc9068332805700f4004801900ae00ac1b1803a80af16ac0ba8fec807718143438009003216ac9ba801b1202078409c81ed005e468c3d7807f0f3a06442079468805f1afc35e80c28037002400c85ab0cb2006400d8e0901b600ec0028d690fd2180c126402b8d0e1adc978812122d6137a00dc08b00ae002400c85ab0e6a267c3f4801b00ea2d0434384cb00da) (ReplayFast.packedGroup 6 0x382409b815b0582006c7888dad1d663eb4398818d0f9e0f92035c0351016533c039800319b615142a385ad1fea01ac3ce80a7079901ae2d6806b00e63fd400180db039200d440580070142336c1858e931c1204dc6188a811602302c5f78bfd00360f3a01ac00306364d6401a407984421dc2020c041010d019e8508f2721063f1c8068ed30192032c147844f15e901360918002806b01340398003006a336c00487571c123fba01ac04d00ce16e47d3800700e602dc033804d0006336c18582051c1200d431f84290a9e10e47f4406780e6001c2a285471446002404a879c809b034c03c800300e61c1c498803701b60c6c06b8231012e0134001831b00e61c1c06d807901a6035c11c8fe528aa24e45058007126200dc04e86ab01861494033912922ee00fa033c00306364b1c037853e809b000c0398707126200dc18d80791416036c06980d727aa0d6c1c98fe528aa001c04e81c919b60134171939722ee141418483f7280600fc06485bb00cd013603c8003063601cc38380db01a6035c7d38931006e282c9ea835b0d1a020c02685e90e6e1bb2041c68d0cc249a2026c0030e7201e4505831b00e61c1c06d80d301ae4f5411c8fe50d1a51549138939000e24c401b81c919b64b1c03793470db640c41ed804d0106031417380851529035e346877f0c5648f48bf40d38b5a3e9c03c40c590c62fda04ec93101b61c1c66d831b05221a0434187330d7e53b41998737141d01e60018cdb00e61c1c498803701b614cc003831b00f200247f282310472025c05b82dd07260ecc1a48075012a1e0c06285bb1c12056c2fa809d01c103162ef85f680eb199c0378074816f0a4494640798e0e3fd42d686670ad201e4311938080f301e431340a1a04613b44d0409d8e220c3a017cf43005d025e383831b064e15bc12740959c121aaa048c3b502560d6a047c08b0bb60c2405a88c6811702ac8f6407380060c6c386922f0c120f74039800319b60c6c386807f26b2181c302922f0012185c30d86190472021c7b2901910de020c03a8a0b01164c3c18480df01da133c70484d28117081437883ef28e60d645944087a95201b603480af01ce01b2041cb9715d22e6452d94eb174901fe2b2861b1eb901ce001831b0e1a182491783dd0c0a000c06d81c91262336c18d93590c0e002430b861b0c3208e40398f65203221bc03a8a0b28aa25d447680c30a4a263c46d87d480eb0c2c72790632142382412d805480e752a403480af0a4201b649c846480d7530c27085f880cf2c6458f8b1b162a2c7458b87bf083e15c2003c00306364d64001831b000e260c1d690ed01f20d6c12480658c16354449f40278006336c9858f5c800f1e9c001831b000e1c1c0048215277a463405e89108013000c66d8f5c800f1c3410e850a8007002418e9359000e0024001831d0662009c6ff806b001d009e2d892b303ea4fe2003c0092626002418e8003000e15243868065071e05ec6ff949f1189001e004802729760c740328389075e50f41c780031bfe39fc88a9311293e049422b86170c3601b40bf80291cfe001ca378067094101b64e289d90af501ae302812480cb0194004806b22f64c42035c009063a000c31a827f1bfe01b4383949f118101965db8008804f002401384071775009e004831d23620dc48bc83a5070e3892003d1151cfe15ea001c009063a000c62883a5000e05bc5f3802711f63044150920a804f002418e8003000e0e945f3816f11f6002418e8003000e0e940b78c51000a37fc2d880a12416172c1668774800f0024001800716aa448c18e8c51254e52ec1d291b126220a741ea91730791001e004831d000645e462883a51bfe01940138233054a0a7439a83d5284601cc03586b31156285400385b90b263892003c0091bfe000c032802704660c7462882a5053a11441d283d5249a01cca11806b115603143598a1529761b948bc80050e42001c36382a305164e440b08217088a0ee41b98555296205fc8b08029088601d41448ed103760e7c7118f531e22424c42a856d01e501d6144808300fe01d45d94083a0b602146eb8e3f1c46378c726812902320e7a03ac07500ff04fc03f8e47093a391203fc8551e4625ac24e82f5213501d65d58bad047e2ea2039d4bb0e6a0c74628827104f20e948bc8dff00e601d42dc91730b3205ec2c9860d122d01d639a85eb1c4901cea1193811abe23ea032c00916aa000a030ca6b0a022972001c009063a37fc00180270eae08e411a879300120c746ff800302fa009a01fc6610a1e49e201acbb317b22bbc5c98bd100aa14b2013d311001100762a78cef0037153c075400380120c740018333046a0074949868d0036305200ec0032476002418e8003066608d46fc8035001e007416780091bfe000c18e833306c64bfc11a888d006a315401d803f198a33bc5f78cd919c2009c673403f80120c740018333046a37fc1b192ff111a00d462a803b04ca37e4111854f007e153c893871101a6317201fcc29183a308ca4685bd086230c201ec711062636aa01dcbb3177e2f645e8803b0e22227201ac00900060c741998235236200fc1b8402b915e199a001c00300124c4c01540038012000c01a94a123620dc4988831d1bfe4c4c118803d216e109c28a80191cfe01841c483af135e01fc8cf915102ad01868bd93090182)))) (q (q (ReplayFast.packedGroup 6 0x345200dc0070006000479a8c11123a006c6ff83ad0e460ca439d86b70db204ca00dc007000230442d8800306364bfc301869502261db402682310069001e00180011e6a0134016800724760002004c07b014e345a003c003009a001c50593d51e6a0c6c00d8021012200246c3812f2886185c30d80c3004e52a48bb9128804f2714287846e8013000c18d80011e6a0134003868d1682010c004803700363e9c2d582352372336c505808f0e7a4afc1a58939004d00dea3a8040804f0084346803f22fe4d1c437810280130004001804d0012001c0218f350036336c11a868d1f4e16ac7f18a0b27aa0c6c31086170cc227d4a549019004e0d6a00dc001000e3e9c2d5804d046a000c66d800900863cd400d80b100a1006e0018cdb009a08d4003868d001200047d385ab1fc608c418d92ff2372010c50593d51e6a232c29488c513923224a549019006e006c013c3b5011e1ce401386db05f238244308cf9033a007a021c5b11f4d00c67938e4f1f8e3df402580310ef100f68ec91ac800f000c026823519b6010c004800116820c6c19b91b9008a1ccc2d580570042001c6c39503025e185c0b0819b05ba0e4c1d9834922ca128402a80e70079015618591be807b0c2c704801d007a44f41be91e517dd001e0018009008a018c00085ab008629e400180011e6a010c02285ab0e66015c0328029001246e4026823519b60c6c97f83b3069201540338617000e01d2033c04d046a000c18d800125fe3cd438686250202199c0cf9265013e483405781ea80cb0004001804d046a336c5a0831b25fe002479a86210c364b1c3868d8713ea040416e83b300aa067c932809f241a277202bc0030012018c00091b9009a08d466d823106364bfc79a8051118a272446592db0702189416e8667076601541ff9265241a119a02acd290dcd014603d80a704120ffa022c0010006013411a823106364bfc02b803502021c3430c87348087013411882350002000c18d92ff0b62304430c876d006b005c6f7841c8013013400180011e6a0024016cdff21da260c0b989c88013013400080090005005e02b8059008a0d7a004c0171e6a0c6c97f823504621a1c3028f4319b600241ce89eb0e1a00a407e835b020202a41da91ad0b6e288a00ec01d00a9009e43786db2061009618d922e80131a1c004400180060c6c37d8000801b186c00640099e86120a000c003001237fc00090ed21ca0eb418d9311042a00941ad93dd05aa2f54032828304662304322802c804b43b473f85cf1f6d00260018cdb004a000418d922f0a9215340c18009114602c4053820100f6032470488fc804b009400493d50166084c000800323b60b243a085cf017a06044e49503111d0096001831b26b2000400180270cf201440c0800919b600d411c8043014e4e5c1008069004a019c46e899113de23f450895191439019e03d80c910c623da012cf43004a510c18d889f0b92528404185f7258e10f447686db10dd01462e780cd141a46e2013c0090006000401380cd27c227ca013c0030002002402180b51e86324c0018cdb040a009c004830b0002010c0408e090aa1010e18d89c9111e540c0978181076a0d6a01ac0010a82000c18d8f9319b601fa015c0790e19006e35c835a800f01b47b240018006001c872800306364d6400d8073000600aca5080011f321f8435783b5098e0d543298f6c8003000c66d80730e0e001c0158c35003652841028a0b06361454000901900124f54a548327244a16a402881c9006e218401a84c10c4212dc06482c7148100de01b81cd141900d6505886106b60ed44d79031155629045568ab5151a2564554402b80e6006c01a800900ce00ac01a80730036000c66d800904723a04a5482050636010c08080fd10c208ec03580c9013651cc057808b298e26eca548621136d01ae5288bf3148d010e00380730e0e006c01584a7000200d40018cdb001208e41188e812952081418d8553001a060c49182b90086026ca3980ab206200dc4308948808700ac01a80730e0e006c0018cdb00123a04a548205019211cc27b9527006e21845278a3914a24cec51b402b806a006c03987070056010c033c5a91b8a1d5a021c0730e0e006c0158239006a01ac003805100860214014810101fa019c04d80ad015e022c7824067805608e4349800319b60c2c18d80670c4a199c03182dd0766141c2678473015e13ac6bf406799b608143108066810b0144383802b047208c4001831b0aa600341c0884104d2199c031803705ba0ecc283874508e5018e05e83b512a9010e039806b00a200d4383801b005608e411886930006336c102830b000e0c6c622928d13d6120c34c810101fa0d6c1c9873724aa12d40648e090086018c591406b9672006a028c021004a154a01ac113003500ae349802b0c4d006e001831b26b200d40018cdb00361abc34688bb0ca6167a00dc01b0006336c10280730e0e00247f2823900a21d5c03e806a80a300d400d80850006336c18580091fca001c03982050e0e0c6c043865700a2154c0808066810f006c042800319b60c2c0048fe51c1200ec0ad85f50a9e0792042c073292e028c2a18547030615140018cdb0036081438381230f3a01ae05380b100d200dc06488611169006e01a880b00d600247f28223000e01cc01a80a10006336c18580db0392) (ReplayFast.packedGroup 6 0xdc432a800506e2000c72b8003016237fc00280b3076e008409a801300de008c12880a70402218433a401d9ffe400c2248dfa802b538c05e801480374994038803b26220ccc05580e30b56346a00ac0e90621000e001800506e21c9c32f81df028a002c00a8b412476006c11c94a90462185c196861f073a1c34608852720620074365800f175e0a441c9802f00a22184962801e803b08c4a5487270cbe0fc4002801d005621846949161007d00ae29380d500822a0c8de8aae803748ec00287270cbe002c18583f1028a51a498894090c561ccc00d8527005600ee9328a0500e100ae12e90310096296a00dc33306424c44002830b07e2051406d802b126a016406081a124ca22540e8903104ba0066633805a802b000c005800506e21c9c32f81df028a005411c94a90462185c196839d0e1a1dc400c820510c2006c3659115175e0e4c01784f728e600ea017d031152a29cc559804f154d006e00d90312a4e52e4045915680372aac520804502ce2a3200cc015047208c439386170e1a1dc430f8735073a52a4005865f07e2051400291211fca00f43658019222a0a4400d84ff0d3200bc1c9804309ee4524430803b8076032451c8a75147d010e185903101de01340e88a9514e60a7c559403d802a08e411887712952002c393865f07e20514002801d008652e42f490310079007605480b6802b002c393865f07e2051400294692622005400e804780e202b40558562803b08141858861003a09748188ae7146e296453284f71b36222200ec20510c2097452d401586160fc422c802b015a403c038801480174d6411a870928f5000e002837107e21c9c310865f0c3a077c0a2931100aa000c06d8c110392002c9ac91230e1600748079137229a04b200ec8d72826218400e8047289e0974020401da622001402b89f7056a050c1718265147628fc7778a3c80171c9c32f861d00aa000c60886212622036c0e483f1028a0014005801d201e00ac089857705021a3a015c0430ac50076a0990ad1b220192005c7270c424c4432f861d00aa000c60880db0c2a504c1f881450b5a0f2c20a8411083600aca7f85f9014615f400e81d100361a64002931106160974005405d965a34346238c8308d6340a005c0050616002c02dcba3170a01745b0400b81a2033c3e9800b04d60af4149803901ee2d7c1ca8b5c80071c9c31094130cbe0fc40a2800500b6235c11b8003045e018c06a8e4720be40bc12c804080c74c444308063277613d2001c20510c20354723905f205e000c804405b8e4e1884a09865f0c3a0fc40a280050616016c515923b1452097403180418082296a031c25d030e4c4400288610096130c06880cf0fa6002c10680c680b70014393865f0616188430a9413028a081400a8005040a0c2c988941307961054208899b0146072403140558e4e188498886152826197c30e83f1028a001402a80db182207248cc805b00ca27dc5ed936d1c510196002830b00c7218412e805680b714ec2f786d480af296c5308a671bb628da02ac7270c42504c32f80050a4e08dc36b923b0616081400ac25d10c2296c5298a5914c2299c535801514bd014e274803e80a333c45f88caf009e33da01ec03d1fca41a40268a8314b62abc5528aab14e6290424f8ab0809b007c6208b95164a33c467a857319e5012e5ce8b73170a2df43cb8b98808b2a0c5568a95151a02945204043817e173401f404194c2298c52e8a5f0a7a4be201fd31d0e7100f65188b33073900ee527823d156500563889305112e1a644168014806f4fb49b1401180223b7a00ac7390a6a0052008c8670021006e383801a806b1adc44f403186362b3a016c2351bc9009e8e48000804b4d84000401d8e6e13b433d401b852219ea00bcc9701b2323200ac5bb2395003613c82f2800f15340034009844e011ca5340079a0e1c32001c25915cd0006001831b0002001c00d80091bfe43b48728173001a524413a860d133a016c00e400d875a3dec00740098036000c0008f35001216dc0068cdb034500360048001001a026434b8003065216dc00d8f351eba4e1c0d2822d037a0824056809301d2040473792ab28c90036006802500060ca400b400d8006003400a8006801b00040018f35003600242db8329122a3d749498007030e0c6c19b8b41245e1a4c74094a9001a00a4080911d034a34a444a8203092e13143108030801b3a043498b410b6e3cd418d803d0f3a0034a9382b90989007607285b28013013411a801b000e000c0008f3519b600242d581a3002b0c6c9178757066500260018001002a3cd400d807d19b602c40044015802a0074012c003000e0c6c2a6922e803b000c66d8015002f3cd44e48f5c802b000c66d801b000e000479a801714161f847cc83b50116023c10487331e1e476400a809f034d005e0018cdb0036001c0008f351eba005c00a80250202009c4ef801c804f1ce439d808b076a027c68b401d8002000c0038015004a0c6c301876d23722d0400d86c1003a0d2431e86470e7a11b49a3401d800e1b04001831b19b6000479a8f5d0c0600543b680250202138c07e8b410036061c19b80910bb6007432b8030803b00a424a830b22fe149c87e83db1c12007200bc0010006336c79a8f5d002e1ccc185801b06362d04003879d001a3c2c96594a90a4e40c4704803b00a6)) (q (ReplayFast.packedGroup 6 0xa4015401f838e007a021c005170a00240008019172e014403192bb006a014c1b6804314b620fc91d8b9d0ce22e52029c33500a300040048005170a01444848239046a2d8402988ad00aa187c32f8655006a01646088b9d125e4c145ca8699048e319a02ac05b00a70154000836100860cb4484841880a300240008711172e00663b394df145500260028ae900122e1402f813b040a013c0288b9d03ae006436b8ff9172d014601a8b9d03ae2e5429385011b323f54425886900a10026000872b000a00040278035003224245c2806511de1c9c2e4802d113e2e5c32a805300561a64388930528d24ccc02b800916c10196025800080b71ca40004019800a2e141118ae9046a2d84027803500ca1e2402d80190fee1a643e48c4504ca441a032c005170a074c02fc02514b50066000877b0031016601a80bb1709005e00b8e090632328a00bc05912ba005c6408ca116fe019c5ef82eb00de32740328a8f00be098c3da87bb0f9221cc0359107023e43141329479193d01960378c9d1942019c5ef8b7f05d6005c034800d0e2201c40028c7b00da00dc0328c9e80e30dbc5bf8ca117be0bac185836d211501be32a8c8f0caa2dfc00b8c81151e017c037929b2826381a037cc8119422dfc547805f0caa019c5ef82eb2952389c1a78e3280cf01ac6508b7f002e32041788067151e017c13187bb0f7221cc3fd8637161e44e440a8c8680cf32845bf82f10772005c640836d046a407c6dd902509fa08dc643401780de088c0348c81000a3824a048b7f18f6328ca7092bb194230cc3bd82f1193a090c033862b14520fcc00b88210f72098402f8a8f06da0cd2033cc81194231ec034800d0e221a4c0338c8680df088c0028c7b00d200343888c8100de1a4c3468c8700ce3282037cb0f1c12328c0028c7b16fe01a40068c8100de0fcc038836d151e042402f93a51e6101c6704872b194501be9758c9d28d218b464f806d80d20034388865f16fe3284178869b10d901a602c895d00d201ae0028c7a80d3472459c8b7f18661dec64e824319420bc46408c870a4e13f4369886b10a627fc64f849120bd019e5bf82f119f501667048ca280a71ce4029802a80af1cac2e492b300ae00a602c920701fa00a4125857880b315fc69b863b0d45015e88b935f114100ce961914307d618aa016c5af04d9003600091c900ae00346a580010066303c32f802c801b315c66580010066303c34a8bb905e2016411a92eb1a8e0ef495687f9191a214c00689ff1a9101660198c0f072a4c4c64640558e4e000201cc361211500ce01c8d4d00664ecc62b40338066332c4f38328807300cc4f48cca8067015401c8c57006632341ca8d4d0e1e42445dc40558072315c0198c8d072a2e1c4ae8d4b27623bbc1de86f304ca099c3fc8d490fba1a1ca039245137d00ce000803312ba352a019c2ed0d8e00e41dc828b17720c2c02a8059006644f202ccc570caa49141f88d9e80ab1b1c1dc828b06160bb402c80671b620152033c2230d41016636383b905160c2c176800f16761ca41b68ac5040a18dc0e987f71b2a212a01cc039191a000402c8d4b06c201a2032c089224d00e601c89e113ca01646a582ed00ca353438789872802500c982936f0e261e241cb84d70d4a1dda032c0591a960bb41dc828b06c20c2c6d28a2080b350bc0004039800250bc03289e11a9600e402c8d4c80730bb4133870f289621fc3989127130e50049b7869d0d3e480442b87cf0df21bf43c48673052e0dfc01c874c80cb00040328d4b0cd20a2c7358b3b191a0ee4035806715890196334828b1cd62cec64683b900da2ee4173806f158a08140e980650c6d01be036836726f901b66a68987075a1f843898d4680d7352c1b3806985da0ee4145916f0616088c6d2805480cf08140e9878900cb1fdc42583611b2d01666a582ed04ce0dcc33483b905160c2c02c4063a812538202ecac503ae2912017c0010d16408ca0386b701723aa439d91c90b2e00bc403405986360d841a9906480af27a4000403d807a4ce202ac971276101461c9873d0e7616ec34c85e507761b3a015c5f723920094393872b000600ac2bc857f0a9a497a027c95d000100ae015824b0e5600a42a5857b029e06fc1a38130809b400c6fd844b201100d601a8000801b1a54302817704f251a40068fe7001100d601d872b1a1a2e8c1b08c4707e2090c01a8c83063a4d640028cb717462fec18582e7208100d61b98005174632dc0288b2d2392311c1ca804f1a12009455981d300aa2fec17383c30fee1fe43f287dd20663e2c6888d0d006a013202ac005196e2e8c11a86590d2a1694975805c809f001465b80512392311c1ca8ba3165a075c02a83bf17f61fe411a86950fba4bac0274055800a32dc5d182e7255a1dec6864051938e01346f38d0900aa19640288bfa80ab001465b89c7009a379c6848ba30e6601445fd823525764bac6238d0d255a3e2c17187db08460ac2028c005196e2d0467e871117461cc49bc8755156647241b68c470e5a013e7c58d0c809b0004022c04500970d8402140458e560002021c36d0005006ea54801a80831184a09403d964207547218ce480771dec000402f815a02ac1db402b8c764f0200fc3832731004e009801f14e1008e0e083a6803f0bc41738a7e80270bac1738aa0800700141b88727000a) (q (ReplayFast.packedGroup 5 0x457c34980331f9e3f5c7f4801d041a023425d8e90801b0004395836b040a013c014801115ce00248e480030056049c8048503001a3fe4575402b83864022013c04f093213f402c401f803e522c39e401980ba2a6200bca49150a27a454e801905e24ab43fa80170ff21edc6134019953a0bc436382430c5e0e4c1ca873b13c6005c34c831d18024c34362827914f60c2c0154005800200144ae8034800b0004002802714e600b400c93131519006654a801105e2006455892ad005e2aba013c037004e2a0a01bc6c705160c2c54a80370d321dec19b801105e22abc121873b07e20e4c6cf9090806f0cdc00882f100322ac43bd8aaf0922090c015cd9f006d006601c8a83008600440278035005629cc000936310d6214c4ff80188073010c008804f006a00ac53982eb00020114557865506ca0c2c01c4045805629cc008804f006a4d8c43987ff10d2216400089a524462a3413291c713f22a52015c0050055010e027803500021a6c00c402b8056013c01a8011152a0bc40008655155e1a6c366886b10a627fc016ca83046a4aea015c04f006a004454a82f10002163c557869b0e521b34435885313fe0d8454140198ef62aba008c4fb00220c640224011802223bc27d8a5f0e22004418c8043009e00a445c801909fa00b452e40198022013c03b8028802313ec008895d00510046008923b003213ea008c4fb002200663bd86c714ca01840158a6109f6299c18c81450086149c20f90e8802300ac53084fb0096299c00883190085004600c8a5f14ca0044534860500a1012e740804b0e59014628187c50b7616f439e820f14c500ae00c84fb0632014451b8a650086140c52f8711111200aa028c4fb0e4e1954395801914be299418c80430d8e12fc531923b14ba149c3978cdd0b76372c8bf822b0e79006627d8019146e13ec18c872b009613ec18c804314ca1c9c32f80290a06049c2938db92a1a00ae4f48a58805300a45e780511722015401a805715da075c0298a6b040a00ac02d8ff9177900ae0288b9100562de40298a6b00ae00a41028bcf15da075c02a8bc30006179c5f2405b8a824a240e180598a4e402202bc0551c122f6402b91b700961c0a02bc051172200ac5bc8e0917b2015c535836d23622e0402a803500522ef4388805900b607449f9405b8b6e06840ee8163033101660e184cc80af015401a8029179e2ef43888051172200ac5bc81db27e62e0495a8bb11f120fec421881d230203645e185d117910156704831917b1014e704936117b1014670489e917b100ae70491c917b100a60008319004b0094013802900061caa014d2b3113e1cac39385c90632) (ReplayFast.packedGroup 4 0x418c8001004a00049b08001063200048e4872b0006001c01d8009001e013c0038001007648ec293800b000a4724395800300120dac2e8801b28d240c41a28019007e1c24190831d003e0122005c00123921cac001800706d6013c004800b0046005410480ad01ba27dc0069469001f372c0188332801b0004395836b2392013c0078562801700048e4872b0006002400d800123921cac43083330642139a004c0010e561c9c19686171cae105a003c00123921cac001836b0e4e081401d800d00120cb4a5486170032001a004c0010e560dac027820500760034004801123920fc4005830b28d24c44023825c802300048e4872b0006372c00091c90e561c9c0208615000f218400384e6801b00048e4803b07e20024395836b009e005c009803d001a0042009c005009e0004393803b23920fc4004872b06d6081400980411b9618840268dbb1be5004e027800100121cac1b5820500160c2c0098fe880330d1426e4017800247243958003269e000439391c90e56000c6e5861500623e4a008c01715a9003600280010e560dac00c8711009e1e9401e400980760044000872b06d608148e480030e4e002419694a90c2e218420b802109cd0026000872b06d60814027802915ce0024013872723920fc400685271b76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34568 : (runProg 6 (evenMask 217) (s34568,get4 s34568 0) p34568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h52 h54 h61 h64 h74 h84 h90 h94 h108 h114 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34568 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7469,(R u1 Z4 1)⟩,⟨Z805,Z4624,Z805,Z805⟩,⟨(R u114 Z1741 114),Z5259,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u57 Z2522 57),Z6795,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R (R Z7674 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,Z4782,Z1070,Z1070⟩,⟨Z1902,Z5525,Z1902,Z1902⟩,⟨(R Z2770 u125 125),(R (R Z6928 u44 44) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4132 u84 84),(R (R (R Z7851 u44 44) u52 52) u108 108),(R u65 Z431 65)⟩,⟨Z1222,Z4935,Z1222,Z1222⟩,⟨Z2044,Z5678,Z2044,Z2044⟩,⟨(R u57 Z2946 57),(R (R (R Z7078 u44 44) u74 74) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z649,Z4382,Z649,Z649⟩,⟨Z1484,(R Z5112 u84 84),Z1484,Z1484⟩,⟨(R Z2241 u123 123),Z5864,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3422,Z7293,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,(R (R Z7518 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z859,Z4700,Z859,Z859⟩,⟨Z1779,Z5289,Z1779,Z1779⟩,⟨(R u114 Z2602 114),Z6834,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z297,Z3879,(R (R (R Z7728 u44 44) u52 52) u108 108),Z297⟩,⟨Z1106,Z4835,Z1106,Z1106⟩,⟨Z1937,Z5569,Z1937,Z1937⟩,⟨Z2848,Z6971,Z2848,Z2848⟩⟩,⟨⟨Z512,(R Z4181 u84 84),Z512,Z512⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4988,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2074,Z5717,Z2074,Z2074⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7158 u74 74),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4444,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R Z1579 u63 63),(R Z5134 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2346 u125 125),Z6429,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3470,Z7334,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R (R Z7584 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z922,Z4739,Z922,Z922⟩,⟨Z1816,Z5443,Z1816,Z1816⟩,⟨Z2651,(R Z6867 u52 52),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),Z3994,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z4857,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1968,Z5601,Z1968,Z1968⟩,⟨(R u127 Z2868 127),Z7009,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z551,Z4245,Z551,Z551⟩,⟨(R Z1364 u28 28),Z5026,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2112 121),Z5761,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7200 u52 52),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z739 71),Z4498,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5157 u84 84),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2405,Z6717,Z2405,Z2405⟩,⟨Z3521,(R (R Z7379 u44 44) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z162,Z3823,(R (R Z7627 u44 44) u108 108),Z162⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4759 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1860,Z5477,Z1860,Z1860⟩,⟨(R u114 Z2704 114),(R Z6895 u74 74),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4052 u84 84),(R (R (R Z7813 u44 44) u52 52) u108 108),(R u71 Z364 71)⟩,⟨Z1177,Z4898,Z1177,Z1177⟩,⟨(R u7 Z1996 7),Z5630,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2916,(R (R (R Z7049 u44 44) u74 74) u108 108),Z2916,Z2916⟩⟩,⟨⟨Z599,Z4344,Z599,Z599⟩,⟨(R u90 Z1424 90),(R Z5061 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5809,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3357,Z7265,Z3357,Z3357⟩⟩,⟨⟨Z785,Z4561,Z785,Z785⟩,⟨(R u65 Z1692 65),Z5233,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6754 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3579,(R (R Z7430 u44 44) u108 108),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R (R Z7479 u44 44) u108 108),(R u1 Z12 1)⟩,⟨Z809,Z4638,Z809,Z809⟩,⟨(R u114 Z1750 114),Z5264,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6806,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z268,Z3861,(R (R (R Z7693 u28 28) u44 44) u108 108),Z268⟩,⟨Z1075,Z4810,Z1075,Z1075⟩,⟨Z1909,Z5539,Z1909,Z1909⟩,⟨(R u126 Z2806 126),Z6937,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z453,(R Z4144 u84 84),Z453,Z453⟩,⟨(R Z1229 u84 84),Z4963,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2058,Z5690,Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R (R Z7105 u52 52) u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z653,Z4408,Z653,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5117 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6033,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3428,Z7298,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R (R Z7529 u28 28) u52 52),(R u65 Z32 65)⟩,⟨(R (R Z888 u26 26) u50 50),Z4712,(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨Z1790,Z5296,Z1790,Z1790⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6839 u28 28),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3903 u84 84),(R Z7743 u28 28),(R u71 Z319 71)⟩,⟨Z1115,Z4840,Z1115,Z1115⟩,⟨Z1951,Z5581,Z1951,Z1951⟩,⟨(R u127 Z2853 127),(R (R Z6978 u44 44) u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z519,Z4196,Z519,Z519⟩,⟨(R u121 Z1279 121),Z4995,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,Z5725,Z2078,Z2078⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z7169 u44 44) u74 74) u108 108),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4456,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1588 127),(R Z5139 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2382 126),Z6509,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3491,(R Z7343 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7592 u28 28),(R u65 Z71 65)⟩,⟨Z938,Z4744,Z938,Z938⟩,⟨Z1822,Z5452,Z1822,Z1822⟩,⟨(R Z2660 u123 123),Z6875,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z336 7),Z4006,Z7777,(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z4865,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1973,Z5609,Z1973,Z1973⟩,⟨Z2888,(R (R Z7018 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4314,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1372,Z5037,Z1372,Z1372⟩,⟨(R u121 Z2121 121),Z5770,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3321,(R (R Z7223 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z746 71),Z4506,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,(R Z5169 u84 84),Z1638,Z1638⟩,⟨(R u127 Z2433 127),Z6725,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3528,Z7398,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3827,Z7636,(R Z188 u84 84)⟩,⟨Z1038,(R Z4764 u84 84),Z1038,Z1038⟩,⟨Z1867,Z5485,Z1867,Z1867⟩,⟨Z2719,Z6902,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z368 71),Z4072,(R (R Z7823 u44 44) u108 108),(R u71 Z368 71)⟩,⟨Z1194,(R Z4909 u84 84),Z1194,Z1194⟩,⟨(R u71 Z2013 71),Z5645,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2925 u128 128),(R Z7059 u74 74),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z615,Z4354,Z615,Z615⟩,⟨(R u90 Z1432 90),(R Z5065 u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),Z5820,(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨Z3376,Z7273,Z3376,Z3376⟩⟩,⟨⟨Z791,Z4570,Z791,Z791⟩,⟨(R u65 Z1700 65),Z5239,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,Z6764,Z2482,Z2482⟩,⟨Z3594,(R (R Z7440 u44 44) u108 108),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,Z7489,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4644,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u114 Z1755 114),Z5272,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u121 Z2550 121),Z6811,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z287,Z3866,Z7713,Z287⟩,⟨Z1082,Z4823,Z1082,Z1082⟩,⟨Z1920,Z5549,Z1920,Z1920⟩,⟨(R u126 Z2813 126),(R (R Z6942 u44 44) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z462,(R Z4154 u84 84),Z462,Z462⟩,⟨(R Z1233 u84 84),Z4976,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2064,Z5702,Z2064,Z2064⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z7124 u44 44) u74 74) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4416,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R Z5124 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2323,Z6245,Z2323,Z2323⟩,⟨Z3441,(R Z7305 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R (R (R Z7562 u44 44) u52 52) u108 108),(R u1 Z37 1)⟩,⟨(R u114 (R u90 Z899 90) 114),Z4722,(R u114 (R u90 Z899 90) 114),(R u114 (R u90 Z899 90) 114)⟩,⟨Z1796,Z5310,Z1796,Z1796⟩,⟨Z2632,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z324 71),Z3955,(R (R Z7752 u28 28) u52 52),(R u71 Z324 71)⟩,⟨(R Z1124 u94 94),Z4845,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1956,Z5590,Z1956,Z1956⟩,⟨Z2857,Z6986,Z2857,Z2857⟩⟩,⟨⟨Z540,Z4206,Z540,Z540⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5002,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2082,Z5734,Z2082,Z2082⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7177,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4463,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1595 127),(R Z5145 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2390 126),(R Z6525 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,(R Z7353 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,Z7607,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),Z4749,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5461,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2665 u123 123),(R (R Z6880 u44 44) u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z340 7),Z4022,(R (R Z7787 u44 44) u108 108),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z4880,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),Z5615,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z7031 u44 44) u108 108),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z580,Z4322,Z580,Z580⟩,⟨Z1379,Z5048,Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z5783,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,Z7241,Z3335,Z3335⟩⟩,⟨⟨Z758,Z4524,Z758,Z758⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5176 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2440,(R Z6732 u74 74),Z2440,Z2440⟩,⟨Z3545,Z7412,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3831,(R Z7647 u28 28),(R Z192 u84 84)⟩,⟨Z1051,Z4771,Z1051,Z1051⟩,⟨Z1871,Z5500,Z1871,Z1871⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6913 u44 44) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4082,(R (R Z7829 u44 44) u108 108),Z387⟩,⟨Z1200,Z4922,Z1200,Z1200⟩,⟨(R u71 Z2021 71),Z5653,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2930 u128 128),(R Z7068 u74 74),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z629,Z4359,Z629,Z629⟩,⟨(R Z1445 u84 84),(R Z5071 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2210 u44 44),Z5832,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3385,Z7278,Z3385,Z3385⟩⟩,⟨⟨Z797,Z4590,Z797,Z797⟩,⟨Z1706,Z5247,Z1706,Z1706⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z6775 u44 44) u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3611,(R Z7446 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,Z7501,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4666,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5281,Z1765,Z1765⟩,⟨(R u114 Z2593 114),Z6818,(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨Z293,Z3875,(R (R Z7719 u44 44) u108 108),Z293⟩,⟨(R (R Z1101 u30 30) u54 54),Z4828,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1924,Z5563,Z1924,Z1924⟩,⟨Z2825,Z6965,Z2825,Z2825⟩⟩,⟨⟨Z499,(R Z4162 u84 84),Z499,Z499⟩,⟨(R Z1256 u26 26),Z4982,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2070,Z5710,Z2070,Z2070⟩,⟨(R u57 Z3032 57),(R Z7146 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z680,Z4430,Z680,Z680⟩,⟨Z1559,(R Z5129 u84 84),Z1559,Z1559⟩,⟨Z2334,Z6329,Z2334,Z2334⟩,⟨Z3451,Z7327,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,Z7572,(R u1 Z41 1)⟩,⟨(R u114 (R u90 Z910 90) 114),Z4734,(R u114 (R u90 Z910 90) 114),(R u114 (R u90 Z910 90) 114)⟩,⟨Z1808,Z5429,Z1808,Z1808⟩,⟨Z2640,Z6858,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z328 71),(R Z3980 u84 84),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u71 Z328 71)⟩,⟨Z1129,Z4851,Z1129,Z1129⟩,⟨Z1962,Z5596,Z1962,Z1962⟩,⟨Z2863,(R Z6995 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z545,Z4222,Z545,Z545⟩,⟨Z1355,Z5012,Z1355,Z1355⟩,⟨(R u57 Z2091 57),Z5745,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7183,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4478,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,(R Z5150 u84 84),Z1606,Z1606⟩,⟨Z2396,(R (R Z6673 u44 44) u108 108),Z2396,Z2396⟩,⟨Z3512,(R (R Z7366 u44 44) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,(R Z7616 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R Z4755 u84 84),Z973,Z973⟩,⟨Z1848,Z5469,Z1848,Z1848⟩,⟨Z2697,(R Z6889 u74 74),Z2697,Z2697⟩⟩,⟨⟨(R u7 Z344 7),Z4038,(R (R Z7804 u44 44) u108 108),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z4886,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),Z5623,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2908,(R Z7040 u74 74),Z2908,Z2908⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4334,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R Z1392 u123 123),Z5054,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5793,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3351,(R Z7252 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z776,Z4546,Z776,Z776⟩,⟨Z1659,(R Z5190 u84 84),Z1659,Z1659⟩,⟨(R u127 Z2446 127),(R (R Z6746 u52 52) u74 74),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3572,(R Z7421 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,Z7654,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,Z4776,Z1058,Z1058⟩,⟨Z1877,Z5506,Z1877,Z1877⟩,⟨Z2761,(R Z6922 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z424 65),Z4112,(R (R Z7843 u44 44) u108 108),(R u65 Z424 65)⟩,⟨Z1207,Z4926,Z1207,Z1207⟩,⟨Z2035,Z5661,Z2035,Z2035⟩,⟨(R u57 Z2939 57),(R Z7073 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z637,Z4372,Z637,Z637⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5099 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5847,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3412,(R Z7285 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z801,Z4612,Z801,Z801⟩,⟨Z1717,Z5254,Z1717,Z1717⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6783 u28 28),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3616,Z7454,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R (R Z7470 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z806,Z4632,Z806,Z806⟩,⟨(R u114 Z1744 114),Z5260,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6796 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨Z247,Z3858,(R (R (R Z7683 u44 44) u52 52) u108 108),Z247⟩,⟨Z1072,Z4801,Z1072,Z1072⟩,⟨Z1903,Z5529,Z1903,Z1903⟩,⟨(R Z2771 u125 125),Z6932,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4136 u84 84),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1223,Z4953,Z1223,Z1223⟩,⟨Z2047,Z5684,Z2047,Z2047⟩,⟨(R u57 Z2947 57),(R (R Z7080 u52 52) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z650,Z4386,Z650,Z650⟩,⟨Z1485,(R Z5113 u84 84),Z1485,Z1485⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,⟨Z3424,Z7294,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R Z7520 u52 52),(R u65 Z29 65)⟩,⟨Z864,Z4702,Z864,Z864⟩,⟨Z1782,Z5290,Z1782,Z1782⟩,⟨(R u114 Z2605 114),(R (R Z6835 u44 44) u108 108),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z298,Z3881,(R (R (R Z7737 u28 28) u44 44) u108 108),Z298⟩,⟨Z1108,Z4836,Z1108,Z1108⟩,⟨(R (R Z1945 u46 46) u54 54),Z5570,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2850 u63 63),(R Z6972 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z514,(R Z4182 u84 84),Z514,Z514⟩,⟨(R u121 Z1274 121),Z4989,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2075,Z5718,Z2075,Z2075⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z7159 u44 44) u74 74) u108 108),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4450,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1580,(R Z5135 u84 84),Z1580,Z1580⟩,⟨(R Z2347 u125 125),Z6469,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3471,Z7337,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R Z7586 u52 52),(R u65 Z65 65)⟩,⟨Z926,Z4740,Z926,Z926⟩,⟨Z1817,Z5445,Z1817,Z1817⟩,⟨Z2652,Z6869,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z333 71),Z3996,(R (R Z7768 u28 28) u52 52),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),Z4860,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1969,Z5604,Z1969,Z1969⟩,⟨(R u127 Z2869 127),(R (R Z7012 u44 44) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z557,Z4246,Z557,Z557⟩,⟨(R Z1365 u28 28),Z5027,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2115 121),Z5765,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,Z7203,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z740 71),Z4500,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5162 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2423,Z6719,Z2423,Z2423⟩,⟨Z3524,Z7383,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z163,Z3824,(R (R (R Z7628 u44 44) u52 52) u108 108),Z163⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4760 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1863,Z5478,Z1863,Z1863⟩,⟨(R u114 Z2706 114),(R Z6896 u74 74),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u71 Z365 71),Z4062,(R (R Z7814 u44 44) u108 108),(R u71 Z365 71)⟩,⟨Z1182,Z4899,Z1182,Z1182⟩,⟨(R u71 Z2007 71),Z5634,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2917,(R Z7054 u74 74),Z2917,Z2917⟩⟩,⟨⟨Z602,Z4350,Z602,Z602⟩,⟨Z1426,(R Z5062 u84 84),Z1426,Z1426⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),Z5811,(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,⟨Z3372,Z7266,Z3372,Z3372⟩⟩,⟨⟨Z787,Z4562,Z787,Z787⟩,⟨(R u65 Z1694 65),Z5235,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6760 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3589,(R Z7434 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R (R Z7483 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z810,Z4639,Z810,Z810⟩,⟨(R u114 Z1752 114),Z5266,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u121 Z2544 121),Z6807,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z269,Z3862,(R (R Z7695 u28 28) u52 52),Z269⟩,⟨Z1076,Z4811,Z1076,Z1076⟩,⟨Z1911,Z5540,Z1911,Z1911⟩,⟨(R u126 Z2807 126),Z6938,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z455,(R Z4146 u84 84),Z455,Z455⟩,⟨(R Z1230 u84 84),Z4964,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2059,Z5691,Z2059,Z2059⟩,⟨(R u121 Z2963 121),(R Z7107 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z654,Z4410,Z654,Z654⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5119 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6209,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3430,Z7299,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,Z7547,(R u65 Z33 65)⟩,⟨(R (R Z889 u26 26) u50 50),Z4714,(R (R Z889 u26 26) u50 50),(R (R Z889 u26 26) u50 50)⟩,⟨Z1791,Z5305,Z1791,Z1791⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z6840 u28 28),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3915,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u71 Z320 71)⟩,⟨Z1118,Z4841,Z1118,Z1118⟩,⟨Z1952,Z5582,Z1952,Z1952⟩,⟨Z2854,(R Z6980 u52 52),Z2854,Z2854⟩⟩,⟨⟨Z531,Z4200,Z531,Z531⟩,⟨(R u121 Z1280 121),Z4998,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,Z5728,Z2079,Z2079⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z7173,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4458,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1589 127),(R Z5140 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2384 126),Z6513,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3495,Z7346,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3763,(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z87 u74 74)⟩,⟨Z940,Z4746,Z940,Z940⟩,⟨Z1825,Z5456,Z1825,Z1825⟩,⟨(R Z2661 u123 123),(R Z6876 u52 52),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z337 7),Z4010,(R (R Z7778 u44 44) u108 108),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z4866,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1974,Z5610,Z1974,Z1974⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7020 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4316,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1373,Z5038,Z1373,Z1373⟩,⟨(R u121 Z2123 121),Z5771,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,Z7232,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z748 71),Z4508,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R Z5170 u84 84),Z1640,Z1640⟩,⟨(R u127 Z2435 127),Z6726,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3530,Z7400,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z189,Z3828,(R (R Z7639 u44 44) u108 108),Z189⟩,⟨Z1041,(R Z4765 u84 84),Z1041,Z1041⟩,⟨(R Z1868 u108 108),Z5486,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2735,Z6909,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z369 71),Z4074,(R Z7825 u52 52),(R u71 Z369 71)⟩,⟨Z1195,(R Z4914 u84 84),Z1195,Z1195⟩,⟨(R u71 Z2016 71),Z5647,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2926 u128 128),(R Z7060 u74 74),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z620,Z4355,Z620,Z620⟩,⟨(R u90 Z1433 90),(R Z5066 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2189,Z5821,Z2189,Z2189⟩,⟨Z3378,(R (R Z7274 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z794,Z4578,Z794,Z794⟩,⟨(R u65 Z1701 65),Z5240,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2484,Z6767,Z2484,Z2484⟩,⟨Z3595,(R Z7442 u52 52),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R Z7491 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4654,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 Z1757 114),Z5273,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u121 Z2551 121),Z6813,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z288,Z3868,(R (R Z7714 u44 44) u108 108),Z288⟩,⟨Z1088,Z4824,Z1088,Z1088⟩,⟨Z1921,Z5556,Z1921,Z1921⟩,⟨(R u126 (R u114 Z2815 114) 126),(R (R Z6955 u44 44) u108 108),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4156 u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1234 u84 84),Z4977,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2067,Z5703,Z2067,Z2067⟩,⟨(R u57 Z3020 57),(R (R Z7126 u52 52) u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4422,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,(R Z5125 u84 84),Z1553,Z1553⟩,⟨Z2325,Z6265,Z2325,Z2325⟩,⟨Z3445,Z7320,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,Z7567,(R u1 Z38 1)⟩,⟨(R u90 Z907 90),Z4723,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1797,Z5424,Z1797,Z1797⟩,⟨Z2633,(R (R Z6846 u28 28) u52 52),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z325 71),Z3974,(R Z7754 u28 28),(R u71 Z325 71)⟩,⟨(R Z1126 u94 94),Z4846,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1957,Z5591,Z1957,Z1957⟩,⟨(R u127 Z2859 127),(R (R Z6988 u44 44) u108 108),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z541,Z4208,Z541,Z541⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5003,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2083,Z5735,Z2083,Z2083⟩,⟨(R u126 Z3207 126),(R Z7178 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4464,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1597 127),(R Z5146 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2391 126),Z6529,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3506,(R Z7357 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R (R Z7608 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),(R Z4751 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5462,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u114 Z2693 114),(R Z6884 u74 74),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u7 Z341 7),Z4024,(R (R (R Z7792 u44 44) u52 52) u108 108),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),Z4881,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z5617,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z7032 u44 44) u52 52) u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z589,Z4326,Z589,Z589⟩,⟨(R Z1389 u123 123),Z5049,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2131,Z5784,Z2131,Z2131⟩,⟨Z3337,(R (R Z7244 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z770,Z4526,Z770,Z770⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5185 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u127 Z2441 127),(R Z6733 u74 74),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3547,(R Z7413 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3832,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,Z4772,Z1053,Z1053⟩,⟨Z1873,Z5501,Z1873,Z1873⟩,⟨(R (R Z2744 u54 54) u61 61),Z6918,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4086,(R (R Z7837 u44 44) u108 108),(R u1 Z389 1)⟩,⟨Z1201,Z4923,Z1201,Z1201⟩,⟨(R u71 Z2022 71),Z5654,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2933 57),(R Z7069 u74 74),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z631,Z4360,Z631,Z631⟩,⟨Z1447,(R Z5090 u84 84),Z1447,Z1447⟩,⟨(R Z2212 u44 44),Z5833,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3386,(R (R Z7279 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z798,Z4594,Z798,Z798⟩,⟨Z1712,Z5248,Z1712,Z1712⟩,⟨(R (R Z2503 u108 108) u128 128),Z6779,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3613,(R Z7447 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,Z7503,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z4667,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,Z5282,Z1767,Z1767⟩,⟨(R u114 Z2596 114),Z6820,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨Z294,Z3876,(R (R Z7723 u44 44) u108 108),Z294⟩,⟨(R (R Z1102 u30 30) u54 54),Z4830,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1925,Z5564,Z1925,Z1925⟩,⟨Z2826,(R (R Z6967 u44 44) u108 108),Z2826,Z2826⟩⟩,⟨⟨Z500,(R Z4170 u84 84),Z500,Z500⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4983,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2071,Z5713,Z2071,Z2071⟩,⟨(R u57 Z3033 57),(R Z7147 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z682,Z4434,Z682,Z682⟩,⟨Z1564,(R Z5130 u84 84),Z1564,Z1564⟩,⟨(R Z2342 u125 125),(R (R Z6333 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3454,(R (R Z7328 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R Z7576 u52 52),(R u1 Z42 1)⟩,⟨Z917,Z4736,Z917,Z917⟩,⟨Z1813,Z5439,Z1813,Z1813⟩,⟨Z2645,(R (R Z6859 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z329 71),Z3982,(R (R Z7761 u28 28) u52 52),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z4852,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1963,Z5598,Z1963,Z1963⟩,⟨Z2864,(R Z6996 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z546,Z4238,Z546,Z546⟩,⟨Z1358,Z5014,Z1358,Z1358⟩,⟨(R u57 Z2093 57),Z5748,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7192 u28 28),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4482,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,(R Z5153 u84 84),Z1614,Z1614⟩,⟨Z2401,(R Z6713 u74 74),Z2401,Z2401⟩,⟨Z3515,Z7370,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,(R (R Z7619 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z4756 u84 84),Z976,Z976⟩,⟨Z1854,Z5470,Z1854,Z1854⟩,⟨Z2698,(R Z6892 u74 74),Z2698,Z2698⟩⟩,⟨⟨(R u71 Z361 71),Z4042,(R (R Z7808 u44 44) u108 108),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z4887,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z5625,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2910,(R Z7041 u74 74),Z2910,Z2910⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4338,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R Z1393 u123 123),(R Z5058 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2161 u46 46),Z5794,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3352,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z777,Z4548,Z777,Z777⟩,⟨(R u1 Z1663 1),Z5218,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2449,Z6748,Z2449,Z2449⟩,⟨Z3574,Z7423,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3839,Z7668,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1062,Z4777,Z1062,Z1062⟩,⟨Z1879,Z5514,Z1879,Z1879⟩,⟨(R Z2766 u125 125),Z6923,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4114,(R (R (R Z7844 u44 44) u52 52) u108 108),(R u65 Z427 65)⟩,⟨Z1210,Z4927,Z1210,Z1210⟩,⟨Z2041,Z5664,Z2041,Z2041⟩,⟨(R u57 Z2940 57),(R Z7074 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z644,Z4374,Z644,Z644⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5100 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2238 u108 108) u123 123),Z5848,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3413,(R (R Z7287 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z802,Z4614,Z802,Z802⟩,⟨Z1723,Z5255,Z1723,Z1723⟩,⟨Z2507,(R (R Z6789 u44 44) u108 108),Z2507,Z2507⟩,⟨Z3617,(R (R Z7457 u44 44) u108 108),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R Z7472 u52 52),(R u1 Z6 1)⟩,⟨Z807,Z4634,Z807,Z807⟩,⟨(R u114 Z1746 114),Z5261,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R (R Z6802 u44 44) u108 108),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨Z263,Z3859,(R Z7690 u28 28),Z263⟩,⟨Z1073,Z4806,Z1073,Z1073⟩,⟨Z1905,Z5530,Z1905,Z1905⟩,⟨(R u126 Z2800 126),Z6933,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z444,(R Z4138 u84 84),Z444,Z444⟩,⟨Z1224,Z4959,Z1224,Z1224⟩,⟨Z2048,Z5685,Z2048,Z2048⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7095 u74 74),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z651,Z4392,Z651,Z651⟩,⟨Z1487,(R Z5115 u84 84),Z1487,Z1487⟩,⟨Z2310,Z5869,Z2310,Z2310⟩,⟨Z3425,Z7295,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,(R Z7526 u28 28),(R u65 Z30 65)⟩,⟨Z865,Z4704,Z865,Z865⟩,⟨Z1787,Z5294,Z1787,Z1787⟩,⟨(R (R u114 Z2607 114) u122 122),Z6836,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z3895,(R Z7741 u28 28),(R u7 Z317 7)⟩,⟨Z1109,Z4838,Z1109,Z1109⟩,⟨(R (R Z1948 u46 46) u54 54),Z5578,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2851 u63 63),Z6973,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z515,(R Z4183 u84 84),Z515,Z515⟩,⟨(R u121 Z1276 121),Z4991,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2076,Z5722,Z2076,Z2076⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R Z7163 u44 44) u74 74) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4452,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u127 Z1583 127),(R Z5136 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2377 126),(R Z6493 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R (R Z7339 u44 44) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,Z7587,(R u65 Z67 65)⟩,⟨Z928,Z4741,Z928,Z928⟩,⟨Z1818,Z5450,Z1818,Z1818⟩,⟨Z2655,(R (R Z6870 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z334,Z3998,Z7769,Z334⟩,⟨(R u7 Z1143 7),Z4861,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1971,Z5606,Z1971,Z1971⟩,⟨Z2874,Z7016,Z2874,Z2874⟩⟩,⟨⟨(R Z568 u44 44),Z4247,(R Z568 u44 44),(R Z568 u44 44)⟩,⟨(R Z1366 u28 28),Z5033,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2117 121),Z5766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R Z7217 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z742 71),Z4502,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5163 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2428,Z6720,Z2428,Z2428⟩,⟨Z3525,(R (R Z7384 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z164,Z3825,(R Z7633 u28 28),Z164⟩,⟨Z1023,(R Z4761 u84 84),Z1023,Z1023⟩,⟨(R Z1865 u108 108),Z5479,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2709,(R (R (R Z6897 u44 44) u74 74) u108 108),Z2709,Z2709⟩⟩,⟨⟨(R u71 Z366 71),Z4064,(R (R Z7819 u44 44) u108 108),(R u71 Z366 71)⟩,⟨Z1183,Z4901,Z1183,Z1183⟩,⟨(R u71 Z2010 71),Z5635,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2920,(R Z7055 u74 74),Z2920,Z2920⟩⟩,⟨⟨Z605,Z4352,Z605,Z605⟩,⟨Z1427,(R Z5063 u84 84),Z1427,Z1427⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),Z5812,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨Z3373,Z7267,Z3373,Z3373⟩⟩,⟨⟨Z788,Z4563,Z788,Z788⟩,⟨(R u65 Z1695 65),Z5236,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6761,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3591,Z7437,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R (R (R Z7484 u44 44) u52 52) u108 108),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4640,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,Z5269,Z1753,Z1753⟩,⟨(R u121 Z2547 121),(R Z6808 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z3863,Z7698,Z270⟩,⟨Z1077,Z4814,Z1077,Z1077⟩,⟨Z1914,Z5544,Z1914,Z1914⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6939,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z458,(R Z4150 u84 84),Z458,Z458⟩,⟨(R Z1231 u84 84),Z4967,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2061,Z5699,Z2061,Z2061⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7109 u74 74),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z657,Z4412,Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5120 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6217 u44 44) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3434,Z7300,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R (R Z7548 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u90 Z895 90),Z4716,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1793,Z5307,Z1793,Z1793⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6841 u28 28),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z3927,(R Z7749 u28 28),(R u71 Z321 71)⟩,⟨Z1121,Z4842,Z1121,Z1121⟩,⟨Z1954,Z5584,Z1954,Z1954⟩,⟨Z2855,(R Z6982 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z532,Z4202,Z532,Z532⟩,⟨(R u90 Z1316 90),Z4999,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2080,Z5729,Z2080,Z2080⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z7175,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z713 7),Z4461,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1592 127),(R Z5141 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2386 126),(R (R Z6517 u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R (R Z7349 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R (R Z7595 u28 28) u52 52),Z88⟩,⟨(R Z964 u84 84),Z4747,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1831,Z5459,Z1831,Z1831⟩,⟨(R Z2663 u123 123),(R (R Z6878 u44 44) u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z338 7),Z4014,(R Z7780 u52 52),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z4874,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1975,Z5613,Z1975,Z1975⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7026,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4318,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1375,Z5039,Z1375,Z1375⟩,⟨(R u121 Z2125 121),Z5772,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,Z7233,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z749 71),Z4514,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,(R Z5174 u84 84),Z1649,Z1649⟩,⟨(R u127 Z2437 127),(R (R Z6727 u44 44) u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3531,Z7404,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3829,(R Z7641 u52 52),(R Z190 u84 84)⟩,⟨Z1044,(R Z4766 u84 84),Z1044,Z1044⟩,⟨(R Z1869 u108 108),Z5492,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6911,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4076,(R (R Z7827 u44 44) u108 108),(R u71 Z370 71)⟩,⟨Z1197,(R Z4918 u84 84),Z1197,Z1197⟩,⟨(R u71 Z2018 71),Z5648,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2928 u128 128),(R Z7061 u74 74),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z626,Z4356,Z626,Z626⟩,⟨(R u90 Z1436 90),(R Z5068 u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2207,Z5829,Z2207,Z2207⟩,⟨Z3382,Z7275,Z3382,Z3382⟩⟩,⟨⟨Z795,Z4582,Z795,Z795⟩,⟨(R u65 Z1703 65),Z5243,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,(R Z6769 u28 28),Z2489,Z2489⟩,⟨Z3596,Z7443,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R (R Z7497 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4660,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 Z1758 114),Z5274,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2589 114),(R (R Z6814 u44 44) u108 108),(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨Z289,Z3873,(R Z7716 u52 52),Z289⟩,⟨(R (R Z1098 u30 30) u54 54),Z4826,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1922,Z5557,Z1922,Z1922⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6959,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4158 u84 84),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1235,Z4979,Z1235,Z1235⟩,⟨Z2068,Z5705,Z2068,Z2068⟩,⟨(R u57 Z3021 57),(R (R (R (R Z7133 u28 28) u44 44) u74 74) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4426,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1554,(R Z5127 u84 84),Z1554,Z1554⟩,⟨Z2330,Z6305,Z2330,Z2330⟩,⟨Z3446,Z7321,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R Z7568 u28 28),(R u1 Z39 1)⟩,⟨(R u114 (R u90 Z908 90) 114),Z4724,(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨Z1799,Z5427,Z1799,Z1799⟩,⟨(R Z2634 u52 52),(R (R Z6852 u44 44) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3976,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R Z1127 u94 94),Z4847,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1959,Z5594,Z1959,Z1959⟩,⟨(R u127 Z2860 127),(R Z6990 u52 52),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z543,Z4210,Z543,Z543⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5009,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2086 57),Z5736,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7179,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4470,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1598 127),(R Z5148 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2393 126),(R (R (R Z6553 u28 28) u44 44) u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3509,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,Z7613,(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R Z4753 u84 84),Z969,Z969⟩,⟨Z1845,Z5465,Z1845,Z1845⟩,⟨(R u114 Z2694 114),(R Z6887 u74 74),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z342 7),Z4030,(R (R Z7799 u44 44) u108 108),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z4884,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z5620,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2905,(R Z7037 u74 74),Z2905,Z2905⟩⟩,⟨⟨(R Z593 u74 74),Z4328,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R Z1390 u123 123),Z5051,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2136,Z5786,Z2136,Z2136⟩,⟨Z3339,(R Z7246 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z771,Z4542,Z771,Z771⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5187 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u127 Z2443 127),(R (R Z6738 u28 28) u74 74),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3550,Z7416,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R Z7649 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z4773,Z1054,Z1054⟩,⟨Z1874,Z5503,Z1874,Z1874⟩,⟨Z2757,Z6919,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z392 1),Z4092,(R (R (R Z7838 u44 44) u52 52) u108 108),(R u1 Z392 1)⟩,⟨Z1205,Z4924,Z1205,Z1205⟩,⟨(R u71 Z2023 71),Z5658,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2935 57),(R Z7070 u74 74),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z632,Z4362,Z632,Z632⟩,⟨Z1458,(R Z5097 u84 84),Z1458,Z1458⟩,⟨Z2226,Z5835,Z2226,Z2226⟩,⟨Z3388,(R Z7281 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z799,Z4602,Z799,Z799⟩,⟨Z1713,Z5251,Z1713,Z1713⟩,⟨(R Z2504 u128 128),Z6780,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3614,(R Z7448 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R (R Z7508 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4668,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z5283,Z1770,Z1770⟩,⟨(R u114 Z2598 114),(R (R Z6825 u44 44) u108 108),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z295,Z3877,(R Z7725 u52 52),Z295⟩,⟨Z1103,Z4831,Z1103,Z1103⟩,⟨Z1928,Z5567,Z1928,Z1928⟩,⟨Z2828,Z6968,Z2828,Z2828⟩⟩,⟨⟨Z503,(R Z4174 u84 84),Z503,Z503⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4986,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2072,Z5714,Z2072,Z2072⟩,⟨(R u57 Z3034 57),(R (R (R Z7148 u44 44) u74 74) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z693,Z4438,Z693,Z693⟩,⟨Z1574,(R Z5131 u84 84),Z1574,Z1574⟩,⟨(R Z2344 u125 125),Z6345,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3458,Z7332,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R Z7578 u28 28),(R u1 Z44 1)⟩,⟨Z919,Z4737,Z919,Z919⟩,⟨Z1814,Z5440,Z1814,Z1814⟩,⟨Z2646,(R Z6861 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z330 71),Z3990,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z4855,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1965,Z5599,Z1965,Z1965⟩,⟨(R u127 Z2865 127),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z547,Z4242,Z547,Z547⟩,⟨(R Z1362 u28 28),Z5016,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2095 57),Z5750,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7195,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4484,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5154 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2402,Z6715,Z2402,Z2402⟩,⟨Z3517,(R (R Z7373 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,(R Z7621 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R Z4757 u84 84),Z982,Z982⟩,⟨Z1856,Z5471,Z1856,Z1856⟩,⟨Z2700,(R Z6893 u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z362 71),Z4044,(R Z7810 u52 52),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z4894,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z5627,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2911,(R (R Z7043 u28 28) u74 74),Z2911,Z2911⟩⟩,⟨⟨(R Z597 u108 108),Z4340,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u90 Z1421 90),(R Z5059 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5800,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3353,(R (R Z7261 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z779,Z4554,Z779,Z779⟩,⟨(R u1 Z1672 1),Z5220,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6749,Z2454,Z2454⟩,⟨Z3575,(R Z7424 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3840,(R (R Z7669 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1064,Z4780,Z1064,Z1064⟩,⟨Z1898,Z5518,Z1898,Z1898⟩,⟨(R Z2767 u125 125),Z6924,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4116,(R (R Z7845 u44 44) u108 108),(R u65 Z428 65)⟩,⟨Z1212,Z4928,Z1212,Z1212⟩,⟨Z2042,Z5669,Z2042,Z2042⟩,⟨(R u57 Z2941 57),(R Z7075 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z646,Z4376,Z646,Z646⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5103 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5850,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3415,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z803,Z4616,Z803,Z803⟩,⟨Z1730,Z5256,Z1730,Z1730⟩,⟨(R u57 Z2518 57),(R Z6791 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,Z7461,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R (R Z7475 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z808,Z4637,Z808,Z808⟩,⟨Z1749,Z5263,Z1749,Z1749⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6804 u52 52),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z267,Z3860,(R Z7692 u28 28),Z267⟩,⟨Z1074,Z4809,Z1074,Z1074⟩,⟨Z1908,Z5535,Z1908,Z1908⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6934,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨Z447,(R Z4142 u84 84),Z447,Z447⟩,⟨Z1228,Z4962,Z1228,Z1228⟩,⟨Z2057,Z5689,Z2057,Z2057⟩,⟨(R u121 Z2961 121),(R (R (R Z7103 u44 44) u74 74) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z652,Z4396,Z652,Z652⟩,⟨Z1490,(R Z5116 u84 84),Z1490,Z1490⟩,⟨(R (R Z2316 u46 46) u61 61),Z6009,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3427,(R Z7297 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R (R (R Z7527 u28 28) u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R Z887 u50 50),Z4710,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1788,Z5295,Z1788,Z1788⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6837 u52 52),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3899,(R Z7742 u28 28),(R u71 Z318 71)⟩,⟨Z1114,Z4839,Z1114,Z1114⟩,⟨(R (R Z1950 u46 46) u54 54),Z5579,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2852,Z6976,Z2852,Z2852⟩⟩,⟨⟨Z518,(R Z4184 u84 84),Z518,Z518⟩,⟨(R u121 Z1277 121),Z4992,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2077,Z5723,Z2077,Z2077⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z7168 u44 44) u52 52) u74 74) u108 108),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4454,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u127 Z1586 127),(R Z5138 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2380 126),Z6497,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,(R Z7341 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R Z7591 u28 28),(R u65 Z68 65)⟩,⟨Z932,Z4742,Z932,Z932⟩,⟨Z1819,Z5451,Z1819,Z1819⟩,⟨Z2658,(R (R Z6874 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),Z4002,(R (R Z7772 u44 44) u108 108),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z4864,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1972,Z5608,Z1972,Z1972⟩,⟨Z2878,Z7017,Z2878,Z2878⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4248,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1370,Z5034,Z1370,Z1370⟩,⟨(R u121 Z2119 121),Z5769,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z7222,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z745 71),Z4504,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,(R Z5165 u84 84),Z1637,Z1637⟩,⟨(R u127 Z2430 127),Z6723,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3527,(R (R (R Z7393 u44 44) u52 52) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z185,Z3826,Z7634,Z185⟩,⟨Z1032,(R Z4763 u84 84),Z1032,Z1032⟩,⟨(R Z1866 u108 108),Z5484,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2717 u84 84),Z6901,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z367 71),Z4068,(R Z7821 u52 52),(R u71 Z367 71)⟩,⟨Z1193,(R Z4908 u84 84),Z1193,Z1193⟩,⟨(R u71 Z2012 71),Z5636,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2923,(R Z7056 u74 74),Z2923,Z2923⟩⟩,⟨⟨Z609,Z4353,Z609,Z609⟩,⟨Z1430,(R Z5064 u84 84),Z1430,Z1430⟩,⟨(R (R Z2187 u74 74) u122 122),Z5814,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3375,(R (R Z7268 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z790,Z4564,Z790,Z790⟩,⟨(R u65 Z1698 65),Z5237,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6762 u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3593,Z7438,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R (R Z7485 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4642,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 Z1754 114),Z5270,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u121 Z2548 121),Z6810,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z285,Z3864,(R (R Z7708 u44 44) u108 108),Z285⟩,⟨Z1079,Z4819,Z1079,Z1079⟩,⟨Z1919,Z5548,Z1919,Z1919⟩,⟨(R u126 Z2812 126),Z6940,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4152 u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1232,Z4972,Z1232,Z1232⟩,⟨Z2062,Z5700,Z2062,Z2062⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z7114 u44 44) u74 74) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z663,Z4414,Z663,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5123 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2322,Z6241,Z2322,Z2322⟩,⟨Z3439,(R (R Z7303 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R (R Z7557 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u114 Z897 114),Z4721,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1794,Z5308,Z1794,Z1794⟩,⟨Z2613,(R Z6843 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),Z3939,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R Z1123 u94 94),Z4844,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1955,Z5587,Z1955,Z1955⟩,⟨(R u127 Z2856 127),Z6985,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z535,Z4204,Z535,Z535⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5000,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2081,Z5730,Z2081,Z2081⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7176,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4462,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1594 127),(R Z5144 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2388 126),Z6521,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,Z7350,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,Z7605,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),Z4748,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5460,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2664 u123 123),(R (R (R Z6879 u44 44) u52 52) u108 108),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u7 Z339 7),Z4018,(R (R Z7783 u44 44) u108 108),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z4876,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1976,Z5614,Z1976,Z1976⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7027 u44 44) u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z578,Z4320,Z578,Z578⟩,⟨Z1378,Z5040,Z1378,Z1378⟩,⟨(R u121 Z2126 121),Z5781,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,(R (R Z7234 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),Z4518,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1653 u94 94),(R Z5175 u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u127 Z2439 127),(R Z6729 u52 52),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3534,(R (R Z7407 u44 44) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3830,(R Z7646 u28 28),(R Z191 u84 84)⟩,⟨Z1046,Z4769,Z1046,Z1046⟩,⟨(R Z1870 u108 108),Z5499,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6912,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z386,Z4080,(R (R (R Z7828 u44 44) u52 52) u108 108),Z386⟩,⟨Z1198,(R Z4919 u84 84),Z1198,Z1198⟩,⟨(R u71 Z2019 71),Z5650,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2929 u128 128),(R (R (R Z7064 u44 44) u74 74) u108 108),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z628,Z4358,Z628,Z628⟩,⟨Z1439,(R Z5069 u84 84),Z1439,Z1439⟩,⟨Z2209,Z5830,Z2209,Z2209⟩,⟨Z3384,(R Z7276 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z796,Z4584,Z796,Z796⟩,⟨(R u65 Z1704 65),Z5245,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,Z6770,Z2495,Z2495⟩,⟨Z3606,(R Z7444 u28 28),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R Z7499 u52 52),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4665,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,Z5275,Z1760,Z1760⟩,⟨(R u114 Z2590 114),(R Z6816 u52 52),(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨Z291,Z3874,Z7718,Z291⟩,⟨(R (R Z1100 u30 30) u54 54),Z4827,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1923,Z5559,Z1923,Z1923⟩,⟨(R u126 Z2818 126),Z6960,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z493,(R Z4160 u84 84),Z493,Z493⟩,⟨(R u57 Z1248 57),Z4980,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2069,Z5709,Z2069,Z2069⟩,⟨(R u57 Z3022 57),(R (R (R Z7141 u44 44) u74 74) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4428,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1555,(R Z5128 u84 84),Z1555,Z1555⟩,⟨Z2332,(R Z6309 u28 28),Z2332,Z2332⟩,⟨Z3447,(R Z7322 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,Z7569,(R u1 Z40 1)⟩,⟨(R u114 Z909 114),(R Z4733 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1805,Z5428,Z1805,Z1805⟩,⟨(R Z2635 u52 52),Z6857,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3978 u84 84),(R (R Z7757 u28 28) u52 52),(R u71 Z327 71)⟩,⟨(R Z1128 u94 94),Z4849,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1961,Z5595,Z1961,Z1961⟩,⟨(R u127 Z2862 127),(R Z6993 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z544,Z4214,Z544,Z544⟩,⟨Z1341,Z5010,Z1341,Z1341⟩,⟨(R u57 Z2089 57),Z5744,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3257 127),Z7181,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4472,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1600,(R Z5149 u84 84),Z1600,Z1600⟩,⟨(R u126 Z2394 126),Z6653,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3510,Z7365,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,(R (R Z7614 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R Z4754 u84 84),Z971,Z971⟩,⟨Z1847,Z5466,Z1847,Z1847⟩,⟨(R u114 Z2695 114),(R Z6888 u74 74),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u7 Z343 7),Z4034,(R Z7801 u52 52),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z4885,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z5621,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2907,(R Z7038 u74 74),Z2907,Z2907⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4330,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R Z1391 u123 123),Z5052,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5789,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3341,(R Z7248 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z774,Z4544,Z774,Z774⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5188 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 Z2444 127),(R (R (R Z6744 u44 44) u74 74) u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3559,(R (R Z7419 u44 44) u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R (R Z7650 u28 28) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,Z4774,Z1056,Z1056⟩,⟨Z1876,Z5504,Z1876,Z1876⟩,⟨Z2758,Z6920,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z398 1),Z4104,(R Z7842 u52 52),(R u1 Z398 1)⟩,⟨Z1206,Z4925,Z1206,Z1206⟩,⟨Z2030,Z5660,Z2030,Z2030⟩,⟨(R u57 Z2936 57),(R (R Z7072 u28 28) u74 74),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z635,Z4364,Z635,Z635⟩,⟨Z1461,(R Z5098 u84 84),Z1461,Z1461⟩,⟨Z2228,Z5845,Z2228,Z2228⟩,⟨Z3390,(R (R Z7283 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z800,Z4610,Z800,Z800⟩,⟨Z1714,Z5253,Z1714,Z1714⟩,⟨(R (R Z2505 u108 108) u128 128),Z6782,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3615,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R Z7512 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4698,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z5285,Z1773,Z1773⟩,⟨(R u114 Z2599 114),(R Z6829 u28 28),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z296,Z3878,(R (R Z7727 u44 44) u108 108),Z296⟩,⟨Z1105,Z4834,Z1105,Z1105⟩,⟨Z1931,Z5568,Z1931,Z1931⟩,⟨Z2829,(R Z6969 u52 52),Z2829,Z2829⟩⟩,⟨⟨Z509,(R Z4178 u84 84),Z509,Z509⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4987,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2073,Z5715,Z2073,Z2073⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z7154 u44 44) u74 74) u108 108),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4440,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R Z1577 u63 63),(R Z5133 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2345 u125 125),Z6405,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3469,(R Z7333 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,Z7582,(R u65 Z62 65)⟩,⟨Z921,Z4738,Z921,Z921⟩,⟨Z1815,Z5441,Z1815,Z1815⟩,⟨Z2649,(R (R Z6865 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z331 71),Z3992,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z4856,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1966,Z5600,Z1966,Z1966⟩,⟨(R u127 Z2866 127),(R (R Z7005 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z548,Z4244,Z548,Z548⟩,⟨(R Z1363 u28 28),Z5019,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2099 57),Z5759,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7198 u44 44) u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4486,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5155 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2403,Z6716,Z2403,Z2403⟩,⟨Z3519,Z7378,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z161,Z3818,(R (R Z7623 u44 44) u108 108),Z161⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4758 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1857,Z5476,Z1857,Z1857⟩,⟨(R u114 Z2703 114),(R Z6894 u74 74),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4050 u84 84),(R (R Z7812 u44 44) u108 108),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z4896,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),Z5629,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2914,(R Z7044 u74 74),Z2914,Z2914⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4342,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨(R u90 Z1423 90),(R Z5060 u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2167,Z5808,Z2167,Z2167⟩,⟨Z3355,(R Z7263 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z780,Z4558,Z780,Z780⟩,⟨(R u65 Z1689 65),Z5228,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z6753,Z2463,Z2463⟩,⟨Z3577,Z7427,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3841,(R Z7671 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1067,Z4781,Z1067,Z1067⟩,⟨Z1900,Z5519,Z1900,Z1900⟩,⟨(R Z2769 u125 125),Z6925,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4130 u84 84),(R (R (R Z7849 u44 44) u52 52) u108 108),(R u65 Z430 65)⟩,⟨Z1217,Z4930,Z1217,Z1217⟩,⟨Z2043,Z5670,Z2043,Z2043⟩,⟨(R u57 Z2945 57),(R Z7076 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z647,Z4380,Z647,Z647⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5108 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5863,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3417,(R (R Z7289 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z804,Z4622,Z804,Z804⟩,⟨(R Z1735 u50 50),Z5258,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u57 Z2521 57),Z6794,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3619,(R (R Z7464 u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34568 ok34568)
