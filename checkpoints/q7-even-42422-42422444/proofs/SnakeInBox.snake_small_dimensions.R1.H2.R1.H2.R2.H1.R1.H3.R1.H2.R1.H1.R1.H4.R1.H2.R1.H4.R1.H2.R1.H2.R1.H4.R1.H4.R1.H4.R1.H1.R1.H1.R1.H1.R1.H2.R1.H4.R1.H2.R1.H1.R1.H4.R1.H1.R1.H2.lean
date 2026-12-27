import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s23930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117009263874179112) (lf 57349) (lf 57349)) (node (lf 9076653869361651925158) (lf 1008926169741606984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6778806339) (lf 3506533)) (node (node (lf 81605370723245044590002182) (lf 8043735273822407524396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8338874188302428700867) (lf 8412724223781565628506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 140753461969072) (lf 1008900883859898412)) (node (node (lf 14832279693) (lf 1144026463994478644) (lf 14832279693) (lf 14832279693)) (node (lf 7449862223) (lf 138002669437008) (lf 7449862223) (lf 7449862223)) (lf 2007229) (lf 1008926169741606923)) (node (node (lf 59926403964941) (lf 8486529194683838267446) (lf 59926403964941) (lf 59926403964941)) (node (lf 12765570287955625001034) (lf 828759099599880230) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3522861) (lf 1026904284635660312))) (node (node (node (lf 1597587) (lf 1144050653250650152) (lf 1597587) (lf 1597587)) (node (lf 172627486720042) (lf 1117019159478976584) (lf 172627486720042) (lf 172627486720042)) (lf 61029808136231) (lf 3424627)) (node (node (lf 3288604689) (lf 9150593961442522431532) (lf 3288604689) (lf 3288604689)) (node (lf 1026937276495052932) (lf 9371972933313251541088) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023635) (lf 125351036878859)) (node (node (lf 12819095707) (lf 123152416636980) (lf 12819095707) (lf 12819095707)) (node (lf 15101206735) (lf 891802895568650252) (lf 15101206735) (lf 15101206735)) (lf 2105599) (lf 1117015862219309152)) (node (node (lf 4228243495) (lf 1144019866924679232) (lf 4228243495) (lf 4228243495)) (node (lf 6241869901) (lf 936859785516154954) (lf 6241869901) (lf 6241869901)) (lf 3506491) (lf 9150611964845915668504))) (node (node (node (lf 188423) (lf 7822239236948668891180) (lf 188423) (lf 188423)) (node (lf 140200551833775) (lf 9150566957436944203852) (lf 140200551833775) (lf 140200551833775)) (lf 59930565173291) (lf 3441021)) (node (node (lf 14161240211) (lf 1008906378532012084) (lf 14161240211) (lf 14161240211)) (node (lf 927853687049044106) (lf 137999716352020) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023543) (lf 1035927976698888203)) (node (node (lf 12013887651) (lf 8412580088802280210486) (lf 12013887651) (lf 12013887651)) (node (lf 1744981) (lf 828753600833699860) (lf 1744981) (lf 1744981)) (lf 3383707) (lf 83567715876888)) (node (node (lf 35737416622121) (lf 8265123235300205346880) (lf 35737416622121) (lf 35737416622121)) (lf 69825498701915) (lf 3391821) (lf 119852807651368))) (node (node (node (lf 1400971) (lf 918828887084433452) (lf 1400971) (lf 1400971)) (node (lf 1153027620231151800) (lf 9371927890719907987540) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13503516619794991923246) (lf 1035911484024225803)) (node (node (lf 153933775577108) (lf 112155286896692) (lf 153933775577108) (lf 153933775577108)) (node (lf 100344827939109294114897932) (lf 134704134389840) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 206716307161204) (lf 1008918476045942860)) (node (node (lf 127005875298467) (lf 8486421108292781178934) (lf 127005875298467) (lf 127005875298467)) (node (lf 1843413) (lf 765703207124287526) (lf 1843413) (lf 1843413)) (lf 3293463) (lf 1026904284635496472)) (node (node (lf 434227) (lf 1144019866924957760) (lf 434227) (lf 434227)) (lf 140202699612319) (lf 3440987) (lf 123151745351720)))) (node (node (node (node (lf 548875) (lf 1035947767908483112) (lf 548875) (lf 548875)) (node (lf 1107989974220161190) (lf 1117012562409111624) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15504007363) (lf 3457383)) (node (node (lf 1695889) (lf 954857686116761644) (lf 1695889) (lf 1695889)) (node (lf 55531042054213) (lf 8486529214475047567450) (lf 55531042054213) (lf 55531042054213)) (lf 974931) (lf 94567328989228)) (node (node (lf 120958896783500) (lf 1035944469373550644) (lf 120958896783500) (lf 120958896783500)) (node (lf 13893198023) (lf 765688905285681164) (lf 13893198023) (lf 13893198023)) (lf 69826438225983) (lf 1035947767908483083)) (node (node (lf 97318390292645) (lf 9150620988537844842550) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610245066955) (lf 909828290939273254) (lf 122610245066955) (lf 122610245066955)) (lf 3424565) (lf 1143997876692123672))) (node (node (node (lf 4630618117) (lf 918828887084269612) (lf 4630618117) (lf 4630618117)) (node (lf 12953559213) (lf 1144050653250650184) (lf 12953559213) (lf 12953559213)) (lf 15504007335) (lf 3375481)) (node (node (lf 11879456909) (lf 9150611975841031946284) (lf 11879456909) (lf 11879456909)) (node (lf 15503777987) (lf 1144037459111002208) (lf 15503777987) (lf 15503777987)) (lf 2056371) (lf 7113965579)) (node (node (lf 35736342700049) (lf 1117018059967332404) (lf 35736342700049) (lf 35736342700049)) (node (lf 1008921229322190992) (lf 7010528436916257636364) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249018081) (lf 1117018061242564708)) (node (node (lf 12819243183) (lf 8412634137495366893632) (lf 12819243183) (lf 12819243183)) (lf 15101305051) (lf 3408193) (lf 9372062965723380514840))) (node (node (node (lf 10201727108) (lf 819749697295401004) (lf 10201727108) (lf 10201727108)) (node (lf 1144019871287656606) (lf 1026932872340865100) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 13355938164705535279146) (lf 3359103)) (node (node (lf 10182981044251920580612) (lf 1116992771199516724) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1679437) (lf 1130512368456482842) (lf 1679437) (lf 1679437)) (lf 8523800679) (lf 981890277923356683)) (node (node (lf 125905692565637) (lf 918834384642572342) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132995510293) (lf 111063023042582) (lf 51132995510293) (lf 51132995510293)) (lf 3260685) (lf 1116976278524985368)) (node (node (lf 35737416572945) (lf 8412724209487914467392) (lf 35737416572945) (lf 35737416572945)) (lf 123710025195727) (lf 3211601) (lf 7113965608))) (node (node (node (lf 9887797105876965343236) (lf 1026915279751938092) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1597507) (lf 9150593983432754987092) (lf 1597507) (lf 1597507)) (lf 17114718383) (lf 9328558120)) (node (node (lf 1515673) (lf 125351037042740) (lf 1515673) (lf 1515673)) (node (lf 990906280989769924) (lf 138001058676774) (lf 990906280989769924) (lf 990906280989769924)) (lf 2039993) (lf 1117004867103031372)) (node (node (lf 126456052433063) (lf 8265096208204882935862) (lf 126456052433063) (lf 126456052433063)) (node (lf 1843353) (lf 891806195714146346) (lf 1843353) (lf 1843353)) (lf 3277083) (lf 1143997876691959832)) (node (node (lf 12282388627) (lf 1026932871938015304) (lf 12282388627) (lf 12282388627)) (lf 1843297) (lf 3162463) (lf 136347495497768)))) (node (node (node (node (lf 1138821) (lf 123152416636968) (lf 1138821) (lf 1138821)) (node (lf 136902151184537) (lf 123152416637000) (lf 136902151184537) (lf 136902151184537)) (lf 13134604257418382426180) (lf 3457387)) (node (node (lf 1433759) (lf 8412697176895033917484) (lf 1433759) (lf 1433759)) (node (lf 125908377182403) (lf 9150621008329054142554) (lf 125908377182403) (lf 125908377182403)) (lf 679987) (lf 4832264203)) (node (node (lf 2214846487) (lf 1008926169741606964) (lf 2214846487) (lf 2214846487)) (node (lf 16040714439) (lf 7453178237092054122508) (lf 16040714439) (lf 16040714439)) (lf 1720444884026638398) (lf 1117012563684425818)) (node (node (lf 846771849111306380) (lf 9372062982216054931510) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9224371956933029675210) (lf 909828291207708714) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359031) (lf 9150503878454858579992))) (node (node (node (lf 1351813) (lf 1026915279751774252) (lf 1351813) (lf 1351813)) (node (lf 4362592311) (lf 8486457149184428113996) (lf 4362592311) (lf 4362592311)) (lf 131407143297191) (lf 3473785)) (node (node (lf 14027202705) (lf 1116987273641803820) (lf 14027202705) (lf 14027202705)) (node (lf 1663051) (lf 1144039658134257764) (lf 1663051) (lf 1663051)) (lf 9224480056518695862450) (lf 139646432870411)) (node (node (lf 10625756967207516225552) (lf 1144040757645852724) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14698586323) (lf 909828289194442764) (lf 14698586323) (lf 14698586323)) (lf 17248821441) (lf 1117019160754192486)) (node (node (lf 16040452267) (lf 9371864829330008408128) (lf 16040452267) (lf 16040452267)) (lf 15101305045) (lf 3162439) (lf 954857684640038952))) (node (node (node (lf 1245328) (lf 7527136367765052981292) (lf 1245328) (lf 1245328)) (node (lf 1581121) (lf 1117004865827848268) (lf 1581121) (lf 1581121)) (lf 7315742797) (lf 3473791)) (node (node (lf 14295441557) (lf 954868679756480564) (lf 14295441557) (lf 14295441557)) (node (lf 51132458688581) (lf 16443179040) (lf 51132458688581) (lf 51132458688581)) (lf 2040055) (lf 116557561364552)) (node (node (lf 125355399856260) (lf 1026920777310076982) (lf 125355399856260) (lf 125355399856260)) (node (lf 102762974726246480931749908) (lf 7453250302382673575962) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244303) (lf 9150359763266782461976)) (node (node (lf 12953460911) (lf 8486529200181396406336) (lf 12953460911) (lf 12953460911)) (lf 17114603743) (lf 3375445) (lf 1008906378532012072))) (node (node (node (lf 11610988677) (lf 1144008871808401452) (lf 11610988677) (lf 11610988677)) (node (lf 13624713411) (lf 9150611997831264501844) (lf 13624713411) (lf 13624713411)) (lf 2105583) (lf 136348770959400)) (node (node (lf 14698111123) (lf 139646433034292) (lf 14698111123) (lf 14698111123)) (node (lf 990906280989720716) (lf 1130514568956166192) (lf 990906280989720716) (lf 990906280989720716)) (lf 208914994790492) (lf 981901276328181844)) (node (node (lf 25841543503907) (lf 9371900852629469298742) (lf 25841543503907) (lf 25841543503907)) (node (lf 16711852185) (lf 104465954013246) (lf 16711852185) (lf 16711852185)) (lf 3227943) (lf 9150404799263056248856)) (node (node (lf 1499191) (lf 1144026463994478664) (lf 1499191) (lf 1499191)) (lf 1585320401457348688) (lf 3408225) (lf 1026932871938015272)))) (node (node (node (node (lf 1204363) (lf 1117018059967332392) (lf 1204363) (lf 1204363)) (node (lf 1116998273120780440) (lf 125351439925320) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15369789637) (lf 3309935)) (node (node (lf 1187857) (lf 9371927868729675431980) (lf 1187857) (lf 1187857)) (node (lf 125908377182341) (lf 9372063002007264231514) (lf 125908377182341) (lf 125908377182341)) (lf 2007251) (lf 116557561364532)) (node (node (lf 4228112411) (lf 1117012562409111604) (lf 4228112411) (lf 4228112411)) (node (lf 101553310987325458780586000) (lf 909804095509102604) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9445881521099734106302) (lf 1035951066443415563)) (node (node (lf 3288719399) (lf 1026926274868215872) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956382669815962) (lf 909834889216999492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359035) (lf 8412697165899917639704))) (node (node (node (lf 13221601413) (lf 1144008871808237612) (lf 13221601413) (lf 13221601413)) (node (lf 106115691372703) (lf 8265123241897275113548) (lf 106115691372703) (lf 106115691372703)) (lf 2040039) (lf 3219847)) (node (node (lf 3422773267) (lf 100060390408244) (lf 3422773267) (lf 3422773267)) (node (lf 120410416455883) (lf 1144050653250650218) (lf 120410416455883) (lf 120410416455883)) (lf 958517) (lf 954863185889493046)) (node (node (lf 15235063971) (lf 864791188845625398) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 7674755338759085572108) (lf 1728707) (lf 1728707)) (lf 3260675) (lf 139646433312779)) (node (node (lf 8781505959783715651750) (lf 8486457142587358347328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1810645) (lf 3457353) (lf 100059182432296))) (node (node (node (lf 352267) (lf 8412580083304722071596) (lf 352267) (lf 352267)) (node (lf 106115691421873) (lf 8412697198885266473044) (lf 106115691421873) (lf 106115691421873)) (lf 7315497005) (lf 774702701744422923)) (node (node (lf 10256524826167014998022) (lf 1035933474257109044) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 59928551710733) (lf 134701986906160) (lf 59928551710733) (lf 59928551710733)) (lf 17114783927) (lf 954875276826345483)) (node (node (lf 30239321546787) (lf 7822338321638029361206) (lf 30239321546787) (lf 30239321546787)) (node (lf 9003002017000365523092) (lf 7453340374375221149722) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162391) (lf 918817891967991832)) (node (node (lf 12953460881) (lf 1035933474525855808) (lf 12953460881) (lf 12953460881)) (lf 14967070927) (lf 3490133) (lf 1026926274868150312))) (node (node (node (lf 139275) (lf 8412634126500250615852) (lf 139275) (lf 139275)) (node (lf 14161600707) (lf 9371981933915436531796) (lf 14161600707) (lf 14161600707)) (lf 2105553) (lf 918828891312324652)) (node (node (lf 14832328853) (lf 1026932871938015284) (lf 14832328853) (lf 14832328853)) (node (lf 7449747535) (lf 134703463465030) (lf 7449747535) (lf 7449747535)) (lf 2105589) (lf 116555346771979)) (node (node (lf 95668988559498) (lf 8412724203990356328502) (lf 95668988559498) (lf 95668988559498)) (node (lf 52233044189259) (lf 130854233079918) (lf 52233044189259) (lf 52233044189259)) (lf 3457321) (lf 8412580072309605793816)) (node (node (lf 11437512780695877238806) (lf 1035944469373550664) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1153045214564942032) (lf 3375461) (lf 1008922871206674472))))) (node (node (node (node (node (lf 548871) (lf 1144030862041055272) (lf 548871) (lf 548871)) (node (lf 1107989974287311026) (lf 1026940568519524424) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 7181492323) (lf 3539301)) (node (node (lf 1187979) (lf 8265096202707324796972) (lf 1187979) (lf 1187979)) (node (lf 1613893) (lf 8486511200076538052698) (lf 1613893) (lf 1613893)) (lf 974965) (lf 1026915279751708679)) (node (node (lf 103364428988556) (lf 981901273039798324) (lf 103364428988556) (lf 103364428988556)) (node (lf 14027448523) (lf 134705074077790) (lf 14027448523) (lf 14027448523)) (lf 1810621) (lf 1008926172627337306)) (node (node (lf 1351139265060642858) (lf 1026920777712959542) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 12765570287955625000986) (lf 855785095410728998) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3260721) (lf 1035911484024619032))) (node (node (node (lf 1597603) (lf 819749693805723692) (lf 1597603) (lf 1597603)) (node (lf 172627486720026) (lf 1144040757645852744) (lf 172627486720026) (lf 172627486720026)) (lf 13208400242012121219110) (lf 3473779)) (node (node (lf 5436088337) (lf 9371954890327439704108) (lf 5436088337) (lf 5436088337)) (node (lf 8412670172895966150788) (lf 1035951066711900256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023603) (lf 125353654517812)) (node (node (lf 14966579355) (lf 1117015860944044084) (lf 14966579355) (lf 14966579355)) (node (lf 15101206733) (lf 828753600296828940) (lf 15101206733) (lf 15101206733)) (lf 17249067233) (lf 1144037459110920203)) (node (node (lf 7449600047) (lf 7822338327135587500096) (lf 7449600047) (lf 7449600047)) (node (lf 6510321749) (lf 7674755369545411149892) (lf 6510321749) (lf 6510321749)) (lf 3522875) (lf 9371972893730832941080))) (node (node (node (lf 319495) (lf 8043600165833586163756) (lf 319495) (lf 319495)) (node (lf 140200551833759) (lf 8412724216084984234060) (lf 140200551833759) (lf 140200551833759)) (lf 61030076604459) (lf 3473789)) (node (node (lf 945853788618653843) (lf 1026920777309929524) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 981897982156300426) (lf 16443015190) (lf 981897982156300426) (lf 981897982156300426)) (lf 8523817079) (lf 100064887128118)) (node (node (lf 15235113123) (lf 8486367065097252634678) (lf 15235113123) (lf 15235113123)) (node (lf 51132995625029) (lf 936849887495585812) (lf 51132995625029) (lf 51132995625029)) (lf 3178765) (lf 1026904284635398168)) (node (node (lf 35737416605737) (lf 8412697187890150195264) (lf 35737416605737) (lf 35737416605737)) (lf 12913153249393756454942) (lf 3457357) (lf 123151745187880))) (node (node (node (lf 1663115) (lf 954857684640268332) (lf 1663115) (lf 1663115)) (node (lf 1153027620231151792) (lf 8412724220483030745172) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 13503584176538449985582) (lf 83569997447179)) (node (node (lf 12416393365) (lf 116553870278708) (lf 12416393365) (lf 12416393365)) (node (lf 114912724082829) (lf 134706147655790) (lf 114912724082829) (lf 114912724082829)) (lf 206716307161204) (lf 1035940071326973963)) (node (node (lf 100067236438178) (lf 918834386655871030) (lf 100067236438178) (lf 100067236438178)) (node (lf 2040021) (lf 101166211170342) (lf 2040021) (lf 2040021)) (lf 3408153) (lf 1035911484024455192)) (node (node (lf 450611) (lf 9372062987713613070400) (lf 450611) (lf 450611)) (lf 17114587343) (lf 3473755) (lf 125351037042728)))) (node (node (node (node (lf 286739) (lf 1117012562409111592) (lf 286739) (lf 286739)) (node (lf 106115288719513) (lf 1144034160575987784) (lf 106115288719513) (lf 106115288719513)) (lf 15504007331) (lf 3359083)) (node (node (lf 1302667) (lf 9150539918246993887276) (lf 1302667) (lf 1302667)) (node (lf 55531042086981) (lf 1026940568922259546) (lf 55531042086981) (lf 55531042086981)) (lf 974899) (lf 1116987274916986924)) (node (node (lf 990895282450497676) (lf 116555346772020) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14966972619) (lf 909804095509020684) (lf 14966972619) (lf 14966972619)) (lf 1720444884563640414) (lf 1035947770391609434)) (node (node (lf 846773498580123812) (lf 9371981917422762115126) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122610245066907) (lf 936849888703545382) (lf 122610245066907) (lf 122610245066907)) (lf 3473717) (lf 7822338305145354944536))) (node (node (node (lf 4630683653) (lf 954857684640104492) (lf 4630683653) (lf 4630683653)) (node (lf 1581245) (lf 8043735291414593568844) (lf 1581245) (lf 1581245)) (lf 16577847527) (lf 3408249)) (node (node (lf 14026940557) (lf 9371972904725949218860) (lf 14026940557) (lf 14026940557)) (node (lf 126457663250626) (lf 9372063005305799114848) (lf 126457663250626) (lf 126457663250626)) (lf 1859795) (lf 9329000500)) (node (node (lf 53330676293657) (lf 1144039658134208564) (lf 53330676293657) (lf 53330676293657)) (node (lf 1728595) (lf 7453250294686092181516) (lf 1728595) (lf 1728595)) (lf 17249018049) (lf 1144039658134208523)) (node (node (lf 16040468655) (lf 8486421113790339317824) (lf 16040468655) (lf 16040468655)) (lf 14832853205) (lf 3440961) (lf 94561490010152))) (node (node (node (lf 10201727108) (lf 9150404810258172526636) (lf 10201727108) (lf 10201727108)) (node (lf 1144019871287591070) (lf 9150611993433217990732) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 13355929156955920744490) (lf 3383707)) (node (node (lf 10268876947) (lf 1144014369366392884) (lf 10268876947) (lf 10268876947)) (node (lf 44535388921925) (lf 1130514567479771162) (lf 44535388921925) (lf 44535388921925)) (lf 8523800631) (lf 1008911876090232843)) (node (node (lf 94569074278532) (lf 954863182198407222) (lf 94569074278532) (lf 94569074278532)) (node (lf 12544308438262509879364) (lf 114361557975062) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3326221) (lf 774702702281457688)) (node (node (lf 11215908654132681342992) (lf 1008911876761583680) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 140202833862875) (lf 3244369) (lf 136347495333928))) (node (node (node (lf 9887797121270329483274) (lf 1035922479140896812) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4765294659) (lf 9371954912317672259668) (lf 4765294659) (lf 4765294659)) (lf 140203773452495) (lf 123151745089543)) (node (node (lf 1269787) (lf 126450682888244) (lf 1269787) (lf 1269787)) (node (lf 936861435992506508) (lf 1130514568553513002) (lf 936861435992506508) (lf 936861435992506508)) (lf 2089211) (lf 1144026463994478603)) (node (node (lf 162730942472230) (lf 8412670160794827784246) (lf 162730942472230) (lf 162730942472230)) (node (lf 2039961) (lf 909820594223661098) (lf 2039961) (lf 2039961)) (lf 3178785) (lf 819738699897421848)) (node (node (lf 100067571941522) (lf 1035940071326974024) (lf 100067571941522) (lf 100067571941522)) (lf 53332690051105) (lf 3211615) (lf 139646433034280)))) (node (node (node (node (lf 1204357) (lf 1117015860944044072) (lf 1204357) (lf 1204357)) (node (lf 105565532897432) (lf 1117015860944044104) (lf 105565532897432) (lf 105565532897432)) (lf 1603345246266892386) (lf 3539307)) (node (node (lf 1695903) (lf 8486484153190006341676) (lf 1695903) (lf 1695903)) (node (lf 125908377247941) (lf 9371981937213971415130) (lf 125908377247941) (lf 125908377247941)) (lf 13651122103079349665842) (lf 112155286732811)) (node (node (lf 4228128799) (lf 1026940568519524404) (lf 4228128799) (lf 4228128799)) (node (lf 16040845519) (lf 8191048000041778364428) (lf 16040845519) (lf 16040845519)) (lf 140204310388927) (lf 1144034160575987723)) (node (node (lf 846773498580074636) (lf 954868679756546112) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9224371956933029675162) (lf 7453340383171314171946) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408183) (lf 8043735262827291246616))) (node (node (node (lf 1613957) (lf 1035922479140732972) (lf 1613957) (lf 1613957)) (node (lf 8523358271) (lf 954875278302806092) (lf 8523358271) (lf 8523358271)) (lf 9076870067985174806694) (lf 3506553)) (node (node (lf 1543675923) (lf 1144008871808679980) (lf 1543675923) (lf 1543675923)) (node (lf 58829979623499) (lf 9372063007504822370404) (lf 58829979623499) (lf 58829979623499)) (lf 991349) (lf 864791188308672523)) (node (node (lf 11208532131) (lf 136347495776308) (lf 11208532131) (lf 11208532131)) (node (lf 14295916739) (lf 936849886958714892) (lf 14295916739) (lf 14295916739)) (lf 3219847) (lf 1144040757645852683)) (node (node (lf 12819226791) (lf 8043735284817523802176) (lf 12819226791) (lf 12819226791)) (lf 15101305037) (lf 3211591) (lf 1008900880973791272))) (node (node (node (lf 1138699) (lf 7822284272944942678060) (lf 1138699) (lf 1138699)) (node (lf 175926223028272) (lf 1144026463994724428) (lf 175926223028272) (lf 175926223028272)) (lf 7315742765) (lf 3506559)) (node (node (lf 14295408773) (lf 981890277923356724) (lf 14295408773) (lf 14295408773)) (node (lf 59928551710789) (lf 138002265882656) (lf 59928551710789) (lf 59928551710789)) (lf 16712130743) (lf 119856096297032)) (node (node (lf 1026915284114751620) (lf 100062672257078) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12544308438262509764628) (lf 7674611231267590848538) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3260687) (lf 819738698689445912)) (node (node (lf 106114751766673) (lf 1026926275271098432) (lf 106114751766673) (lf 106114751766673)) (lf 15101321375) (lf 3391829) (lf 105557948629032))) (node (node (node (lf 13758472325) (lf 7822338316140471222316) (lf 13758472325) (lf 13758472325)) (node (lf 14161584323) (lf 9371972926716181774420) (lf 14161584323) (lf 14161584323)) (lf 1958097) (lf 94567328546860)) (node (node (lf 981871590588432522) (lf 954875276826345524) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5436465227) (lf 134702926594110) (lf 5436465227) (lf 5436465227)) (lf 2105595) (lf 1008922874092453972)) (node (node (lf 7181017131) (lf 8412697182392592056374) (lf 7181017131) (lf 7181017131)) (node (lf 16711950489) (lf 107764488896580) (lf 16711950489) (lf 16711950489)) (lf 3260711) (lf 864774696171208728)) (node (node (lf 34638307581975) (lf 981901273039798344) (lf 34638307581975) (lf 34638307581975)) (lf 1585320401457348640) (lf 3440993) (lf 112157300195368)))) (node (node (node (node (lf 1335435) (lf 1144039658134208552) (lf 1335435) (lf 1335435)) (node (lf 136352328261784) (lf 1117018059967332424) (lf 136352328261784) (lf 136352328261784)) (lf 15369543845) (lf 3482023)) (node (node (lf 2214731789) (lf 8412724198492798189612) (lf 2214731789) (lf 2214731789)) (node (lf 1026937276964839618) (lf 8486529217773582450784) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2007219) (lf 119852807651339)) (node (node (lf 6375596059) (lf 1144034160575987764) (lf 6375596059) (lf 6375596059)) (node (lf 12396576851988690042896) (lf 101166076755980) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9445881521099733975230) (lf 123152416636939)) (node (node (lf 4228259887) (lf 1035933474257174592) (lf 4228259887) (lf 4228259887)) (node (lf 1810525) (lf 936856486981271620) (lf 1810525) (lf 1810525)) (lf 3391803) (lf 981868288764755992))) (node (node (node (lf 11074183301) (lf 7084369473998944649260) (lf 11074183301) (lf 11074183301)) (node (lf 140200686117047) (lf 8412697194487219961932) (lf 140200686117047) (lf 140200686117047)) (lf 2040037) (lf 3375485)) (node (node (lf 5570256915) (lf 918834384642424884) (lf 5570256915) (lf 5570256915)) (node (lf 120410282221763) (lf 1130496974353940492) (lf 120410282221763) (lf 120410282221763)) (lf 2040053) (lf 981884783653765174)) (node (node (lf 11476983971) (lf 7822284278442500816950) (lf 11476983971) (lf 11476983971)) (node (lf 1728659) (lf 8191264172823892541452) (lf 1728659) (lf 1728659)) (lf 3285391) (lf 139647305891946)) (node (node (lf 1450033) (lf 954868681233039424) (lf 1450033) (lf 1450033)) (lf 1810637) (lf 3490121) (lf 4832264232))) (node (node (node (lf 614411) (lf 8486367059599694495788) (lf 614411) (lf 614411)) (node (lf 106115691389105) (lf 8486484175180238897236) (lf 106115691389105) (lf 106115691389105)) (lf 1957999) (lf 83572212269080)) (node (node (lf 10256632915856606773254) (lf 105560230330420) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 44535388872717) (lf 16443179172) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943) (lf 954875280517398604)) (node (node (lf 30239724216359) (lf 8043699250522946633782) (lf 30239724216359) (lf 30239724216359)) (node (lf 1827027) (lf 12349374496) (lf 1827027) (lf 1827027)) (lf 3211543) (lf 954846689523826712)) (node (node (lf 864788446912544912) (lf 9150620994035402981440) (lf 864788446912544912) (lf 864788446912544912)) (lf 17114587355) (lf 3539285) (lf 112155286896680))) (node (node (node (lf 253963) (lf 918828889097732140) (lf 253963) (lf 253963)) (node (lf 15235342531) (lf 1117009263874359380) (lf 15235342531) (lf 15235342531)) (lf 2105521) (lf 954857688331354156)) (node (node (lf 12684845197) (lf 1035940071326974004) (lf 12684845197) (lf 12684845197)) (node (lf 5302214727) (lf 138002266783818) (lf 5302214727) (lf 5302214727)) (lf 2105565) (lf 1117009263874179083)) (node (node (lf 1417261) (lf 8486511180285328752694) (lf 1417261) (lf 1417261)) (node (lf 52233044189211) (lf 828755801064947750) (lf 52233044189211) (lf 52233044189211)) (lf 3375405) (lf 9150449835259330035736)) (node (node (lf 105015777091763) (lf 116555346772040) (lf 105015777091763) (lf 105015777091763)) (lf 1859683) (lf 3391845) (lf 1026937269984591912))))) (node (node (node (node (node (lf 155659) (lf 1008926169741606952) (lf 155659) (lf 155659)) (node (lf 1107986675685277862) (lf 1035947767908483144) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 15369789635) (lf 3359079)) (node (node (lf 1302673) (lf 8412670155297269645356) (lf 1302673) (lf 1302673)) (node (lf 46734412161093) (lf 9150593986731289870426) (lf 46734412161093) (lf 46734412161093)) (lf 958547) (lf 1026915282369413164)) (node (node (lf 120956615032972) (lf 1008922871206674484) (lf 120956615032972) (lf 120956615032972)) (node (lf 14966989007) (lf 738671712144621580) (lf 14966989007) (lf 14966989007)) (lf 1153058959936684220) (lf 1026940568519524363)) (node (node (lf 1351139264859291660) (lf 9150611981338590085174) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12765570287955624935450) (lf 882806693175001126) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3375413) (lf 83569997840408))) (node (node (node (lf 873787397950750852) (lf 864785690750517292) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 172627486654490) (lf 136347495776328) (lf 172627486654490) (lf 172627486654490)) (lf 16040911075) (lf 3506547)) (node (node (lf 5436219409) (lf 8486529189186280128556) (lf 5436219409) (lf 5436219409)) (node (lf 1026937276964839556) (lf 9150621011627589025888) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2056419) (lf 126450682724363)) (node (node (lf 14966841503) (lf 1144037459110920244) (lf 14966841503) (lf 14966841503)) (node (lf 14027432081) (lf 7453232280287582666764) (lf 14027432081) (lf 14027432081)) (lf 17249067201) (lf 1035953265466703883)) (node (node (lf 11879702699) (lf 8043699256020504772672) (lf 11879702699) (lf 11879702699)) (lf 6510321741) (lf 3350935) (lf 9150620972045170425880))) (node (node (node (lf 581639) (lf 8412535047308448284716) (lf 581639) (lf 581639)) (node (lf 864796144030826654) (lf 1008918473831350348) (lf 864796144030826654) (lf 864796144030826654)) (lf 13355938164705535475786) (lf 3506557)) (node (node (lf 1220629) (lf 1035927976698888244) (lf 1220629) (lf 1220629)) (node (lf 981896882577490058) (lf 1130494776270176282) (lf 981896882577490058) (lf 981896882577490058)) (lf 8121147495) (lf 1116992772475125814)) (node (node (lf 8338730055520019054755) (lf 864791191127326774) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132995624981) (lf 101166210138134) (lf 51132995624981) (lf 51132995624981)) (lf 3195149) (lf 1035911484024356888)) (node (node (lf 26941055115281) (lf 8486484164185122619456) (lf 26941055115281) (lf 26941055115281)) (lf 12913288357932668928030) (lf 3490125) (lf 125351036878888))) (node (node (node (lf 1155085) (lf 981879282807144492) (lf 1155085) (lf 1155085)) (node (lf 1153027620231119024) (lf 8486511196778003169364) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 17114718439) (lf 1116976278524854279)) (node (node (lf 1253525) (lf 119852807815220) (lf 1253525) (lf 1253525)) (node (lf 112713566560397) (lf 101166210785318) (lf 112713566560397) (lf 112713566560397)) (lf 206716307161204) (lf 112157300195339)) (node (node (lf 126455515504802) (lf 9150503894947532996662) (lf 126455515504802) (lf 126455515504802)) (node (lf 1745049) (lf 101166479605802) (lf 1745049) (lf 1745049)) (lf 3195163) (lf 83569997676568)) (node (node (lf 417811) (lf 954875276826345544) (lf 417811) (lf 417811)) (lf 17114587295) (lf 3490139) (lf 126450682888232)))) (node (node (node (node (lf 548883) (lf 1026943867054456872) (lf 548883) (lf 548883)) (node (lf 136902151184567) (lf 1026943867054456904) (lf 136902151184567) (lf 136902151184567)) (lf 1035953273856082082) (lf 3391851)) (node (node (lf 1433739) (lf 9371900847131911159852) (lf 1433739) (lf 1433739)) (node (lf 117111747289283) (lf 9150612001129799385178) (lf 117111747289283) (lf 117111747289283)) (lf 811091) (lf 100059182432267)) (node (node (lf 120958896734348) (lf 1117009263874179124) (lf 120958896734348) (lf 120958896734348)) (node (lf 16040714443) (lf 6272586616372495335436) (lf 16040714443) (lf 16040714443)) (lf 1720444884563640382) (lf 119856096428122)) (node (node (lf 792728653582860428) (lf 1116992771199942710) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610245001371) (lf 999900283486847014) (lf 122610245001371) (lf 122610245001371)) (lf 3506485) (lf 8043699234030272217112))) (node (node (node (lf 1155205) (lf 981879282806980652) (lf 1155205) (lf 1155205)) (node (lf 1548461) (lf 8265096220299510841420) (lf 1548461) (lf 1548461)) (lf 16040911047) (lf 3424633)) (node (node (lf 1450129) (lf 9150620983040286703660) (lf 1450129) (lf 1450129)) (node (lf 44535120453701) (lf 9150621013826612281444) (lf 44535120453701) (lf 44535120453701)) (lf 1859763) (lf 136347495333899)) (node (node (lf 10625612834976808763408) (lf 126450951569460) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 6107603027) (lf 8191120057635816423436) (lf 6107603027) (lf 6107603027)) (lf 2105569) (lf 126450951569419)) (node (node (lf 11745452199) (lf 918839884214009920) (lf 11745452199) (lf 11745452199)) (lf 14832853197) (lf 3522881) (lf 94562832187432))) (node (node (node (lf 1179780) (lf 9371765739143089799212) (lf 1179780) (lf 1179780)) (node (lf 9371810785588483047582) (lf 9371972922318135263308) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 13355938164155175485482) (lf 3408255)) (node (node (lf 14295408787) (lf 105557948629044) (lf 14295408787) (lf 14295408787)) (node (lf 59928820162635) (lf 1130534358689366042) (lf 59928820162635) (lf 59928820162635)) (lf 7986798647) (lf 1144019866924613643)) (node (node (lf 125355869642914) (lf 981884780365283382) (lf 125355869642914) (lf 125355869642914)) (node (lf 12544308438262509879316) (lf 765696601867157530) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3162383) (lf 774702703623634968)) (node (node (lf 106114751783085) (lf 9150593972437638709312) (lf 106114751783085) (lf 106114751783085)) (lf 123710025195679) (lf 3260753) (lf 139646432870440))) (node (node (node (lf 11611021453) (lf 94565114118188) (lf 11611021453) (lf 11611021453)) (node (lf 5033746499) (lf 8486529211176512684116) (lf 5033746499) (lf 5033746499)) (lf 140203773452463) (lf 123151745089547)) (node (node (lf 10404368998033136959498) (lf 7114129460) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 990906280989769868) (lf 1130525563669954602) (lf 990906280989769868) (lf 990906280989769868)) (lf 2056411) (lf 1144026464867303500)) (node (node (lf 19864617001) (lf 954863183674900534) (lf 19864617001) (lf 19864617001)) (node (lf 16711950549) (lf 101166882258992) (lf 16711950549) (lf 16711950549)) (lf 3244321) (lf 8043600154838469885976)) (node (node (lf 169332575739954) (lf 112157300195400) (lf 169332575739954) (lf 169332575739954)) (lf 53332689952801) (lf 3277151) (lf 954875276826345512)))) (node (node (node (node (lf 1335429) (lf 1144037459110920232) (lf 1335429) (lf 1335429)) (node (lf 136352328261814) (lf 1144037459110920264) (lf 136352328261814) (lf 136352328261814)) (lf 1603345245797105732) (lf 3244399)) (node (node (lf 1695919) (lf 981879283881033772) (lf 1695919) (lf 1695919)) (node (lf 117111747289221) (lf 1117012562409242714) (lf 117111747289221) (lf 117111747289221)) (lf 2023669) (lf 112159514787892)) (node (node (lf 6375612447) (lf 1035947767908483124) (lf 6375612447) (lf 6375612447)) (node (lf 1712209) (lf 8781343810401557757964) (lf 1712209) (lf 1712209)) (lf 140203773386943) (lf 1144034161448697946)) (node (node (lf 1433647) (lf 981890277923422272) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029609626) (lf 882809992917844030) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424567) (lf 8412670144302153367576))) (node (node (node (lf 10000375941) (lf 94565113954348) (lf 10000375941) (lf 10000375941)) (node (lf 69823350956087) (lf 9150539935839179931724) (lf 69823350956087) (lf 69823350956087)) (lf 1892581) (lf 3539321)) (node (node (lf 1812111379) (lf 9372062976718496792620) (lf 1812111379) (lf 1812111379)) (node (lf 99739700883462732043010058) (lf 1117019159479009382) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 958565) (lf 100064886849590)) (node (node (lf 11476967587) (lf 139646433312820) (lf 11476967587) (lf 11476967587)) (node (lf 14295916691) (lf 7453340366678639755276) (lf 14295916691) (lf 14295916691)) (lf 3227907) (lf 136347495776267)) (node (node (lf 16040452263) (lf 8265096213702441074752) (lf 16040452263) (lf 16040452263)) (lf 1843421) (lf 3227975) (lf 1026915279751708712))) (node (node (node (lf 106507) (lf 8043645201829859950636) (lf 106507) (lf 106507)) (node (lf 175926223028256) (lf 9372062994310682837068) (lf 175926223028256) (lf 175926223028256)) (lf 7315693645) (lf 3539327)) (node (node (lf 954846693886673028) (lf 1008911876090232884) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 42336231399437) (lf 134701315817510) (lf 42336231399437) (lf 42336231399437)) (lf 17114783975) (lf 123154631229512)) (node (node (lf 125355869642884) (lf 1116992771199664182) (lf 125355869642884) (lf 125355869642884)) (node (lf 117112149942421) (lf 8191120065332397817882) (lf 117112149942421) (lf 117112149942421)) (lf 3293455) (lf 864774695634239512)) (node (node (lf 12953460909) (lf 9150611986836148224064) (lf 12953460909) (lf 12953460909)) (lf 140202833862863) (lf 3424597) (lf 954868679756480552))) (node (node (node (lf 13758734477) (lf 8043699245025388494892) (lf 13758734477) (lf 13758734477)) (node (lf 15235326147) (lf 1035944469642133588) (lf 15235326147) (lf 15235326147)) (lf 1958065) (lf 819749699509993516)) (node (node (lf 10403094669) (lf 981896874993221684) (lf 10403094669) (lf 10403094669)) (node (lf 5436465223) (lf 134703329247300) (lf 5436465223) (lf 5436465223)) (lf 2056413) (lf 1026937269984591883)) (node (node (lf 95669055742090) (lf 8486484158687564480566) (lf 95669055742090) (lf 95669055742090)) (node (lf 136354475966616) (lf 108864000524358) (lf 136354475966616) (lf 136354475966616)) (lf 3408169) (lf 8043645190834743672856)) (node (node (lf 11437512784544503578662) (lf 1008922871206674504) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1585320401323032608) (lf 3490145) (lf 1117004865827602472)))) (node (node (node (node (lf 1597579) (lf 1117019159478976552) (lf 1597579) (lf 1597579)) (node (lf 4228210715) (lf 1144039658134208584) (lf 4228210715) (lf 4228210715)) (lf 1099004218327990436) (lf 3359091)) (node (node (lf 3288473613) (lf 8486511174787770613804) (lf 3288473613) (lf 3288473613)) (node (lf 954875284410613892) (lf 1026943867457142880) (lf 954875284410613892) (lf 954875284410613892)) (lf 2056439) (lf 119856096297012)) (node (node (lf 4228112407) (lf 1026943867054456884) (lf 4228112407) (lf 4228112407)) (node (lf 12396644407632502292496) (lf 855774098549620748) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 9445881521099197104318) (lf 123154631311456)) (node (node (lf 7449485359) (lf 105560230395968) (lf 7449485359) (lf 7449485359)) (node (lf 6510321755) (lf 999906881764573252) (lf 6510321755) (lf 6510321755)) (lf 3440955) (lf 9150566928849641881624))) (node (node (node (lf 13221666949) (lf 819749695013699628) (lf 13221666949) (lf 13221666949)) (node (lf 140200686117039) (lf 8486484170782192386124) (lf 140200686117039) (lf 140200686117039)) (lf 16644882660) (lf 3391869)) (node (node (lf 10403094675) (lf 954863182198259764) (lf 10403094675) (lf 10403094675)) (node (lf 120410416439491) (lf 909804098395127820) (lf 120410416439491) (lf 120410416439491)) (lf 2007269) (lf 1008906381418037302)) (node (node (lf 12013854883) (lf 8043645207327418089526) (lf 12013854883) (lf 12013854883)) (node (lf 14698569923) (lf 8781559983183671934988) (lf 14698569923) (lf 14698569923)) (lf 3449251) (lf 1144050653250650123)) (node (node (lf 26941189365801) (lf 9150539929242110165056) (lf 26941189365801) (lf 26941189365801)) (lf 1826911) (lf 3162443) (lf 112155286732840))) (node (node (node (lf 1155211) (lf 864785693569187884) (lf 1155211) (lf 1155211)) (node (lf 869299194305118384) (lf 981901274113589332) (lf 869299194305118384) (lf 869299194305118384)) (lf 69826438324327) (lf 981868287690473483)) (node (node (lf 1253401) (lf 1116998268757737524) (lf 1253401) (lf 1253401)) (node (lf 100344827939109294114947140) (lf 16845832356) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023607) (lf 981896874993221643)) (node (node (lf 56628540153895) (lf 8265060179407863906358) (lf 56628540153895) (lf 56628540153895)) (node (lf 1827015) (lf 101166210138144) (lf 1827015) (lf 1827015)) (lf 3227927) (lf 981868287690702872)) (node (node (lf 1466419) (lf 9371981922920320254016) (lf 1466419) (lf 1466419)) (lf 14967070879) (lf 3359067) (lf 116553870278696))) (node (node (node (lf 385035) (lf 9150503889449974857772) (lf 385035) (lf 385035)) (node (lf 14161633475) (lf 1144030862041235540) (lf 14161633475) (lf 14161633475)) (lf 1712305) (lf 981879286095626284)) (node (node (lf 14832328845) (lf 112157300195380) (lf 14832328845) (lf 14832328845)) (node (lf 6375989323) (lf 114361558278224) (lf 6375989323) (lf 6375989323)) (lf 2105533) (lf 1117009265149542484)) (node (node (lf 26941055131661) (lf 1008906379203444790) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133398212635) (lf 7231889380094826070054) (lf 51133398212635) (lf 51133398212635)) (lf 3391789) (lf 918817891968155672)) (node (node (lf 105015777091751) (lf 1117009263874179144) (lf 105015777091751) (lf 105015777091751)) (lf 6913040483) (lf 3424613) (lf 1035944469373550632))))) (node (node (node (node (node (lf 286731) (lf 1026940568519524392) (lf 286731) (lf 286731)) (node (lf 1107989974287311014) (lf 119853881704520) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 15369789603) (lf 3408231)) (node (node (lf 1433745) (lf 8486457131592242069548) (lf 1433745) (lf 1433745)) (node (lf 55530505183301) (lf 9371954915616207143002) (lf 55530505183301) (lf 55530505183301)) (lf 974947) (lf 1035922479140667403)) (node (node (lf 120958896783508) (lf 1026937269984591924) (lf 120958896783508) (lf 120958896783508)) (node (lf 16040730831) (lf 828743704692031500) (lf 16040730831) (lf 16040730831)) (lf 2089087) (lf 1026940571136852058)) (node (node (lf 1351139265060642828) (lf 9371972910223507357750) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 12765561280206010400794) (lf 891813892429758502) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3391797) (lf 1116976278525247512))) (node (node (node (lf 1409392645) (lf 94562832252972) (lf 1409392645) (lf 1409392645)) (node (lf 172626681348122) (lf 139646433312840) (lf 172626681348122) (lf 172626681348122)) (lf 15504007367) (lf 3252619)) (node (node (lf 1187981) (lf 1026915280154820652) (lf 1187981) (lf 1187981)) (node (lf 12027628456416746422278) (lf 1117015860944126048) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2056403) (lf 7113965575)) (node (node (lf 35736342749209) (lf 125351439925300) (lf 35736342749209) (lf 35736342749209)) (node (lf 15101206673) (lf 828755799320117260) (lf 15101206673) (lf 15101206673)) (lf 2105593) (lf 1117018059967332363)) (node (node (lf 11879702695) (lf 8265060184905422045248) (lf 11879702695) (lf 11879702695)) (lf 6241820749) (lf 3375425) (lf 1116976278525526040))) (node (node (node (lf 10268844165) (lf 8486322023603420708908) (lf 10268844165) (lf 10268844165)) (node (lf 1144019871287656622) (lf 9150593979034708475980) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 13355938164705535475754) (lf 3539325)) (node (node (lf 46732801155093) (lf 100062672109620) (lf 46732801155093) (lf 46732801155093)) (node (lf 981897982089117834) (lf 1130496975293464602) (lf 981897982089117834) (lf 981897982089117834)) (lf 8121147447) (lf 1144014369366392843)) (node (node (lf 125905692565667) (lf 9150449851752004452406) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734814781461) (lf 909820588183601174) (lf 46734814781461) (lf 46734814781461)) (lf 3244301) (lf 83569997578264)) (node (node (lf 35737416605713) (lf 9150566950839874437184) (lf 35737416605713) (lf 35737416605713)) (lf 15101321435) (lf 3178833) (lf 126450682724392))) (node (node (node (lf 9887652990688889487364) (lf 1008900880974020652) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1153027620096901296) (lf 1008922871877861460) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 17114718415) (lf 1116976279800709144)) (node (node (lf 12416393365) (lf 123151745351732) (lf 12416393365) (lf 12416393365)) (node (lf 114912724033677) (lf 134702523793446) (lf 114912724033677) (lf 114912724033677)) (lf 25233924212) (lf 112159515033676)) (node (node (lf 126456052375714) (lf 9371864823832450269238) (lf 126456052375714) (lf 126456052375714)) (node (lf 2040033) (lf 882798996459388970) (lf 2040033) (lf 2040033)) (lf 3244315) (lf 1116976278525083672)) (node (node (lf 12282388643) (lf 981896874993221704) (lf 12282388643) (lf 12282388643)) (lf 9371954918371161129118) (lf 3539291) (lf 7114129448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035951066443415592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 136901614297241) (lf 1035951066443415624) (lf 136901614297241) (lf 136901614297241)) (lf 1876069) (lf 3441003)) (node (node (lf 1695883) (lf 8265123224305089069100) (lf 1695883) (lf 1695883)) (node (lf 125907840311491) (lf 9371972930014716657754) (lf 125907840311491) (lf 125907840311491)) (lf 811059) (lf 105557411659787)) (node (node (lf 2214846491) (lf 1144030862041055284) (lf 2214846491) (lf 2214846491)) (node (lf 14966972615) (lf 7010456379322219577356) (lf 14966972615) (lf 14966972615)) (lf 1720444884563509310) (lf 1117012562409111563)) (node (node (lf 846773498580123788) (lf 1144014369366818870) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410684874907) (lf 1071957877524906022) (lf 120410684874907) (lf 120410684874907)) (lf 3522869) (lf 8412634115505134338072))) (node (node (node (lf 1220741) (lf 1008900880973856812) (lf 1220741) (lf 1220741)) (node (lf 1564735) (lf 8412670172889455689804) (lf 1564735) (lf 1564735)) (lf 16577781959) (lf 3449251)) (node (node (lf 1712273) (lf 9371981911925203976236) (lf 1712273) (lf 1712273)) (node (lf 180325276262468) (lf 1117018059967381604) (lf 180325276262468) (lf 180325276262468)) (lf 1728691) (lf 136348770959412)) (node (node (lf 10625756950164884619280) (lf 1117019159478976564) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1745107) (lf 882806691430170636) (lf 1745107) (lf 1745107)) (lf 2105537) (lf 1117019159478976523)) (node (node (lf 12819226795) (lf 9150503900445091135552) (lf 12819226795) (lf 12819226795)) (lf 1810651) (lf 3547567) (lf 918828887084204072))) (node (node (node (lf 1245316) (lf 864785691287486508) (lf 1245316) (lf 1245316)) (node (lf 1144019320927797406) (lf 9150621000632472748108) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 7315742821) (lf 3441023)) (node (node (lf 10268876933) (lf 918839882200645684) (lf 10268876933) (lf 10268876933)) (node (lf 44535388921869) (lf 16443015200) (lf 44535388921869) (lf 44535388921869)) (lf 17114800375) (lf 112159514787912)) (node (node (lf 1026915284114751620) (lf 1008906378532159542) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12544308434414017740820) (lf 828753601236353050) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211535) (lf 8043555118842196099096)) (node (node (lf 11879702701) (lf 9371954901322555981888) (lf 11879702701) (lf 11879702701)) (lf 15101321423) (lf 3342673) (lf 954863182198259752))) (node (node (node (lf 13758505101) (lf 1116987273641525292) (lf 13758505101) (lf 13758505101)) (node (lf 13356277955) (lf 1026937270387376212) (lf 13356277955) (lf 13356277955)) (lf 1144045712428351662) (lf 125353654517800)) (node (node (lf 14698143899) (lf 136347495497780) (lf 14698143899) (lf 14698143899)) (node (lf 990904631520952460) (lf 134702523875376) (lf 990904631520952460) (lf 990904631520952460)) (lf 893021) (lf 981901273039798283)) (node (node (lf 1400875) (lf 9150539923744552026166) (lf 1400875) (lf 1400875)) (node (lf 15101239449) (lf 891809494249029680) (lf 15101239449) (lf 15101239449)) (lf 3277089) (lf 8412535036313332006936)) (node (node (lf 1387172460461703188) (lf 1117004865827602504) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 53332555735073) (lf 3318163) (lf 1008918473160097832)))) (node (node (node (node (lf 1597573) (lf 125351439925288) (lf 1597573) (lf 1597573)) (node (lf 136351858475160) (lf 1035953265466703944) (lf 136351858475160) (lf 136351858475160)) (lf 1603345246266892356) (lf 3285391)) (node (node (lf 927837191354318986) (lf 9150566939844758159404) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 125907840311429) (lf 1144034160576118874) (lf 125907840311429) (lf 125907840311429)) (lf 2007267) (lf 116553870114827)) (node (node (lf 2080595991) (lf 119853881704500) (lf 2080595991) (lf 2080595991)) (node (lf 53331750395977) (lf 765688905285763084) (lf 53331750395977) (lf 53331750395977)) (lf 9445881521099734106334) (lf 1026943869671735392)) (node (node (lf 3288719403) (lf 1008911876090298432) (lf 3288719403) (lf 3288719403)) (node (lf 9224362949183415074970) (lf 909831590682116158) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522871) (lf 9150539907251877609496))) (node (node (node (lf 11074117765) (lf 1116987273641361452) (lf 11074117765) (lf 11074117765)) (node (lf 8523341879) (lf 9371900864724097204300) (lf 8523341879) (lf 8523341879)) (lf 16711999717) (lf 3187075)) (node (node (lf 1812127763) (lf 864791188308672564) (lf 1812127763) (lf 1812127763)) (node (lf 113813212455107) (lf 9372063008604333998182) (lf 113813212455107) (lf 113813212455107)) (lf 958549) (lf 918834388870463542)) (node (node (lf 12013838499) (lf 1144050653250650164) (lf 12013838499) (lf 12013838499)) (node (lf 1794259) (lf 7453376395475658784780) (lf 1794259) (lf 1794259)) (lf 3252619) (lf 136348770959466)) (node (node (lf 16040583343) (lf 8412670166292385923136) (lf 16040583343) (lf 16040583343)) (lf 14832804045) (lf 3260743) (lf 1116987273641295912))) (node (node (node (lf 221195) (lf 8265006130714777223212) (lf 221195) (lf 221195)) (node (lf 175926222913568) (lf 8265123246295321624660) (lf 175926222913568) (lf 175926222913568)) (lf 7315693613) (lf 83565568262155)) (node (node (lf 30238247673875) (lf 1026926274868150324) (lf 30238247673875) (lf 30238247673875)) (node (lf 51132458688525) (lf 138000119136298) (lf 51132458688525) (lf 51132458688525)) (lf 2089207) (lf 136348770959432)) (node (node (lf 1368103) (lf 1144014369366540342) (lf 1368103) (lf 1368103)) (node (lf 14295802005) (lf 909828290133966874) (lf 14295802005) (lf 14295802005)) (lf 3195157) (lf 83567715975192)) (node (node (lf 11879686289) (lf 9371972915721065496640) (lf 11879686289) (lf 11879686289)) (lf 140202833862815) (lf 3473749) (lf 1008911876090232872))) (node (node (node (lf 7527046280383705464964) (lf 8265060173910305767468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 13624729795) (lf 9150621005030519259220) (lf 13624729795) (lf 13624729795)) (lf 16040730801) (lf 94567328710700)) (node (node (lf 12684845205) (lf 1008918473160097844) (lf 12684845205) (lf 12684845205)) (node (lf 6376005711) (lf 138001864130628) (lf 6376005711) (lf 6376005711)) (lf 2056381) (lf 1035944469373550603)) (node (node (lf 94569476931722) (lf 9150566945342316298294) (lf 94569476931722) (lf 94569476931722)) (node (lf 1794139) (lf 114361558663248) (lf 1794139) (lf 1794139)) (lf 3424553) (lf 8265006119719660945432)) (node (node (lf 11437512784544503578646) (lf 1026937269984591944) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101321425) (lf 3514795) (lf 981901273039798312)))) (node (node (node (node (lf 1335443) (lf 136347495776296) (lf 1335443) (lf 1335443)) (node (lf 3422904347) (lf 126450951569480) (lf 3422904347) (lf 3422904347)) (lf 1892455) (lf 3391859)) (node (node (lf 5435957261) (lf 1008900881645305900) (lf 5435957261) (lf 5435957261)) (node (lf 1026932878448541828) (lf 9150612004428334268512) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023651) (lf 123154631229492)) (node (node (lf 6375596055) (lf 1035951066443415604) (lf 6375596055) (lf 6375596055)) (node (lf 14027448525) (lf 882795696313892876) (lf 14027448525) (lf 14027448525)) (lf 17249067257) (lf 1117015860944044043)) (node (node (lf 4228243499) (lf 1116998268757803072) (lf 4228243499) (lf 4228243499)) (node (lf 6241869909) (lf 1071964475802632260) (lf 6241869909) (lf 6241869909)) (lf 3473723) (lf 9150593950447406153752))) (node (node (node (lf 13221798021) (lf 7527091331768779194412) (lf 13221798021) (lf 13221798021)) (node (lf 140200686117023) (lf 981896876067078220) (lf 140200686117023) (lf 140200686117023)) (lf 61030211084331) (lf 3416479)) (node (node (lf 12013756563) (lf 981884780365135924) (lf 12013756563) (lf 12013756563)) (node (lf 8043708269824413548682) (lf 1130514566540247052) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007253) (lf 1026920777309929483)) (node (node (lf 15235080355) (lf 8265006136212335362102) (lf 15235080355) (lf 15235080355)) (node (lf 14698569875) (lf 101166076821524) (lf 14698569875) (lf 14698569875)) (lf 3547567) (lf 83566373699608)) (node (node (lf 35737416622125) (lf 9371900858127027437632) (lf 35737416622125) (lf 35737416622125)) (lf 53332690034767) (lf 3260747) (lf 116553870114856))) (node (node (node (lf 1269899) (lf 9150449846254446313516) (lf 1269899) (lf 1269899)) (node (lf 9445602264933595545776) (lf 9150566961834990714964) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 61030076833871) (lf 1008889885857349643)) (node (node (lf 18143619768341) (lf 1144019866924613684) (lf 18143619768341) (lf 18143619768341)) (node (lf 100344827939107644646129676) (lf 134702926430270) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2039929) (lf 981896878281670732)) (node (node (lf 88859811120685952352403462) (lf 8412634131997808754742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 135254830104774) (lf 114361557975072) (lf 135254830104774) (lf 135254830104774)) (lf 3277079) (lf 1008889885857579032)) (node (node (lf 3691421747) (lf 1116998268758081600) (lf 3691421747) (lf 3691421747)) (lf 140202699612367) (lf 3391835) (lf 119852807815208))) (node (node (node (lf 647179) (lf 9371864818334892130348) (lf 647179) (lf 647179)) (node (lf 15235375299) (lf 9372062998708729348180) (lf 15235375299) (lf 15235375299)) (lf 17248690353) (lf 1008900880973791243)) (node (node (lf 12684796045) (lf 1117004865827602484) (lf 12684796045) (lf 12684796045)) (node (lf 7449731147) (lf 134704134553680) (lf 7449731147) (lf 7449731147)) (lf 2007261) (lf 1144030862041055243)) (node (node (lf 59926672416811) (lf 9150593966940080570422) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232909840411) (lf 7453250308979743342630) (lf 52232909840411) (lf 52232909840411)) (lf 3457325) (lf 954846689523990552)) (node (node (lf 855785096552530086) (lf 1144030862041055304) (lf 855785096552530086) (lf 855785096552530086)) (lf 7181475939) (lf 3457381) (lf 116555346772008))))))
set_option maxRecDepth 524288 in
private def p23930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182e30d86108c13186c30445c38c36170a2dcc61b0b7117fe30d85fe8a73192c29c46058c96182a2e7c64b0c0916962d285ce8bdf17bc30c456f8c2e15ba278c64709e1190632284f08c7b18f427846258c8613c2311c64109e1124e31284928c3b188c24945398c3a124a007c539001d14d629a800e997306bc0bc4049814e00b40244c73897231ca2cbc4eb0b2d0afe03182be80ef017403b42c180c60b02162c063058905e6030817882eb01840ba417780c205da28ec4eb0a39146627585188a2f13ac28b451b89d6146a1c9c4ed07250e562768394872f13b41cb439189da0e4220ec4bd08390d6625f8358873313b41cc4bd380622f4a65bc5230a0932862c5857f8c3615fa238c229031504162388504820704142818102986f171c18e426587ce0cdc1cb425d84ca13f412e4b49971207cc5a44be980622fa2079c55301e6021402640f39942154c02f84f709ea13b407980bd186e04322f6c05f024632ba2a9c02f09ee13d463f40818102154c30b85ed07852ef60308bbc979b00cc5e64cb5836211ba650cc61194132ce18284809963154c0404caf81623296182809698a7017c62980f28a9b0204652854c834b01840d280968587018c1614cad83ae025a655c09700ba0422654c4ed058f018c16342f387d20bca653c06d0325329631b85c70635328e03081b102f2008c276830d058d328627b84f50211327e0328108993b1534040461f8c7e187c2494c9b826a064a622c4ed093a129c02c805b188a2baa620c091188132662ae85668a77018429d4189826a062264bc14d02a2325609a818e98af315c040454f8a9e020209dc06102750626030818902ed324e0ea818e983712cc60d416b82d618c2648cc2f017a043212bc1c304ad302e01d8037021915de6058576991f13dc0c98191034a05e2646c23304a5322e326859b8c7e166a31cc1e1097218e2644c55d0ad9321e2e785a50a95321631685aa835b08cc62f413b827606b40bc4c83834e058a271c4e30af313c4315863f0c7905ae30d857902d532062c5861b0af131fe016810c8c73130c31c4c7d810a313a272c4b309c9177e31f85de981f10e44964599981e1662316c62f0c5915562aa808089cb1394196839f0c560d342e9c63f0ba531ee25c81e103dd31e60f0822298ef094c60bcc170b3131d6191848098e707840f64c6f80be31ba638c121049d31be0bb8175003e02446174c6d83c608dc11146498c9619246124c2b896607846154c6b860e025a634c02f009d319e090810698bf12e40f08c5e98cb00c40274c63815e0142630c02d186d15c6313857081b3010406c4537808214da62fc1ed180e088a62ec64b0b3118e60f68c2309c5151631c8544977f124c2788bbf0c39316e618850e8a831504324850e98b302040348c578a9a18dc2a14c55805a00bc08545518aa202022dac6270b69314e00f817898a300c40264c4f805e01222aec6270ab914de04085510a6e157406d483388ba20ca2acc6370ab1312e0208c4a8ad3185c2b445658c7215922dfc4f70b63063c0c98061035e14ee09a81788a6718dc2d8400381da15942b485330a76153c2df808100060ad2626c08503b5312e05b8c498102154429b855d01b1311e07180488aaf18e42ab415580c205525edc06317b531165f3835e98871934306c63f0c1905560d78174829b053400a8154988304cc0b144f389ee13cc275804f009a03a40428087015a099c1254c3f815a00cc0264c3d898630842864c3b8046052a61cc033179d30de053804c986b1324619c50d186319242a0863b8c7613c2617c4ed175f017c079424989862eba123c2490122091a2cbc52108ca146229fc53f0b2d30ae1118c2b0b31301e6038598827b04f409f84b097e308ac1dd8bf0985b304c610c6490a823082615c5410c521392614c06f05e1309e26284e0984b130c2874bf597ea1662611c62b0b0f18fc2c3453d8c5a14f42d58252984318a42704c1f862a120260ec1e70049306e26184e4983304dc0124c178a82169a60ac037029d304e265850e982304ac12a4c0f8a82169c12a45918c961642606c3f10ba618fc2f845898b120954605c53d0b5530263248c078c961612602c3b90a09300e0f7813989e204e42c44c0185520a025ffc1df02ba07d2310c62109252ff619284808bab18bc2ea4bfb89d6133c28c4bf98bca17dc2d04bf78ba2177632585dc97eb192c3144bf38c5e16220e8c1d903a2025a5f8c06f02112fbe115850497db0fc4316862f0be52fae265823503e92fa6056804897a309dc5e84be780c60c2413b82c697cb13ac2928be3845214122afc5b7085f185c2af44278556109c21784b097c3023c0124bdf896a105c5eec4f10bfa04e63178640826f04dc09c84b097b70c2c1634bd98626025a5ebc3b305d90bce179831c8bd318dc2f44bd587660bc25e9c0ad00992f460318309057d2f3e057804c979b02bc0254bcb89e2094c31e863f0b512f261dd822d0a092f1e253849904562f161dd850497870e84159845117830e0427885dd177f192c31d4bbd836205d25ddc4b309c6104c5dcc62b0bf718fc2fd4bb7874211645dac18309e215fc30d864297670ecc2824bb187420acc1c34baf89c614343148bad8c961922273c4b309cd2eae2598ba9898e13925d3c333066a00925d2c1e304620882270c4b309c1) (q (ReplayFast.packedGroup 6 0x35ec345461780ba006c02f817b0c2e040a5a3c17305662d1c5c94b7f9b0a1a2c6c383bb075e1ba45bf87109b2303140814b7f80c6018439b817316d70acc5b54b47968e07cc5bf4d8f869a36360f78d8b8b1e176a66dc05d0032004402f8cdb0205362619883969b0f08ac02e805f02113616115805d00c206426c1c5250a35109621284b099cf08a402e801100c2006c5f28ce7032136062298173044e111c305859e9aff1c5411b86ba9afb004400d81509a1334242234d7b8a06324e02e806119250e66031805f066e0f6c1cc4d79898e35e229fc53f03ed35962c78d649af307dc270853f8a7e18d2361c4530d8535de0f08c0287070f041c14d7580c6017c6b9c337072d35c611582609adf017402f83b5021135b602e805f020535ae11481d504cd34761968d1d0c4535a669e834a9acf12cc2714d658c6a13826b1c1a71abd30d6229845d1869358622981730c76317411041438282050c2584d5f826605926aec2c1058e0eb43924d5b89921432324c6490c5135665dc84e09aaf0ffc2084ba3850e0acc5d14d55896615e45d54d538622145a6a8c03b01a9353e2fa86409a9b01840d78096817f02fc5d74c49808231226a5c5230a2d341e20484db096130b61848d4a8e5f2fcc2d54719846e30b2384c3bb00ea043237bc1a9049d1a961fe84128d0f14ac282466187621412029c6870e12014c39786f70e32341c1ce80530e5e347c1b586a50cc11bde029872f0d0e1c241b9836d0cc21bdc1cf8d1f0d4b031c3524d0786c61bda343c687075e13b46a6468780ae015402c822d0d0e1a940f082270b3e15fc68381849a9b014c3978d45897635126a5c277055535262fe860e9a8f01d40c942a583de123c208429b8536005c1524d458a4e14126a1c0ab00ed350601c82e504e20a7269fc1df0b1e07b269ec5d90c811cce2e182de8dc718ac60d40538dc618ac0298c1b0e6533de2278cf69a77174c2fd8411091a0d2a69cc33106b134de11982249a6b114c31d8605089134ce26e835e9a631894305844a8af718142bd46e38b361b8a697c293083934b62ce8bf318f534ae29685049a530ef41c94d278be20fc2692c3c10709348e67985f29a43176431984e09a3f015c02d8cef065a178468ec5d50699346e24882269a33114c2254d17835e092a68ac62b09c133fe297850480a714840294cfd81a60d6267dc407080a0092656c31507e11cb61a680c502191c9619b83928dc7015c02c8cfa80a71c9438c83d100a5186e0e78cac80a7014c30d872c80a7014c2f385a30a3a08bc67e461b80a6178c30585e70b46015c02d805908b61134247822680a71c9438c805719fe0f44029832b0e5a186c3848bb10dc6343619183f88c370cdc029c7250e320f4467f805300ae016c68686f719de1c241c9861b01de344c28e4cef873e33ba30dc7250e320f4467f8053072603bc689861b0a2d344e2348467012e0c9c1fc4d1188d2025a687cc8504a9343639283610e311b063168baa8c37133c39786a509b21b0402b822f0c35342e26b851a9a13182c3124cff80ae016c1cd83a907623422392c72519fe0eec37184510e5934263848cef0ded1c9667f8d090e4a113c3964d0999fe13ac25e8505045a1a1c683c4530e5933fe275805700aa016467f839b07461bdc25f8505045a1a9434381e1044e34162cf857f030933fe67f805700b21a94681c63b03c231741134d0187b6146a67fc4b90d4933f602b8059044933ee3528cf983c2089a67bc05b00b233c267ac5e119e718b42704cf187fe112a677c32d070d31c60d78c7099db004c0a54cab87762fc41158caa99d70eb41cb4bd585860b1c1388bd499d315642a14ce7897a0542672c3b502192cde59e8421166d0f661ec8ce3866e0e42670c4d70a31337e19b83a9078e0e42294c4d90a2d09ee294850484f309ec13c84b0972f0ecc1744b4996922e5a66ec2730539336e06a8cd98772042266bc4670a2d3356196838099a70d5c1504cd19942060a667c2f70b79333626b852307a2146a623c0ad005e311a665c39d0c45332604a8328998f149428c4cc5876e141223fc47f0a09330e0d48125195d33060928bd884d709ac1534cbf845a064265ec3a709e12f660db8bd8997707841104c9d98e6301c1104c9985b601a2237c51508dd3226137829c988b322406c4c2b81b2326407644638bde118a322c64504892efe23c85048c97087c5df4647826e054a322c1b70a2d190e26b851680cf009c033463f97ba104231ec5dd070109d627885ad04a909ce13a8273096118de29184d707a2145a317c5910b09189e32085f507e118862e286408ae715cc21780da840f137410441ff83fe128c103411b8236312a001c05b0005186e2638c2a8c330ef462246178076052a20ac4b5082903b602b80ec80cf015403342a7808a0a9a0afc04302bd036e02080da856b016c15a406980aa01a2035c05500d507be25c81ee869f12dc1a74353896e0d4a1a8c4b706a10d3625b834c83db12e40f6434b896e0d2a20bc4b5082d104625a8410882712d420946118c5e18822cac62f0b2917f631785fc8bef18fc31e45c18c7e17022bec63f0af914d631385348b7b18dc64e45af8c6e16f22d6c5af0b59168e2d785a28b1f16bc2c745818b5e16022fac5f70be917962fb85e48bb317dc2ec45c58bee17122ddc5f70b75) (ReplayFast.packedGroup 6 0x38a62928e288183048c06044978852125a6d4c4591b511cc6290873097f7147c5fd4e2f80ae016467c4e2d884210cc0294e2b89721892714c23b1b29389e1178d949c4b115c3524e23834e05a2710c01f00260542663c4d7198d387e09981669c3b12bc1024e1b8626049428a83e69c330f6c3924e178a46146a1c5c28b1aad0306060838a97b3029c5ec4e1586620e4a709c40b004930862618c209c2314bc2404e0f885a0c42706c0c1071e2eba294c24b0a520912695c3b5045a34aa705c22b1c1314941304497893e125c25284ab027a069c0b24e07815a0142702c45508211cee26283fd0e761382701c3bb021938061dc83589bff0e7c196834a9be70e7c1968df2984330842854dfd8a7a139a6a7cd4f07e937ee24c849506bd37c60888df09bf3052c20e4df787760bba622c12f022202cc6224df580aa016c5924df38ba60d2a6f8c0a1189137be29085049bdb044406cc0b301b137ae27f810c9bd3009c04d80689bcf0edc19783589bcb0eec1ac4de38c62139a6f0c5ad04a5377e0b98ba49bbb12bc251835e9bb7368420b46498c92306a6b2cd651b3d37661cf8d7a9baf359463d4dd58c56161c6cf4dd389c214e431445b78b6e16d42178551000a03626e8c3ff089e104a6e7c3fd08210b961c682e50205373625e85049b97130c2854dc987fa1052625c07505e130962738629175a0ad61198c2484db09b415a4117822e312a6e3c3ad19d603ec1764dc58c56370e2c381ec8d331a642734dc18a5e2fba6dfc457082d36f61ce8c5a9b77031c1a94db987460d2a6dbcda103d915ce2b9815e9b6b16b432a4709845a1c226d9c58703dd36c61d785049b5f362c63d4dad875e04326d5c033009d0c4618882aa99af148466b446f8112021c2374d9589b214621c5c38b175d0ce619c827f0961363e1d682b907b1360e08b80b701be30aa2aac55508c135fe0958d1d9a1e139a67fc22d021233945f1c0bd175d2e4e186827f05812e46312860b08892d26302858495fb03ac111473b8c5617ec208473188ca1c7626a85168e2b116416e4711865e1c3626e84b08d73115435c434f8a622f8a152c289054a0d3c2468491082236840f742a58bae176c2ff858f05491bb61448d568dcf137436146d58912122c6c746d3876a0fe2368c4d90476360a361c337072230b41af46b9850e104235bc4451886142a35ac2891a7517162e286008d030e741e083808cfb08b403a818e8cf712e46cd46759926053a30bc6230ba32fcc0f6414f8bde1a0430b80f300c601842e8868b029e2dfc38886750dd22e4439b4675876e33fa0a7c6810ba219d430b814e8b2f13542cb4163845e14620a7c68b011a006c39b817302c60184338814f086a1cc40ae8b7a829f1b5c37e801d0022018400d87290542053a33bc5fd0b39174630b808f0106017400e80110cfa0d8c35a86b706520a7433b86f30daa1c0c370839f065a0a141a58b2f0ba217741c082cf173519de30b852b0cfa0d8c00e80110d6e0a74047808306521ad411584bb01e619ec33b86c30cf21b9c35c86de8cef19dc36986ed0d730cb435c467b8cf61b4437886db0dda0c5c1ce83f10be22bf42fb46ed978a336235cc3a3096e017402f86410bb2040c062834c8cfb1ad45c983bb07720e6c11586170a5613441de86b90cea10e433e851708ea099a33ec08d0116018c1278b490e1a1bb433e87151afe1bc438584b718691bb615986e107821bb2386c71d0e1a0f0439d4b9384562d9e29584bb0d7b03cc28246bb80c6017c1d783948d6f0eec35b46b9811a006c0b146b780c6017400e801108760a8417746758d02185c36285ef0cea1aec35ac3af1ae9053e0a7828916cd19d61b186748d2b353c1f946758cea1ae411586bd011e020c00e80110d6a1a541dd86b706520a74361c317050a2e6a34ac4b7073a1b0c02e805f0216031468e468181e61a045c986949b0b0ecc6ca46958bde1af46c28694972305cc1598b908927124c6c4c5d90695006602e80190022017c06a810a97271a040798b931b0b0ee467fc22b19fd2e4e34a8b9299570eec176469583c612cc047808d0116017402f822b0212040c655839b075e031434a81ef0b1e13c466cc4590dcd2e4e259805d00be1b0c1158cd90d720e8c32085d90212040c1d780c5172533661158ba980ba017c66c46818cea2ea4340867a9adf0ea46c24681898e08ac2f78dab0d012ea633a83b90966017402f822b021603145d486730d3318ac2c38c7a8c2f362430b8699192635ba67fc4bf19fd35be33a84c7045617bc6b786810cf636ae1d184e10c56174c02e805f0212040c1d780c51af619f26d4c4510d11369e22d85189b4b01740088061003605440c84da3882636862ff858a992708a46494d9f83be07ba6b7c05d00be0ee408580d1042d17be1158d6e8aab17bc2aa4d9d97e631ca34ccd890d32185a124c4b3046e09226cdc13918e536663158d978b0e31ca6cac06300ba0c8c1764d9387fe104a6c2c06300be0f2c1ca46e788a61b9a34cc22b011e0234045805d00be085c081810919560314068839b075e1a5463d858d0b1e176434c86db1af61b7a34cc4b31b091a5625986950d321a7422c8d1c9b1308441158cda9b0f0acc2224d8588b213c26bdc32d06992e4e1a6832d0d7511260b9844896ff018c02f83ab1b11185e5bf8d870c2e))) (q (q (ReplayFast.packedGroup 6 0x3d661dd8d449eaf0e941d188f29eab17dc32685109ea70c2c1604f5181d6041a7a7c0c71bb13d360ef8c029e933c4468f43838bbe0e0a52bc3bd0a3528e651c8a569a4f0cb414283171e9237fc15985d31e4a349a7a5c32d05663d26142831706960b747a3c5c30bad3d161de87309e873d0c22c845110913d0e4b18453107d3d066908dfe9e7f0a146ff4bed97da1382790cf2108b211444444f219466114c4394e959d2a3c8441a4f3d865a2ec252bca57074a0e745154a57945a0e8452b4df39be63c4279dc4891ad13ce6278858f03da122c2714f119e221144229887487070cb41c1489f913e11442298876913f291422c889e9e6f0f0442a4f3583be131c0fa4f3387460e7c5424f318386094a797ca85065a29a2796c3a31e570e7c4e04ea7924224944918ea7184139461cf8e509e530e7452f4f27864a0bb24c5c4c3098e13144c54f25926a0f0448b4f2386160c347524f2188b223f2601c4b9180539e673c82ee9e3f0e8443b4f1d8c7617745d84f1b897a37ba78cc58f074a13c278bc2931e2b09c416048b391661144229887e916722cc22c8a529e273c4c228845310f93c4e458845914a13c4644a8459147d39a619584911cd10de660d8d1f0c522eb41bc8ec09cd339a41ac4137826e052a787c0eb070d29761d1839d14b93a9628f8ea49e1b13146b34f0b9836370e5dd862b091e370a784c48b1b6d3c1e22a86409e0b11546b34f039b421a92780c3a5073a28ea77fceff07420e745234eff950a0e945204efd89b6102c2584efb951a0e7454f4ef9896615e277bc52f0da53bd677a89a70742270277ac39d074a2692779c45311213bc63118eef97e617f40f78eef08213ace2278eb29ddf0a0c06283589ddb368c63d4eeb86ca1e82736c235175639b431483eb175a304a774caa1074a2932773c3ab066200fc01d83589dcb12e45244ee383862f2a518ca5b074228c2770ca631c4a220a621c45d1d2e310c6ad4edf88a2113c5174edd85860b14181830d1c6e09fa76dc881073a220a76cc4b90bed14f629e84e09da3114c7684ed7898a138a76ac45b1da706ec2404d57889e35646ab4ed19d2e310c7604ecf88ae17da751c2891d453b3614486ed1b1336243004ecb864a30a61dd8c289d930e7c1d38a3a9d8f2f746ab4ec5873e0e9c47a434d818e0d32761c28906953ad61818eb48b5717f42d54cf399e63a5a760c45d0992142a75fc32d1ad13af61458d3a9d473a8c2eb834a9d770e7c1d1891094730e7c1d383a314713ae61cf83a3150d3ade0638d6a9d6b0c8c1614eb388a62162758cdb70d493a6e6c68352990700546414611874e3a6a1a2c4b7088a183c3058bf30c2218941a281ee9d5f0ff42628bba9d5b077c26685389d57113c2298830918b13144624d4f8256353a6b4c4b71ad137166e28baa8693138431585fb0b0e2b2c1a48c7a9d5324dc22e892e9d133a2446f4833906620e2753c92508ba247a752c4cf0a2d2e4622d8b909d4309fc7504ea38bfe355a750cdf905813a7e18a845b09013a760ef81ec9d37114425b86230bfa0e2a74cc6250c163a5a748c44f1d2109fe011801704fd37e604a80891bf13a5e201845d08893a56229845110513a4e31185fd1c0934fe05881da949334fc278487b9492115c22a887a9493229c22c8a489d23114c22888789d1f03146b54e8d89420e4a6fcc1db1d0509fe13f82711bf13a2e14e841c9ad71b546b54e8988ba2362743c451089e292a742cd3b0dc53a0e181830d0901394e18182c09a4b34941a8430988a2394a13bc27706120b023e6c7c70f9a1f2422e8d5a9d03113c2fb4dd3865a374a73fc3ff089e39f65ee84129b8b077c6e24e7b87fe113c5c84e7789d639da73cc2c7063e0bc2691cd2307e539de26b84b099fb00841634295876e0a5467e4e3d9c7a167273ac2290d0d39ce25984b51251342e2908d0a9ce308c46874e6f8a3e38c2736c2351a1d39ae00f802102f202541634e598122024c72c4e4b8042005c06a4e35897a01d411683bb1c96141423d8e349cd303140f7427b897609ea678c44f19e11cb639684e69ccf132c11a850c9ccb121c2704e4b897a01d411683bb1c951cb61dd862b0ba61cb2731c5250a2d374e20184c51ba539866038cba9aef12e46bb4e3b8806132471d4e5f8466306c5fa8cba97f32fe46774e5d8bb21802611cc7b1846306a72dc30d03623962713c45b1c4d39660bc8023058d35ae270862b0b0e174c6b54e579b8a139a679c4c319e6183a72ac62b09cd34f669e83509ca7100c6984681865a1a0267ac8d311a2235446e88df065a1a042618cf49ca30cb46778bf70695393e19d8d329c9b0cec0614e4b977e0bc2724c01702a1391e29683f89c8b12542824e4383a6064a343c4bb0d0d33e667c8e41980e31ca71dce3b1c7f100c22e844c9bab37545d54d0f9a1e2eaa71ec62d183538ee308860e9c7312cc25b890c9c6f07547084e358836064a719cdaf06a538c6267851a9c5b322c2864d6b869a349624881ee9a3f130c27145798af2139a67fc4c3098e232a651c3b519fd1c6626587188717113c1c54bd980ba2f62376c44f0dd91c4625f87109933027c64c4c4b873a34925f3c3bb18952b362978d6a9597113c6ab4ac9846a304a563c39f1a3d2b1602b84ed00b62b2c5f38ac900b22b1c09d8ac519462b34252849d1c59) (ReplayFast.packedGroup 6 0x404c48c8ff19fe22a527e6d019078208dc7e65019846e25da80bc1d5032540565348a47050a284a71dc2b31c75404e7898fe90782316c24584c91ac22ad2808c59b197540161058374968f262c5a388b4931722cc4c54fe990fa225c4458fe92009403e44f8d1ea01b3b0441b500b94d2291c4918a13150a362e1428d8b18e5402648c8897200f3fd454a50058bc221ba2c4c58903d9400e44a845d112538e625c8e38a0030c8c6a14ff798361a643148635175a16b479887cc9f870b344f0c9e11ff205cc4ef4ed1835a3b02753cea711693a2660d8e89187933d67688fc319e93f3e7fb888a9e4b3c944914fc598e620d24c8c23113213cde51c8fc49c9f3cdc42b40c3895a12ac0618024976f34cc10a48af9d7222bc4598ef9176d25161198254928720dc79887ca90773cc43978c7288930ebc60d8e4f0c560ef42cd8fc907260ac4075844918da250a224cc1b0c5618341248f43128a112441d4ed190be3f3c4ef8ed113b50cfe1d7833e97c30ef4612433f867e03c45f08f53072d3ffe6128ff897c30ebc7e48393058203c45f04ffd848e387c0dc809707ba3fee077839293bb277454c8fd914fe2aac7a58ab89ff3139c6108e898c56365c7444fc79d060b0a792cf250782117448a4fc59f8a18e47e3453f898614fc60d4ff7937a29ec4868ff582e639825a3c991157229545a38a989f07136c60e84b0986308cc61848df91e237144ab44e398e6237a242ceb91f06121424484e314fe0cb454c44e389ce138c31584530ba629f46ff8a969fe7243c6ff891a9a9f0e946a74c1784663cc460b82249fe307846b04bb79d4e29544f1893710422a6425c8bb69fdf0cc47e44fed9ad20d2c22985db12663e262c78c729b7308cc4de49c189ce18ac2e98587187a30846dc8f891bfe08cc4e04f8998e624126dcc3c11b7208cc4d94f839d723e2455c8f8314fd3e2625984e71fda18aa75ccf891d713fb62e9834b0bee114c53e4fe7810e02141254c35846630d27c1c4531ad13b060b989329d4f05cc55c4a379d4e28dc2fb4dd38966374a288c5111841393e6128ec09317262c2714c1d83ce3f9a35bce4f183a1c42288cc250a210b3645782cd0a223094458845d115914467c1885c859b3084458887d115a14444508f130806132416686b6915f228c45a88af116628dc7864493916222b441b88a11116100c26481e109723e142494feb866e3f227f4c8a10782225a7f3c1e900493f9618283289fc706d40b249dd93fe28545138a2913e223c425b83a308a23ce2288c50b0a22132411989da8ca731cc47f42cd8ca617d45d683a507e20c5c16689fd096e18ea4d8c9b113ba278a7f0c48906950fd609583a507e930c611b894687eb0c5c1fa49e19862278461081e111b927860f08e889363278c4d889cf13c23f7e25983a508a2138a645c2330a1e322c1124ec19842192411b8943928a11744a14c319fbe277c46e89cd13b626bc25c8ec1074a11446184fdf98363f7c3154e899d12236a7efc59b044d28de1d183a5146d3d2e2288f4a9fbb0c5c1574d7f846635fa6a0c3651a813f6e26e833b03d212c27e3ca391f8e27327ecc9011cae29527ebc075195538b61198e2d0449340e25c8d029fab08cc61e4fc79f9e3f1a7e9c23304413f4601e80d49f9f271c1e089cc9f9b25dc4b2896f12aa17844bf4fcb975e040a7e4c3af0721398663982331cc12fae0f1815d17d53f1e4d789c7137a17844cf4fc591aa233446988cf11a20f042f04e5783c2395a7e1cc730b1e18d42708c1b13bb13144ee4fc19b3213827dfc06d031d08d611a8c3c97b708b403681d3031d0ade5eb8bd5056e2f6a7dec2891d8d3eee6ed81ec9f730ffc35c4fb3922e3ecc47e4fb792020e8448d4fb587fe11126f0c1c31bc13ece1d084e29f630f443984d8b9b1637fa7d7cc8706393eb67d6839f074228d27d6ca5f074e29027d5c2871b7d3e9e1458fa69f530f5428e4fa78512279a689c523076a344c28b4fa58806111a7d1c52f04c530061468c009f4314bc0e882669e3b12d430b4f0987423c72709cf09082510262048e129f3712d47cd4f8788ae3e1a7cfc4b51e713e761b2890a8a9b028c2a64f9b88ae347a3fbc3a30fed3c2e26184571e153e661418db79b6e2b2a7c3c4b50c4617f45f98c7b03da03142478f8706b13e2e2278f8a8afb15f42d44f9788ae113c4584f9587821e727c9c4b50af13e46290851a9f1f148428c4de38bfe378a7c6c5211b292ee65dc84e69113115c22788889f1713845dccbb91b2518f631e85f89d733ae4535407380e6380a7c4c3a3073a29822f9c5fd0be52ede0e18bb69f0f0a0c2084f8587463b6a604cac918123a727c1c45d10b53e061ff84469eff0e8c1ce8a589efb0e8c1ce89f29ef70e8c1ce89029ef33a746d08d929eef36dc6c94f7582ba108a7b9c3650ec93dc65f98e9c9e9b031c7a64f6f8512238243dce9110f539fe25a8e7e8e671ccc2f14035806a035274dc0c71d353db604983289ed7116c1de8ea49ed306c46634f6788b608bc5fd4f658966347a7b1c30b05850de61bc8cf2981b0ac414182e88d2b04ac34a45e1850a0c5c6068dfe8bab17842ea8dfe9ec300e40854d8d818e36346ec4d4f862e353a5d8c2b317620e1424683bd088a116c7524f5f875e35127aec2851ad130ee01f8c3b05393d6e0e381bf1961)) (q (ReplayFast.packedGroup 6 0x3bd40dc88579a3e194e22c845313590d5e0c481811a4e318478b8c411d0613f41ab810c8c9f08cc1b288990436091c5b8464d91ba217c4e689af068b12e463984591e310b16069810c837321444278fdd10ad06060dc8e3903022ae449b88b514fe194c5554181858a06e40c48d2718c210d40c082ef0562124c71c8fcf068a16541d1864d125e30d4499464d8c9a114c6cd464d903e138e119883a8927217c41b88ad116208cc264845d065714346cb864c830310d416281b90312318425e82830832106c14b828f0926138c32782b11c723f3c4578595074606047f6832b092233ac0f680eb1d8224c2457c9df11ba2734329c45318e60e8c09c46218c42207a327ce391f9e0d142ca83a31fda12440c081ed126618861198d608303163c2c384f10b52114c0c0881f045e3cc22cac9231fea2a9a0c0c45312663984119818116390d164ef88dd13b6114c0f084c9080611741a244e38d16217c3db88ad116208cc264845d0a1a193c2ca889917d6212a249c283037206242498fcf1e663fb41969009138d124e4458897065a124a162c1b9031238e4789848509e2160416289e3116a208475381c30305127e27e810c859b08cc79842c5858a06e40c48f131c7212143118bf3086a349c45782cd06563f3c329867b1ad20a1447742cd859a3c4c71c84850c7631747e48397077a03ac7e18ed11a6d12162428a69074a28d2242c3a3074e291a166cff105990b160dc8f13031238e46938c61056209fc7e68277058a3d4c04a8093061a0c0c620824b090213f408480eb071e18842428c3b1f9e127c5db84e2893f38e480a83a31262188c6ce8ec0890b09fc1628d271ea610d4242849e8c43222c450887d10de0a14310448598c206246938fcd061a0c0c620848109fa1064242810c936303ac6c84621862e0e8c31082dc926333e446e8c170f95138e5ca8b9d0a122e7a242c41d007a3cbc74541b98312349c63084bd09ce18ac2c385d30bbe28dc0dc848512620bbc14782970832106c6ba889909c524c621a84e70c56161c0dc860d056231cc49848038746200a271c247042a138c5b8489989da3db2242cd2718c226c41778283090a22624d8cd2718c20ac413f8e7905063fcc24280eb1d1d06e64e08be118723fac61c89c1146e062421a89b11a4e318461682b919ea0bc4239832509ce18ac2cd849f0d760cdc3928d3301d603bc1238e1f012e06e40b78d36893f107424f86c299eb28dc61c827f0d7627040c484bd052e106420d84ed1eda091c10a823316e130e651b8d2718c233d41778c3905d935ce119822299eb28dc4d88d2718c209fc16380931d0613f40848c25975e02f470149c1946e062421a8d2718c227046128feb077a3fe2612c189086a3fe41de8435185a31840c48d27146e2704273862b066e1c940758d331fd12706273862b0ba6161c21a8cf505620bbc1418c251ff23a240f6850909222702612c8d11bfe234a51bc189086a22bc7a48c2511663fc4273862b0b0e12cc51b4c259e9206244578c25031210d47a48d27115e35cc0758ff11f853d260c488af09ce18ac30684351362349c63082b104fe3f3474184fd1e9224c408680c50d313d267a98f49021a03147e2c23309ce18ac2c38c3d1fee3f1463988329fe73fcc6c88c7a913322346ff889889c7138c1188c7311953fa62cd858718da31cc45b4d1987460e944d141db810602340ed4931926224d441c840302e634624d8cfe9136206246208fcd086a12cc45784e70c56161c61288b31fd60ef451bcc73146d30966128ff1877a3faa7f4cd2718c211f461f82f09edb3074386c3370e1932462828c91021126c60c48c41189a349c45784ed1f9a26c4132c265072926c60c4843513623db44574fcd84fe0b02620c09518813db60758fc3077a3d267a483371f9209dc6994f49866e1122457ca39115d3cde0b982209e2302147b64edd838605b2626c0911899349e1dc8189076a0eec1d7839b115f10d44578f370466349a747c88d19de2262620c08903b506262978189076a31020c4c1890a5e0ee46204e3b84fe0b1a64cc0291931310625e822b0d790626297822b097a062435e45bf8b7e098a5a3c13502ed0626630818906ea08ac0ea818f0a5e098c566820b18e2039c0814a85810e02544eec3290901262e0908bae83130eec1d7839b1c7614bc1158c611c7233b40c48d51086a262c130822f1509262e71c83bb075e0e6c1058b47131627725a3ce3907760ebc1cd8f10831306241ba438382e633e20c4c3af077638ec115852f18c2040c6768baf0242098c0c48edd04c238e41cd820b188210d45a38435075e0eec075839b1d1e0e0c8054ced803e33b2747c3bb1c720e6c63084351d1e403a71dc52f045612f471d86bc9e5f09c420e4e3b87760ebc1cd8c610456405c21a852f1f9a09841178d279c722a1680d8e391a4e227c68f8aa711422a144914d279c723d247898fe920263fc46934a859e5e291c5528a8502e6078471d4fcd98c23f341159017075e0eec71c839b203722cc2bc89dc9f9b40147e64d27921a23fc48c8d2711dd3d2632483c11e91406600a80231d153f36630822b202e0ebc1dd8e39073610d4788cf111d1f0e6c1d783bb1f9a38e41c18d1f01d63c8474a8e8f02053c46807900a870738e47e68c1b1a3e18ac79083831e213f3671c8fe91f9a) (ReplayFast.packedGroup 6 0x36d644c86369b3b0f8c66b4d918f4a031c497431186220d7a6bac1e102e6089a6b1c4cd1ee935660ef84cd02ba07b421185cf0b09301625f822d18090e260f08c9c84fb09f41c482c682c7116c0b14d3b9a7634521f2c4d707ca146a6a8c285074e11547424b9f82ba2e7a69ac3ed0261349e25f84ed07561412661cea519862fea688c3c11b9533d6281818e8c4300b4310463d873e0cb41ff828b1c0a0acc31e4ceb9ab21bb2672c23703c608825cbc323172d06c60d88178968f13340ae8b4698ef2e941188c7699a31494410851a994b00c409b45838ade160a648c22b0211323e15883908447078c1114b0d80b2015c58640d5805e035224bc4971ac61072021c041008607e20dac1b502d1310e1d58e188bd717ac2438e128bd7370c2704153807e054a285c4c508ba142a2b2c4ed1ebd0f0e1e180ed0aca17aa328c6090ca130ee11481d51f4530e61ed8fea986b2abc22a8a50827b04f40b34c17823e03625f5c0af024a329205ac0b5021e03b25f0c0af07ee3f925dbcbb70b512f661d58e1497af08ec10b4a57845e295a5eac3a31ad52b265648db512892bf60f18afc976f166c63c4ba782e6112a5cfc1e303e92e761dc8bee972b0cdc1ed835e9693161c0f085390bee0e6c7344b4783c608c40fa4b1d9d6a2f5252ac0df1bd9291e03a8df6946f113c7da4a31889e3e024f1c4eb1e3527860928bd880cf026c03349918a3e26420dcc3a90371277625c8e728237015c08d45b7808216da08bc057022d270625a8ece9363074c0e6809692870ed44a189ad8a460f441fc499b8742188a4c8c4cf0a2e06dc718494388e618da236c4d508da1462498cccd064e208245ac4770a3922ce01e829c915f0f5c1fc489988ce344242bc2b9072120ce1ea8cd6904308fc11e80968f9b0f0460946b780da390a340c039007a040a327c05d00c60bba1cbc05f00c60e5a326c1e104661622310c0a700ed185e1cf83a70dbd17561cf8ebe86a3266c22e899c866b08ac67241cf865a0d420c0c62b1be63c820a4c331066a2eba048c18118c208b42ea81cf028e02445d4814907722e9c1ac80d118d117560c0822d18c2106c2d3cc3f032516560c981d700a1143e0868109017a354223cc99113c5024628783bb030208b463084bd0b2a051c2d3818f02f202442ea82f108f232422eac50f083616522d3c50f17a616560c0822d18c2064c0e781d7052e0132287c18118c208b42878595028e2f4c0c78179010e31422cac1cf032201840c984bd083211ec80c8c8f0a09143e1da84fb030208b46308595028e2f4c2874595830215e61168c610926144620390188a1f063c0bc8087012a06c44ee41cf8322064c20e81cf080e05e2286c9051bfe2442249c1910326073c0bc44838baa1a02195c23306550de60b98d3686af05cc0c141b9878e1c920c4cec512060e844794181886a06042968d27031231840dc832317ae37e45ea83c71c8d06e60c081b9116614b40c48ea106f2337c1ab437993c622d441089371d4e070c6688c7286af12cc72b8fb70af109fe2598f38837306240c0852d1d4206e4789849319be09fa1a2c17318e62d24223427f84fe08cc1ab883b123224bc47f834512650d5e3fa881d103e202c1a2c2b3188509fe4ef88dd13b626bc4e381730972117415983a11a6906e60c481810a5a3a840dc8c6104fe337c60d86350b5a18a45d6862b0b0e1f3460d862b0b0e12cc3298d1f18e6234c1d088ce84ff306c315859b098612cc28883bd1fde09fc259885b10aa2174428845106f106e60c0852d031206e47508cde84ff08cc61e827f1d2a20cc7d941b983120d142498e391f5a3c4c0dc84f10b5a0d5a1a2c181031214b47508cdf068911260f08d72868b130c25986391d2a347c7d98ec514620de4481427f984607844d88d72837338e446e89bd135e078422c83a70c2d060621a8189037206046938c61068a120c17782f100c609fc18183251cf20cc41ac8295019a1122241c8b30a1a22cc241450d955624dc52a84b90b29120e2598fd909ce15e431583a50b0e143a1a2c1b903020a0c14984830a1a2aac49b834514a916561d28d9a8a1b120c273862b0b0e3f64286850f98e62492286c4b308b20e942bc4483916a21fc451887109ce0c5c31885b9055d06e621a81811a4e31840dc829305de0bc413f83251cf20cc414a804c889312f40128407083a226423e8473168e3ff20dcc1810312349c0dc8449092619342ca848306620d6406282330a1e16a42d38587175a31ec49789331d52356a224c1b903020624693850d06620d640628621089208cc7fb44498c42349c0dc818103121434198835901a603345bf84ed0c9e09fc13b8f53004a112420386b68c9f0cc47f78397077a03ac4f046219a4e06e40c081890a1a0cc41ac80d3019a03145bf84bd0a220ef47f7827f004a101c44c8fc508911436286893109663bd442b450d915e393c28841b9830206240dc84930c9a1434241450f84663cc41ab83a50fe9143620c841b16fe0a6414884bd0c9d120e7898eff04660d5c2d485a70bee2eb424184b90a1a3c9428743578466250c79884b903c218820dcc181050606241ab81b91fde0ef47ff41b9837222bc498cc1b0c6a16b43148bad0c56161c3e6c2331e6231cc3e648af896614441198c3d20060f0478f900e8373306c31885b90966)))) (q (q (ReplayFast.packedGroup 6 0x24cc2df83bd04563af43558f411e721cc479941298b7e08ac75e86ab02523d0435388348253049c4908935078204a22dfcebd0b7e20d446389330d4f1a9c476845717be0a2468fc3631215231e2df883504563af42598f49124e115c4e0862b1a3e359c6138935098e24b44638f5188ca38a27a4c4df01223ce421a8f339e1a24b22dfc6ab1e823af47998933097623b42df8f0511f93cce799822f18753d0611584d71b3a30ec11e88210d6e14ec5ed4f39906a3a5422b83bb13c6249a799c64912693cbe09a81b099af0f7c66b4f2983aa325c80b46b58d6a3952693c22b0a5e349a792c22d1a893a3e1158e8e9e3f049c49083a31f393af6297822b024e24841d1839d1216349c48b4d47812210f20b0c22d1a8d05160b081449aa303147a84ccf8a1e064a610c3a71d79303e1d38f5c92630ff46b146a99a3a236a093c12706c2242a093c12706ce24ca093c93111fa23b41428c21024e1cc449686ab098a135c270862b0ba637fc48b81b901de344a093c93111fa23b449a81270eca1aa4499836f199e242a354c1270eca24c447e8d511e0a23b2157c4e91599049e09388db181e0abc49989310d5223f2782c43b0872249c35c892c981f049c46d82af1266303c09388db055e24cc49888fd11da1ae4353c43b124d049e09386a68d7312d41fe845517ba1ae2353c92d0d4e24cc496843b126223f44768927096a0ff422a86b90bfe1894354c3a706da242a353c935126223f447684df183618ac04885fb124e15561fe86b8824f107c0938f048253159448b4127926a08cc35386a90986192461e84e1060218d42d68d1d191a04a4093819d0aa93c6e1198d1c9e0b10e4499493198423432157c931055e24d2498c9311842343447e88ed0e6224b426283b10752242c48b82851e8124c661086ab1c8e0c8449845b981d606e2157cc1b0c6216e428384df11da30840488ef7124e343418a88fd050e0aba6a8c3a5074e24841b7890a8cc312fc3304d0d8a5a0ecc6864ccf9aa202444934c2198420c8c47e836712660f1c1e88917126a0e8426180911e0a249a610c3cf07a60d9c499852d1842333c31a85ad090206ec35581d111b60f4464689349843116c1b38933077a0f446108934999f306c1e889348c8f3b9c3234b49845214bc667473b8e760a0c613862b169218a278cc44f08ae21726d8c4b5096e27da669c40b02f121b601e8cd289a713b46d84203889e21b20ffc4d3041a38a411d8439040607fc0f38fe29e2f209c21d8869018a31ec2c585ff1ba221b230fc1e30c3d37e625c862509e217fc2c78df89e13115c2fd85871bf337e42094ef584663d9460d86490c6a0fac2d689449da30744767c52f09f53b1e1458ec583c23eea760c44f1f793afe4108e7911313ad60be8b649d5323a44708ea78516238a750c17d16c13a3e10582609c9b135428d46458c8a146a4d0c231046e2682169c2cb05a6189a707c45508a22ac26b8c2291a4d2ece26b8f8e9527116422a8890879b0f3473d4a87824a165a541c52d17651986296866094170a2c702470b94161c2c31b4a61845a041a505c4c30916121c5438a83151e246c0f6858b0bfe10545308a0a9507130c262843515251c2e38584c3098a2a4c54b84350986246c547844f09163dda530c28906c22982385c4650e1525d617882ed04e20b1a385c4c515061314263897507a23334121870b0982344a694c5311ae1333e0ea825e8dcf02441d784d71c320f6c29086430a3603bc37384690489320e0b98ce498d731b411b80eb1a521922583c28d1c0116f67998f2914d113ee1158262893f13ec24f45b785c6350c00b8e528ae7028c66743c587da0f122b8c26f1c1d0a9e05882a68aa307a47264537803e05e2153c1ab18d507ce2db82a6800f0684003415f855a09aa08ec14302f1002e13c82aa800f047402081f3000e154429b85710016057a003c005000e15ca0cdc0ad012d044e089819b0b792c16641804c84fb0c2c13e40e9960a03a4583442b9a5a31e2074c0e918c9109621584249d1708b4036810c9d133cc439781ec9967148404b88991966335a742c45708aa21fa188c32f062130c611989d488f330c423c43dd87ba39ea741c3bb05e139ee1d78ffa9cf314841f24e7387760ba209fc023027e40641514c878a8e157452a4c7f990e12fc73984ff0a02075c63f804c9ce7039406a4e698976086c57a4c878026075c026431b990e0c6a624c2710541003662485b7001a0a9a727c0c708ae0a9265bc0e918c52fd663d88e68e2f115443041538542008c0a94707802a008c150470388a23c22344c44f08ae1a2200dc0110036054430b46f197562fd45d246e19b0a1b8438b839d0e0d1b861db82930c9d1b7e1da8cb68db71b6c370839d0dbd1b6e1d083a50e05185e02e8061197d099630b86f107421b6a045c4ed011e022c031805f04c9390e25a8e7a811b0234045814f048938c611684929c3f008c01081ea9c2b0ee411589e2834b113c7bc4191832206940c94e1389de17aa65bc4eb196d16fe116807503aa14bc2df8bc8993708b403a80f101de00947098c9b0cf9384e0e689b105720e4465782ec95c30ae41e483908c870f6c3214ad988aa17aa2e2cae108fa2b62170c45505c2171420b4df9891e07b26fbcf890c0537ce2628fc09bdb115c2f54dcb87fa18fa6e1c44f1d8d) (q (ReplayFast.packedGroup 6 0x21a477c863d88a6286230ec1a5098314842758bc9092a31fc1a4c1610cfa04d609a81af82f206c40d78518821708b403a8a4702160ac47874309834a36c418484c10406187450488e50e16281c1a4867a8c3b080c30e457b91fa15ec678461d873e0cb419185211ad20a0c73982b11782145e1de86d28983280c50d88e9073e3adc1b487808407115c1014309834a148419180750da60f5c65142d39efa19ea10fc64b1ba106966d884eb0a42087c25d8309034a27b44f389e513d20b4c4a4820d047638242818bee85a70cb4169843913d50b4e31e83ff099a18720d2c21f0612145c4f989f713f60694714843905a627e20d2c94b034a238a184cdb10612279c4f289e913da113c1cf84c08d9f38940e1864b9be2180a260c62317e63d2a184c21f1b62145c4f989f713f6192c4c982b308aa0e841b5877f09820f444fa812b0c4a18ec18482750c16177410e89268c9710e44fc44c189823a9228bc21f1b62145c3258f3b140d192e1458455074e3d246e58439143d145e501832d0a2e1cc41de8bc31431145e501832d074e285c50c84030a2e35ec7524517856611445c8421f9b62087c28b89e48c7b0784470461d8a7217e46e8451793ce0e7c4f486cf13de10f43988597045e04944f6844f0c7631746b3848b098e08846b0894902de21841208933045a186c7df8096870314ec0c742d393f60acc22a845b146e183c2fe86a4843f36c410f8a0313e63e9c1d38dc3140d087e6d883a10c96115410f89fb13fa0acc32085e51dae27e439883bd070212246b3421f843e1cc41de84550c7a1cc41de83a1144a0b4c7d88a10843f36c4290821e8983116c721421f865a0a2c22a83a11ea60acc1ff863d159639941de85f90bfe116c28b85dd0c0a130479e844b043e18727a9cdcb143d39961598e648c970e846d889f714360cb450c845105661c0c5e183bd0e62285c26284030c960c227a5cc7311c13d2614582b30c7a3dac7324f3b85160e9c6e14f39976239526a5c3cb1a95382e11d8e0a9c9b13547268517045e116c110848f088d3cce2988f1f8456099a782c52f1809375e0638dd69b0f11446c34efd88e232e461d4d39875634e2761c0eb1a453afe2288d6686a711541a94e9388aa0ff47494b7996ea10845bc4ebd807a3d82170c28705c104760d7811c9c67078c0f088c09a7b13a45b64139827207bc2488d3c8c5f13bc71941f98c5e07e273cc2431cf13a8e75f8821176539965658d49146d38760b98a9c9be316041ab4deb8a0237aa0f9c22d032500361228e63049d0026006800903e52c4602a805b162100c60188150806f00dc0a84d0388aa340a662c4bf19893206640816c9953048c1858c2f004232a26d9cdb3149611644544db388ae115443e4daf9f2e22a42298aae9b3b3c0c6394d7b877a2f0a6b8c0eb174917861e085e09ab705bc1124d53896a370a4bac50312e9166611885991a45343e0638d3a976f135c1378c190555295e2458db287e717c42d4812b1822295c1f94ba5976e09521dfc23103c62eac6878d790c5618d406f8115016629542cd85ad0aba2e9411182530ada01640cb8d83014237c41df812e849701740c641b7836e092a642cc851835350622785ea9a7736bc6ec4d238462088a68fcbad1ab534760f089209843298c2278a66834301246d58c6305e1067e0d0819f16f50476251849b095212bc08e4c1987c6354a5d8c45518412e7e1d18ec286af114c1ab433f803e0cfa35bc22b0d6d09b617d826c961b14bc6b8415f85ea057a385c3e90e152c160568b0495c30394627493587522b82238c1d508e124ce26b8d9c925b0154586492787422ec2490c44f1eed245e1d18ea2827312dc09c433f80260cfa485c4531eed23f622b818491db08f47b445e187461782386c4ed0e19236e1149016918f0fa47c24835873e3d2a3e4c1e71df91b9e0a68151026a33d201dc03b18311ad66a080488d5704846a646a989423872353c0d3019a10222ebc1b302d10d4e1d2828b1a750b4e259832d025319042ea85e505a60e02093c6a71266049c117835302521aa2093c5d7126a135c29083530d4e24cc09389210b2e146c49683bd07b6131448b839d1a45175e09488db046604a446d86a7126634741a9c8ed024e2484373890b07461aac49386a71266175c1a988fd08aa1ad22ebc6ab124e1b9c48582890d4e24cc0938921106a115c3e4435385120e8c38480c506a6175c2ec85ff0c66399420a47c987461d9679d8d668dcf04a446d8127124204ac7b946ab918e177c2e9812911b6049c490812b0eca1a9c78f8365121610d449686ab0c6618d42fa85ad173e148426b88ed0dce245c1968dff1af60a0c14280c511fa1c2441a8c9b077a146c1178f310f91326e1f88381062a0ac47394b9f8d4e0242463c62b0d5610d449646ab8d4e309c49946a78a4e23b435388fd024e24841d28f048d4f347c476843b124e0eec25d812712420e8c14486a708ae20d41168075179215942758917126a37fc24183c10ba60ac42f88cad05d91a9e21d892711da0a240938921074612d43128d690bfe123420845bf899a2e7a094c5bf077a08ac2978ebd024e2484355812912661a9c49a83c1122e13b419b8feb075e0e4c6e68927118e20d4799845511fa01d415d8c9b202e00ec3844f339d7a3d92463cdcd124e3e6c49a46a78252) (ReplayFast.packedGroup 6 0xf0c11a836f042d0f0e51488ef12aa08dc2dc8c5e846b02dc4fe88ef141234ec05b81a51452046c47783b50456255411b80c5020e03ac62f411b816e046c50981a51452267c4aa8a1b11de08d44fe83c31412166409583650f0d0f0e1e08c08846b12d41d18235046e132c564863b18b6282462e83bd075e3b0c392411b816e286c11a8361023508d62278a24823702dc4fe81a51452255408d83a713de0c8c477852d133e255436983bd1811046e77288ee81af08ac1da8f331a522b3437b812502423bdc6868c9118aa350a05bc0b701ae046c1158235183618a45d683c3046e264c3e68dbd0a7d0f0e60d862b0a5e25444a783c309da2c34662883d129215061d289c08787253c60d8629175a18ac261894d10ce0f0468889c117da116c1e1883c846b069446f411b81ae046c11a8c1b0c522eb411b89930f9a14fc1d78c1b0c522eb411b89930f9a14fc315859b066e31aa29fc63911c90f0e18a8e368237035c05b81a512ae25444a5894f18360e8c315811b045e270461d883c823706944ab8c1b0c56166c4a78649077a0f044a683af0e4a03ac63c88b881af0d8405b811b046a0da42a0823703c60fa42598719183630f429f83bd0c5618b4180811f1dee34342cd83150b821dfc4f288e301ae115463c899b0785170660d862b0ba6170431c8ea911c237fc22a83a711ca192c16e454193ee0da426387811bae23a208dc1a51a26255a05bc1a50c7e1dac05b82350a82046c4cb8c1b0e3218a41e08dbd1329046e0f18bab1e36046c6bc862b01be35fc2c38bf48a830d8405b43bf8a82161211ac1a51b8a23c205bc76b098e069431f8939016e08d44cb871909c20ef41e0862b132a166c1d78afd0e4908d611a83bf13e9264e31c88e6846b078c2638bab0e3208d478d8d79023618ac180811501be35fc06b859b09ca0f0c6b943bf9afe046a05bc1a50c7e1dac49c84c7016e264c4668dd706d21dca05bc0b71b8a238a08dc1e317561c6411a8f1b1af218ac31a83010b3616b46728d73191a065c08d40b787d2078c5d58719046a3c6c6bc862b060204542cd85d31ae60efc05b8dd9078524e626381a5143a27fc49c8a1517560e8c3158d670b36270422a822310e227c40758e65845a370e03a83bb021124e647884c71bae0da43c4476b834a255c4a889391b8639944a78d7f06ca1daa732c95706c2370e49c8dc31172130c1b4894b1bae1daa6e1c94f1dea113c4a94dbd846e2eb462e8c13077a370c1114ac9878236f22cccac90b320ef46e1c0eb17b1046e050811a9b6314c427d4d138c7222e24d0c3a71ec9042e1dd810a8c7f18fc4d089388c7f08c411989568287050c0bb4311896a18fa0d2c1a506c60c425fec1d917f92e761ff84570b3a167c2fe857f0c16104447e82d50895213e290863d897e2e72188c3110a42069425f84eb17390c4631e8a1b06221e1c29081a509d6344c6d8845708aa21bc42789ee9b63284c47780d103c219ec1ce8a09066238047cc8a249adf0e944f7473b87fa1314259873a9a0313ac2908c048c7b35bc1888521034a13ac3c087570c7a1d342f584550efa213e1168cc48c7b1d5c6f687808b13135c68043119a2618f40d2884f09d614846028311133e21bc4778a1318e60784095858b0b12182c1178b991b2a289422d8da182e628c2188c4ef0bd60c42433c94f073a2532188c52109ae36846c48c390c860f6c15d84650621213e0d28d130c7a14844cc8a0d11d204ac1ce8a031cca254426c83db188636c428d437d86fa33c231ecd130a4206942758c050c7a370c7328457109e21bc72188669ccb266450d8a0d1c8704ac7384dc38c7a277427885f70b1e18ac5d58e9d11dd18f627581a50a4230146e182030c7a21a26e1c1a513ba390c2758521180a0ee426b832f1cca370c7c38ef911dd39964278f871199370e6e188669c8714844cc8951141a13646e14e178bf218145184ba182e633c25ccc99f04622552599c1e112152cbe59982cb97320b3c1658b2e97332e6416d8b3096672ccc5d082d51735023611d808d10412f5e27d8bd704cd38164c583e5175d37c66cf8dcb818a1c226e1c5f707e536c6075822f17493686473839d11c9362647383a511c135ee5dc81269adf0d940d24d1386c20692651ceaf11d5291e29283d704c607642928a46976307645c8c9331d45291e0e888991f51287e1178bb2940f0a2c3be44139bee104a500c7e303c23a2443441a5834a0ebc26b83db0e621b0a38bc4570e2d27b622a844f13d9249e4938d7493cf136470b82431a250f2e6b783cb066e135c1e68d12924f03ac70c486584a605bc0dd867c8c970ac466f4353874e0a2c1a9848709123624702430997623452169c22b1eb1069618481a505a627dc21c89f9097614842758bc911c6218443142d3861212ec0d285211b6213ac5e48367124e192c4328a0111ca115c169464b873e279c32581e11b1a0dac3a649e7904e10e422b88eb0c4617f47124927940621a4474839f0c7a19ea430cc731b423892325c457073e19ea30ec22f18f10c2618489f713fa18744318ded11c50c2630e83090c96280c50488e510ca280422b8f7d04fd192e0d2861d061236c4325470b88ae19ea325c64b04060e7c385867b11dd1c2e1cf832d0baa18ec31186410506177431685f5184e3e7c47388eb1e8a326a325c39f1436))) (q (q (ReplayFast.packedGroup 6 0x135c6b743439a6a283c26383b106ca0da427081e31ace18ac31489c90686212269ac4df1d56295c2dc49ab880611746b149a5897a1b7c04845b98b720da41d848fb88a226a2322cddf110516e61d8836511f626945d5862b0b36161c26f85b9135634d40ef8d9f1af235543c5839b07ba278c04884fd09ae19126bccbab0c56166c79082311a4639c42208d791b070cb46c149ab88a235546e28ce28b7321ec4d585b8929f08bc68548fb934a253c1168bab0c52164426384df13c60e6c21a8d6708a237143de8b4711f5253e1d883650b72253c4d5844f1b8a23e24d5c94f098e39cc74c8a428b733b7c6aa8e990b7126961d88365134a3a8c26384e11d023a5c31549a587620d941168dc1098e137c270862b03c63a0474b845113c60ebc21a89a51ba626aa74bc4b30bee39cc1d389a69d0326d47ef89a2994f0e946b346178c2e186c65380969cd308b474b4dc19a82131c74c89c91d7e26a26a0c3650761110626384b3088133366e08f7f073e2a02220c6f10882187a251c4a30362047428c4af796fe1b6a4a7c451074e355243bc3a710ed232e41583a3105d22de2598e8087630ec43dcce57024d1dbe26384e10c56161c272ce9d024d0ec64a783b109ce18ac2c38c730ea50ec61d8894f09ca139c31a85ad0ede395c41181c304ae3cc4646812b045e232c66688c08edf139c315858718e61ee2272ce57116d0ec61d8894f09be2bdc272876f08a2295c45d8eb712b1295e11689418776278a3b7c4df07623be4272c22d0736278a1d8c94f076224f44618ea912d50ec64a784e5045a34041d889411a821dba4a0cd01118235fc465493d889e2ee2272c94f045a137c734894115ee22dc49d84e7018e18ac52b84e5127a3a5e1d789e29cd3350445b4bb3809231a4086494f89be253c5d98e43928602425d9c4df17660dd2542c0d3019a33ea0b4ce2302d206d45424bb3865e31a46d58e00943f06ec23a8a1f04a506ce0b481b503662eca57bc22d094f0ee44f143b1876236ac25342a9855210f24a7ce991d56131c270862b0b36253c6e28e970ec2137c10c8e43123a2bdc1918dab17cd2bde474890711f20a6c1428af71cd234aa2dcc5b914c5253e74c8eab098e1384315859b1b8a3a5c68083611256253c48e4eab898e138431585fb0b0e374474e88d6894f19842538c6906b128c60b9845d14613aa60638698946728cc1d28a669d47114c428c45110a133c66b38e731e552126306859b10a621240b989c119e20e6c1be82b114293a662638f8a9d2f377c4184d359bbe20a23b2c3a7050a1d9260cc45308a220fa1e2c4031a6904fe17b83c4826704cc09f4aa981462aa2588c4d718310cfe010833e943b069450e43d78a460f5a583c05716210cce1998b0699370e7464d472d87461cb2739c3a31acd044e05081128ae704542b943c5822a0f1209fc015027d1b865bf86e09a6b12e47564aa9822a34d248bc44f122d22ce67584891d991e2e51c8ef8854700f4151435585120a1c3c54273896209cc1aa88b28a731b6c77c434389660ffc6ab83430a7129f655483a314f92a8653983a31541382e4b583a312f1375e44d83a311090df60f18ddf02e6089c1be89b29b833dfc531410b8506042a530c0d1077229824a4c3a310191fbe04289488fdb1fbc3fc83a50fd936f648f83a3121136b653e89bf1bbe2232424c849137d22d645a8262801b0c14183800c9303131c26289809b03100c6c04d73845624cc5c880851f4128be7648a2f074229624e4c9c9074626da6b7c3dd0c8b0f6c32248c5898e2312523c515148d350e1d28f64929716e44a58a42914721fc1d288a29a2712f46e04ce39eae24141d388f692e3259c1d3897092bb338c4ae83a712d133964be83a312d9338e1d283a312b1273e4e783a3137d323e19b835e849f021c0428089049e3b42424cc8f10a521166718845089e2122671c45308ae260a647cc831375283e78c8eb313a52226444888508a629ba16fcf4705bd27ae50783a513d5278e4f1809090b72764229885a98d70e845014c4991c20e844724c098156063a5fac3b71e4d1dbe4a08979130e35fc3b74bef81d601946484bed824e114c41548c7918e3b6c1cf888e95fb0f6c1d586c2848309042348f8c942b0f6c67149f5876a14c45f749f19d2e0ef464747fd901e0e8c3fe49ed88a2049a0dbc121036d265e60e8710932b137c0484993864a0c7c04b43d789b2090c1eb851a92ab11441598e98929f35fc3b0494d875214124a5c3a714c5252611583af01de315403b8c9087bb0cdc1ee493984563e8249ac3290162097246fc22b1b591fbe1d183a70fdd219e1148f28907b12fc276833109611f367078a4c8da71b4c4f68a18806f062c01b818e8ed731fc62647199d56049a369c9ed08a227a2325c4c3073a0f045f645c186621702323c6d1062638a231fc20b1c150f26639872f19190af61e48391126a3bdc15e8e528b8312fc27686468b730e941d18a2e8b330c8c0b08fd717ce00fc624453f91c60e7c472411b8376046a1c4c071053d046e1178db081af046c29780b7143612d44aa81a5145208dc265822b01ae284c1c48a25089e2b2450484ed1b7a33146b7863a8713286c47789fd07460e24385886e871307540d28a29046e14fc33e816f071114fe50d83c393de08d622a867a81af046c05b81a501ae) (ReplayFast.packedGroup 6 0x1874768442782f2109c0bc865310f6306c315858706c231cc41fc8f91a862472329cc1b0c56161c0bc85798af23d9463988f9074e241a2bccc1b0c56161c2a0c4590a7331cc47c4427914a21e443d88a7183618a45d6850b19e60ef415882b31fd622421b7c17906de14e421389410af2194c41f8ded0c56150448046539bda24922bcc8a31bf220e2213c17906de14e426184271e161582213c17906de14e460d862b0b0e109c2bc85eb105115e60bc836f0a72306c3158587084e130c65385eb105d14e642e8c1b0c56161c29c8c1b0c56161c261857908b2329c48e8e9d12f115e644d83a50af10dbe329853109be0dbc10b8add0c790dbe1b786538ca605e442e884d10a236fc429828b1bda2402426c84d10fe2234263830890bb24ac42dcdc5130d214e6f6890e90a317fc318883f89c237b467f465386c205e460d862b0bf6194c41f8f0b1b7e21447b788f290a33eac753483f983618ac2c3853908b23d9429c83a7129a3a744834653983618ac2c38653084e17ac7b2882b074e20a2329c8850c6721e41d3857990f63d922b0cf8b024d14e647c8e9d12bd109e22b883f08aa3a7441443f190a6216a14ccbed17710a4611584d2830308b43b74179886a26540bc84eb0a4230142bc417990a206040bc841d07e228ca0bcc18105320a444ca885102f20fc460e84eb0ac10fc633c85388303144442889a5132a05e412084bd10ba060420e8165080a12b425584eb1266081c2138d330a2a0ef451c852109ce1e2c3198635113e194c2fa85ad07e2287c60f418190ba214414184e703021e2a42ec99502f2136466b8fcd187121460bc899506d20f4400880830095194e329885110b92a16115820b04cd28ce2558a851c011bc614c82910de126960bc8995134a11d471442c587720b1229ccb7f0a7105160f38144934b05e426f852f0122257611d84fa908b08ec704417989be05e405d83438456129a0bcc0bb09be14441a1847102f202421a1c343108a25747a18ef88687137c1a1822d094e02ec1a185111df90d0e05d83430456137c2534343934a30ac4228a39098e12cc2708ef91aca18ac79085d314660a0c1a38342934b21142638e95134930ae1d780bb09da344a4d2cce31acd23b60f18226908b137c4d2822b017505e647681788a1b241447b88e7050a1432190c321108930660568192981b14b445a4a3394663c846ff887508a222522b0c4190e21118e2318560907f115422b883e97db115422b87ae97731ed422c87f08a3b1e741598790860f0c1c182851c959713ac6f7457d94962a341598aae8307060c2be8f30948b385c6e84a3f97e2025a439c3a5074621ca4c1c1731ac2058c68449318b7e24c4117845b198d25f67438c3488db149411e846c92db260c4b6897d06a6258a51bc28b1d2528ce790845908a637fc51f4a07866e39da4f3cc31156522ee45d8aae84ef09dc6474997977a055428c496193162ebc091851c92b70f8473d495993260ba24a0ce8512810ec61cc83b0929b25ac1d3895e9283293422c88aa917f2a4c51d477f8efe281c3c048bb82e622a2420c84114f50a0625782808e2f1c5c4f4845910d119e666c8da90cf122d6276894c911312d473e485b94c60a145214853850e0a2451643d38146001a1e7c3d3079e0742423c4070839211641088b485df0edc177403d807a0a820a9c41b02a5210e11e8cb2850312b4140484182e6222a2bac4b51d8105b62ba816c904712dc31285ff051210442468d6887a30f444f3476f89da0ebc6e646f199f6265a30fc75907421d722dcc5fb0c1a2b2c6068a368883341c2048f828763285470c82bb01e20092068c4d91f2102ee3dc83b106d2187c2dc84410176139c315858701a21bc41d1876e8de331cc45e40d18176139c315858707620a4c0688d390de20e743b7cc7311811bc663988be8c8b070c10f461f8b7202ec1d8836509de2ee470545b99a8216e430f8ef9088202ec26f84531082208c4a084fd0122078421a8849108e374c421461f845a16e422084df128116e66a08441017612cc273862b0bee113c42288c312d6372c6b5444181760ec42dc80bb0882350426f8ef908a230644ac88bb045a278c21a83af12c2256c0f08dd2888302ec1d884410b730d944ae444181763be4227845112bd0d0e1a1861e86fb28cc1d383a3148902ee05d876e86870fec20e410b9bb237fc062810a817711041d885b906fa0d94263834309c218a42c8862b0b36037426f836912821bc427e8091109219146b3859b0462348c738810f01751bc622083b10b720df41b28369098e0d0c270862b0b36137c4a084fd012221243228d671b8a2fb2322cddf118d11062dc864506f902ee2cd84c703c6348c22081f701760cb4615464589be295a1bec3b106ca0d0c37884c709c218a42c8862b0b36161c1be87191112077c6cf82311a4639c42208d8303ed0df61d883430de20da426384e10c56166c6aa837d1ce63a646ef889a86fb0ec41b4836506861bc426384e10c5618342cd86451cda0e746d68521109222041be8a588de316e41a183b1098e1384315858706ca0da46f88f8b0982131c2708629175a241c48e892b1ce61bc421f8e6686870ec42dc834306ca34d426f83691282024427e84351092078c263885319e2114c42d8dd310a9214e42989b51366114c1ce8d549093)) (q (ReplayFast.packedGroup 6 0x124a01bc43308f604ec01b42c5862208b4162804e86230c44207887b081317ac6bd4311897e0c4427683311a4e2dfc14a80bb08123e0c15d8c0088130c445bf8d2701760cc414a84090d4e03c42a8431190ae12ac1fd83110d4e37941418de308290c461dc8d850c9e2ea4141822d0d1214d41884857865e215c42ec295064a013242bc0f30772215c197829506a612fc2588f8303ba0ccc06284e70c5617ec2c381ef084d215e02e806305d914d62f5853490a725bc1d1897e90a30e844aa484f83c236da0a4c1e107fe03ac0a48d751dde167219cc1730ea1021e04380850489060e0e18182857f0ce415f459580921652426c087199121162eb81b517f511de23b8cc2880f08b46674147880e051c20e483f93fa0e9c4f74497897613ac28f8bc88267125c0998164826f0cc427684bf1dce04da41cc4b70972238a14bc99305e10a3e14782971839201653d83a3154d1fe640983a31001120e5f38fd705060ac424147f78fee1fe41cf88048fef0e743fb4803845a15923ebc22910891f563ea83a30fad1e2e2c585850afe31740c38bef18f11c761f086d08def0ee40698ebd1c011b9655583a314fd08e6115823904c11a7e55283a5149d1a7625a83a7146d1a1649183a31219194e4de83a3139901ce11580728c2b21cc43b88828a6b1a7c1ce869c89cb200c40a42b7864e01bc15b42639e5a098a24ec9250746243a235c9bb0746272a230c173173a35d2200c24313250b1603882c487c70a2414389a287bf004400e82a10c9d092e1d389b480c301841254353808602ea18ac4df06e90c2601982a085c3161c2cd80b684c726cc1ce89b483b33aec7bd890483570cc40adc3df10ad032e1dd822b1c063244065898a819f33f45d740438086033c0d5822b077614940ac8ce717ca01d41a481d30e12324405e82631042056a0d5c0cf0a4a010c1dd84eb0456141426f81d904ce085c0d58263011a01bc0738e0284c70f8c5888dfa849f0f7c235871c83b3033c0d581d9126602320d5c0cf0a4a010c1dd822b04c6056423a851882b7056428d8519024606ac6578baf071a0bb2067c043019e01d41dd8c9103aa30ec638867c82b3127472240cf8456010c26f83bb0a5e033c039814f049e0132067c22b042e098413386f718fa319a039c0cf00e504d60118e48816f31ec6a88c788087137c207852f008609dc3f78d7d03aa13ec11e823f0f1607542978cb3026a2f6a021c52f09be103c02182770fde38840ea8b0d09f6262c5668a61042d010e297883f03aa13ec11780b706a6103c2618c1b187a19243158629060217ec2c385911ba21a14093896d1072077c79a8d9f1d5e2eec20b804303ee056c0ac802b0166100423086150a6a1be418486e4816f20fc0ea852f09f609dc207822b1b4a0ed4605886700ca01b44268315016e194c272862b05c1213671b8cc11ded0b865d5896712e20b82272c5fb0b0e3744272898e8ca7130c60d862b0bf6161c63981270ca633ac47943539cae0d4a41fc40f0fdf053413b478f88ae22223c0c6a51a3e17e2068c22f01a11dfe4f688f88db70a1c7624353924a243c1a989008d6f1e3c3ca82850f010d561aa877e8947148c45741418282128a205c4eb109d051620581448ce714bc5fe446788ce3b421b7c4d715f90c8608680bd13150b0e26b8e6284ef0dbc13b823b187605e41b782770c8e38a422d852504763a3c1908bbd0d6e0b0c3f786731cf23b42339c87b0db63e7c3398471024d1fbe0bc887b109a3c0477c46b784561fbc1d78ed116fe006213bc17906de149426f827703aa324c35b84fb047e08f4659878b89aa10f213bc32102f20dbc3c5883f04ee119433a887b09be35cc10b8365147221444628d66907f0dbc3c58179064211a40ba887b08ca119c4c08277058620fa13bc4650cea119c3f783af11323b44237851304ee2852428c87b0bd520fe4268f011acd1e2e0bc84df06de0c8441f814f10f635cc10b83650f15213644d8a4315022a7470e8b6a907f0dbc29286428af33a34731432186de18dc2f7822b148e17bc11585251dee0c9c190447182e629121b7c57906de14bc0ea847102de139c27d862b045e404241cc44f08aa3a744b145798af20dbc0bc892b120220e44928353121e0d9402488da907315e40bc892b12023ce41b0890e8d0b20443f983530ffd15e62a085788ca73ee41c588e28c97344474f864a8493116c124463388b63e9230ec2851fb915e60bc88f902f215e448e89ed1a8515e60bc88f906c205e44f689a1120d0dbe0bc836f0af218744a085ea8c3b05e41b785791282240430e8925074a3e4a30ec57902f20dbc1b0861d0c6637b443f4633928218746f68ec711191876487883912020a2c6df86010bb20e9c1458fe1061115e631c836f0a83306c220c62b0bf6109e6e8812686df05e41b78941149a24ac21383b9045622ac4a08ab118e605cc2c58cf90afe03ac64f8184884f24ac53983a704fd0dbe1b78179183618ac2c3842718e6306c31585870c3a15e42a0883f11f21a8c1dc84bf183618ac2cd8f650742244c19887ef057a13b41158ed11f42049c19f822f03f605cc220822501d631522bccc1b0c56161c2bc461d906218cc442887b10f218746a1889a8c3b306c315859b0b0e18b4259822b077221ec3428879133631ec44880c506621fbc08382bd01d6) (ReplayFast.packedGroup 6 0x6fc087848f03ca111c22582ff038e000a127c08b02e613bc12742a7811613bc72b824b0386139c31586350c1a16b4129822f024e05cc127c5971f1a18cc6de424b81e21b0a0c8c08b01e2092c3f6837d0d4e338a078c0f1080e0644276808b0736344c4a58ded19c503c620384df032208ac045817b01e2143c29784d3029a401456d40f18a5e101c02180f10322022c276822b044e382c55084091c7a320a113c4bd178903c61cb8191011605ec203839b09de21cc292846d049e03c40a780431c16102426381e302e63454292824f08da166c3068e4d044e0f840758a3e81e31494115871d047638a431f86d10032025c5f8806f09f603c41c688df054e3f4417543978a1e0644203822b073614bc0ac8bc7072e142c2de85ed1542384c24e45ed84760d222dec39b03220e5c203808b0086382c4c08aa103c613841a4862b081208bc2cd8f368a1714bc5e38191080e306c31586290b0e18345d68c73024e142c6de450f832213b41cd8d12880f101c34284070a1e338a2d8c8c1074622f2203c39b032213b46898407115e252c287c19109da0b4a242c9490ff5102654e83a314dd101e1cd822b032213b4343808b166620121a4ccd712b63b4215cc173193908e640883a30ffd073655183a314e90646115839b03222d9c2de419183b228e44718ccd10e618e475c408b8c2a022c2de8485103a17444718ccc81170d2440e848508120e6c0458be50c7e38a424c819102c1022e1a48409090a207403a839b01161b9424c84f90472082c203819180ea08ac0e981cd1b86143c07785ed0572064211cc075045608e42d88d8f136116c62d8825e8dcb0354204434986921024242881d0ba218542de804319990d26242881d08120e6c3728be50a4a339c24c849502b6256c4d883488dcb1024242881d0ba218544298aa100861b92429c6150812221c0218805113e1854204804310a631b4075888c913f16742fe8dd0911b121440e84090456370a443c485103a17447058615090a20742e888af0e1203146ea8865923a0e8c483481d918e13b430a888d08120e6c4658e131a26375a30ac615081214ac25d822b10c91856204839b01e639d2242c615073628e42768f250909102640e8409090b1214443862a890b139c24248878b0e31cc6714409903a102444f88ad0ca5102640e889f0812221a471c4ef0bd60762204c4ef081119f61168c1b046618ac31a859b0b5a370c33e8252910f17444578887118a247233ec1bb01d6356c33e48c59b961a62443c3a30982221a457ca7107462a7a456c22d0d0a06b426086e4914b08c40dc48a38482025a44fc81d111a395c465488d91160e8c45048878ba208b44e48aa1035a241a43cc93b074624fa3e7c7cf07461f42125cd190496269a0b0c1611e5e19f240ec4bb0a4e2074432839b1e4a13b40ec839b1e4a13ac2768eb904c608cc0dc8a3890cb134c463481d89de08b44658439087620746ce8dd6903b22741d188868f4b13b46a2450b873613bc4f8850a8db7321416646c391a20e8c46a469f847e0f922f6c3bb1fae17b41c8462f8176277c118898c8ba310ec52b42d780ea236a0bfc32d122d05be0bf816f156e130455a8a4f08a205fc49785d10d3e19ea0dcc709018a31ec2c2858718ba16a44328cba82ff22b449782d713b620743538ab482df24bc16b89db04661b0c0dd8c731cc2317c2c7858717e605bc07585a902fe2a940dc8a4f0cfa18ba361c2d70792276a317c8ad02e62ad20bfc2d713b612e41198c110f4a0d9453b83a309e2398416b89db191a05fc456822d035a31cc52782d713b608cc49784b90b0a163c2c38bf318ba16a465d8c79191a03ac0dc869f0c5e13c20dcc92f09721b0c4cd81b88d8705fc2e888ac835b370c07581ac827312dc09c41b983722a422e8c22d076a278c21e458d88aa1b6a16bc2d7087a163455b840b14ee08a425e86df154a14940c08a9110e6293c5108835156916362838d4685fb132c11b8ac885af24bc16b82fd11590b5e2c688ad156a24bc25c82d71312114c524458d954a0e741d185d115210b5e29782d7125e082c115826703760754456868915690b5e497852f111a31ec2c685d903c20b5c53b87a504561b0c55283a31e9e2a4460184d3097a21e2361c89f15220ed426e83c70d85227e44682d71a7629da16bc88d113e0b5c552892f03c2300c1ce8d2715210b5e49781e1111a0b5c556892115690b5e49783b9097e2ad416b88ad17ca024216bcc7b180e0b5a44fcab508a2114c2278a4f115a295c556488d818a364453b83b9045621fe024810c90f32ab42278ab48c5f114455a45d19a4e29da2a4c23303050bf655a81e105ae17442ce42d783c205cc6ba822101d608bc16b42d9876a08ac46d8c0b10cd0b5e6d88d29076a08ac6238106854b031c31782a482e3106c14d412d88760692033c54905ae0b6417e805b0136019c658812d02e23d6c5da48779f2a1ea2439c22b097a13ac2928bc483f3077c0ae81f91d390fce1d180c707e607be2c385d303dd215e22e844f0f010d162298344869b08dc2df41ef83de12441a646a783861a261ab8ca118e5154625a84b911d114d621d8090882b138460d8414886728a4119899e882b131451143118466233206ac52f052102f60868109017a0352162c52b09f504ee1a984db06ca0b1201cc03f0072))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac0ac81d106923b2c421400196ba02645a0806b000204540048b8b01460fb4097856d0aba0392004c00f170a00040048b8901322d046308b2305aa026c6f4400f804e2d3c0048b89179a003c59182e701fa03ec1b2836b13c60a6a013c00100122e2404c8b4106fe02d42b3855d00ed00060008027005900065c6800917120d745c382fb008a016c04c8b4100020c141fb8329059202e423e847317022e3c050819d0a9e15146f4802d98c22c8a004c00916462d7401380d90059002604f82e317162d740048b8d07da0bdc05182c900ce30da004c0ed16ba00245a7810f00ae02cc045809f05c62e2c1648041170a018c0008be70192065404b81251706068c0cf8bbd171d032615682f5008a1532004c0b30116027c1718b8b00822e1415682f516ba028c031806b0002048c04b8195168a044400440b3813e0b8c5c58041170a0ab417a8b5d01460b245c683ed023d022e04f82e317162d74051806b0616022a04fc02d17162d740208b8501322d0404f835d170e2d1417a82ad04d6157c52a409f96ba00b45c580a300d6022e5c6811507da04bc033856a80d334ac310406780822e14299855902be2e1c1ae80671719009e5c5809f01322d0401380b3170e022c5c2804116ba2e245a282cf14aa33a4034408b85ea022a059c09f01322d04013806b06ba2e345a280670166156c2a28557193201a40648b8505920d040198c8881170b6c156808a8137151c2ae806781322d0403580e4808309c404c8b4100661ad46d58365053a2c8c5ae82c91bd2321c5a2400f968a044404c8b410166010404d802700b601ac0008ae514aa31142ad855d085e0fa42a285570ada37a406482c905aa0d045c28033053a3f941348b8d00ce003a06cc0f10a8e157404c8b4100ef29545a2402d860600045738ae917c20ca45c680d9164600b403b40f181322d0416482e31bd22c8a06cc3e916ba02645a0806b022a026c097856d0aba03645a240e5982e2d1203bcd2b00ed02660008ae080d701ac5ae408b813e0c6c034406b81ba00045a280df189e2d02014c363087900060728029171a2d7408a80af17160fb417b808b0132015407883190b92171c2e685450ade2aa4097806901ba00042b98b6317d22e040df806a81e302bc5c582db01e22e12014c02901db0d745c3402981da2e140538b23005202bc5c582db02be16cc2a2813e81db02bc5c5811d05f20bd40768b8e823b0d745a28183170e022c04c80ad17022d740888009033a04745c7418381ba36aa09fc0a716460264034411f8632172c2da815e81cb029c591408b830602bc5c58089011615c4216835d185a2d145c680ad014e0b2c6fa804117022c8c5ae80e50a8617a42b9813f032e141c65a8b7a81172e3c0c88b8d038e2e145a28041023e02bc5c582f9013202b40538b8116462d740ce805518ae022a0e3c191171a02bc5c582f90132029c5918b5d05b603941f68fae83230d740c1c0af171602645c380ad014e011417a82ad17022c8c5ae8b8500aa022c2a2811d171e06740c8411d815a2e0402280af17160bd45ae80a716460154045854302262e0c2a585a50b5e151404c80f103062e3408e8b8904da0ddc1798e1a823b02b45c08b5d014e2c8c02a8113170602645738ae9023a2dec0cb81918172153a0c1c0a7164602bc5c58b5d011603c42a585a505ea02641f6831c823b047413e842508dd03c60578b8b01120b241678f151711022e01980e5059e2e24138808a81cb37a45b18b4101ca3192045c08b08362d8a076c571170d02e60888b4481170a7c43682c91bd22d02001c0030172022c076817318ee070c078843b030502e605c824a81e3000c0f880f101761fe20c1c003011603b46ef859d0bfa02e42778d9310c903b609380b98006022c0c180ed0006078c078808b0172242c4e44183846220ec11c8003011639046ef40ed800607c407880bb011610ec0e3400381da000c0458ce50b621a9c3e740ed800603c443c40b981e211aa001c0030322073404880b901da03c40458a7d100a060c60d83a30c6a07644dd418381e2022c53e88050db6272a076c0f1011603b44e78645154103b6078808b01da060c2618c1b1f1618d44e481d98b5a0b320c1c0f10466194a076c08b030605cc076418381e2022c2618c1b1f1618d46f089c881db03c404584ef0306194a05cc08b06ee03c427287f90faa08cc60d8f1b0c9230f4315863507d60c0408a859b0b5a19b43358c8d10223d6c0b983790ad23f4c05c80ec839b10e421d81cd090a1ff427280f10faa08cc42b8238839b03c404581d90d86272463981e10b16242c2ff8e250399076627781d9154212746ce8ec514f20a2451141d98116070c1e482cd1b7a076443241918006064475c41d98b5638920c8c0f104c6022c3fb84e303b1000e0c8800303ca10ec34241e5800610ec078808b038f194c40286a70ff1000e00181e509de36740e341e58006022c1258865044a07943e1422580060e8c432824b01161efc0f2c6cf024d000e0f28865024e37442fc86030c0a000a0f2c08b038e07940f0890b0399079604581e1121610e440241c781e2022c4e484090d4e12120c8c2a70fee06443fe83db0e61064626284e10c56161c639812709ce18ac31a860d0007168c2d68191011607640b9837704960b24277824f045e094c12a8221044a) (q (ReplayFast.packedGroup 6 0x3d440af419d8ebe060c4918163033a068c021819e8233046448e419d8ebe06740c18923123e13140d18163008624740c1892302c614bc059822913c60ee40c08d210a19068e059816303aa14bc542419d833a24742e880b2833b060c08c8922832b2d242eb8000832308343eb40778ba6177c03b4163824e239c0c88923032a23dc22881630eca009a0b1c163123e06740cfc435123906760c8892302c604ec48f41958322248c0938163123e239c05985d1123a04ec00188b3004d06460b18439123d058e0c181631246249446a819d024d060e21d891d024e0d8c47380030aea009a0b1c0b30306125c0c1843b024e23dc0c1891d02c6009c7a48911100602ca0c1c923096613140b1800309c218ac0c188f7024e11442fb418392461314270862b0bf602cc2e884271239058e68080b38166247c0b18439124502ce0b189230876049c48e882f02e6100c0b189230f8638943678a450bf2235422d845d0b22173c49280b31c5223020b1c82f02c6114c093416382c6247c0c881950736060c2758163123e1314417812708061384315863502e618342d6844708b6344c46a80bb1f1a08bc79887c2832b058c786891e830720bc26f818302c6247c04881919d5e24720c1c457012224720b1c435123a058c46084c7105e115c6b3813b0005058e21a891d105e1f0c0b18f5111aa05b60e1821f024d058e21a815f923a150449241198306247a04ecc73124500ae1ff845303c205cc6398cf91b6e162c2c2802b0afe182c62e88fd06ae111c2258cbb013a0b540d182ff02323162076c0eb085503266d081631e6d02e664081ec8167358c7b385be8147070c784816c813f0a1c22a8ddb1d39026e04d80b30eb202e43b0809b013e1d9c051875f074a057c3ab40b98eb204dc3af83a508761d9c273862d0966049c2288622813703b4064809b013e1d9c05c809f06ce1d9a0bfce5d0aa903b61b180c98ece024404f87608173049c3af843b0ec2032404f87670eae02e43af875b02fe03b43d2875c81931d84064875681b30d8c00140c98eb20e9420780c90ec2027c21c876681470364051409f89be027a051c1910eae13ac3ac85550bfe18c40ca84bb014634ac3a54195984e1d9a0afc2871aa6049a06cc40f0166057c3ac40a3826e049c3aa80a30ec1032635c8762813f03243b481950ec611941a984db1caa027c45b8126813f027c31b875e81931d9c0ca8763098603643ab82890191067622e8fd4832b1d9c0c1c4c50ac1057e0af8761030606543ad41979b42049a0c1c76108aa1d5c14384170bf2173c2c8815f0e7e060c3a989310321065634e819188721d8a0c1c2c90476191c106836d0fae24d43ab875f029a0c5c5bb415f8ec20b243b3804304ee022c0a641458886049a09fc45d1356194473341378876390a097c51d0f4d04962298f64823f05cc2a4411d944a21bc477810f88060d12085c3a10cf503c62c181ca817b012405e40d99aae049a05cc0b30ed202e422e876308721d9c2618ceb019304ec3ad40b98a0213dc27e8bc901e102ce32d84eb016602e409380d908b603243ab843b0ec203b46a2822d01e311c43a540ed876e0eb41d9875b0eba05fc3af40e584820392064c0b90cb602cc06c84650ec6116c3b384c50191039673c899281b30904290848108023652064c7670172138431584d90cb602cc1208127126639e44c98cb3077601bc61485b905da1d8413884bd051e106450382c6817302cc05c876706a61d8421a80c90ec61d4c39f821702ba00042eb825c819302e405d876681731d4c32d84390ec61334059875708761cfc422876102ba0ff400082130172116c2398423024e181c2fd85b90dda0edc3ad40b99c222fec339831f104102ce23a80b30ea602e421c8bfb0ec61cfc422815d0002096c10940b981661d4c3b383530ec210d439f8e23042e1d8c05ac15d000102ce23a81bb0a4202cc7148d950ece1d541178dfc816702cc3af81bb09b2196c23a843b1c522fec04f87610eaa08bc12182530b5227043a589330c3502ce1d983231359027e1f480031a020e743ae83e90006027c09387671a4e1d5404d874b0147191439f409f8146027c4398e2906a61d8204fc39d0eba0fa400184bf09d60cc40a18295073602ec05987610b82027c2628763028a0ec2059c39d0eba196c1f48003052628cc09b8d2e81471d6430f83a51a961d7a04fc4e10c56183409383ff089e1d2c5d381270176355c270862b0c1a1d2c4e08da108b60e6c141865b05620b443ac82411f1a090c4ac409b88761d8203bc32d0215009e03b802714c501de0018e7f14cd01ae1068acc805b31942ca4027887629a4013806b12d1009e482802d136a299c5348003004e29ac7b28e5f087e3f52013c02714ce00b44da8a690de601dc6108451145a090421a85211f1a29941178243098a14f44c98ed280ef29a40018d67098a299421a8076804f00b44da8a690006116c7ea8a6b120a009c6b384c508ca2992013c027184101de2f58a62805b29a401688830006022c5358f65005a01dc441408b847630ea03bca67184211442e88a2c80d7371448240679e6e08bc76840418a0e0242016c17b005a24140f081ed0b1617fc21c843b1dc22992016ca69120a37b45318027886a37cc532400f9026273455388a10d4e248a004c525178e256c1dd815b0c9e) (ReplayFast.packedGroup 6 0x15c0848385070e123462583bd00b601641b186ff0586116c717859f0c16113437c411d80ae016c02c8cef0bc6182c08e822b02661a4c1dd8687024e13ac67b86b10d4238fc21b80528267016c02b8e51050a1a4208ec05b00ae33bc084c5e7020b168c71740f586d61a6c32e83630dde031c6968e2e819b02c438f870106c60dac0c180270cbe031c56340b1819a02c2069c3630d2d0336115852b0976134a058c4ed075e1ab439a8e2f0b3e182c67b8d130e4d02ae0128002814f08ac292876e80bf37b422084e680970fd42f98554804b08b41dc8365004a0cbc37b804b014e0422012c0ab06ca00940eb8c4e804b02ac07a822d0326034c066805f0132009405885270772278c09a40b181e63012055c22d07720d9443f4099992a064a02ec671016a1b1201bc21502de2cbc3fa80b512c900a6014836518c900a61b28099045a0cbc01484f506b201242d34029805200dc19784bf1a0e08b404c80ab00ba32fc0c580b107123802058c22d08f6331202ec029006e1c44214832f097e1f241b18cb909ba01741004029815600a204cc0d3045a0262055c3b9045a0d8c4f14037806e02a61b08039801e14d201bc363007212fc25484dd045a0ee40f384ad006d00e6116836519b6079c0f4832f0072380406982a90049017661d821a80730d8c01c81e703d202a402e802509521bc413784ad09ba08b425f83b9006f301421e8105006d02a60f3822d0926106c0f3822d0926054401cc1e7045a00e204cc0491832012a007c28f126600ec78a8c39058e09a4057803b1cf20904499841b02a6148404c895d0076148404c828f083612040bc828f007610ec16384eb097a10647ed86f11c723c4c77f843502de116c14181410a421364702800f023a1a0466e84af1a660ef416585d50c4e0c5c5204099851e0b1c01d841b02f2050413484351cf2090429084d909d612f4054843b08ea10640b785191fb61bc40998fcb04e607ec5bc80988077318401d84d91cf20b1c1348241086a02ac0a08b95016233b427584bd18ca32947e580e30d5102c64998521045a186c0a3806d031d00ee1638521048210d4055803b0282107405884ab1a66145424089331cf2066a058c41d095a090421a8207015705946af884680770b1c147814109b200ec65b8204807709a405580b10a42136427584bd095e12b40f4841d08e6190c4b08fc7050200ec0814141858e09a421a89330a42136427584bd176e0aac0118017080a09e420e814b045a06c40a082a683631484163843512660aac0118017176e101420e814b045a13ac6e68e790c3609a424081b100da33d2147c2c704d201bc14742cb921a222c0878a7a851f0b1c1208e79132609a4499852109d612f41138c2908320a3c3868974823b04740b742c78106004402642bd8cf6049a153c47d1811063e0d7818e854b22645fd425f816a175c711825e853b226404b851903521202005cb11001509f614482a48273031c09c426d87fa1e3a135cdcb1a4909a64998e791145098e25e822d0a42134a12ec3fd1b463a72121c2430f09095621d815e823f114c08f424b873a0f047aa42438486057c68e809a848710ec04d87870486092c0d2815f0f12093e2278f6484971e1c21a8783098a359c22984510e9a17443be42438736090c09b809113c6000c680822b0e9a1dcc35381e484871e1c709815e83cb1d1c04d81e51a3a1d0a109c749042613bc04d81e50bd61d0a11cc23303710896227867a842707943a18e7f0e8d079621d8749086a026c6f9874483c70ea415e400d812600320ecc39f19a9073e1cf81ce83570eb40d5415b875a056a0e6caf70005072e2e8859882a708b430b400d812a003201fc03f02a503b60e580ed0e81072e1b5819c81db06741b381cb0fa603b43f081cd04661faa0e6c1cb0fa6067426887bb0a3e0fcc0e641cb8f76067425d852b04560dac3a083630fba07846c681ca838f0f9423340ed833a03b41b5874081db06740e687bb038e1f8406383a303b21f7c1d780ed07b60ef43f58c7b0daa0efa0eccd0f0f7503b63dd80ed0e4907361b187dc8397134c3ef41c786ce06763dd819d0fb61f9c22887e904fe2b640af83a5026e1f820dfc13702bd06763dd87e9033a10d46f987e4833b057c6f688c50f59065629a815f91d212e40ca815f033a25440df8999045608346398bf3159a053456e8f590e2e188a0dfc7e3032a2874119883b10d206e4369867a833b06742c28c72833b07c42c8815f143a25443f1834d0872285a0afc15f1439065650e815f143a06544cc8233140228740ca8999046606e411689e90aca31aa0cac39b033a08a40ca8d4509da280c1ce83a1141a27a40cfc07505b106560ca8a1a833b28740af8869033a254450c8a1d19063dc42ce419d841a053456e819d06c627da0cec3a705a627a20caca1d0c7223a20afc6391435027621a815f087625fc0b7881302ba30ec26680b303be08bc0fa85930b0e02720afc435032a13140af419592f6131c0afcfc1016702cc0b181831246067406e87c3023223040218217123a10d448f815d032904660c1892302be04640af891f02c6067c22d8e29124a068e22e8126833f060c491815f123e1314270862b0c1a068c05984ed0ba2049c488819f11ed068e0c1819d01ba0dd40598f0502c5067e2018d8682bf10d40c1892302c6))) (q (q (ReplayFast.packedGroup 6 0x34e4141829304861e4450a8d01062e0e9415887510e2a11642e18e2a80f301dc3d0809b00f217443a887a700f71a9c3a44079875e015c3d480770f421e443d3807904c61d4203cc09b00ae1ea41e580030972114427885a3124d01de02b87a907961e7c04d80770f220e9411a407780ae1ea404d83ad00ee0cc403c8f8700f501e604d80570f5201dc19883ad09de256c03c8bd90f4e052403dcd010ea101e602b83db0f5101de3d380570f520f2c00182250135015e3a4809b04660784744875100ae06e43c840578a0e015c22a805b8a6a1e8202bc09b04660784744875100b20e9c02b84bf0f2d016633d809a80af0e943cf822d1819015625b8cbc804301dc24185f11959007e166899e800f1a6474a8ef8800b007c002800719ee183c31684e6800f008431580068043166c02a401f800a008402b872b0dc601e400f4057932a0012010c021000a007c12880bb00a704dc0074021800e18ac2cd8058803f001402b805b003e01f403d401f800a015c0108043003e306c029873880fb001402b8c1b00b6008439580539ea2014a02dc05700b6001203dc6bf098e1384002405b886a014e613805280af008402b862b0c1a166c02c8cf700a9016671786a080af18ac2cd807b097a183402d8059026e015c7148f5108b6015402984030899015e315859b1c5e046429785df00ae016c3588c4b05221a6a03dc59b00ae016471788ed0d1901567178126803f37446a48cf6800f139c002c00500ae016467c86ac800b02c41b3802100f6007c003800500ae016402a820f00fa34dc119859b0b52094c4a2807f038619fc095865880ff19b4608865680ab015c02d805515f62cc403f8b5680f7001c00f807b048e03cc02b805b00aa024c363823104462d6459a859f01f603f430585271b9a1cac67b87388127001c00f807b048e03cc02b805b00aa08cc5ac8b3500ff03ec07e8d4480f7015c02d86cd0d961acc11b8c6d0b42168c2f286551896304c7f886c8803f007c010c05700b2024a00fc07f003e0ef402b8059004101e602b80590b3634da010c0791915007e02c807b0042007c02a8b2d01fa2bb405f40218042007c04a80fd00f6033405fc0fb1a89025600f807b00fe132420f800700aa016404a8b29048e04847068c2d1a650256284805700b238b4049ccf90d1d01fe003807d80ae016467c86b080f7007c00284bb18de034c1c784d10285007e002801f02ea05dc04a80231ab9007e02b805916aa016402b8007000a015400f86cb0e4619fc38d8d3708a6341200fc05700b224b400285b7003e2d4a03cc4c9004310e4029401f87da2d32003c007000a007c496836b0091007e28f84cf132d001e28f84cf000a265c003801f1e460014010838d0246033a010cf230a3e133c27584bb00aa01647378ea51322048422d82451c1a047459381fb161212c41fd80cf09a603dc0748b1701be196433183450135001e002851f099e015c02d8059000e265c5a84007800a001c00fc51f09d612ec07d80fd0a09001e28f84cf00b6015402c89971655001602d805500b203d4401801f017e2cac58380051cde264429b898a800b024c07a80bf160e015402d80591656001459a8fe70d55001602d80bf00aa03d40038b3d0182200c585801f16762af4002807f00f601f402b850906c61b3438986eb0dfe08c419680db0e06118a003c0c10126200c07a80bf160e007c02d8055167606dc59a84d106c6001c1af833b175e3c4458c8b3907da04cc391400780b601545838b0b16762afc11680071a8a03e415580e91632008406f8baf1e220dac59c83ed0cbd001e03c807f00b6015420f8431000e2c92060c05b017e015407a8abf0209024e40180f5017e2c1c02d805500b22cac04a809318a502fe05f80c0820b08b47ac40c180aa03d402c801f125a2aec401822d1eb2041205fc01f1006396c75280bf1a2e034c00f8ea5100603d402b805b00aa2c4c58a8b0f0a120d8c09a40bf9006396200fc0f5003e02140918ae10205007e40180f502823d8c26884bb00b6015402c8abf16562c1c5d780bf0182007c258810907ce147c0d7410980aa016c02c8b2b012a0c4c1878cd30212014a0a0c49707ce0c2c1828caa823b015402c820f164d042659b8165164903d607a8ac502120ebc7924109823a147c07a8ac500ea0504602800300ae01640a581090dba340c34d410980ae016c0848cee8297015c02c86d91a061a5a084c4b50bca042478386928283047428f80f5158a015c02d843b0e0a1a8471785a1180a179467786f4823b08b42b280f5158a149c602805700b6047409ac7130dfe33bc2f385a31c5e1ac208ec22d0aca03d45628527180a000c03a8133023a04d436e86ef096e18ec22a843b0e0904d602b805b1896179c2d181351c5e1a3a09ac05700b6312c2f385a300b234da099c05700b601643658701004e2fe469b411d80ae016462e811d0d9234dc389411d98ba177402b805b00b2346c1c3410597a212ec2688ddd06be0afc0498e0c81eb03f40798f2481a739647358bae819b2b1402d805915d618646548aec816302c41b387350d5a03343938cf7020a184a066c1370163016c02b80b1019a034c38780f50df633bc2f385a31c5e1ab207ac0b1019a034c07a80b1019a034c356870f00ae016c0848c4a81eb102c39e40d381ea0474069839d00b6) (ReplayFast.packedGroup 6 0x1aec038400989ae00f400485250a36398c1d780a70d760162053c30d07b101661d7822f10423a2c062842a807b00243688043014e1494351803d075a2f9424c849502b6146c731882103a6058201ec6d10086029c46184c7079602cc47c83a50efe359a004c3cb014e1b44021800910f60cdc7e4814f00e203bc075873113020b0c22d8b93061a119c02c82c10a2639cc70f883d12d6000c6aa40098da2029c19b8fc90576056c1d7822b029e1494275863d02b2334403788df007a0022038c3af0a4a0e4c2bc839509420cf4186851b05822fc441040599536226c54e8e331b0100ee0018d76807314d406780390836016401d80ba80b314d429085d10876033c01c841b086a05bc07d818100e223bc09388ff121a2464228805880e301c45288a2514f6362c54a4071826e000c639867b0b0a01c407e84510b222d1c01d896481fb26bc22889de818731cc059405d919205743e540398ba2017409b803880e31fd4228881e80bb017461f8c6103e501760848435087605e40b7814702ce033c20e8405042a017411689e300e203f408080c28213051c71840cf819e14d2082cc6111b5033e64984eb03aa14bc0678d01172238d427d8bdb197214ec28840fb9a0200da07cc72f04ad03a607489b7087603d607a80bb137903d607c80f501d2003c4db40f981f226f44df863911a103e621d89b701d326ec22784b501ea000c07489b901ef2f7435240f586ce26f4273862b0bf604dc4db8dd1137503a646884391cae26f2070c4030131036e0598aa70d122282069c1370a42003c4244037887604dc0078e150176034c26b84eb065e12f421a813d12663f341b2862118c636ac01b40d3886a13ac2908cc5052624cc6f3836f1c7603fc17740cf847a11a466340cd819a26f44868a7b0d4e2002066c90d02f629ec2298841019a16742cf8bf30c16033c11d8e9d12dd033e663859708b63e940b740cd921a078437e8b91010a24cc0334005800a044a040c0050101030606080d30276033a060c0d3019a04ec06040d3881e0694069854111e1034e31c840f034a3aa44ff40cf881e06946cc8414819b00a441340c19bda115c65140b180520dd2056cd0d198231d2046c0c1011a02c40ed8477189a310428f84cf015a0a72060c08d0162103c06688d3105a053406087c0819b033443080b1019e0dac3a740cf89d2141c058808d10aa103c0a6809304fa22041b68b5b0256223a005c51f099e13ac25d800a819b10e404680b1081e2714449814d101203060e18d3c817f2a1c398408d811a08fc5fd84750589023605881ff017e24cc04640bf89d202240418938811b023433a82a481630dac016c22d0059024e03e8093025a282204cc45303c2260a04ac14f1721024e0d288e5086a37cc502407f908a02d203ec07d1532139c315858718e6246a03ec91b08762a3c639858b0bfe374454b407b8256031c03d856301c101ee06381ee80ef3ad45b64031813200c202dcab307962a7a02cc32d181d015e09b897c804701643c880230f3e1e9c04d84b900b61e841ff80770f52015c3ce812f10ee0e94228863b1a622f0c2ee848918960874564405780461e7c02d87a100b21e441d2803500ae1dec04d83ab06622c347c3875080ef00d403d83ab142a0ac403b407b80b204bc03bc03500ae1dec3338d01172201dc042875100b61e843d380590f22114401a80570ef6026c03283b90292324203bc05b006a34043a887a70f420ce42bd405b806a015c1a1877a80b3016402d809b006a015c3bd81e10a5e008c3cf83b70f4e12e422783ff1a4e2f1c3ce839d1de1016602b877b006a1494275822b198900d601a8023000601dc3d385d10f22114402c40778f4e1e8422780230006016201ac09b0f4e1d4422980230057000c33d4023826e0d8401180c50f42015c3bd83b500561e443d38797051600d40328c9101d601dc3ce81cf17ee3cf203bc0570ef600ac0118e4b078e337c7298ef6806b008c0158e4b05461e843c887970516031403b807b067e00d458f407b8f220e9c3d384510f3a04bc16f81ce80471e9c3d080570ef60ed4115802b0f220cd4083806501d601ec0128797074e008c3ce812f00f9008e02b877b005601dc1e38cdf1dee394c0118efc80fb114414587331e7901ee02b877b04560ed408380eb0f4e1e840158791013611843a8402b800a01dc02b877b0f4e026c33282d70ea201f43d0802b00f501f63d380570ef601dc16b875108a608ac29884bd044e134c252879d1a5e10743cb82830ba901ee04d80570ef601dc16b87510f4e31ec19c858b0b0a07842bf8c5d06ae046c110407780ae1dec03b807d018a01ec03a833480f7026c6fb807a80fb1e9c09b87a107fe113c776809a80f704dc3d087a70f220e2c1b0879680ef04dc0a640578f4e01ec3d080570f3a01dc3cf839d1cfd01de03b822d00ae026c29683b502b201f43c8832300ea3f5c58e8833035a1ea203ec7a700f61e841ff844f00ee015c3ce809b0972266c2fe802514161e5a03dc07700f617443c8407b80ae1e7409b879f073a01dc3d3809b0972114415986410c76179411684a70f2e0cb40ec8877086a003c0b783c50ee101e621a816e80ef1e9c3a8807b0135015e03b87a100ae1ea404d807900fa031463d858518ba026c3d38c431a0203ac6ba875080fb0f2c3cf809b0756)) (q (ReplayFast.packedGroup 6 0x1401980e31bd500ce27f8501097e02f2002c00509fe12f425f801f08e62bfc0198af90ae210b457a8c2d06ba0ba458183f107da2b42019caff003e00cc1568af4806713fc25e84bf00660a6c150827118c20bb2002c47309fe13e40028af906ba0fe2002c067003e2bbc57f80a507d213fc25e84bf008a0bd41568af5053600cc15082c91c8e2b44138831d05da171c4f0800515e5019e04a806700d6022a04ac09501ba381a04ac06702ae022c0dd84bb014e082c04a40a7804607940b584e680cf022c033841f037612f463f814d08ea025412d8b05159e17145618adf15c62b5417c83d2812b12f463f80948117022c63f84bb042a12f404ac14d15b5022e3b5849b011606a40d38206811731fc0ed8c41033501ae24a849b00d6096c104406b892a126c1024067897a12ec21e401f803e0d9c033806a80430f04010407784660f042788bc11592092c2d1848b028a0882035c07700d6090c1b5801e80d701ac0458a0513f2343c475408b803e10ec0af800300d6007c045843911d5022e00f806b0976149c21c84d30e1608b443540778872007a035c0a7011601dc20f801f045a025421d815f00d6030422e8351024e37e40d686d28183022c04a806b003e10ec0af80a7099201dc0608e7f06562672035c06b003d030600f843b0aa2057c093844f01962b3406040cb803e10ec2a8820d01830c446194095811608b4060809501e6007c21d8f5902be1b4c12e4095812a01dc06540c19172049c06080a701da04fc46640c18116029c00f84bb0a560a44060812711ca03cc31e8bc91072214447040c1812a01dc06080cb92a639fc0ca40c18972007c25d852b0522022c03b80c101e6090c31e8bc901963d3421d86d28197029c4fd89e510a227ca060c01f0a5608b420f821104be03b2053c01f04aa025447884b9144e01dc22780f68117022c0af80a7104e01dc13640a7803e0d8c05340b184560ee45d940a7803e10ec00f807702be053413688631e2e13a459f80c706d6090a045c43b003d01de0458077012a029c049839f004a27fa053c39b003e13b4055822d04f50256096801e80ef01dc0d28053012901de045887100ee23c204ac08b003e02540968956812b022c277801f025a007c478825d04a9022e04a808b0736007c41380a71cea13b429f8c4906e20682053c095003e10ec0af8311034613bc3c04095803e10ec0af81e109de3ac2045c077003e10ec0af8e250bf2181400f843b02be28c40934077803e10ec430815e80cf0d8c00fc01f00ee06fc207806706a501de045815f00ee007c0af800d0121022e00f84b309ce18b4053808b0c46080c2278a11024e139c31585d30b0e01d411680b113f62f5404a872c8117007c02f840f0116000c00f80b180520d4a053c01f09ce18ac20784b30da617dc0018d8902761cec4f54095868e09aa045c1a5003e209c31c887080ff08cc05b406782be03041b48242808f0d84007401f808e21bc00f803901ad007e00f8047007221ba00fc8ef003e28240af806714260e741e1804710de06945148067045a23bc0d6899f0a5e075454280b080cf0694477804710de019c4cf843300fe06e44f7407f82be23bc00f8a09074208d2033c04710de075429688ef003e28240338057021627ba033c04710de058463a404791de12e400f8a09008e14bc03380d7026e284c1ce8091086a05bc51284d701c1019e033807780a60242033c8ef003e28240af84570cf60e7c1ce89fd06c2284a023c8ef133e011c0d28066808f011c4cf88ef00a6019e219883b01d9011e47781e10972007c50480d7173204dc509839d1ac2289200fc8ef008e21bc03b815f08ae06945148c730b0e16a433d80670006349c00f4067808e21bc03b815f08ae19ec63985870b52161462e81e1034a28a4033801f803e0672033c04710de1b5c03f8331079a078c0338a2480ff20fc1e38d0c80ef011c43784b9026e024421a8521006e05bc51284d700060382023c8ef008e27bc27683af045a278c03b823502bd01de4f7883f074a19845094047808e035c4778a2502be113c36b8d8f00520f7430d81cb0055011e04880390349006600c800f09d229c200cc00f14e2006421c896b0ff6003c538807f14d900660078a7106d6003c538801903fe03a200cc795004e04ac3fd8907005a221407c8c72801f00340238019001d011e023822d1b4a00f2036c8fb13a500f6120822d0079011e25980190006139c3158d970bee014c38c403d84d224cc73c81d700da0e040a94019801a139c315801904820f5c26b8833026e0ed4275822d02a634ac6d28c7f012e302c0368c9680330f2c25983d11b0a099433c85f6801b001c05d400980ee2c6a003c007019e0032003c00d10e6003409b80090a4a00340bc8ced1c0a001c3108102800f1494275863d018a000c003400d8a4a1a7c00687ef0012003400d80190129006e1158bf100de3092006c4d7007a006c0458277008e0064006401b8a4a0c1c00d84fa801b08f4006853b17b62082045c0091cca2f8c384403d9876011c01e8089113238da038c22b06423242023c22b1b4900f64d8882100da08ac29282670012137c01e80cb01c6011c13b86e702190066045840b0c7e38a411d822b0a4a1fbc1dd8019038d016629285190ce6208201ec22b0a4a2f5a00dc01b136100261ed800901d6) (ReplayFast.packedGroup 6 0xda454f801b149603dc557401b803624a44ea8aaf09820212046caaf003624a44ea8085814222a200dc2510a0e1ca45c8808500b6006c046405b9252032c02d8a4b01f219ec01283a714e1016e065803513aa24a41d781030a0e0f2c1ed8e1900b603ac4a7867b174a000c0958eea820724a401a89d51566279c0dc88a9006a2754494823301e307847448818819736bc01a89d509da08b40498521156601e406a40a18d4e206202fc52f00bd01f629780ca80e3094408189851252077c0cf817b0a6208ac1da83e900e201f461d81d501962acc1178fc70afa132c1708af115a6164c05081f703ea04440cc80f10261040e4ea810313aa0426454808b155e22ec494814d0d122b5c0dd81551b61040e56682d90416012207ec02514e103e607e8db301f22a7c52583a702030d8453840fd9b66292c1d280f98cf624a2046c9d504562acc0468a9f0a4a2abc525840b014e29c401680f7906a007a06ac0250006035449480ef92fa19ea06ac23301a903b619683a30251038e276807881c306e402b40d5837224a2065c22d0125031e6e886771e6d01a64c68237157100160028068814f001414840a5800a303204fc0051595024e00284d2811b001436f408b800a27d203ec00517c901e60028d2a80eb00145414073800a2f22038c005069d01ae002847e80cf00145df405f800a1412026c0050961010e00a8017081900be01780ba806b001406a402f800a00bc1dd8092805f1fbc01a8043000e216c022802f004a0c52017c365000a007c0228c1b0c522eb431585d3009a010c297802f0522290c0138f3f0059013603a804d00e6219a026c4df042e2b32022c005076a08a46068c3b18c201c201ac043118600d4003892b183618ac2cd80451062320c0934045800a14bc00380431256306c31688c30452075445a802d008a092463a4045896623e43bf899a806b001c4958c1b0c522eb4315859b0166001c4958127005e320c418402f800a08ac29781d50c96134c016c02d008a013400f8067006a0d8c001805f005e10ec0358a59014a244c14281df1d3501ae01a8363009a0b2421d829b003e0a1c035814d09d22dca035c2af0069017e02f8035005e0dac3b6405f806a10ec02f804d003e026c04f8798809b01e401a836b009a08ac1dd8bb2809b28ac01a843b147623d400f836b04fa1e32017c035087601ac01a804d00fa007c169802f122623d42aa86010b7601e448183670c3a060a017c035009a01f4169801f03c200bc51d807914b228bc1428e9b06d61e62017c035009a01f403582d30a56007c639858b0bfe15543528dc9005e0a246028a2a80d700d4026807d04563d6401a806b003e10e454489150b1a28f203ec20d0a5608ac2a984f304c10136016804591a6007c01a805f0eea01e4074827d014d00b60268035005a011203dc003069500b601a808d00fa01343e0807b06e6022c016882c81173b742bb82cc80f701343e08035011a01f4093807b023e20b203dc04d024e009400f8903000615d2026c04d00bf0dac01a404d80be00d421c804d00f601e46fb80cb1c4a296a01dc341018e00ea03dc04d00ce022c012805f00f6009c065c27d003d01ee026812b0c9a01ea045c08b1122013401a8363003e09f4440408b881e017a03dc03500fa023402f407986c600d2026c035009a01e43a782331076079203cc17b045a01ec03c81ad0f1901e63a782c90f36009403c407b809a00d203cc0790f19013603e808d009901e63c983a708a219ea02fc05f00cf0d9c01a405f80be019c0358035112200941b5800314b201ec3cc406b887600d2033c88f00722a0202fc0350876201c3538a8a806b00d4033805f00fa003c07d808b12e6139c315860d0b363404448891300d61484545817308a6100c65d8e27088d01ae02f807d006a003c680806b0276224c6f6891480d7017c03e8035001e03ec03c4067806a019c0f880ba80bf00d402f803509ce18ac2c38c73011601ac065803500ce244c46985d1026e23d40b184511de9022e065893d006901ae0338855019600d4283808b1dea0244035408b806a223c09b808b1121017e02f8507012200d403cc07909cd035e0d6812681971ee401a4067806a019c273862b0bf6001c03e8dd10c72049a045c4e70c5617ec2078dd10116109a033c035000e024403340798c56161c639891280cf244c01a800700fa18e401a4041983618ac2cd8c231aa235d201ac01f1232010454680350b1a2902020c03900f2024402089c70686297c25b852f112e00d409b8eff09ae019c48c4041808201f402980ca806b00141dd8035012708ac29786bc806b00d44e382330126225c0dc89188127246401a9007138d00d601a807d1232078429080fb1a02035c546889709de31cc2c585850bfe182c62e86a502de13540648a94806b001403e8919012613ac52f80e3006a03842918bc9112e04dc7278a8c81c70da4070c00301af001403e891907762b2c260822b112e07844e380cb00a62a34068c4571e39032e48c81e1112e25dc1188e8910150306411801e815f0a2400f40a78876270a052c43b12e502561de80d0811722547858a8a80d713bc1278ef280cf038454a404d88761e62022c43b122500ce7078a4d1ba2294a017c8bf1526115c43a4005800a02bc630804d005e37aa002c00500ce13e4240400598c2)))) (q (q (ReplayFast.packedGroup 6 0x1c02e40db800e036a066c0070199015e00380568047001c0114129800e05ba092c00720190476003897c8237001c6d74119800e36ca08ac00708f1044e0038db88223001c77f410d800e1ba2085c0070d5d042600386c48207001c3904101800e28d207fc00712c903f6003887c81f7001c47f40f9800e294207bc007135d03c600388dc81df001c48640eb800e277a070c00714f503460038aa68177001c4a340ad800e204a055c0071115029600388a08143001c42f409f800e22c204ec0070d15025e003897e811b001c53f4085800e24da040c007109501fe00387f480fb001c41b406f800e1eda036c007157101a600387ca80b7001c400403b800e016c016803b005e2ae429780cf03aa006c25a804501e630140398aa714f62974528897d0516049c09c82fd00462a144c6405b80fa00ee0038127008e36bc297803b154e029c016839d0cf500ee003803b024e22c4023801b1b5e1cdc1da8c7318be162c3c580eb0bfe06ec034805b14a101a66d8852f17e202b201dc007024e22c40238daf045e31cc2c5857f007636c40dd818700ca0cd46238d2880b73eac00f403b800e049c023802f00d231cc5f9852f045e3a3c0118daf09722a9c01d8ccb01fa29ea023c02f0a6900c6003881e805f001c093873703c200bc01880530036034401e88b08063001c02389df024e078431780310072016a018c007005e049c0f0801b01a222c426080ee805f001c02389df024e078401780310c5e016e4588e89103d00c60038031008e277c5538127005e0e944c688a514a1011e00380470e6e3d02023c00700823c4c0188aa714a20e9415e4041845600ce1dd809e806304dc003803114a20c8c1da852307961cdc68684a307aa0adc26b829c8063001c093801b18e6162c2ff8033006202fc0b78555003d00ce1da8327135900c600387371b6900be0038031154e00bc1ce808c8063001c39b83d0805f001c5538127005e001c39b82bd007a001c0298dae805f001c1cd8003073a0d9401680231c3204ac6b8400f98c22f4c018400d83d60132003c0070a6a003400780450fde003c115800d01e601d2007c02f09ce18ac2c3800d000e0104070800f008e31cc019892a808f0384003800d005e0104007822d09ce18ac2cd8587076a011c3bf87cd00fe01b2023c0e1000e00b42738629175a18ac2cd862d096617dc4cd805b1352293405088f8801f038427386350b5a18ac2c3800f008e0b3407b88a710620c8c1b08e91145e3b62017c0e10082001c00684ed00f200bc115800f06ee139c31a85ad0c522eb4315858707d203840238c8d1faa251415a82cd0382072418081150d060202007cab11156003c4eb404781c231cc46b402f814a003601784e70c56161c04e802f09ce18ac023800700de003405584e70c5617ec25985f7010a00ce273862b0b0e0384639867d11ad00362fd84b3006617dc07084ef001900ce070877f0c7200ca042c0e112562314019406f89ce18a45d6862b0b0e0384297802503aa029c542809d005a192c4958a731d521e8a023c0470006139c77c862b1b2e1c62023c4b309ce18ac31685870186011c693802d010a332a023c4e70c56161c06180471cae1c62023c0e1000e010402388d70c72275a023c0e11dea2ac4455800f8d4e24aa006c3a51dd23bd44d4400789ce18ac2c38007008e030a003c00f1a02139c31585870176021400780f1001a0904290800709ce18ac306862d09b203842598ccb0bee00b4370833112b606ac0388295012e0a3460e806f17ea20f415883fb01f2229c41884450d32116c0628f8d05ca14a207cc4e70c5618346cc8ba7024d03c6273862b0b0e0384259887b0bee0e9429c40bb806e003a020c0bb01c20104007881b0c7203c2020c0f101c202ec02080f9103603ec3f883a504fe340414c40fb8176038407c881b01e2010425984e7118a18ac31687b50b36205c2298d75199603ac621802c81f3038405d804109be03e41b2802904261ed46bf87d901f60e7407ecd27005903ee07080bb024a205a07cc02f017702ec26f80fa81e3137c07880f901f703ec04840f981c21f12078c0e10f8a02ee0078994813b31cc08c4041813a038405d80f90f8a01043ec80e10cde139c315859b102e03c411687b503c205cc7e983d1103503c6070881709ce18b425980f10fe21144311899b074e00b43fd84ed0cc103c629683b501c20c8c04f80f11035010607080f90f8a02ec1da80070456011440d87b50082205a07cc1370177139c31585870185027605d8007013a03e405987b30fa220540f082370d82167479b881081f304dc017409d81760384022809d101903de29680f189ce18d42d68c8d1daa3f52070c93d0f71035615880cb872200b2050c449056a03ac1de837b17b200b2042cc730e3101c61dc809f066234e44ad80ff052d016e77c8a2f1c26062201ac22b1765006e00d80a113aa01c4084401b806a24a40f0801b010a008a01ac9290142275401a8efb1b5e19ea00dc05b005a02844ea801f00362a7c4948ab304560d9453885e11a76292c0628c611c050286494801b019609444f38ab301aa0282065c05b005a032c33d839f0201032e00d825113ce038400d825113ce028607888a8811b00b411785210b11006e046801b004624a40f0808580b600b46c680fc80370d94538805b005a) (q (ReplayFast.packedGroup 6 0x1aa017c3b51c8e031419a80452002004c2db822b020e36c40908037005d00ee5a580df16bd00be01780ca803f0ab400f403786ee2eba016c3c7005900ce1d7802c805f0cdc016402789da00b200ec40f06a900361198019073a2b2424480768013006c00480190a6a277431285ff0a6a001c01280ef0dda007a004c00d09da0024016400d82f601e4006800280130e7c00440198036114c228844f00fa03ec2e88006802b000429a4011823e01a2006c02500f9002e0008090801300940774001805e0004120800908e62f3c5fd8ea500222faa004c02f002a3184004843b10f60eec0d082f119560dc4138830880130004017843b001600244a1852109d6003400c80b3004e301406181e10b1617fc00e889b101a070c05c401d8d4a2274051880e80330034017843b001600244a1852109d600740398f251a020e6c00c836b003e37e404d88f30096242200ec02f001a250c21d801d06c6006200ec02f1286007406c8df8803b007425a800b001a00bc00f803310560ee41b8809b1a9e0684414403382da002a00ec4b500160034120802f003e002400e87bf0f561f1c3348371013604ac6a787bd01ca00cc016839d0d2a025413a403389d600bc7ac833100e2371c14181270562373c6a48ba0803b12d4017800b001a007c00e87b107720dc40f28d4f03421eba00ec241005e133c4a18521003a1c2c00183a5073a3b14016828316fe01c43f9400d805e007c2908943087613ac0068073045a1594016832d0682000c25b86231046303c5f98538801b00bc00f8943001610ec1a080031046053425b867b001a20c40e18ee31a7a08bc23a8bfa805f00240008053087900862c780c2802b00e41168da5007a0002005c00b002a0024094852109d6008401c80731a02001c07b869d01e90086000800b002a03c400481290142014c4308006802b000411d8e2908ea3b3a005c00b002a0644000401580163404275852100e6007c00a83e3045a024c01680e9065a3c941cd80091286008446c88cf02fe01ea010c021173e36ec1b5877680433e242ed4015801634040748521045a024c016843b11ae0dac6878778801710ec0048943000209040ff8015006608bc0a68175141e00dc35285f90c0618142c0858f018600bc412812702e6031c6d0821f16ca06140ee81bb03fa0194750800b08420082017ca0f0d4a180c2c7802e806f235c42c89d303c20ae2019c00103fe005421d85211b2a116c01988d710b2043c4e94033800207fc21d8a0f0a42365422d80150d4a17e43028033032e2092019c001128610ec0ff8015141e1a94301858f018600be30085d9003e07b42488b9f06c603a200ac43b001223644e88d1d13b10036034843b0f890006017803300020d6c685808700a1000600084cf0066002421d84eb009e0054009800c80670dac000400d80860032017c02f000214842748f1e805f19d45d8401d98e6162c2c2860b18ba078406440018012148400081b50bae3382000c00109820072000c01d001204a4017805d00660002017c0090252006c201802f006e001c08d8412805f12e400481290806250c290800309ae00bc04c806e805f135c00e8009025200bc04080b50067010410a402f801204a4201801d005e0424353810f0d1202ec22d81bb1cc601641828e10805f00240948521099a3a742c585850c1216445ff822f1b4e358a00ec0090252148400e80fb00fe03fc01780b5042a003c07e8e9d0b1616142ff85911c4a16fc003822f008e135c6d3810e805f00240d9401d8012250c2908169003a00e400f8521006e135c4cb8009025200cc142802f00ba04945be841b16c100be00e8039003e250c004803700660a1400181290036100c01780ad012e078405280db099a3a6c6ac8383038a06f40fc845f022d00be00e8039006e00cc00f801b106a00bc0164033819a02aa017c01d01a61484053401d800e115400481291e06001c22a800902520ff44a18c7301660e944444009886a00244a1801d039a10e40038e7f005d00865b48b2102fa2dba00ec01d08ca00242cb873112861484240884d17d5007623285210c8624cc00e8435087227740038009128604442cb801f037608bc05f861b03a204645ef82870041007600f80091286004400e80630106023c1948399005a10e421a810300360434003829f062e2e8a004c52109d601cc2cb8009035231842328521006609646208d3f0c8625d2004c9430a4213ac21c8435000e006c22783ff001233140018888801314842328439086a001c05f848100360ffc4a185030012264c08183df1afa2dfc030802d013a0e743c740098a42119421c80bf09020c7c2cb83251a9a006c21a800718c208f4120821518a200240c68d1d00f900c618b801e80432f2c07b400f8452033c0078104803700c4012802f0042006c29a811a8037008400d802d007603ac017806d045a39a406b811c80af038c0164021804200c604f803b01d600bc0368233007603ac093883b006100860708127005e01b401d80eb046606e407c83a70cf5006e070801b073e0af200dc02f00da006c06880e1073e011c08d80210239006e09380e1073e006c04f81370e16001a00dc0e1073e12dc017803b01d601b4119822d076a006c31d84f118ba163c05b8126803700bc036803b01d608cc02b81b9024d001e003801a80bb) (ReplayFast.packedGroup 4 0x6a00ac001002a023407781e1046600a401180aa805300040468011047219ec08080030742015a012c1e100473a2402d40218516008200ec5d10039005600a801c804300e400340118016001c227801a801b0094008814d06ca0d841b1800d042e008c5ad801106c6001c00d8e7f1ba20fbc0108602804700a4011832f10b900a60118029077208ac07980668053008c1b08f11109a0004006824d06c60d9410c811516e1008e1b28363001a085c5bb401186c6002a006c0a907720d8c003800d018a006c1ff80290236008c0008eed003601f407880110109008e1b28034801b00dc1b1832f06b20a0c1b0800d000e115c76280b2801b0d8c0008007006e115c197835905060d9401184dd00620a5419980b1001a35b47c38c1d073a009c02683fb1bee1042006c28313ba001c26e810b010a3074078812b001a251401385a9009a17ec1fd841080630004003845713ba00f404280fb074a00c431286270b860ef41e080d505b900f600384571d8900de1b1802900fa078419783590506001c6db801a805f04dc00386110035006600380190c4a17fc62d84870821007605780068027007435b4005805e03141da822b020e14c401b8335008a36c400980750009004e0918c2f002640044f08480806f17bc1e7402f876a08ac723802f01e6))) (q (q (ReplayFast.packedGroup 3 0x1e0008009001e001c048814c800f0064001801b00160054003401b803a00660048add01150056077801101810026010801500320004004807d010a38e400880030bee16a40114019802200ac00ac021002a03bc00c8029015500660008015011a03bc01081130049005601080151c72006c01780fb064600641cf802d1a19008e16680688033000404282330a5a04dc28b80188037005409b8007109e006a010c0f1002a004401081371d8a001a010c0f1003b38e400880031b35005600a8023014203a400e802101ed008e00a80f101d20a0c71c801118e6162c2c7860b00aa13c407b8003172e04dc15880071742) (ReplayFast.packedGroup 2 0x3052003c00d1736000400380491d0610ec009400781ba31a401d8b42800b10e4000400386d600060068001000a0072000c001000a000c71c8011010a03bc05986410bca17d4003832d078217540768283193603ea003c0090456009c019805e800b04dc004800f000e0534002822b076a017c56080e70179)) (q (ReplayFast.packedGroup 1 0xaac5ba801f16e500062748000800f00041b58007001a31a45808009093e002c039817116ed002e01f8b768013001c0068c6916ee05c420d87090e0e) (ReplayFast.packedGroup 0 0x80050006319463180071b56013c00b80510112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23930 : (runProg 6 (evenMask 217) (s23930,get4 s23930 0) p23930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h18 h28 h29 h30 h64 h68 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h118 h120
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s23930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5155 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1389,(R Z5680 u100 100),Z1389,Z1389⟩,(R u57 Z2515 57),Z3782⟩,⟨⟨(R u7 Z317 7),Z5269,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1706,Z5817,Z1706,Z1706⟩,(R u120 (R Z2928 u118 118) 120),Z4228⟩,⟨⟨(R u78 Z696 78),(R Z5372 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u7 Z1997 7),(R Z6552 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3206 126),Z4623⟩,⟨⟨Z1086,Z5494,Z1086,Z1086⟩,⟨(R Z2316 u61 61),(R Z7578 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3534,(R Z4843 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5192 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5700 u100 100),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,Z2632,Z3837⟩,⟨⟨(R u7 Z342 7),Z5296,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1762 u100 100),Z5842,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2956 121),(R Z4291 u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z5399 u90 90) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u120 Z2064 120),(R Z6952 u18 18),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u126 (R u120 Z3292 120) 126),Z4668⟩,⟨⟨(R u7 Z1146 7),(R Z5597 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2356 62),(R Z7754 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3595,Z4892⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5212,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1597,Z5730,Z1597,Z1597⟩,Z2726,Z3876⟩,⟨⟨(R u65 Z431 65),(R Z5320 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1920 u117 117),(R Z6116 u18 18),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3018,Z4351⟩,⟨⟨(R u65 Z854 65),Z5437,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2136,(R Z7097 u28 28),Z2136,Z2136⟩,Z3341,(R (R Z4756 u84 84) u100 100)⟩,⟨⟨Z1187,Z5625,Z1187,Z1187⟩,Z2404,Z3672,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5247 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1655 u80 80),Z5767,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2848 u56 56),Z4031⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R Z5352 u90 90) u100 100),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1950,(R Z6382 u18 18),Z1950,Z1950⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),Z4528⟩,⟨⟨Z958,Z5459,Z958,Z958⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7489 u18 18),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3428,(R Z4793 u90 90)⟩,⟨⟨(R u57 (R u29 Z1242 29) 57),(R Z5649 u117 117),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,Z2443,Z3737,(R (R Z5131 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5167 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1393 u75 75),(R Z5685 u100 100),(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u121 Z2547 121),Z3789⟩,⟨⟨(R u71 Z322 71),(R Z5273 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1726,Z5823,Z1726,Z1726⟩,(R u57 Z2940 57),(R Z4240 u117 117)⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5377 u90 90),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u71 Z2016 71),(R Z6905 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3231,Z4631⟩,⟨⟨Z1103,Z5501,Z1103,Z1103⟩,⟨Z2332,(R Z7591 u28 28),Z2332,Z2332⟩,Z3566,(R Z4848 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5197 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u126 Z1541 126),(R Z5707 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u116 Z2643 116),Z3858⟩,⟨⟨(R u71 Z363 71),Z5301,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u107 Z1805 107),(R Z5849 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 Z2960 121),(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z775,(R Z5406 u90 90),Z775,Z775⟩,⟨(R Z2078 u100 100),Z6973,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u126 Z3302 126),Z4688⟩,⟨⟨(R u71 Z1163 71),Z5602,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z2377 126),Z3615,Z4903⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R Z5218 u117 117),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨(R Z1602 u93 93),(R Z5739 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R Z2743 u61 61),Z3880⟩,⟨⟨(R Z462 u14 14),(R Z5325 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1924,Z6268,Z1924,Z1924⟩,(R u57 Z3029 57),Z4439⟩,⟨⟨Z909,(R Z5443 u100 100),Z909,Z909⟩,⟨Z2154,(R (R Z7251 u28 28) u75 75),Z2154,Z2154⟩,Z3376,(R Z4766 u84 84)⟩,⟨⟨Z1199,Z5632,Z1199,Z1199⟩,Z2429,Z3690,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5252 u100 100),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1659,Z5772,Z1659,Z1659⟩,(R u120 Z2860 120),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u108 (R u68 Z592 68) 108),(R (R Z5357 u90 90) u100 100),(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨(R Z1971 u118 118),(R Z6412 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u116 (R u108 Z3117 108) 116),Z4548⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5466,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z7505 u18 18),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3446,(R Z4798 u90 90)⟩,⟨⟨(R u121 Z1277 121),(R Z5657 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2454,Z3750,(R (R Z5136 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5174 u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1439,(R (R Z5689 u100 100) u117 117),Z1439,Z1439⟩,(R Z2581 u52 52),Z3806⟩,⟨⟨(R u71 Z330 71),Z5286,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1746,Z5830,Z1746,Z1746⟩,(R u57 Z2947 57),(R (R Z4267 u90 90) u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z5390 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2022 71),Z6926,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3235 u61 61) u64 64),Z4644⟩,⟨⟨(R Z1127 u118 118),Z5508,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2342,(R Z7646 u28 28),Z2342,Z2342⟩,Z3572,Z4857⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5202 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u29 Z1554 29),Z5712,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2658,Z3862⟩,⟨⟨(R u71 Z370 71),(R Z5308 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1871,(R Z5859 u117 117),Z1871,Z1871⟩,(R u121 Z2964 121),(R Z4311 u90 90)⟩,⟨⟨(R Z782 u14 14),(R Z5411 u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u121 Z2115 121),(R Z6995 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3306 126),Z4704⟩,⟨⟨(R u71 Z1171 71),Z5607,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2386 126),Z3642,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),Z5236,(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100)⟩,⟨Z1606,(R Z5748 u117 117),Z1606,Z1606⟩,(R u62 Z2780 62),Z3884⟩,⟨⟨(R u78 Z479 78),(R Z5342 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1929,(R (R Z6310 u28 28) u80 80),Z1929,Z1929⟩,(R u121 (R u107 Z3047 107) 121),(R Z4476 u100 100)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5448 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2161,Z7337,Z2161,Z2161⟩,Z3385,Z4782⟩,⟨⟨(R u120 Z1217 120),Z5638,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u107 Z2433 107),Z3707,(R Z5095 u84 84)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5257 u100 100),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u65 Z1692 65),Z5777,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u116 Z2909 116) 120),(R Z4184 u84 84)⟩,⟨⟨(R u78 Z632 78),(R (R Z5362 u90 90) u100 100),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1976 u118 118),Z6512,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z4560⟩,⟨⟨Z1024,Z5472,Z1024,Z1024⟩,⟨(R u108 Z2284 108),(R (R Z7522 u18 18) u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3501,Z4811⟩,⟨⟨Z1341,(R Z5662 u100 100),Z1341,Z1341⟩,(R (R Z2475 u44 44) u64 64),Z3759,(R Z5142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5181 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1445 u84 84),(R (R Z5694 u100 100) u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u116 Z2589 116),Z3824⟩,⟨⟨Z334,Z5291,Z334,Z334⟩,⟨Z1758,Z5837,Z1758,Z1758⟩,(R u121 Z2952 121),(R Z4276 u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5395 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2052,(R Z6940 u80 80),Z2052,Z2052⟩,Z3259,Z4655⟩,⟨⟨(R u7 Z1135 7),(R Z5592 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2347,(R Z7742 u28 28),Z2347,Z2347⟩,Z3589,Z4877⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5207 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1585,Z5725,Z1585,Z1585⟩,(R u120 (R u116 Z2697 116) 120),Z3868⟩,⟨⟨(R u1 Z404 1),(R (R Z5315 u90 90) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1899,(R Z5871 u117 117),Z1899,Z1899⟩,(R u62 (R u57 Z2972 57) 62),Z4332⟩,⟨⟨(R u65 Z847 65),(R Z5431 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7022,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3323,(R Z4719 u117 117)⟩,⟨⟨Z1177,Z5612,Z1177,Z1177⟩,(R u126 (R u78 Z2393 78) 126),Z3656,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5241,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1634,Z5762,Z1634,Z1634⟩,(R u62 Z2792 62),Z3983⟩,⟨⟨(R Z515 u43 43),(R Z5347 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1934,(R Z6358 u18 18),Z1934,Z1934⟩,(R u121 Z3057 121),Z4515⟩,⟨⟨Z919,Z5454,Z919,Z919⟩,⟨Z2187,Z7364,Z2187,Z2187⟩,Z3422,(R Z4788 u90 90)⟩,⟨⟨(R u120 Z1228 120),(R Z5643 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u107 Z2438 107),Z3713,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5262,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u65 Z1700 65),Z5782,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 (R u116 Z2921 116) 120),Z4212⟩,⟨⟨(R u78 Z685 78),(R Z5367 u90 90),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u7 Z1987 7),(R Z6542 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3200 126),(R Z4575 u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5488,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2297,(R (R Z7530 u18 18) u28 28),Z2297,Z2297⟩,Z3512,Z4832⟩,⟨⟨(R Z1365 u28 28),(R Z5667 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2504 u80 80),Z3775,(R Z5150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5156 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1390 u75 75),(R Z5681 u100 100),(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u57 Z2518 57),Z3783⟩,⟨⟨(R u71 Z318 71),Z5270,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1712,Z5818,Z1712,Z1712⟩,(R u57 Z2933 57),Z4229⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5374 u90 90),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u71 Z2007 71),(R Z6558 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3209 126),Z4624⟩,⟨⟨(R (R Z1098 u18 18) u30 30),(R Z5495 u117 117),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R Z2318 u61 61),(R Z7588 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3548,(R Z4844 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5193 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5701 u100 100),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R Z2635 u52 52),Z3839⟩,⟨⟨(R u7 Z343 7),Z5297,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1763,(R Z5843 u117 117),Z1763,Z1763⟩,(R u121 Z2957 121),(R Z4292 u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z5401 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u120 Z2070 120),(R Z6961 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u126 Z3293 126),Z4671⟩,⟨⟨(R u7 Z1149 7),Z5598,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2360 62),Z7803,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3596,Z4893⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5214,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1598,Z5732,Z1598,Z1598⟩,Z2735,Z3877⟩,⟨⟨(R Z436 u75 75),(R Z5321 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1921 u117 117),(R (R Z6178 u18 18) u75 75),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z3019 57),(R Z4356 u117 117)⟩,⟨⟨(R u65 Z856 65),Z5438,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2141,(R Z7132 u28 28),Z2141,Z2141⟩,Z3372,(R Z4762 u84 84)⟩,⟨⟨Z1193,Z5626,Z1193,Z1193⟩,(R Z2423 u43 43),Z3675,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5248 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1656 u80 80),Z5768,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2849 u56 56),(R Z4035 u117 117)⟩,⟨⟨(R u68 Z586 68),(R (R Z5353 u90 90) u100 100),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1954,(R Z6398 u18 18),Z1954,Z1954⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4535⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5460 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z7491 u18 18) u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3433,(R Z4794 u90 90)⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),Z5652,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,(R u107 Z2444 107),Z3738,(R (R Z5132 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5170 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1426,(R Z5686 u100 100),Z1426,Z1426⟩,(R u121 Z2548 121),Z3801⟩,⟨⟨(R u71 Z324 71),Z5275,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1729,(R Z5824 u117 117),Z1729,Z1729⟩,(R u57 Z2941 57),Z4248⟩,⟨⟨(R u78 Z703 78),(R (R Z5378 u90 90) u117 117),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u71 Z2018 71),(R Z6911 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3232 u61 61) u64 64),Z4632⟩,⟨⟨(R Z1124 u118 118),Z5502,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2334,(R Z7592 u28 28),Z2334,Z2334⟩,Z3568,Z4849⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5198 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5709,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u116 Z2644 116),Z3859⟩,⟨⟨(R u71 Z364 71),Z5302,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1814 u67 67) u100 100),Z5852,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u121 Z2961 121),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨Z777,(R Z5407 u90 90),Z777,Z777⟩,⟨Z2083,Z6976,Z2083,Z2083⟩,(R u126 Z3303 126),Z4691⟩,⟨⟨(R u71 Z1165 71),Z5603,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2380 126),Z3616,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),Z5220,(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,⟨(R Z1603 u93 93),Z5741,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R Z2744 u61 61),Z3881⟩,⟨⟨(R u78 Z467 78),(R Z5326 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1925,Z6272,Z1925,Z1925⟩,(R u57 Z3031 57),Z4443⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5444 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2157 u44 44),(R (R Z7252 u28 28) u75 75),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3380,(R Z4768 u90 90)⟩,⟨⟨(R Z1206 u56 56),(R Z5634 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2430,Z3691,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z271 u14 14),(R Z5253 u100 100),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u1 Z1663 1),Z5773,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2868,(R Z4161 u84 84)⟩,⟨⟨Z599,(R (R Z5358 u90 90) u100 100),Z599,Z599⟩,⟨(R Z1973 u118 118),Z6472,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 (R u121 Z3151 121) 126),Z4551⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5467,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7506 u18 18),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3469,(R Z4801 u100 100)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z5658 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2458,Z3752,(R (R Z5137 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5176 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5691 u100 100),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R (R Z2582 u18 18) u52 52),Z3809⟩,⟨⟨(R u71 Z331 71),Z5287,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1755,Z5831,Z1755,Z1755⟩,(R (R u57 Z2948 57) u61 61),(R Z4271 u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z5391 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2023 71),Z6929,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3255,Z4647⟩,⟨⟨(R Z1128 u118 118),(R Z5588 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2344,Z7654,Z2344,Z2344⟩,Z3574,Z4860⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5203 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u29 Z1557 29),(R Z5713 u117 117),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2665,Z3863⟩,⟨⟨(R u1 Z389 1),(R Z5309 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1879,Z5862,Z1879,Z1879⟩,(R u62 (R u57 Z2966 57) 62),Z4319⟩,⟨⟨(R u65 Z840 65),(R (R Z5413 u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2117 121),(R Z6996 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3320,Z4707⟩,⟨⟨(R u71 Z1172 71),Z5609,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2388 126),Z3644,(R Z5066 u84 84)⟩⟩,⟨⟨⟨Z194,Z5237,Z194,Z194⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5749 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 Z2781 62),Z3885⟩,⟨⟨(R u78 Z484 78),(R Z5344 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1930,(R Z6328 u80 80),Z1930,Z1930⟩,(R u121 Z3048 121),(R Z4484 u100 100)⟩,⟨⟨(R Z915 u90 90),(R (R Z5450 u100 100) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2162 u44 44),Z7338,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3386,(R Z4784 u90 90)⟩,⟨⟨Z1222,(R Z5639 u117 117),Z1222,Z1222⟩,(R u107 Z2434 107),Z3708,(R (R Z5115 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u78 Z291 78),Z5258,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u65 Z1694 65),Z5778,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4192 u90 90)⟩,⟨⟨(R Z651 u93 93),(R Z5363 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u7 Z1981 7),(R Z6534 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3195 126),Z4564⟩,⟨⟨(R u29 Z1032 29),Z5482,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u108 Z2287 108),(R (R Z7523 u18 18) u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3503,(R Z4826 u100 100)⟩,⟨⟨Z1358,(R Z5664 u100 100),Z1358,Z1358⟩,(R (R Z2477 u44 44) u64 64),Z3760,(R (R Z5144 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5182 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5696 u100 100),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u116 Z2602 116),Z3830⟩,⟨⟨(R u7 Z336 7),Z5292,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1759 u100 100),Z5838,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2953 121),(R Z4283 u90 90)⟩,⟨⟨(R u7 Z720 7),(R Z5396 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z2053 u56 56),(R (R Z6949 u18 18) u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3260,(R Z4659 u117 117)⟩,⟨⟨(R u7 Z1137 7),(R Z5593 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2348,(R Z7743 u28 28),Z2348,Z2348⟩,Z3591,(R Z4879 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5209,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1586,Z5726,Z1586,Z1586⟩,(R u120 (R u116 Z2703 116) 120),Z3873⟩,⟨⟨(R u1 Z405 1),(R Z5316 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1902,Z6056,Z1902,Z1902⟩,(R u126 (R u121 Z2992 121) 126),Z4340⟩,⟨⟨(R u65 Z849 65),Z5433,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7024,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3324,(R Z4720 u117 117)⟩,⟨⟨Z1182,(R Z5613 u117 117),Z1182,Z1182⟩,(R u126 (R u78 Z2394 78) 126),Z3658,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5242,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1637,Z5763,Z1637,Z1637⟩,Z2825,(R Z3988 u90 90)⟩,⟨⟨(R Z519 u43 43),(R (R Z5348 u90 90) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1937,(R (R Z6362 u18 18) u28 28),Z1937,Z1937⟩,(R u121 Z3059 121),Z4516⟩,⟨⟨Z922,Z5456,Z922,Z922⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R (R Z7401 u18 18) u28 28) u80 80),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3424,(R Z4789 u90 90)⟩,⟨⟨(R Z1229 u84 84),Z5645,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u107 Z2439 107),Z3715,(R (R Z5127 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5264 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u65 Z1701 65),(R Z5784 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 (R u116 Z2922 116) 120),Z4216⟩,⟨⟨(R u78 Z686 78),(R Z5368 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u7 Z1990 7),(R Z6548 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3202 126),Z4583⟩,⟨⟨Z1076,Z5489,Z1076,Z1076⟩,⟨Z2299,(R Z7568 u28 28),Z2299,Z2299⟩,Z3527,Z4836⟩,⟨⟨Z1368,(R (R Z5668 u100 100) u117 117),Z1368,Z1368⟩,Z2507,Z3776,(R Z5151 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5165 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1391 u75 75),(R Z5682 u100 100),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u121 Z2541 121),Z3784⟩,⟨⟨(R u71 Z320 71),Z5271,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1723,Z5821,Z1723,Z1723⟩,(R u57 Z2936 57),Z4232⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5375 u90 90),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u71 Z2012 71),(R Z6887 u18 18),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R Z3210 u118 118) 126),Z4627⟩,⟨⟨(R (R Z1101 u18 18) u30 30),Z5497,(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R Z2319 u61 61),(R Z7589 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3563,(R (R Z4845 u100 100) u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5195 u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z5703 u100 100) u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R u116 Z2640 116),Z3840⟩,⟨⟨(R u7 Z344 7),Z5298,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1764 u100 100),Z5845,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2958 121),(R Z4295 u90 90)⟩,⟨⟨(R u71 Z751 71),(R Z5402 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u120 Z2072 120),Z6965,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u126 Z3294 126),Z4675⟩,⟨⟨(R u71 Z1158 71),Z5600,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2362 62),Z3613,Z4896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5216,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1600 u93 93),(R Z5734 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2740 u61 61),Z3878⟩,⟨⟨Z440,(R Z5322 u90 90),Z440,Z440⟩,⟨(R Z1922 u117 117),Z6244,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3020 57),Z4364⟩,⟨⟨Z859,(R Z5439 u117 117),Z859,Z859⟩,⟨Z2143,(R (R Z7217 u28 28) u75 75),Z2143,Z2143⟩,Z3373,(R Z4763 u84 84)⟩,⟨⟨Z1194,Z5627,Z1194,Z1194⟩,(R Z2426 u43 43),Z3677,(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5250 u100 100),Z247,Z247⟩,⟨(R Z1657 u80 80),Z5769,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u120 Z2856 120),Z4041⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R (R Z5355 u90 90) u100 100),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1957,(R Z6409 u28 28),Z1957,Z1957⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4539 u117 117)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5462,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R (R Z7502 u18 18) u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3443,(R (R Z4795 u90 90) u117 117)⟩,⟨⟨(R u57 (R u29 Z1254 29) 57),(R Z5653 u100 100),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,(R u107 Z2446 107),Z3739,(R (R Z5133 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5172 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1427,(R Z5687 u100 100),Z1427,Z1427⟩,(R Z2556 u117 117),Z3803⟩,⟨⟨(R u71 Z325 71),Z5276,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1743,Z5826,Z1743,Z1743⟩,(R u57 Z2945 57),(R Z4255 u90 90)⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z5380 u90 90),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u71 Z2019 71),Z6920,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3233 u61 61) u64 64),(R Z4636 u117 117)⟩,⟨⟨(R Z1125 u118 118),(R Z5504 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2336,(R Z7594 u28 28),Z2336,Z2336⟩,Z3569,Z4851⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5200 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5710,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u116 Z2645 116),Z3860⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z5305,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1819,Z5855,Z1819,Z1819⟩,(R u121 Z2962 121),(R Z4307 u90 90)⟩,⟨⟨(R Z779 u14 14),(R (R Z5408 u90 90) u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u57 Z2089 57),Z6979,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u120 Z3304 120) 126),(R Z4695 u117 117)⟩,⟨⟨(R u71 Z1167 71),(R Z5604 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2382 126),Z3619,(R (R Z5061 u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),Z5221,(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨Z1604,Z5742,Z1604,Z1604⟩,(R Z2745 u61 61),Z3882⟩,⟨⟨(R u78 Z473 78),(R (R Z5340 u90 90) u100 100),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1927,Z6292,Z1927,Z1927⟩,(R u57 Z3033 57),Z4467⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5446 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2159 u44 44),(R Z7295 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3382,(R Z4772 u100 100)⟩,⟨⟨Z1210,Z5636,Z1210,Z1210⟩,Z2431,Z3692,(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R Z5254 u100 100) u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u1 Z1672 1),Z5774,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2869,(R Z4163 u84 84)⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5359 u90 90) u100 100) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1974 u118 118),Z6484,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 (R u121 Z3156 121) 126),Z4552⟩,⟨⟨(R (R (R (R Z996 u4 4) u18 18) u28 28) u52 52),(R Z5469 u117 117),(R (R (R (R Z996 u4 4) u18 18) u28 28) u52 52),(R (R (R (R Z996 u4 4) u18 18) u28 28) u52 52)⟩,⟨(R u108 Z2280 108),(R (R Z7512 u18 18) u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3471,Z4805⟩,⟨⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R Z5659 u100 100) u117 117),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,Z2463,Z3754,(R Z5138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5177 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5692 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2584 u18 18) u52 52),Z3821⟩,⟨⟨(R u71 Z332 71),(R Z5288 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1756,(R Z5833 u117 117),Z1756,Z1756⟩,(R u121 Z2949 121),(R Z4272 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5392 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2030,Z6931,Z2030,Z2030⟩,Z3257,Z4648⟩,⟨⟨Z1129,(R Z5590 u100 100),Z1129,Z1129⟩,⟨Z2345,(R Z7733 u28 28),Z2345,Z2345⟩,Z3575,Z4862⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5204 u90 90) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1560,Z5715,Z1560,Z1560⟩,(R u120 (R u116 Z2693 116) 120),Z3864⟩,⟨⟨(R u1 Z392 1),Z5312,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1893,(R Z5864 u117 117),Z1893,Z1893⟩,(R u62 (R u57 Z2970 57) 62),(R Z4324 u100 100)⟩,⟨⟨(R u65 Z843 65),(R (R Z5414 u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2119 121),Z7003,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3321,(R Z4715 u117 117)⟩,⟨⟨(R u71 Z1174 71),Z5610,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 (R u78 Z2390 78) 126),Z3645,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5239,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5752,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u62 Z2789 62),Z3886⟩,⟨⟨(R Z490 u90 90),(R Z5345 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1931,(R Z6350 u18 18),Z1931,Z1931⟩,(R u121 Z3055 121),(R Z4488 u100 100)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5452 u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2171,Z7340,Z2171,Z2171⟩,Z3388,(R Z4786 u90 90)⟩,⟨⟨(R u120 Z1223 120),Z5641,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2435,Z3710,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5260,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u65 Z1695 65),(R Z5779 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 (R u116 Z2911 116) 120),Z4196⟩,⟨⟨(R u78 Z683 78),(R Z5365 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u7 Z1984 7),(R Z6538 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3198 126),Z4567⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5483,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R Z7524 u18 18) u28 28),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3509,Z4830⟩,⟨⟨(R Z1363 u28 28),(R Z5665 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2480 u44 44) u64 64),Z3762,(R Z5146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5185 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1461 29),(R Z5697 u100 100),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R Z2611 u118 118),Z3833⟩,⟨⟨(R u7 Z337 7),Z5293,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1760 u100 100),(R Z5839 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2954 121),(R Z4284 u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5397 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z2054 u56 56),(R Z6950 u18 18),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3261,(R Z4660 u117 117)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2351 62),(R Z7745 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3593,Z4881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5210 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1588,Z5727,Z1588,Z1588⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3874⟩,⟨⟨(R u65 Z418 65),(R Z5317 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1908,Z6077,Z1908,Z1908⟩,(R u126 (R u121 Z2996 121) 126),Z4344⟩,⟨⟨(R u65 Z851 65),Z5435,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2126 121),Z7026,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3333,Z4731⟩,⟨⟨Z1183,Z5615,Z1183,Z1183⟩,Z2401,Z3661,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5243 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1653 u80 80),(R Z5764 u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2836,Z4019⟩,⟨⟨Z546,(R Z5350 u90 90),Z546,Z546⟩,⟨Z1945,(R (R Z6364 u18 18) u28 28),Z1945,Z1945⟩,(R u121 (R u107 Z3060 107) 121),Z4523⟩,⟨⟨Z926,Z5457,Z926,Z926⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z7413 u28 28) u80 80),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3425,(R Z4791 u90 90)⟩,⟨⟨Z1235,Z5646,Z1235,Z1235⟩,(R u107 Z2440 107),Z3733,(R (R Z5128 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5266,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u65 Z1703 65),(R Z5785 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 (R u116 Z2923 116) 120),Z4224⟩,⟨⟨(R u78 Z687 78),(R (R Z5369 u90 90) u117 117),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u7 Z1992 7),(R Z6549 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3203 126),Z4584⟩,⟨⟨Z1079,(R Z5490 u117 117),Z1079,Z1079⟩,⟨Z2304,Z7570,Z2304,Z2304⟩,Z3528,(R Z4838 u100 100)⟩,⟨⟨Z1372,(R Z5670 u100 100),Z1372,Z1372⟩,(R u57 Z2509 57),Z3778,(R Z5152 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5166 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1392 u75 75),(R (R Z5683 u100 100) u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u121 Z2542 121),Z3786⟩,⟨⟨(R u71 Z321 71),Z5272,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1724,Z5822,Z1724,Z1724⟩,(R u57 Z2939 57),Z4235⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5376 u90 90),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u71 Z2013 71),(R Z6891 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3211,Z4628⟩,⟨⟨(R (R Z1102 u18 18) u30 30),Z5498,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R Z2320 u61 61),(R Z7590 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3564,(R Z4847 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5196 u90 90) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R Z5704 u100 100) u117 117),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R u116 Z2642 116),Z3854⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5299 u117 117),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1787 u43 43),(R Z5848 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2959 121),(R (R Z4297 u90 90) u117 117)⟩,⟨⟨Z764,(R (R Z5404 u90 90) u117 117),Z764,Z764⟩,⟨(R u120 Z2076 120),(R Z6972 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 (R u120 Z3301 120) 126),Z4687⟩,⟨⟨(R u71 Z1161 71),Z5601,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2365 62),Z3614,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u68 Z178 68),Z5217,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R Z1601 u93 93),Z5736,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R Z2741 u61 61),Z3879⟩,⟨⟨Z456,(R (R Z5323 u90 90) u117 117),Z456,Z456⟩,⟨(R Z1923 u117 117),Z6248,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z3022 57),Z4367⟩,⟨⟨Z897,Z5441,Z897,Z897⟩,⟨Z2145,(R Z7232 u75 75),Z2145,Z2145⟩,Z3375,(R (R Z4764 u84 84) u117 117)⟩,⟨⟨Z1196,Z5630,Z1196,Z1196⟩,(R u107 Z2428 107),Z3689,(R (R Z5083 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5251 u100 100),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1658 u80 80),(R Z5770 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u120 Z2859 120),Z4044⟩,⟨⟨(R u108 Z588 108),(R (R Z5356 u90 90) u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1963,(R Z6410 u28 28),Z1963,Z1963⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z4540 u117 117)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5463,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7504 u18 18),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3445,(R Z4797 u90 90)⟩,⟨⟨(R u121 Z1276 121),(R Z5655 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2451,Z3741,(R (R (R Z5134 u84 84) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5173 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1430,(R Z5688 u100 100),Z1430,Z1430⟩,Z2560,Z3805⟩,⟨⟨(R u71 Z326 71),Z5285,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1744,Z5827,Z1744,Z1744⟩,(R u57 Z2946 57),(R Z4263 u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5381 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2021 71),Z6923,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3234 u61 61) u64 64),Z4643⟩,⟨⟨(R Z1126 u118 118),(R Z5505 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2339,(R Z7596 u28 28),Z2339,Z2339⟩,Z3570,Z4853⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5201 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1553,Z5711,Z1553,Z1553⟩,(R u116 Z2647 116),Z3861⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z5306,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R Z5858 u117 117),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,(R u121 Z2963 121),(R Z4308 u90 90)⟩,⟨⟨(R Z780 u14 14),(R Z5410 u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6993 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 (R u120 Z3305 120) 126),Z4703⟩,⟨⟨(R u71 Z1169 71),Z5606,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 (R u78 Z2384 78) 126),Z3620,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R Z5235 u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100)⟩,⟨(R Z1605 u93 93),Z5745,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u62 Z2777 62),Z3883⟩,⟨⟨(R u78 Z477 78),(R Z5341 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1928,(R (R Z6294 u18 18) u80 80),Z1928,Z1928⟩,(R u121 Z3045 121),(R Z4472 u100 100)⟩,⟨⟨(R Z913 u84 84),(R Z5447 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2160 u44 44),(R Z7322 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3384,Z4776⟩,⟨⟨(R u120 Z1212 120),Z5637,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u107 Z2432 107),Z3696,(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z5256 u100 100),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u65 Z1689 65),(R Z5775 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2877 u117 117),(R Z4168 u84 84)⟩,⟨⟨(R u78 Z629 78),(R (R Z5361 u90 90) u100 100),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1975 u118 118),(R Z6494 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u62 Z3191 62),Z4559⟩,⟨⟨Z1023,Z5471,Z1023,Z1023⟩,⟨(R u108 Z2281 108),(R Z7515 u18 18),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3472,Z4807⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z5661 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2469,Z3756,(R Z5141 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5179 u84 84) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5693 u100 100),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R (R Z2586 u18 18) u52 52),Z3823⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5290,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1757,(R Z5834 u117 117),Z1757,Z1757⟩,(R u121 Z2951 121),(R Z4275 u90 90)⟩,⟨⟨(R u7 Z716 7),(R (R Z5393 u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2041,(R Z6934 u80 80),Z2041,Z2041⟩,Z3258,Z4652⟩,⟨⟨(R u7 Z1132 7),(R Z5591 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2346,(R Z7735 u28 28),Z2346,Z2346⟩,Z3579,Z4866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5206 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1566 29),Z5716,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u116 Z2694 116),Z3866⟩,⟨⟨(R u1 Z398 1),(R Z5314 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1898,Z5868,Z1898,Z1898⟩,(R u62 (R u57 Z2971 57) 62),Z4328⟩,⟨⟨(R u65 Z845 65),(R Z5417 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7016,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3322,(R Z4716 u117 117)⟩,⟨⟨(R u71 Z1175 71),Z5611,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2391 126),Z3647,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5240,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5761,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 Z2790 62),(R Z3979 u84 84)⟩,⟨⟨Z496,(R Z5346 u90 90),Z496,Z496⟩,⟨Z1933,(R Z6356 u18 18),Z1933,Z1933⟩,(R u121 (R u107 Z3056 107) 121),(R Z4508 u100 100)⟩,⟨⟨Z917,(R Z5453 u100 100),Z917,Z917⟩,⟨(R u108 Z2177 108),(R Z7356 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3413,(R (R Z4787 u90 90) u100 100)⟩,⟨⟨(R u120 Z1224 120),Z5642,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2437,Z3712,(R Z5120 u84 84)⟩⟩,⟨⟨⟨Z296,Z5261,Z296,Z296⟩,⟨(R u65 Z1698 65),Z5781,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2914 120),(R Z4208 u100 100)⟩,⟨⟨(R u78 Z684 78),(R Z5366 u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u7 Z1986 7),(R Z6540 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3199 126),Z4571⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5486,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2295,(R (R Z7526 u18 18) u28 28),Z2295,Z2295⟩,Z3510,Z4831⟩,⟨⟨(R Z1364 u28 28),(R Z5666 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u108 Z2485 108),Z3763,(R Z5149 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5188 u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1464 29),(R (R Z5698 u100 100) u117 117),(R u29 Z1464 29),(R u29 Z1464 29)⟩,Z2613,Z3835⟩,⟨⟨(R u7 Z338 7),(R Z5294 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1761 u100 100),Z5841,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2955 121),(R Z4288 u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z5398 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u120 Z2059 120),(R Z6951 u18 18),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u126 Z3291 126),Z4667⟩,⟨⟨(R u7 Z1143 7),(R Z5596 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2354 62),(R Z7747 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3594,Z4887⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5211,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1589,(R Z5728 u117 117),Z1589,Z1589⟩,Z2723,Z3875⟩,⟨⟨(R u65 Z430 65),(R Z5319 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1919,Z6080,Z1919,Z1919⟩,(R u126 (R u121 Z2997 121) 126),Z4347⟩,⟨⟨(R u65 Z853 65),Z5436,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2128 121),(R (R Z7085 u18 18) u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3339,(R (R Z4752 u84 84) u90 90)⟩,⟨⟨Z1184,Z5616,Z1184,Z1184⟩,Z2403,Z3666,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5245,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1654,Z5766,Z1654,Z1654⟩,Z2837,Z4023⟩,⟨⟨Z547,(R Z5351 u90 90),Z547,Z547⟩,⟨Z1949,(R Z6366 u18 18),Z1949,Z1949⟩,Z3071,Z4524⟩,⟨⟨Z943,Z5458,Z943,Z943⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z7448 u28 28) u80 80),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3427,(R Z4792 u90 90)⟩,⟨⟨(R u57 Z1239 57),(R Z5648 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2441,Z3735,(R (R Z5130 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5267,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u65 Z1704 65),Z5788,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 Z2924 120),Z4227⟩,⟨⟨(R u78 Z695 78),(R Z5371 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u7 Z1993 7),(R Z6550 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3205 126),Z4587⟩,⟨⟨Z1080,Z5492,Z1080,Z1080⟩,⟨Z2310,Z7572,Z2310,Z2310⟩,Z3531,(R Z4839 u100 100)⟩,⟨⟨(R Z1388 u75 75),(R Z5671 u100 100),(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u57 Z2512 57),Z3780,(R (R Z5153 u84 84) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23930 ok23930)
