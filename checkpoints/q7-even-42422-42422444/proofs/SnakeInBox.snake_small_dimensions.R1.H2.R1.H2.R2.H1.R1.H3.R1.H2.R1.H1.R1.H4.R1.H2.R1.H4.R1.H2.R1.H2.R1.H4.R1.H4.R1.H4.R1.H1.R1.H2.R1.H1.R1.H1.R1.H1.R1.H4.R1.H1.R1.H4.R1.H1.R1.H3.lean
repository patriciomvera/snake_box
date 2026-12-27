import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s34201 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162463) (lf 90117) (lf 90117)) (node (lf 10625756967207516209168) (lf 7822239228152575868956) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 4094009373) (lf 8634112159970596012096) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 6493920523659648335884) (lf 1826975) (lf 1826975))) (node (node (lf 756683911430455428) (lf 981870486713761803) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751782949) (lf 864783494143279144) (lf 2751782949) (lf 2751782949)) (node (lf 12027628456416746422278) (lf 1080983764853358682) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15772442795) (lf 6493992588950267789338) (lf 15772442795) (lf 15772442795))) (node (node (lf 5436219409) (lf 1053942377423388726) (lf 5436219409) (lf 5436219409)) (node (lf 792728653582860428) (lf 1008900882584829996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 1103500665894404116) (lf 1695823) (lf 1695823)) (node (lf 8121147481) (lf 1044949476047454278) (lf 8121147481) (lf 8121147481))) (node (node (lf 1269787) (lf 1008922874092453972) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 8633941019886220738618) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109332) (lf 1103490773108179006) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3326247))) (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 123708011454609) (lf 864776897073512476) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819325111) (lf 1053958868151468104) (lf 12819325111) (lf 12819325111)) (node (lf 1013431976446263456) (lf 6493947545257412608012) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 95118293082253) (lf 954855489039663144) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104984289445) (lf 1008898682219397160) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120437257) (lf 1080992561483350122) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175128783) (lf 7674755346455666966554) (lf 16175128783) (lf 16175128783))) (node (node (lf 10134659219) (lf 102263910498362) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 8265006136212335362102) (lf 11745452199) (lf 11745452199)) (node (lf 1827023) (lf 1103490770692259866) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 8043618171440365453450) (lf 123152013983755) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 65425170161703) (lf 8265096210403906191418) (lf 65425170161703) (lf 65425170161703)) (node (lf 118761350283414) (lf 134705745313866) (lf 118761350283414) (lf 118761350283414)) (lf 3473717))) (node (node (node (lf 2483134469) (lf 3473779) (lf 2483134469) (lf 2483134469)) (node (lf 3020234789) (lf 1035913684256079900) (lf 3020234789) (lf 3020234789)) (node (lf 12953567392) (lf 8053882952) (lf 12953567392) (lf 12953567392)) (node (lf 1892455) (lf 1044928581433901068) (lf 1892455) (lf 1892455))) (node (node (lf 385035) (lf 94562832187403) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 8264961094718503436332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416455883) (lf 1103486371437723656) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177961) (lf 7969786163542802956324) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537312389) (lf 105562176946240) (lf 10537312389) (lf 10537312389)) (node (lf 97318524526761) (lf 8265060179407863906358) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085556881) (lf 1103489671851704356) (lf 123709085556881) (lf 123709085556881)) (lf 3162383)) (node (node (lf 87971467575444) (lf 8053882891) (lf 87971467575444) (lf 87971467575444)) (node (lf 991273) (lf 1053944575440011322) (lf 991273) (lf 991273)) (node (lf 12765696389844703002698) (lf 7674512142180183867400) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211591))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 8264961092519480180776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55530505150531) (lf 1053954471044661324) (lf 55530505150531) (lf 55530505150531)) (node (lf 1044962122311188646) (lf 7453250299084138692628) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1433735) (lf 837769595577647158) (lf 1433735) (lf 1433735)) (node (lf 33538124898341) (lf 954857684640268332) (lf 33538124898341) (lf 33538124898341)) (node (lf 1495239061920104516) (lf 1103478675124649996) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1007667) (lf 7674755355251759988778) (lf 1007667) (lf 1007667))) (node (node (lf 12282224791) (lf 126450682888203) (lf 12282224791) (lf 12282224791)) (node (lf 7084346957107568115856) (lf 8634085132875273601078) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1794259) (lf 1103478677137915946) (lf 1794259) (lf 1794259)) (lf 3326235)) (node (node (lf 10805829783) (lf 7084306414808068325404) (lf 10805829783) (lf 10805829783)) (node (lf 105015911211163) (lf 8855355995265201438784) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393756454942) (lf 7674728314962298044424) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3342687) (lf 155659) (lf 155659)) (node (lf 12953329823) (lf 8633895967397272535068) (lf 12953329823) (lf 12953329823)) (node (lf 96111964126363120197550110) (lf 954875276826345544) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332689952801) (lf 7453151215494289850380) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 352267) (lf 1053928081825431563) (lf 352267) (lf 352267)) (node (lf 2751782921) (lf 954855485617012776) (lf 2751782921) (lf 2751782921)) (node (lf 12027736546106338197510) (lf 1080983765390327898) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177963) (lf 7969741122048971030554) (lf 16175177963) (lf 16175177963))) (node (node (lf 14026940557) (lf 100063611633675) (lf 14026940557) (lf 14026940557)) (node (lf 1062946280693858444) (lf 1080958476622889004) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 1103473178237517846) (lf 5302214727) (lf 5302214727)) (lf 1007675)) (node (node (lf 85231410240267290920763402) (lf 1053958868151468043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 499749) (lf 954865381221662778) (lf 499749) (lf 499749)) (node (lf 14967054547) (lf 1103490773510832196) (lf 14967054547) (lf 14967054547)) (lf 3375405))) (node (node (node (lf 1335435) (lf 3391851) (lf 1335435) (lf 1335435)) (node (lf 2885984291) (lf 981870486714122268) (lf 2885984291) (lf 2885984291)) (node (lf 12819292319) (lf 119853479051336) (lf 12819292319) (lf 12819292319)) (node (lf 7181475939) (lf 6051252709085342334988) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479093893) (lf 92365687947275) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044931881915957412) (lf 1080956277062664232) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12101460469257547055112) (lf 134701583917098) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1925351) (lf 7453232291282698944544) (lf 1925351) (lf 1925351))) (node (node (lf 14161207443) (lf 954868683447631936) (lf 14161207443) (lf 14161207443)) (node (lf 1433767) (lf 8855301946572114755638) (lf 1433767) (lf 1433767)) (node (lf 53331750395977) (lf 1103472079396962336) (lf 53331750395977) (lf 53331750395977)) (lf 3514795)) (node (node (lf 18143888236557) (lf 123153356161031) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465887019174) (lf 981886980059775034) (lf 104465887019174) (lf 104465887019174)) (node (lf 53332287332425) (lf 1103503968992739416) (lf 53332287332425) (lf 53332287332425)) (lf 3440955))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552453) (lf 6862963506918730334248) (lf 95119098552453) (lf 95119098552453)) (node (lf 4765294659) (lf 1080992560946430024) (lf 4765294659) (lf 4765294659)) (node (lf 1612353544697692198) (lf 7453340366678639755276) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 647199) (lf 981879282806915083) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 7084387488397454164012) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314784459) (lf 1103496267042521096) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175145137) (lf 1044949473765752868) (lf 16175145137) (lf 16175145137))) (node (node (lf 1237015) (lf 112155286896651) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 918834387595395126) (lf 132503030849705) (lf 132503030849705)) (node (lf 1008921229322190992) (lf 1103500666968145956) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293455)) (node (node (lf 1302559) (lf 126451891093515) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 981890277923422272) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245066955) (lf 6125057697579801018376) (lf 122610245066955) (lf 122610245066955)) (lf 3342663))) (node (node (node (lf 1122439) (lf 126452897726475) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 819747499211669544) (lf 100616656707747) (lf 100616656707747)) (node (lf 55531042054213) (lf 1008922871475208276) (lf 55531042054213) (lf 55531042054213)) (node (lf 131957033582760) (lf 7674755343157132083220) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1695919) (lf 100064618414134) (lf 1695919) (lf 1695919)) (node (lf 11068316686594672508964) (lf 1035922479140896812) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 114912724082885) (lf 1103496267310956556) (lf 114912724082885) (lf 114912724082885)) (node (lf 13651140118577370775602) (lf 7674755358550294872112) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10805764233) (lf 131950724382792) (lf 10805764233) (lf 10805764233)) (node (lf 8855301943827497287824) (lf 1080963973644058678) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14698569875) (lf 1103496269324222506) (lf 14698569875) (lf 14698569875)) (lf 3473693)) (node (node (lf 12819095707) (lf 6715389547731715719196) (lf 12819095707) (lf 12819095707)) (node (lf 104466155389082) (lf 954868682172563520) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321435) (lf 7969885227341442498568) (lf 15101321435) (lf 15101321435)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (node (lf 12953329821) (lf 837755297430192156) (lf 12953329821) (lf 12953329821)) (node (lf 106115691405495) (lf 1035940071326974024) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457250336) (lf 1044916486805815308) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1400971) (lf 85771236081692) (lf 1400971) (lf 1400971)) (node (lf 3288670217) (lf 7822338313941447966760) (lf 3288670217) (lf 3288670217)) (node (lf 1035941177349128326) (lf 1053965466160939104) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177901) (lf 7305676349792728727578) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 1008908577555300363) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 837769592960401462) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 1103490770423824406) (lf 14027448519) (lf 14027448519)) (lf 1999084)) (node (node (lf 102814874558611) (lf 1008926169741606923) (lf 102814874558611) (lf 102814874558611)) (node (lf 1387141673934684180) (lf 1035930175722291258) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 14967054487) (lf 1103503967650562116) (lf 14967054487) (lf 14967054487)) (lf 3522861))) (node (node (node (lf 1597603) (lf 3539307) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 85769960620060) (lf 12013838499) (lf 12013838499)) (node (lf 4362592289) (lf 119854821228616) (lf 4362592289) (lf 4362592289)) (node (lf 15504007331) (lf 7969732107153134878732) (lf 15504007331) (lf 15504007331))) (node (node (lf 7526974222789667537028) (lf 92368037412904) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044931881915941000) (lf 1053934679835361320) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 58829174317131) (lf 1103463281693196296) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892559) (lf 6494001601647080685604) (lf 1892559) (lf 1892559))) (node (node (lf 1220629) (lf 1008911878976176192) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 981884780365283382) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192721) (lf 1103496268653133856) (lf 62128917192721) (lf 62128917192721)) (lf 3227913)) (node (node (lf 10478020867438799962124) (lf 126452897726564) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 855784546461073558) (lf 8486511182484352008250) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549304248956297288) (lf 127558247997534) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3162431))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 92370051022980) (lf 8264916056523206393896) (lf 92370051022980) (lf 92370051022980)) (node (lf 13356277955) (lf 954875279242330188) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 1044946173620207628) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187975) (lf 94564711235595) (lf 1187975) (lf 1187975)) (node (lf 8633859947400709554314) (lf 837764095402262572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478226456714) (lf 1103463281961631756) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507057660081) (lf 7453340380972290916390) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1252030385236402182) (lf 116557561364552) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 132503030833321) (lf 8634031089679745056822) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898653840) (lf 1103475378334548006) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3227927)) (node (node (lf 6375612447) (lf 128650914381835) (lf 6375612447) (lf 6375612447)) (node (lf 34638576050203) (lf 1053947873035092032) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 6494001586253917896712) (lf 122060489244874) (lf 122060489244874)) (lf 3162443))) (node (node (node (lf 1122313) (lf 819740903148535836) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 8264979106917989695528) (lf 100617059360931) (lf 100617059360931)) (node (lf 117111747289221) (lf 116556286427220) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630370142498865226) (lf 7674611229068567592982) (lf 1630370142498865226) (lf 1630370142498865226))) (node (node (lf 2214731789) (lf 954863185889493046) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 8633995055385167888428) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 127552745070604) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 7969885260326791331908) (lf 1859795) (lf 1859795))) (node (node (lf 14563942549) (lf 112156897542155) (lf 14563942549) (lf 14563942549)) (node (lf 483379) (lf 1053942376416755766) (lf 483379) (lf 483379)) (node (lf 48933972254741) (lf 1103490772168654896) (lf 48933972254741) (lf 48933972254741)) (lf 3211553)) (node (node (lf 14966841503) (lf 7527046286976412385308) (lf 14966841503) (lf 14966841503)) (node (lf 499771) (lf 1008911876358930496) (lf 499771) (lf 499771)) (node (lf 15101321423) (lf 1044949471886704648) (lf 15101321423) (lf 15101321423)) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 7527136358968959959068) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575607) (lf 981901273039798344) (lf 12953575607) (lf 12953575607)) (node (lf 123709622460577) (lf 7674521151578461880332) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 80999653353768227677749252) (lf 819747500486737960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824393) (lf 954855486690852904) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933703852103) (lf 128650914381924) (lf 48933703852103) (lf 48933703852103)) (node (lf 1974507) (lf 1044928582373425178) (lf 1974507) (lf 1974507))) (node (node (lf 1204243) (lf 1035930175722176523) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 864791188845625398) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 1103472078994309146) (lf 14966972619) (lf 14966972619)) (lf 3195139)) (node (node (lf 120409073868947) (lf 1053962166686400523) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228309015) (lf 8265060181606887161914) (lf 4228309015) (lf 4228309015)) (node (lf 14161600663) (lf 1103500669249847366) (lf 14161600663) (lf 14161600663)) (lf 3260721))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 1008892085149630492) (lf 15235080355) (lf 15235080355)) (node (lf 11806208975238779502624) (lf 123153356161096) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 195719848542276) (lf 7305676342096147333132) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 139275) (lf 837764092583575563) (lf 139275) (lf 139275)) (node (lf 58827831894059) (lf 819749695013699628) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979607107) (lf 1103472077786349576) (lf 58829979607107) (lf 58829979607107)) (node (lf 24696987728) (lf 7674611236765148987428) (lf 24696987728) (lf 24696987728))) (node (node (lf 5704491029) (lf 1035933474257109003) (lf 5704491029) (lf 5704491029)) (node (lf 91882494649641645491191848) (lf 1053942375476953142) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 123709085573325) (lf 127554087247904) (lf 123709085573325) (lf 123709085573325)) (lf 3178765)) (node (node (lf 88521223397517) (lf 128652189450340) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120705079) (lf 1053944574500438074) (lf 8120705079) (lf 8120705079)) (node (lf 15101272277) (lf 7453115184498247565320) (lf 15101272277) (lf 15101272277)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (node (lf 56628003282983) (lf 7084369471799921393704) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624729795) (lf 1008918474770874444) (lf 13624729795) (lf 13624729795)) (node (lf 15504007367) (lf 7969687075554907602964) (lf 15504007367) (lf 15504007367))) (node (node (lf 1302667) (lf 1080958476085461003) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 8265006130714777223212) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1103469879031496716) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 7969786166841337839658) (lf 974947) (lf 974947))) (node (node (lf 12282224791) (lf 6711476231) (lf 12282224791) (lf 12282224791)) (node (lf 106114751733905) (lf 8634058111277509328950) (lf 106114751733905) (lf 106114751733905)) (node (lf 1745107) (lf 1103490771497566246) (lf 1745107) (lf 1745107)) (lf 3195163)) (node (node (lf 4228112407) (lf 131950724448368) (lf 4228112407) (lf 4228112407)) (node (lf 94905178124558541550600218) (lf 8043699256020504772672) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 999919527894007962) (lf 7453277314084833198088) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440973))) (node (node (node (lf 9740205152082650513412) (lf 864776899690758172) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8486322024707362447494) (lf 864783492264230952) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 116561454579844) (lf 8486511200076538052698) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906726091) (lf 7674755344256643710998) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288473609) (lf 1008906381418037302) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 8265123224305089069100) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 1103478675661520916) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007253) (lf 1044949475913236548) (lf 2007253) (lf 2007253))) (node (node (lf 118757994446996) (lf 112159515148364) (lf 118757994446996) (lf 118757994446996)) (node (lf 12550856883) (lf 7822284280641524072506) (lf 12550856883) (lf 12550856883)) (node (lf 1531270608053633044) (lf 1103503966308384816) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211559)) (node (node (lf 10625612834976808796176) (lf 6863008536317934354460) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362575917) (lf 1035933474257403968) (lf 4362575917) (lf 4362575917)) (node (lf 14967070879) (lf 5903624713299868942348) (lf 14967070879) (lf 14967070879)) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 8043600157037493141532) (lf 10805829789) (lf 10805829789)) (node (lf 1564735) (lf 1035933475465379904) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7010429357724455305228) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 1008892084880637963) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 8633941009990616088616) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217785703672605851654) (lf 119854821310554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 7453223280784909303834) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940489) (lf 1053942377691824182) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907620) (lf 94566053871660) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465227) (lf 134705744871444) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161176) (lf 1044953874094030918) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 50031738724379) (lf 116554944118795) (lf 50031738724379) (lf 50031738724379)) (node (lf 837769598262853778) (lf 8855301948771138011194) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9002984002601856041108) (lf 1103496270666399806) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162411))) (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624773776) (lf 8633941003393546321948) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325103) (lf 1080980466318344264) (lf 12819325103) (lf 12819325103)) (node (lf 123709555343520) (lf 7453178237092054122508) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 112710479126669) (lf 981877083783626763) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104447385737) (lf 8486511172588747358248) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 134700107522068) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175128751) (lf 7969903251635556663322) (lf 16175128751) (lf 16175128751))) (node (node (lf 10403094675) (lf 105557948629003) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 864791190724673590) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 909811795379175450) (lf 1712209) (lf 1712209)) (lf 3326211)) (node (node (lf 8043618172539877081226) (lf 123154631262304) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015642841255) (lf 954865382295502906) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060287819926) (lf 1103500669920936016) (lf 122060287819926) (lf 122060287819926)) (lf 3506485))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 6778331173) (lf 1053928082765594652) (lf 6778331173) (lf 6778331173)) (node (lf 106115624206496) (lf 1053968763756265544) (lf 106115624206496) (lf 106115624206496)) (node (lf 56631493189671) (lf 7453277316283856453644) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647179) (lf 918828887084204043) (lf 647179) (lf 647179)) (node (lf 96218878664867) (lf 819749696892747820) (lf 96218878664867) (lf 96218878664867)) (node (lf 129206509478091) (lf 1103489669972656136) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175177937) (lf 1044931881579446308) (lf 16175177937) (lf 16175177937))) (node (node (lf 14295474325) (lf 105561169854475) (lf 14295474325) (lf 14295474325)) (node (lf 106114751783085) (lf 918834386253217846) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178579089) (lf 1103490771363348516) (lf 132505178579089) (lf 132505178579089)) (lf 3211535)) (node (node (lf 87971467575436) (lf 9329115236) (lf 87971467575436) (lf 87971467575436)) (node (lf 8120705065) (lf 1080966173204283450) (lf 8120705065) (lf 8120705065)) (node (lf 12765696389844703002650) (lf 7305586267904576503816) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227975))) (node (node (node (lf 188423) (lf 100064886702087) (lf 188423) (lf 188423)) (node (lf 88859811120682653817520134) (lf 819747497869492264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042021443) (lf 1080976068808933452) (lf 55531042021443) (lf 55531042021443)) (node (lf 132506789404841) (lf 7305793440084505690132) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1695879) (lf 864791193073483830) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 981879282807144492) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104460) (lf 1103489670241091596) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811091) (lf 8191264189316566958122) (lf 811091) (lf 811091))) (node (node (lf 10805764245) (lf 128649974579211) (lf 10805764245) (lf 10805764245)) (node (lf 8855301943827497320616) (lf 8855446061760190873654) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1728707) (lf 1103489672254357546) (lf 1728707) (lf 1728707)) (lf 3375389)) (node (node (lf 12819112095) (lf 756690504137375772) (lf 12819112095) (lf 12819112095)) (node (lf 102816351084699) (lf 918839885153534016) (lf 102816351084699) (lf 102816351084699)) (node (lf 1576312652513787934) (lf 7969876220142187741192) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3244369)))) (node (node (node (node (lf 286731) (lf 3408225) (lf 286731) (lf 286731)) (node (lf 15100813471) (lf 8855256896282189807644) (lf 15100813471) (lf 15100813471)) (node (lf 11732417495893935570974) (lf 981896874993221704) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 53332287299617) (lf 7674512144379207122956) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 614411) (lf 1080949679992307723) (lf 614411) (lf 614411)) (node (lf 3288670245) (lf 92365688209448) (lf 3288670245) (lf 3288670245)) (node (lf 13893165251) (lf 1035951066443448416) (lf 13893165251) (lf 13893165251)) (node (lf 15906726093) (lf 1044926383350136858) (lf 15906726093) (lf 15906726093))) (node (node (lf 10805715081) (lf 100064887242806) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 837769591081353270) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1103478675795738646) (lf 6375989323) (lf 6375989323)) (lf 1007677)) (node (node (lf 85232590957989897410068490) (lf 116557293224020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 499733) (lf 981886979388538938) (lf 499733) (lf 499733)) (node (lf 14564352199) (lf 1103496271069052996) (lf 14564352199) (lf 14564352199)) (lf 3440941))) (node (node (node (lf 1597579) (lf 3441003) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 1008892084880998428) (lf 2886000675) (lf 2886000675)) (node (lf 7084410014100092207262) (lf 1035947767908483144) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181492323) (lf 7453205258689818394636) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552835717) (lf 92368305684520) (lf 112711552835717) (lf 112711552835717)) (node (lf 8560081976655523119240) (lf 92367030616104) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12101460473106039078920) (lf 134704134053968) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15772475567) (lf 7453250305681208459296) (lf 15772475567) (lf 15772475567))) (node (node (lf 12013756563) (lf 981890277923356683) (lf 12013756563) (lf 12013756563)) (node (lf 1564847) (lf 864791192066850870) (lf 1564847) (lf 1564847)) (node (lf 62127843418185) (lf 1103478676466827296) (lf 62127843418185) (lf 62127843418185)) (lf 3383707)) (node (node (lf 15944730714125) (lf 123154362990688) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465887019158) (lf 8634058113476532584506) (lf 104465887019158) (lf 104465887019158)) (node (lf 66526963769429) (lf 134705745428568) (lf 66526963769429) (lf 66526963769429)) (lf 3473723))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 774711505958748292) (lf 7084324435803647606824) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5033730115) (lf 128650914381896) (lf 5033730115) (lf 5033730115)) (node (lf 13208400238163494748198) (lf 7674728317161321299980) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 647215) (lf 1008900880973791243) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 837764093523214380) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314768067) (lf 1103500665089097736) (lf 129207314768067) (lf 129207314768067)) (node (lf 16174948529) (lf 1044928583178731558) (lf 16174948529) (lf 16174948529))) (node (node (lf 10256632915856606773254) (lf 112159514787912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607919) (lf 8265096208204882935862) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080978823360118928) (lf 1103503965503078436) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326223)) (node (node (lf 2214846491) (lf 126453166309478) (lf 2214846491) (lf 2214846491)) (node (lf 33539064487963) (lf 1008911876090298432) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610245066907) (lf 6493992579054663139336) (lf 122610245066907) (lf 122610245066907)) (lf 3408201))) (node (node (node (lf 1237127) (lf 756690508365234204) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 7084387486198430908456) (lf 100617059377319) (lf 100617059377319)) (node (lf 55531042086981) (lf 8486511196778003169364) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638249640) (lf 1044949472692011028) (lf 15638249640) (lf 15638249640))) (node (node (lf 7600842271574581133446) (lf 100064886849590) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068316686594672508940) (lf 94566053642284) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 130305886871749) (lf 936825696562053132) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007267) (lf 8191264192615101841456) (lf 2007267) (lf 2007267))) (node (node (lf 14563942551) (lf 9060679752) (lf 14563942551) (lf 14563942551)) (node (lf 8855301943827363070096) (lf 100063612010550) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1744981) (lf 134705745051690) (lf 1744981) (lf 1744981)) (lf 3490077)) (node (node (lf 14966579355) (lf 6862963500321660567580) (lf 14966579355) (lf 14966579355)) (node (lf 102816283967642) (lf 8265123235300205346880) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321423) (lf 1044943974328483848) (lf 15101321423) (lf 15101321423)) (lf 3424597)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 15100813469) (lf 837755299309240348) (lf 15100813469) (lf 15100813469)) (node (lf 12953575611) (lf 1053954470104891464) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401054597152) (lf 5682272791614206427148) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1663115) (lf 774711497837576203) (lf 1663115) (lf 1663115)) (node (lf 97318121824421) (lf 918826689671823400) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453701) (lf 1080987063925211232) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 7453250302382673575962) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027071633) (lf 1008908580441292858) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 8633913996089433210934) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 1103496267982045206) (lf 14966989007) (lf 14966989007)) (lf 1827007)) (node (node (lf 120407060603027) (lf 1008926172627337306) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 1053944574500208698) (lf 1499191) (lf 1499191)) (node (lf 14564253847) (lf 134705745264708) (lf 14564253847) (lf 14564253847)) (lf 3178801))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 918820093944234012) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 123152013983816) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442819) (lf 1044925282898968588) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046280383705464964) (lf 92368305848360) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 1080956277599633448) (lf 1400875) (lf 1400875)) (node (lf 50032947060803) (lf 1103464381204840456) (lf 50032947060803) (lf 50032947060803)) (node (lf 1892527) (lf 7453232293481722200100) (lf 1892527) (lf 1892527))) (node (node (lf 46731190509587) (lf 105562176782400) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446957) (lf 1008906378532159542) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553310987325458780586000) (lf 1103500666699710496) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3260681)) (node (node (lf 10478020865789331144716) (lf 126450683117579) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 532535) (lf 8634085135074296856634) (lf 532535) (lf 532535)) (node (lf 15101272277) (lf 5460866824533992112136) (lf 15101272277) (lf 15101272277)) (lf 3244351))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 94569074278532) (lf 8855211866882985787432) (lf 94569074278532) (lf 94569074278532)) (node (lf 13624713411) (lf 981896877006602316) (lf 13624713411) (lf 13624713411)) (node (lf 15638257863) (lf 1044949472155140108) (lf 15638257863) (lf 15638257863))) (node (node (lf 1302673) (lf 94567328940076) (lf 1302673) (lf 1302673)) (node (lf 8633913991695816810634) (lf 837764096744439852) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058123378647646346) (lf 666609718919331852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506789224625) (lf 7674728331454972461094) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671546515) (lf 119856096297032) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766673) (lf 8855392018564662329398) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 1103478676869480486) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 2080595991) (lf 128652189565034) (lf 2080595991) (lf 2080595991)) (node (lf 32439015923739) (lf 1080969471201968192) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489244826) (lf 7453232278088559411208) (lf 122060489244826) (lf 122060489244826)) (lf 3195211))) (node (node (node (lf 9740061023700435124228) (lf 819740903416971292) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 837761896379007016) (lf 127005875298467) (lf 127005875298467)) (node (lf 116561924366530) (lf 1035944470581657684) (lf 116561924366530) (lf 116561924366530)) (node (lf 1630370142498865194) (lf 7453367393773962166294) (lf 1630370142498865194) (lf 1630370142498865194))) (node (node (lf 3288473613) (lf 981884783385329718) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 918828890037256236) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 1103469879568367636) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 1044943978355015748) (lf 1859763) (lf 1859763))) (node (node (lf 14563844233) (lf 1035940071326973963) (lf 14563844233) (lf 14563844233)) (node (lf 3959873587) (lf 1080963974181027894) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 1103492971191943216) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244321)) (node (node (lf 8191210140627843104918) (lf 7822194192156302082076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094124077) (lf 8486511185782886891584) (lf 4094124077) (lf 4094124077)) (node (lf 15101321375) (lf 1044953869933281288) (lf 15101321375) (lf 15101321375)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 7822284264148849655836) (lf 12953329809) (lf 12953329809)) (node (lf 12953575599) (lf 1008922871206674504) (lf 12953575599) (lf 12953575599)) (node (lf 123709958062288) (lf 6051225687487578062860) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 81000833945388945089052676) (lf 837761898996252712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128104984289447) (lf 8855392010868080934952) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120453641) (lf 131949449314404) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175161551) (lf 7969849208440028119066) (lf 16175161551) (lf 16175161551))) (node (node (lf 1543675923) (lf 1053944574500093963) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 7527136373262611120182) (lf 11879702695) (lf 11879702695)) (node (lf 1695947) (lf 765696607303057434) (lf 1695947) (lf 1695947)) (lf 3227907)) (node (node (lf 6862900449933387776138) (lf 119855828107354) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3691307031) (lf 918836585276473402) (lf 3691307031) (lf 3691307031)) (node (lf 14966907031) (lf 134705745281094) (lf 14966907031) (lf 14966907031)) (lf 3309873))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 8486511165991677591580) (lf 12013887651) (lf 12013887651)) (node (lf 106115691323553) (lf 126450683117640) (lf 106115691323553) (lf 106115691323553)) (node (lf 195719848542244) (lf 7453250294686092181516) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 253969) (lf 837764098019508268) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 7527091331768779194412) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291179273090748661770) (lf 1103473177297993736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 24696987696) (lf 7969759141945038684196) (lf 24696987696) (lf 24696987696))) (node (node (lf 5704425477) (lf 1035933476740448320) (lf 5704425477) (lf 5704425477)) (node (lf 91882494582086001678942224) (lf 1080963973643829302) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595533) (lf 1103473179177041956) (lf 132505178595533) (lf 132505178595533)) (lf 3195149)) (node (node (lf 86322065875085) (lf 131948912345099) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120623145) (lf 1080966172667314234) (lf 8120623145) (lf 8120623145)) (node (lf 1794139) (lf 7674476113383164837896) (lf 1794139) (lf 1794139)) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 56628540153895) (lf 819747495990444072) (lf 56628540153895) (lf 56628540153895)) (node (lf 14161600707) (lf 1035940071327170636) (lf 14161600707) (lf 14161600707)) (node (lf 15504007335) (lf 6051252713483388846100) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433739) (lf 94567060668460) (lf 1433739) (lf 1433739)) (node (lf 26941055131685) (lf 864785693166534700) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 1103472078054785036) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 7453367404769078444074) (lf 974931) (lf 974931))) (node (node (lf 1302679) (lf 6711476235) (lf 1302679) (lf 1302679)) (node (lf 132504104607913) (lf 981884782378696758) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698586323) (lf 1103496269055787046) (lf 14698586323) (lf 14698586323)) (lf 3244315)) (node (node (lf 6375596055) (lf 6346436651858344083484) (lf 6375596055) (lf 6375596055)) (node (lf 94905178115550791936065562) (lf 8265060184905422045248) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 1044931879700398088) (lf 1826911) (lf 1826911)) (lf 3457357))) (node (node (node (lf 9740205152083120300038) (lf 85771235688476) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8486322024707295297670) (lf 7527136365566029725736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 954875284410613892) (lf 8634085152666482901082) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906726059) (lf 6051252716781923729434) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957257) (lf 100062269456395) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577765) (lf 981879284820557868) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697804) (lf 1103489670777962516) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147495) (lf 1044953873959813188) (lf 8121147495) (lf 8121147495))) (node (node (lf 118757323341960) (lf 981901273039798283) (lf 118757323341960) (lf 118757323341960)) (node (lf 12282388643) (lf 8043645209526441345082) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522401300) (lf 134705745100848) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227943)) (node (node (lf 10625756950164884652048) (lf 7084369465202851627036) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362575901) (lf 1053947873035321408) (lf 4362575901) (lf 4362575901)) (node (lf 14967070927) (lf 6051198665889813790732) (lf 14967070927) (lf 14967070927)) (lf 3473755))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 8264961085922410414108) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356244535) (lf 1053947873974894656) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018385) (lf 7231790286609372577804) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 106507) (lf 1008892087766876188) (lf 106507) (lf 106507)) (node (lf 3288670247) (lf 864783495485456424) (lf 3288670247) (lf 3288670247)) (node (lf 12027736542807803314182) (lf 1035947769116541018) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 129207851638955) (lf 6272640667264605274138) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715085) (lf 1080963975456096310) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693907596) (lf 1035922480349102124) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465223) (lf 1103469879702585366) (lf 5436465223) (lf 5436465223)) (node (lf 1007723) (lf 1044953874765119568) (lf 1007723) (lf 1007723))) (node (node (lf 50031738740763) (lf 1035944471588290644) (lf 50031738740763) (lf 50031738740763)) (node (lf 499763) (lf 864793391090106426) (lf 499763) (lf 499763)) (node (lf 1098995421161226388) (lf 1103500668712976446) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195179))) (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 864776898415689756) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 116556286296136) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 7674539165976971395084) (lf 1859683) (lf 1859683))) (node (node (lf 112711552868493) (lf 1008898681950502923) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104984289417) (lf 8634085125178692206632) (lf 128104984289417) (lf 128104984289417)) (node (lf 48933703852041) (lf 134700912828448) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974479) (lf 1044949473094664218) (lf 1974479) (lf 1974479))) (node (node (lf 10403111059) (lf 105562444988480) (lf 10403111059) (lf 10403111059)) (node (lf 1433771) (lf 8486367065097252634678) (lf 1433771) (lf 1433771)) (node (lf 53331750412361) (lf 936833393143447578) (lf 53331750412361) (lf 53331750412361)) (lf 3416479)) (node (node (lf 1286173) (lf 1035951066443415563) (lf 1286173) (lf 1286173)) (node (lf 100617327796375) (lf 8634031091878768312378) (lf 100617327796375) (lf 100617327796375)) (node (lf 122059885166742) (lf 134705745363024) (lf 122059885166742) (lf 122059885166742)) (lf 3522869))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 6778363941) (lf 1080949680529866780) (lf 6778363941) (lf 6778363941)) (node (lf 12953452704) (lf 1080990361923141704) (lf 12953452704) (lf 12953452704)) (node (lf 65427854647335) (lf 7674638245168773726220) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385031) (lf 918828891312324652) (lf 385031) (lf 385031)) (node (lf 102816082665643) (lf 8855256905078282829868) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 1103490769484300296) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177905) (lf 7674728330355460833316) (lf 16175177905) (lf 16175177905))) (node (node (lf 14295408773) (lf 105562445381696) (lf 14295408773) (lf 14295408773)) (node (lf 132503030849709) (lf 8486421108292781178934) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353681) (lf 1103496268921569316) (lf 132506252353681) (lf 132506252353681)) (lf 3244303)) (node (node (lf 86321998758028) (lf 1053968763756265483) (lf 86321998758028) (lf 86321998758028)) (node (lf 1531963) (lf 918839882200711232) (lf 1531963) (lf 1531963)) (node (lf 12765696389844702937114) (lf 6272586614173472079880) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260743))) (node (node (node (lf 319495) (lf 9060286475) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 8486322021404397453352) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 46734412161093) (lf 8634058127770183745620) (lf 46734412161093) (lf 46734412161093)) (node (lf 16108036326) (lf 7674728321559367811092) (lf 16108036326) (lf 16108036326))) (node (node (lf 1433759) (lf 864791188308672523) (lf 1433759) (lf 1433759)) (node (lf 33538393350181) (lf 1008900880974020652) (lf 33538393350181) (lf 33538393350181)) (node (lf 1495237412451287052) (lf 1103490769752735756) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 7674728336952530599984) (lf 811059) (lf 811059))) (node (node (lf 10134659209) (lf 128652189450312) (lf 10134659209) (lf 10134659209)) (node (lf 8855234388183685070992) (lf 1008906380142968886) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728659) (lf 1103490771766001706) (lf 1728659) (lf 1728659)) (lf 3391773)) (node (node (lf 14966595743) (lf 756690506016423964) (lf 14966595743) (lf 14966595743)) (node (lf 104466155454634) (lf 8265096213702441074752) (lf 104466155454634) (lf 104466155454634)) (node (lf 1576312102422429726) (lf 1044942874816839688) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3440993) (lf 548875) (lf 548875)) (node (lf 123708011454623) (lf 819740902141902876) (lf 123708011454623) (lf 123708011454623)) (node (lf 11732417495893667069982) (lf 1008918473160097864) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315920) (lf 7969660049559096819724) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1155211) (lf 85770967646236) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 1053934678895558696) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503777987) (lf 123153356193888) (lf 15503777987) (lf 15503777987)) (node (lf 15906726061) (lf 6494019610548032061466) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456905) (lf 102263910105146) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 8043618185729653817398) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1103486372377247766) (lf 6375989319) (lf 6375989319)) (lf 25502367804)) (node (node (lf 102815008792731) (lf 116556286296075) (lf 102815008792731) (lf 102815008792731)) (node (lf 303125) (lf 1008908577555415098) (lf 303125) (lf 303125)) (node (lf 14564352151) (lf 936856482887630916) (lf 14564352151) (lf 14564352151)) (lf 3457325))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 85768618442780) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 1053962166686400584) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 6272631652368769122316) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552966797) (lf 1035920282600914984) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044928033423917192) (lf 8855473075661373751336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 16443572347) (lf 1663051) (lf 1663051)) (node (lf 1925327) (lf 1044942876427452448) (lf 1925327) (lf 1925327))) (node (node (lf 14161240211) (lf 1008911878707740736) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 918834384642572342) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 1103489671583268896) (lf 62128917192781) (lf 62128917192781)) (lf 3178761)) (node (node (lf 18143888187405) (lf 123153356161035) (lf 18143888187405) (lf 18143888187405)) (node (lf 100617260679318) (lf 981886981401952314) (lf 100617260679318) (lf 100617260679318)) (node (lf 66526426865737) (lf 127557845344344) (lf 66526426865737) (lf 66526426865737)) (lf 3506491))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 94569275629730) (lf 774711499716657192) (lf 94569275629730) (lf 94569275629730)) (node (lf 5033746499) (lf 131949449314376) (lf 5033746499) (lf 5033746499)) (node (lf 15638257891) (lf 7969876222341210996748) (lf 15638257891) (lf 15638257891))) (node (node (lf 81605370723245044590002182) (lf 1008900883859898412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 7527109346167288709164) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043708269824413548682) (lf 1103503963624030216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057856721) (lf 7453277330577507614758) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1252017190627065862) (lf 116553870278663) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106114751766697) (lf 954863183272247350) (lf 106114751766697) (lf 106114751766697)) (node (lf 8855446076609906966672) (lf 134705745002532) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3162391)) (node (node (lf 2214846487) (lf 1080992560946429963) (lf 2214846487) (lf 2214846487)) (node (lf 33539064422427) (lf 105559827742784) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245001371) (lf 7453223270889304653832) (lf 122610245001371) (lf 122610245001371)) (lf 3457353))) (node (node (node (lf 1368199) (lf 774704900767711243) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 7527109343968265453608) (lf 127005338443943) (lf 127005338443943)) (node (lf 55530505150469) (lf 8634085149367948017748) (lf 55530505150469) (lf 55530505150469)) (node (lf 16108036264) (lf 1044923084546768918) (lf 16108036264) (lf 16108036264))) (node (node (lf 1187857) (lf 918834388870463542) (lf 1187857) (lf 1187857)) (node (lf 11068316684945203691532) (lf 8265060173910305767468) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 112713566560397) (lf 1103500665357533196) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 1044942878440718398) (lf 2007251) (lf 2007251))) (node (node (lf 14563860617) (lf 9329115208) (lf 14563860617) (lf 14563860617)) (node (lf 1466419) (lf 1035927977907241014) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 1103486374122078256) (lf 48933972369477) (lf 48933972369477)) (lf 3522845)) (node (node (lf 12819095703) (lf 7084324429206577840156) (lf 12819095703) (lf 12819095703)) (node (lf 855786745484361882) (lf 981890278594658368) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843423) (lf 7674755336560062316552) (lf 1843423) (lf 1843423)) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 837755300651417628) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691372719) (lf 1080976068271767624) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179345) (lf 7231799293808627335180) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155085) (lf 774711504212951080) (lf 1155085) (lf 1155085)) (node (lf 92919941079177) (lf 8486421100596199784488) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964805) (lf 1080990361923141732) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080994218401956012) (lf 7674611231267590848538) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14027202705) (lf 102261292744715) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 8855274924974350483510) (lf 4228243499) (lf 4228243499)) (node (lf 1712335) (lf 134705744887830) (lf 1712335) (lf 1712335)) (lf 1818814)) (node (node (lf 120409073885339) (lf 119853479051275) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691405351) (lf 1080966172667084858) (lf 3691405351) (lf 3691405351)) (node (lf 14967005383) (lf 1103492972668338246) (lf 14967005383) (lf 14967005383)) (lf 3211569))) (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 954848890963263516) (lf 11476983971) (lf 11476983971)) (node (lf 4362575921) (lf 1035951066443415624) (lf 4362575921) (lf 4362575921)) (node (lf 15772442787) (lf 7453232280287582666764) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980976582794) (lf 819749699241558060) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 32438613270563) (lf 6863008545114027376684) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829979623499) (lf 1103466580228128776) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080992568866095278) (lf 1044926384021225508) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 5704425491) (lf 105559827677195) (lf 5704425491) (lf 5704425491)) (node (lf 62126769446953) (lf 100062269603894) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901283135817486237712) (lf 1103503965234642976) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293449)) (node (node (lf 10478020867438799912972) (lf 126453166162020) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 450601) (lf 8855446063959214129210) (lf 450601) (lf 450601)) (node (lf 1777877) (lf 6272523563778688778248) (lf 1777877) (lf 1777877)) (lf 3277119))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 94569275629700) (lf 774711502937882664) (lf 94569275629700) (lf 94569275629700)) (node (lf 14161584323) (lf 1008918473428697164) (lf 14161584323) (lf 14161584323)) (node (lf 15638257831) (lf 7674521155976508391444) (lf 15638257831) (lf 15638257831))) (node (node (lf 1433745) (lf 1035922479140667403) (lf 1433745) (lf 1433745)) (node (lf 8633913990596238000266) (lf 864785691287486508) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058124478159274122) (lf 1103466580496564236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1085497268139327664) (lf 1044942876830105638) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12282159251) (lf 123151745351691) (lf 12282159251) (lf 12282159251)) (node (lf 132504104607917) (lf 954863184614424630) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 1103486373450989606) (lf 6107603027) (lf 6107603027)) (lf 3293463)) (node (node (lf 4228112411) (lf 131950456012912) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124558541550665770) (lf 105561169920064) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122060489179290) (lf 1044926382142177288) (lf 122060489179290) (lf 122060489179290)) (lf 3342667))) (node (node (node (lf 9740205138888510980100) (lf 837755301926486044) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6715398561535624495238) (lf 8633913988392851816488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 954875284410613892) (lf 1053958869091172436) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630370142498668586) (lf 7674728322658879438870) (lf 1630370142498668586) (lf 1630370142498668586))) (node (node (lf 5435957261) (lf 981884783653765174) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 8265096202707324796972) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1103472078591655956) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 1044946177378304068) (lf 1728691) (lf 1728691))) (node (node (lf 14563942537) (lf 1053954470104891403) (lf 14563942537) (lf 14563942537)) (node (lf 3959840803) (lf 864793387868880954) (lf 3959840803) (lf 3959840803)) (node (lf 1531272257522515988) (lf 1103496269726875696) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277089)) (node (node (lf 1318945) (lf 774704904525938716) (lf 1318945) (lf 1318945)) (node (lf 4094124061) (lf 8634085138372831739968) (lf 4094124061) (lf 4094124061)) (node (lf 14967070927) (lf 5534689831825006821388) (lf 14967070927) (lf 14967070927)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 8043645193033766928412) (lf 15100813457) (lf 15100813457)) (node (lf 12953575583) (lf 116554944118856) (lf 12953575583) (lf 12953575583)) (node (lf 123709958062240) (lf 6125012663782550487052) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 81000834017446539126980612) (lf 864783496760524840) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447402121) (lf 954855488033030184) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964745) (lf 1053968764695822438) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175161519) (lf 1044942876024799258) (lf 16175161519) (lf 16175161519))) (node (node (lf 1812127763) (lf 1053944576715079738) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 7822284278442500816950) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 1103478676064174106) (lf 14966972615) (lf 14966972615)) (lf 3252619)) (node (node (lf 8043492070650799079562) (lf 119854821228555) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638307680295) (lf 918836586618650682) (lf 34638307680295) (lf 34638307680295)) (node (lf 122060287918278) (lf 1103496271471706186) (lf 122060287918278) (lf 122060287918278)) (lf 3375413))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 1008892086491807772) (lf 15235113123) (lf 15235113123)) (node (lf 106115624206496) (lf 128649974808648) (lf 106115624206496) (lf 106115624206496)) (node (lf 1603336999258325028) (lf 7674611223571009454092) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385041) (lf 864785690750451723) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 7822239236948668891180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 1103475376321282056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317723467824) (lf 8191120070829955956772) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10537312403) (lf 1053947874981527616) (lf 10537312403) (lf 10537312403)) (node (lf 91882494649641645491191824) (lf 100063611781174) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132506252353743) (lf 1103478676735262756) (lf 132506252353743) (lf 132506252353743)) (lf 3244301)) (node (node (lf 88521223348365) (lf 131950724382820) (lf 88521223348365) (lf 88521223348365)) (node (lf 532521) (lf 102262635266106) (lf 532521) (lf 532521)) (node (lf 52232909840411) (lf 7231790284410349322248) (lf 52232909840411) (lf 52232909840411)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 7527091329569755938856) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161633475) (lf 112158239916108) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 7453232284685629177876) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695883) (lf 94566053412875) (lf 1695883) (lf 1695883)) (node (lf 33538393350187) (lf 864785694508711980) (lf 33538393350187) (lf 33538393350187)) (node (lf 42336231399437) (lf 1103473177566429196) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007715) (lf 7674728333653995716650) (lf 1007715) (lf 1007715))) (node (node (lf 1499287) (lf 9328951368) (lf 1499287) (lf 1499287)) (node (lf 132503030800529) (lf 1008906378800791606) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916739) (lf 1103500667102363686) (lf 14295916739) (lf 14295916739)) (lf 3277083)) (node (node (lf 6375858207) (lf 6715371533333206204444) (lf 6375858207) (lf 6375858207)) (node (lf 105015911276715) (lf 918839883811356736) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034767) (lf 7305793433487435923464) (lf 53332690034767) (lf 53332690034767)) (lf 3490125))) (node (node (node (lf 11342520453) (lf 918820095219302428) (lf 11342520453) (lf 11342520453)) (node (lf 1384489) (lf 7822284270745919422504) (lf 1384489) (lf 1384489)) (node (lf 116561924366468) (lf 1008926171352268890) (lf 116561924366468) (lf 116561924366468)) (node (lf 130307900137643) (lf 7969714100451206758426) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288604689) (lf 100064887078966) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577741) (lf 1008900881242652716) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 1103490770289606676) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147447) (lf 1044957172494745668) (lf 8121147447) (lf 8121147447))) (node (node (lf 118757994446984) (lf 981901276328181844) (lf 118757994446984) (lf 118757994446984)) (node (lf 12282388627) (lf 8265006138411358617658) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 127555160989744) (lf 119311307415701) (lf 119311307415701)) (lf 3260711)) (node (node (lf 10625756967207516225564) (lf 819740898920677404) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 499757) (lf 1080969471202197568) (lf 499757) (lf 499757)) (node (lf 14967070879) (lf 6124985642184786214924) (lf 14967070879) (lf 14967070879)) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 819740900799725596) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638576148511) (lf 1080969471739166784) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690018337) (lf 7305577262904345001996) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 221195) (lf 1035913683047514123) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 918826688061177896) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736546106405347334) (lf 1053962167626055770) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1062978719843958954) (lf 7453232287984164061210) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456909) (lf 100064618807350) (lf 11879456909) (lf 11879456909)) (node (lf 1062944631225090188) (lf 1053936878858616876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376005711) (lf 1103472078725873686) (lf 6376005711) (lf 6376005711)) (lf 1007707)) (node (node (lf 50031738707987) (lf 1035944469373550603) (lf 50031738707987) (lf 50031738707987)) (node (lf 417829) (lf 918836583665827898) (lf 417829) (lf 417829)) (node (lf 1098997070629994644) (lf 134705745215550) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3309867))) (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 954848888547246108) (lf 2617548835) (lf 2617548835)) (node (lf 12819292335) (lf 1008926169741606984) (lf 12819292335) (lf 12819292335)) (node (lf 6913040483) (lf 7969687071156861091852) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293049477) (lf 1008898684836642856) (lf 95118293049477) (lf 95118293049477)) (node (lf 792726454291169416) (lf 1008898683561574440) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12101460473106039095364) (lf 134701181263908) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1974447) (lf 6272631663363885400096) (lf 1974447) (lf 1974447))) (node (node (lf 12013723795) (lf 918839886428602432) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 8633941017687197483062) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192783) (lf 134705744920602) (lf 62128917192783) (lf 62128917192783)) (lf 3482023)) (node (node (lf 18143888236565) (lf 1053965465221333003) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642742935) (lf 954865383637680186) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 127557308473424) (lf 1777753) (lf 1777753)) (lf 3359035))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552483) (lf 6715389554328785485864) (lf 95119098552483) (lf 95119098552483)) (node (lf 1597507) (lf 126451891093576) (lf 1597507) (lf 1597507)) (node (lf 1612353544697692230) (lf 7969786150348663422988) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 385055) (lf 954857684640038923) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 819749698234925100) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206375243971) (lf 1103492968507588616) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175145169) (lf 1044942876695887908) (lf 16175145169) (lf 16175145169))) (node (node (lf 954848892909928580) (lf 112155286896647) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751783081) (lf 8855355989767643299894) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080987069898670284) (lf 936838890701586468) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3260687)) (node (node (lf 87971467526284) (lf 1080990361923141643) (lf 87971467526284) (lf 87971467526284)) (node (lf 34638710399019) (lf 954868679756546112) (lf 34638710399019) (lf 34638710399019)) (node (lf 12765696388194831515674) (lf 7969687068957837836296) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293511))) (node (node (node (lf 581639) (lf 123154362793995) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 8855256902879259574312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530505183301) (lf 981901275053113428) (lf 55530505183301) (lf 55530505183301)) (node (lf 131957033582760) (lf 7674737328758622568468) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1695903) (lf 864791193341919286) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 94564711465004) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920055308) (lf 909804098797781004) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 679987) (lf 1044942877501194288) (lf 679987) (lf 679987))) (node (node (lf 14563860629) (lf 131948912115723) (lf 14563860629) (lf 14563860629)) (node (lf 8855301943827497320592) (lf 1035927976699265078) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569923) (lf 909820591472197674) (lf 14698569923) (lf 14698569923)) (lf 3440925)) (node (node (lf 10671579287) (lf 756690507358601244) (lf 10671579287) (lf 10671579287)) (node (lf 104466155454618) (lf 954868680830386240) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321435) (lf 7674737322161552801800) (lf 15101321435) (lf 15101321435)) (lf 3375445)))) (node (node (node (node (lf 286739) (lf 3473761) (lf 286739) (lf 286739)) (node (lf 10805813393) (lf 7084387479601361141788) (lf 10805813393) (lf 10805813393)) (node (lf 11732412989545260630046) (lf 112156897542216) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457315872) (lf 8191020978444014092300) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1269899) (lf 85769960259595) (lf 1269899) (lf 1269899)) (node (lf 2751766537) (lf 92367030386728) (lf 2751766537) (lf 2751766537)) (node (lf 15503843527) (lf 1035951067651424352) (lf 15503843527) (lf 15503843527)) (node (lf 16175177933) (lf 7231889373497756303386) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940553) (lf 981886982677020730) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 8264979114614571089974) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 1103489670912180246) (lf 14027448523) (lf 14027448523)) (lf 2007277)) (node (node (lf 120407194837147) (lf 116557561659476) (lf 120407194837147) (lf 120407194837147)) (node (lf 4093943829) (lf 102261292859450) (lf 4093943829) (lf 4093943829)) (node (lf 14967054535) (lf 1103500669115629636) (lf 14967054535) (lf 14967054535)) (lf 3506477))) (node (node (node (lf 1597587) (lf 3506539) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 1035913683047874588) (lf 11476967587) (lf 11476967587)) (node (lf 4362592305) (lf 1080983764853276744) (lf 4362592305) (lf 4362592305)) (node (lf 15504007363) (lf 7453223273088327909388) (lf 15504007363) (lf 15504007363))) (node (node (lf 6346382602072256233604) (lf 1080956278874701864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044931881915957384) (lf 1035920281325846568) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 50033081294923) (lf 1103458883646619656) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925295) (lf 1044949473497317408) (lf 1925295) (lf 1925295))) (node (node (lf 7748434236364146507923) (lf 1008911876090232843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 954863182198407222) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192777) (lf 1103490771094913056) (lf 62128917192777) (lf 62128917192777)) (lf 3211529)) (node (node (lf 10478020867438799962132) (lf 123154631426144) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 104465886920854) (lf 1008908577824047162) (lf 104465886920854) (lf 104465886920854)) (node (lf 66526963769417) (lf 134705745477726) (lf 66526963769417) (lf 66526963769417)) (lf 3522875))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 774711505958748292) (lf 7527046293573482151976) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5570617411) (lf 8855392030659290234956) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643271) (lf 1044942875085275148) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187979) (lf 94567060504620) (lf 1187979) (lf 1187979)) (node (lf 6862972516324592599178) (lf 8043618180232095678508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 134705744773128) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057856689) (lf 1044931881713664038) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1252030384766599174) (lf 116553870278667) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 97318390276241) (lf 8486457137089800208438) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080987069898670224) (lf 127554355683364) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3211543)) (node (node (lf 4228128799) (lf 128651921129578) (lf 4228128799) (lf 4228128799)) (node (lf 34638576115739) (lf 1035933474257174592) (lf 34638576115739) (lf 34638576115739)) (node (lf 120410684874907) (lf 1044925282630533128) (lf 120410684874907) (lf 120410684874907)) (lf 3490121))) (node (node (node (lf 1630343) (lf 774704907143184412) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 7822257249148155150376) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289283) (lf 1008922872817385556) (lf 117111747289283) (lf 117111747289283)) (node (lf 1925227) (lf 7453250300183650320406) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 954863185621057590) (lf 1140957193) (lf 1140957193)) (node (lf 11068316686594672459788) (lf 8486421102795223040044) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130306155323589) (lf 134705744805900) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 7674737355146901635140) (lf 2007219) (lf 2007219))) (node (node (lf 10805747849) (lf 1008918476045942860) (lf 10805747849) (lf 10805747849)) (node (lf 450611) (lf 8855491097756464660534) (lf 450611) (lf 450611)) (node (lf 46734814781461) (lf 1103489672657010736) (lf 46734814781461) (lf 46734814781461)) (lf 3178785)) (node (node (lf 14966579351) (lf 774704902646890524) (lf 14966579351) (lf 14966579351)) (node (lf 4362575931) (lf 981890279936835648) (lf 4362575931) (lf 4362575931)) (node (lf 15101321375) (lf 7969930263337716285448) (lf 15101321375) (lf 15101321375)) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 864776895194464284) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691372703) (lf 112158239719496) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025113761) (lf 7453160222693544607756) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 42334217805837) (lf 819747500218302504) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402149) (lf 918826691014000680) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 126451891093604) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175161575) (lf 7969759136447480545306) (lf 16175161575) (lf 16175161575))) (node (node (lf 7674638256168252833928) (lf 102263910334522) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 837769594302578742) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 1103469879971020826) (lf 13893198023) (lf 13893198023)) (lf 3187075)) (node (node (lf 120409073901723) (lf 1035947767908483083) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309031) (lf 102262635036730) (lf 4228309031) (lf 4228309031)) (node (lf 14967005335) (lf 1103496271203270726) (lf 14967005335) (lf 14967005335)) (lf 3244337))) (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 981870488727535644) (lf 12013854883) (lf 12013854883)) (node (lf 4362477601) (lf 1053965465221333064) (lf 4362477601) (lf 4362477601)) (node (lf 1053968771877191842) (lf 7231889365801174908940) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 7527046286980775231620) (lf 819749699509993516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 58827831877675) (lf 7084369473998944649260) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 1103469878763061256) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 7453250307880231714852) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509573) (lf 105562445217856) (lf 46731190509573) (lf 46731190509573)) (node (lf 91880723694654925561987088) (lf 1035927976699035702) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 101553901350691461298454544) (lf 134705744969760) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326217)) (node (node (lf 88521223397525) (lf 128649974808587) (lf 88521223397525) (lf 88521223397525)) (node (lf 991287) (lf 1008908579166224442) (lf 991287) (lf 991287)) (node (lf 1843417) (lf 7231754255613330292744) (lf 1843417) (lf 1843417)) (lf 3309887))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 6863008542915004121128) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 8486511192379956658252) (lf 15235326147) (lf 15235326147)) (node (lf 128108608413863) (lf 6051225691885624573972) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695889) (lf 1053936877918584843) (lf 1695889) (lf 1695889)) (node (lf 8633913991695749628042) (lf 7822284272944942678060) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 693631316683603980) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 1044946175365038118) (lf 1007735) (lf 1007735))) (node (node (lf 1237139) (lf 123154631229512) (lf 1237139) (lf 1237139)) (node (lf 132503030833297) (lf 981884781036519478) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586579) (lf 1103489671985922086) (lf 6107586579) (lf 6107586579)) (lf 3326231)) (node (node (lf 6375596059) (lf 131949449314315) (lf 6375596059) (lf 6375596059)) (node (lf 94905178124558541550665754) (lf 7822338327135587500096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410617757850) (lf 7453250292487068925960) (lf 120410617757850) (lf 120410617757850)) (lf 3375437))) (node (node (node (lf 79791760605864921497911300) (lf 864776899422322716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 837761897721184296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112163408068740) (lf 1080980466855444564) (lf 112163408068740) (lf 112163408068740)) (node (lf 13355992207350703931434) (lf 1044942875756363798) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 2214731785) (lf 1008906381149601846) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125901) (lf 954857687056285740) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697860) (lf 1103475377126588436) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 134155586912434) (lf 7969930296323065118788) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 87970997764232) (lf 112158239719435) (lf 87970997764232) (lf 87970997764232)) (node (lf 3959840787) (lf 7527136375461634375738) (lf 3959840787) (lf 3959840787)) (node (lf 12544182333624451366932) (lf 1103500667773452336) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3162407)) (node (node (lf 53330676293661) (lf 774704905868115996) (lf 53330676293661) (lf 53330676293661)) (node (lf 532541) (lf 1008911877701107776) (lf 532541) (lf 532541)) (node (lf 1827035) (lf 5682263784414951669772) (lf 1827035) (lf 1827035)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 8265006121918684200988) (lf 15101075617) (lf 15101075617)) (node (lf 105015911309471) (lf 1035944469373550664) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709957996704) (lf 6272586616372495335436) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 86321394720901) (lf 918826692289069096) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318121808009) (lf 981877085797302312) (lf 97318121808009) (lf 97318121808009)) (node (lf 48933703852101) (lf 1080990362460094566) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974503) (lf 7969885237237047148570) (lf 1974503) (lf 1974503))) (node (node (lf 5570224147) (lf 102262634921995) (lf 5570224147) (lf 5570224147)) (node (lf 1450159) (lf 8043645207327418089526) (lf 1450159) (lf 1450159)) (node (lf 1695943) (lf 1103489671180615706) (lf 1695943) (lf 1695943)) (lf 3260675)) (node (node (lf 8043618172539944263818) (lf 119856096542810) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638307581975) (lf 8043735281518988918842) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060287918230) (lf 1103503968053215306) (lf 122060287918230) (lf 122060287918230)) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3424627) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 85769960849436) (lf 1351717) (lf 1351717)) (node (lf 12953567408) (lf 131948912345160) (lf 12953567408) (lf 12953567408)) (node (lf 195719848296484) (lf 7969759128750899150860) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 253963) (lf 864785695783780396) (lf 253963) (lf 253963)) (node (lf 90068884478223274941366282) (lf 8043600165833586163756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455107) (lf 1103478674856214536) (lf 113813212455107) (lf 113813212455107)) (node (lf 202317723467824) (lf 7453277329477995986980) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14295408787) (lf 1053947873035026443) (lf 14295408787) (lf 14295408787)) (node (lf 91882494649641645491159056) (lf 7822338321638029361206) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132506252353741) (lf 1103486373316771876) (lf 132506252353741) (lf 132506252353741)) (lf 3326221)) (node (node (lf 720662262378037388) (lf 9060679780) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 991297) (lf 1035930176930496570) (lf 991297) (lf 991297)) (node (lf 50033349713947) (lf 7305577260705321746440) (lf 50033349713947) (lf 50033349713947)) (lf 3162439))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88858040197222780681601030) (lf 7822239234749645635624) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 1035940072535146572) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 7674593213570546450452) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302663) (lf 94567329103916) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 918828887084433452) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1103475376589717516) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007699) (lf 1044942877098541098) (lf 1007699) (lf 1007699))) (node (node (lf 12282159251) (lf 126452897726536) (lf 12282159251) (lf 12282159251)) (node (lf 132504104607889) (lf 8486511180285328752694) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 134705745018918) (lf 14295916691) (lf 14295916691)) (lf 3293467)) (node (node (lf 10805829787) (lf 6862945485923151052828) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276699) (lf 8486421113790339317824) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393756454942) (lf 7453367386077380771848) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3539277))) (node (node (node (lf 11342585993) (lf 954848892238331932) (lf 11342585993) (lf 11342585993)) (node (lf 26940786663461) (lf 8265006128515753967656) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 1053962166686482522) (lf 1630279) (lf 1630279)) (node (lf 15772442827) (lf 6272631660065350516762) (lf 15772442827) (lf 15772442827))) (node (node (lf 5436088337) (lf 1035927979182309430) (lf 5436088337) (lf 5436088337)) (node (lf 130303739076749) (lf 8634085127377715462188) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 1103496267847827476) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986798647) (lf 7969930297422576746566) (lf 7986798647) (lf 7986798647))) (node (node (lf 118757994430600) (lf 1008922871206674443) (lf 118757994430600) (lf 118757994430600)) (node (lf 12550824099) (lf 864793389747929146) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070630109380) (lf 1103489673596534846) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3309863)) (node (node (lf 10625756967207516225552) (lf 7527091322972686172188) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 499741) (lf 105561170149440) (lf 499741) (lf 499741)) (node (lf 1827023) (lf 6272559594774731063308) (lf 1827023) (lf 1827023)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p34201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c0cd41a1811e0682835c10f1e7d3c2e0368f0aa0d30cac215506786563f92832c32b01d51e0e3c182be9fbf3f7c03950638c6600ca830c68b0e211e3641d878c9f6703e47d9505f862203f42198336a0bb1a4c27b4ff983aa01941cf8ff8a0b700c412950598c32153a806c2872019415e7e287b2900f044c2a547b7900e1eda82ac39b0efd1dee3bd88430f651f563dc87d48297046c0a55053805e006c23c408180d20202828c12300653d060278f40a09f0784075504d806211ea825c22d049d4126369810d05320c6c22083688f0b1e14160504782d2167a3a3c5bf1e4d03363a380cca08b0454821c51101d5410608a903f8a2603aa81ec2a5010140ee0b6859ca07303ac0838111038d40de3df872ca06b1d643e04ff39fe607fa03dc06100f53f067e080cc9f370c4c7cd50338c1207fa818c115205d1f4e42887d2a05f024418c80ea89a3024c2684741851201840668741109e1cb403b800504a940b61ab80ea9f87018481647c3819a3f0c0a64745819a1d043a2884f10861cb43e1902d80ea001c240502b8b6e188a26ac09309a940a6036831b01d5409e10f8442a04707540439022a04b0e7c3bf5023823a0e7c3a85021806e027280ec50300c2113480e501f80c2407624d8482a0334064066501b8fc214d280cc7450e6201da3a5c74b0199405e030814ca02b0f3c1e48f26a0271cc43f1501187a63c9a807c7410199095612a8260a01b03e43bf500b8da60da2804c061050600ec03950078e621e5a7cacf9500f5401607b8287061e1dfa7d3c6090a6d1dfe0308fcd100e1dfc12f800f000a3e9a7e6c0610e6a1d547e64fc19f8209923dac8330f69400e36983649f5303347d481fe8e87005406687430e311e1e4038786a00308bc18247c98f721f227ffc6c906d13eb602a82f5049708bc125418987a203347d681889fbf3f7c0fc4ffd81a60d827fdc7310e793fe608e814a857b0f4415e4f5580da3d527fbc08905793fd603080f7039a07e40a58ff39f8a1dca7f8c21f0c453fbe0fa84409fdb0c6c13a4f918b4a05ac2ce47298e521fba7aac31b1f211fde42b87f6908f212442347498e9203323f4c8570fd11e0e3c18f55066d3fae10c84429fd308440e34f93820a3e4a7f3c3710f4f0f5c395c72b0f4d3f9628a80ea8f0b03343a187849fc7213c3c14fe190861dea7efc7730e63210c3984fb380ca0a1c7d94fdd90c21e9a39dc8510e753e5e7cb833a9e4f1ba43868f2710793e863748fa110293f6e119863a90b321643864fd990a21e127e0cfc10ef53f3e10c84449f7b01947e7477788ce3d32390c0f305ce0cea38bc7770efe1c5c390872d0f8e3ef27ebc74501993ef67de80769fab210c3e14fd38efe201c3e34fd185ea094a7e7c22b04c13efe22684888ea3018c7df471d80c603e414880cd0e821d1438b871d0e5a1d447e6c0730006052a79fc04f1e7d3f2e04c83370f2b1cec42887949f93024c28780ea9f8f3f0c0664fbf9f7e03327e2c8430ea13f0e3a88fc190861d127dfc7471ea2052a3cdc7210f353ef600384829f2702340de8f928e9b213c3a64fbb80c600ec07b8fb980e63e560668f950e591d76419875c9f6f08442224fa39f461dda7dac1d302953ece01c80729f63213c3bb475990a21d623dfc84f0f7d3ebe0668fad8eb21d0e42887429f5707e40668fa99f2a1dba0cfc08f033d1d4e3a988330ef93e9e0a580731f4b1d347d1c84f0e593e86430883c9e97024c7a54f9f80c6052a7cec7210efd20a642b882884ab1dfc06687210e910936126801d04a9068e04781a29f3708ac12f41a3824a068a7ccc3371f2f03343c98f95909e1d027c9c053015d3e4611682749f1f01b4193822d04ed20e635d87278e4e20e27c6c0511e653e2e04781a29f13087c2224f8782ba0dec1d5479d8f3a1e9a7c2c23704721bda394c72910993e0e37c87109f0305741d64f7f814613fa7bec6fb0e053dee0c181ae9ef31c0c39288448e571cac429c8530e193dde42a860c9eeb183c42ac80b0e4b1c9442a870c9ee71fac2ba4f718c1a3dbe3f4885710153db637c85590b6a050c2c0479d90c21e7241fc83f0dd11fae42487ea9ed7044c22247f590c21fd23fcc5c30dd21fe4424883e9ed30f9c1f4837f05a11e7e424879e86970d7c1a580ea9ecf1b043884637805a00bc31b4f65847a0c941684f63842a028c0e14f618dd61c427afc323059d3d7619082d08aa3211c424880c8a8f151c06b85509eb7006c01784749eb30f9c1f58091045e0c8c1684f5788260f9a79dc4591e753d5642787928f63213c3d84f538f8a3d4641987528c9f124432786f69e9f037407180329e9b18fc119c70d1032212442c4231846208cc37b4f4b8a3213527a4c6d5063e3d1e29080ea9003213c4004f458c2e144c2a74f4381ca088a7a0c069021a0a7c0404f3f80d20a8c0404f3d82220d9a79dc0930a2e133279cc5111e6f01bc22884909e6b14442a74f3380d2043c0404f3180d214442484f2f8dda1c42796c707096a3cae2e08f298e1a1fd4793c86110a53c9611a82ce9e471c1c25a86749e43211440bc857102d3c7e174870d0f1a20ec42d4f1d8dda3c6e34987109e331bd478bc26f07593c5638384b50b8d3c4e32f8f0a9e2304b40ce4f0f8aba157c0194f0d86661afa785c235064209ea784c33305d13c1e295852f18b1) (ReplayFast.packedGroup 6 0x447c38886f90dde261c4d983ff07e20fdc8838887123224e44178f570ffa06548818996a23f27244e2870510a6208489149c9a23e24e41df89c8a23f443c88e911f12321c240438089225b214c1b88fdd07b5447e88f89972257104c894c5f70e29447688e912887b3021c044840307b2104c48c511f8e0e443c043808b223e440c7c18986a23f1fd488f885322531c4437783f107fa246446a9127859a0f9288fc7fd108244761f883f7223d445e1b883daa21f443c4e391090d121a4441089c50e0a445c429510fa21e447489089730d1644964e29123a20e26ca890c08b010a443288ed11d1365447e48c8413127144763ef8791010a022488389c50d1a235488c911b848a0bb288cc68d222f0ff446a510781160224883510f8116021441788270fba443c88ac6930d1623544e2870507fa20f2889c847105544461a6843ea21f25cc886c52d09c5442e043808507f63fbe0fb81b08fef1fdc4058fef0c1d442604580890d1226cc4e291078c5219da882c68d0e21440e2aa85c6a2031f6c3b450ff811a041407550fd9ec603ac04681c2881f0f4420750fb89a2135422984fea143044c8504e4581f603bc07c8e44a1f3120c87bd03700ed43d60f28113207d43ce03188571ea63e7a878c03f00c603c4878814b0e731d3439c50f1835a0262877c31108661022876c31108661d243db8408a1d700f424b848321d340dc03a50e7809602c2872c31f0d96145435a50e38bea43862b085d0a1bf079c092819aa1bb1a4c27e50db8b963c42801c2a1200543661cc8f9ea187043402890c2a1af10cc0e78fdea1ab07641cf8f9ea1a715842f385d081eb16440bf404381ea010c26f809ca1a3066c0cf812d0ba115f602d857ca0c718d483146598cb21bda867c5ed0c350626044831503111e16044831507a21e12866c39f02363e6c865c7531f3d43261448f9aa18f144424850c58ab215fa861c2a501010d861b383610d920ab2860c22720123e8c12f50bf8a3e1242730c38d1cc1402e08a900aa17b01ac0f680eaa1770be412650b98bda1c5285bcffb013542d63458686a1670e6c7cf50b187363e6a857c019010142b63db840ca1570c7c3648364a1530c7c07550a7872e3e6a827c06b209d4296228865309211b463688710a1470bec38850a18c2e088a84fc691060d427618e81f120813d1e0f88f46a1371a6c07550998d1e1c4284bc68d060d425601c8072a0cf07b403590669dd71c4c7755093809e0202848c45708f1423e39583d49e8f0cac7a3508d8ea60992845c6890d0d404e8098532a1130e6c7da508786e20f5238fcf510e3d1b363668710a10b00c423b5083894a01ea80dc7d12035420626b8534a0ff08ac7d88fe304be0b041c983c5085515f62be8478a0fb08c4129507b8e6201da83cc51f1e6d41de2248482a0eb1a3418150738f761c32838c39b20df3e6c3a98fb4a0b71fd42e050458206020281ec3c5085a10aa811c73100f540862288476a03f114423c50178d1a0c123c1c08905b608a43c1445788ae115437b42ff85fe1c42807c0731f4a3ed2802c0371fbd3f2e187827f1e1303cc02082e71e113f067ce873500e53efe08985489f771f744204783861a1e0a7d3c01f20b53c260428fca84ab019412a486180ca3f02327c06f0c9d1c5e033871690bf07347dd42bd81120af242ec5071f4d216e18b902290af142c7df414b839a052a428c06f2079213e03790449093073480b4843839a401241fc505203d20ee042902080ef018403b407380c201ca03cc06100f101d603080748ceb1c1433a46778e0a19da339c7050ce519c638286708b8b1c1c2e245c18e0e170212fc06504bd0276042809c857f022415f418b810e062a242c0670909120e03384828133021404c44bb811612ea240c067090112260338488890f019c243426380ca098a133c06504cd0986032826084cb0194132414d80c605320a7c063029d054603181508137021404d48338a5a1382160c089058112f604584bc87ab1c241ea45c78e0e171a2e1c7070b850f6e38483da87b31c241ec43d78e120f5a416c3f91e112096424883e903321244124813909220623b2c8570ec91c6e421871a8fa3213c80747bd909e1f423ddc7bd0f751ebe3de87ae8f4b1ef43d247918f7a1e423b6c7bd0ed9204640988108ffb204c3fe47ef90261fba3eec8130fb91f3e40987ce8ed7204c3b54827907620b23edc83b0fb51f3641d87cc903720ec40d472390c21c8a410c861104d202643088208f731ee440447e58f721f92402c83310091fce41987f28eeb20cc3ba471990a21c62386c85f0e19210642e870c907b216c38646e990821ba2391c83d0dd1005639180148e3f1c7c00a471b8e36005238cc71900293f7e07b80611fbd41b61e881d5062a10227cdc0651f353ed608e80631f693fb60368fec9ecb02447b24f5d81223d727afc0911ebd3cd60878f349e8b044c7a244cd8126133205bc08d016d02ce04680b29e2701b4789427580da09d2267c093099d134e04984d284f701b413d427780da09da13cc06d04f10b5e04882d6859f024416742d181220b42169c09105a53c960488f2485ab024416a45818df21602248c06f092102c604680b0815f023405740b5811a02d22c3c6f90b0d160e37c85828aff1be42bf45858df21612788c08f1e210676047819c8337)) (q (ReplayFast.packedGroup 6 0x20e641c883c9cb3209c3394dc78c5218ea43cc8870ce508f638483f30479101e06c840710f2036c21585910e2921e68de91e12362101c1b8887902d61c241fa81830882100c3d34879a39e476a203d1cf23b603647f3902d237a46c406d8e590856101c85c80d9019e088c8ef4407880e0ee485c91c2880f21e4048808f030639f474b8e9b02d20c542038dc69cb33964744c21f23ad39667f3902d237a46c404791e103060edc47891c5027239626e3c0db012602340418029011e39647518e271b8e0eec1cb803f00c203bc0398e890e5a09ec3e885090cbe3a7a8f0c3b710e5477e43991c5030639f6046808f1cfa39628e9cf41088939f673e81ad1c4d3f9e8e791bd2362474c20191db076e1c2443983f503063f9a8eec5af11d5476e1db88f4a3b3211438151d78bda18728eac54f09f5474e0b1844111cd474601380190df2051a43cc3b910f1473e049808f239b15842eb51c9806e01d47fd883aa37b46f48e480d901b60234047842b239708440e1497d92fa16ac4c951c991ce471e1088440a38b23c42d588f8a38724a42d58930a383023404782130385239e1db83bf11cd46f68de8211237f242c1d98944a37b023404781c2a37720d435e47298e5215d28dcc32d0d793dce7b98858a36f451c2b951b58e0621148d9c8170e4a1b7431d51b191c20edc49051af864208d413b51ad9f4a3e7a8d5c31b045a0a4c13b4a9980ae02ca548ca991522119c544508f82ba15642bf859f0b42147479b423d856e423a11dc23b047a1bda8d4c22d052e09da8d3c1150a99469608e87c2a347458426a51a18116142c3e8519f8c0a178a8cec1e907c2066a8cdc1112333078c075519782220794075519583c60c7421d842a9bb746546ed82891d9d465614282911ba9464e2b08938a32318a431e518fa30203ac04783eaa31b136c26c8e04a1d343a4240518b8226041470550f78a0a126c87b8486a313126c24351878cbe09ea8c2cffb0131460e07d9008a303024419180eaa2ff046c08e8df689e713cc05986910a9945f60958f8a8f87018c3e1517b80ba00ca3bdc62f0ded10363bd840ca2f3029418242bf861a08a416d82bea2ef03a406b917584ee45ce00e8080a2af145c8ab4fc7839a3f1c0a8517183d20f84191842aa2df0f847af516da20206ca1b5c2fd020e02ca1b1c36b01aa0d8a8b5c41106f20f928b4c0ad038d459e8b38444a2ab087c8aa5167a13a188a8b2c04d0101458e313863aa2c315842e9515f8246066a3b2c765101545762ad857ea2b71a243885159821215328abc45909214556311861d088a427422051538c72204c415447d80b611da239c473003e11f28a8c52f229f20f439386bea29b0424059514b80ae4526276845308e9451e3f78840a28b1f6c27151438ab6160289dc7e9102e44c631c86e30ae544962ad8584a23b0214044913aa23305742d25109907a209c33b502d8ab216024e4c8210f11271e0ae83aa938b0b341f549b38bb6174a4d2c6ef0e21265e10c8440930f13242e84973901618324b0c15d0b6a167a49cc1950ba524661ad844491ab1db438648879042214a1ecc55b0ba1085e10b87fd12320f644e2870510810f6634c83d90e2227244d28887132e17a437689610ba10f6648c82170ffe1ebc3fd88270f1a02140449109138e25cc4e2868d11aa0bac196833312720f6421f4973842e1fec41388689233085c3fd88271232085c3fd8827130d221e10b87fb104e221c4b98987a23a44924b9c887042e1fec41389199366441c88c89c4910f085c3838f2890d3022c04486748b9f0d148164217810e022c10b85530b9e171c4cb45cf92e627244d285ed042e1a6435286a70e2a21a4041808b010a02242b385cf0baa133c29f861f03c6087407545cf8ad21a9435387150b9e07a489880eb033615141f0861f21fe38ea10bc973139226942f688690106021c0458217130e24644439103132e174c0c791318d4e1a9407582070a8a187a48cc973139226942f68869010644c44cb85d3123214f42a2871503d244fe35380ea923327244d285ed0c3e07d44b98087010a26cc1ff8699036227143b48827220d085e37c8919227d081e10b820701d524664b989c9134a17b438891310d22265c46a85d307e6100448c8195110d44fe89f8972a28307d430f513f8df2021404487110d2244244d988d510621e4488d513d8286160289dc33305d544ce3458f82a22b0cac35a4973938e27244d2808b010a022489889970bd244544b989610baa17443768715226607a419589c9134a21a4041808b010a022435680eb0e2219ec71d8109226b43fc30f4961938e44544b991350cf21a0c88e8960995304e40d94961995220d44b086b8a2731f7c89bc79105d932a6044872519521c4289ac9c7011602140449133938a19d441787dd226944564e489a50bd244542e884c909821ad41958714a22b27244d285e90e2a0cac88a84c909821ad288ac9c9134a17a438a832b0aa644cc4c3808b011244dc4e286b50cea145441588270c361fac2d3857308be445427b51378dda418289ac4e312c314ac4b05133939226942f4855b0ba21be438a832b0a361ad433c8710a26327244d280870116440c2e285c7130e176c2a985b30b3a186c79c857ea25f0d54222512386aa110a88fc3db221f3f743b149c9a21e021c04589c9138a) (ReplayFast.packedGroup 6 0x104c22148cf8482090c4674dd188420de41d8424f86aa093a6e4c06d1b920a441478eb09b9301b40348dd1051637224b9cedd12e548f6036806b08320eba91dc251060d3f0e39987c509363f0a877c1cf21dd48e618782548e2f1c5c130523785ae48d61bc83e6a467112424a8480a0f741ec3f14f4f9e9e1242276c4ed08a613327d5c1cf08623eaa918c5cb1f1548be20985f71f1548b67c28274a45716f40c5522983b2046c86c522781a2033c229805b006548961898266a44707647cf52218982438a90fc221243b150430f521b821248660e19217838e048c7c552098b6647e48eb816324114856103861ea42720f44138670a423209c3fd520b80da09dc01480eaa407211440b8638a3ff11a48f9c6290c7147be0ae9152a363106438a51538ac217448ab85a49fcf119c31c4ee583c6460276ec5a91daf11a489d456f8dc615bc31e4e278802389a765c1c30382014c0594e8b8c4e18e4738c4e11cdf1f7440e4e27812e389641e87db09cd387631491530ce138567dd88329c2718ac33848ff8d2602b418248f58b72450a470c057016d226e21f832d0d7521d609991fb0cce04cc8fd889b026647ec049808d0122238443a88f50d1a1a1c4558305060e1894196823f0d7620dc31d48f581ba036c35a487590ea0eec47f4875a3e621d447a83bb1c2623f241bc813106d384e1f8870905022416119916291eb036c0148275077621d438480930122023c7658e8b1dae0f4c1e688fd0c4e1d1c8e788f491c3242c1da88b29137276448283bb115d21d609988e1011a024443a8301069a226a43ac13310ea245a44dc3b5113521d611f808d003202440148251069a0c143468445123a0844382862910ea0ffc7ed462d902618ea099c133236104de7be8f2122c504ce31691eb026e04cc46f88911c2a384c46f83f323d622441b981831c3a47bc4e94e1d8d163e0c8fe4e1584b6036c0468029011e25e404b8e15056e274c740899f0306387470cc6a904f538560468091011e387c0c18e139d02267a316c13706e604cc12d80930122237c31691e5133e384c4bc8e1513a60adc7374e15826604dc1b9862d1c2647944cf88df011a023c70a91ff112138560c186991c49384e709913313a5384e46f82b707e61c2441e823d0f1a100c21f832d13860914174462d8266237c1f9813706e61c2412d898f1c26389c70c862d13a627644d780dd019e153c0488e150a5e25b2316c09301221a2c34386250c5a3c9c37f89ca9c3304cc70989af131e237c4b685a90d1e024c0488e710fda206c4138e1913a61a1c4e1862508d218e270cc2b71c3219ca738ce270ae611a44e14e4b82722242713c093011e154c2aa85d7133d384e09988df026e096c7094e198c561a7c4e54e1586e60adc11e83991ce1384e4bc898f135e037406d80cf011a00ac00c8091005225b423a85490a5211947098edd1c9609d416f82e31dca0a4c7624e138a521194769839b1ce923e63138f26916f024c04785d490c7218c70c84d91c29218e26d84dd1ce91c7e29791c489671b1c2a742b58a5a3dda09bc90b0267096c45b8e2724060edc43988f9241604cc74088f4826723c443183f30e1202340418091011e060c38688530eda1fd441091031fce23b404b84b31c3e384c0d981b1056a04dc099871f02953f9e0c183f323fa240c15b8fe7241f1b94339520d85c606ca905c3f30e121c343d283710b72087c0bc813111fa09141c852098ab217b42cf520586b63e228fec093011a00ac00c868b23f939be25a92051cdd481e23586389c3b384c1cd8e1ca40b0e6411e5203a3d60edc47c4e978fde15ca713ce27076e3a5a8eec35b0da93a5e046808f239621ca713c8b70122023c90183b711e2479447a818323ba16d47138e97056e240a713c6f9011a023c2da8e27012e41844765203916e16ac90087ef24061b6c37e857311fa11a447552038b560fcc3848f78a4030fcc3848840916f0edc45b51ff828607128f6c68f23d947f623c84fca3f7023404883551d4547ae046808f23d547e62d9902ca3ef396c0d48dfaa3eb1c343b681b2a3e71bf437d88fea3e3090412288aaa3df0adc7f351ed8126023429f84fa9d03024c04785e90ba938860468091011e060c04b8e811c420b6c70f51eb8432070a8f4c4b50b81479e2aa8574a3cb024c04791bca3c71b6c2ba51e18c520adc25a8676a3bf1e943f84e81811a02440478e1b1cfe0b7c74051bd8ab6175a750c03700e5101e1a68300880b176c38a425b84b6101c8de91b1080a242a326c64d0ded101644883f506e610143d783d70306473c4cf440587ea1c24386425b880e46c412d890b080a251212dd1b1080e473c4cf91bd1122060c1fa84030e12024c046890b06e642e412d89d91d42237c7f382b713a6389434584fb23b7148c8e2c83d0e4e1ae2712c9d9135e0374067808d011e25e42a68e249fcf1c2439583da9d4327644d780dd019e024c0478fe713a6470c34989790a9a12d42968ea0a387023400c809100520c14183834d04a13f9e04980911d3f1a347b0868684b7242c1b980db011a0244014869f0d3209ec4e589d30c56096c74f88df1d471a441824e9f856e0f6c3398e85904e1eaa12dc091011e0d6c1aa88b31d3e096c7424e9f81b6033c46f8365056e1a644e94e258a5a025c7124e9b88be39f641e881b0c71))) (q (q (ReplayFast.packedGroup 6 0x1f6c3fa912109ca1714488845f08d626642db915d1311246e3468087010a022438387091332246c0ca8d1b05ee335a3c5c92b10ce4564461878b11ae44743c7878d0fba4b7449fd12125b11e2e495886722b2176c4618087011602143c5911d12aa24fc41e88530fb61fd489084e50b8a244422f846b1192231c2dc915c927f1c1c38489351192065448a478b90ce45642ed88c3010e022c3c587890f1e1e4440987f50fba1c342e291210dba24442f488c9132a091431d4935810e022c0448d230cfa346a495c86722b2176c4618087011624fc34689350f121e3c3fa87dd0b8a448449592d98bd224428acc3f725ce1a3449f4679a5b219e496f88671186022c042915925a71f7c3ed879125a5456689084e325ca244233cc8c3011602148ac867909c64b9629185b70c3519e6972886725a2022c04487db107a19e433d8d66926b021404488bd223624d28acd2e510ce1adc46184d7122214b48ac52e590ce4b444618889127e4b94880c9112242440488552e59186021c04580850b6e186c30e852303ea138c88081b0a5bf230c26b92df032a174c2ea86f50ace0fac33e92e18a36133a96fc8671186135c96f891125c24b92973c3f707fa22f2972c86725be24444618087011602144cc893f0e0e0fdc41e88410fb61ff427191030a462624971c5b90c354b86043808b010a022497085230c3e19e433d8e3b03723a4a970c68d0106021c0458085011219e433d86af0d5a3b8471d8e93229a04240c6801701d54b7e43386b71186135c301852d22421f6c96e91598cf6456296ec999127e1c1c1fb883ca2b3022c04280890cf21ab477091591c754b6e1228934a5b3219c46192cd122244843ed87df0f222294969d2d725a61a3448d52d78e120fc441e52d3a5a64b561f883fd11714b4e41e8709122b02140448915223622e2968c3ff07fa2224346886ca59f0ffc1fe886ca59b16dc4d3c21f0c3926461fe911a92ab248c468492f8b4e230c045808508d613943ec87db10261fac2bd85730dbe15bc1c7883c92471a344db49119186022c0428089134e1a3446589a107fa0914176878f0fba139423389549103138c29588c090d317a4464486790d20fc41fb866f0d6e230c26b808b010a022434a92cd0cee20ac41788130fba1ff489084e30a4614ac4338881125e2444452c4130e29228e10c861e9107065494d48818c3e087c491486787e20fdc1ff80870116176c2e292cb12ea020c29087131102219c49788831222264445285fd032a0d341f48443042a0b1407548818bd2220449588a3069a3faa966c087011602243718629122a24d420987150cea20bc3ee87fd2242171c965d2cb1341451633a8705110d25c68a2883c9187230c4b886930d1623444db83fd10d31c144438868a59717a44ca4831a20e09141fe91371061272617689c9220d0ea61bc83a892eb090c31d48c3a59625d4346868b118525d696589750d264b3446b497592ea4b3638291070c5220ac4138813107a0e2431d52cb810a022412283fd05da1e2c3c888130c764b2636e870ca58f0c6c13c52c5805a006c12847458e8a000400690e8a5871bcc33052c181f21c5a95fc449007a0a241cd80790e5a1efc7d88483019609927e0c39b0512046c01c92bf1f3e031c05d8fc104c94afe01c82890eaa3d447ce873304ca02f403952bd9f4a01d286bc6f507593d5601c90d685270a4c7aa52bb821202d295cc2db20bd43e628d83250d061ad238bd0f90e2d4ade113828104bd48961159224a56b15842fb859ca56717dc8b052b180b2051a957c7e90ae94ab62359190a557270c4488979027211ac67d5277893649da7acc3eb05e23d62954cc1d027228b2953c46b08d22a1a952cc7308d6317a951ce4f1bca461601b9184a46304b491852a18196032412f929f8ea6054294ec227062e097a873c10321cd092e15082f104954a6e2ad85d2a53307ac8af52978c6200ca94ac5ab23694a4e32990be9ebb08d47ae518581de461403941b7836e3c424f2c0f700e5276e4ed8241048627d24edc9db048a2792948c03901f201ca947c22d04f54a3616683028de31bac378829b1f0a4a2e18d8276a513015c0575287810e04740e98742a50b0fdc1b78f26a5071bb42d252818aaa15ca92ec22724b9215642a8612a4ff17340ce527d839a03f43e15171872645c293dcf53091138d6042808b1c6921ae450813910d549e60ed814ca4ef3bcc2508f00a4eb0764928409b835a026a38cc08904561c6204dc0f1013549ce042830f01e61d2a938c021002e16e40a3526f873e210a04ec2e7013949b63ab87b90bc549ae07c8287061e1f443e1872d000601ca934cef309463c0a933c497093a3bea932cd9709423622931c22b04a93ef61898fbca1830a0c86052619bd612546f2525f8d221c4292ec27f2471496e012801724b31be423c4ded9bda13746dd5235832a48d292bc7c51faa3d447eb80090299495637885a0a4a71b3c3365251862e4092927c00d091149363a68f9ea4970e7c18b8fc6a4931a4c05684fea34b074c8d25247848a18fa922c68f0d12133a87cc013000a43e2731c4d708f536fe31386389b7b01bc6de849b0942398a6dec06f00d236fc2498dbc9eeb07d47ba5243804a005c23c50eb889243aa920c06f00d615642d050cba196099a91fc0e301a2153c34785489d63) (ReplayFast.packedGroup 6 0x40e28d84d1099e00c422e893905a902e60d8836b259e06c40db87051186022c04281030172148c4b840b9813e06c41b582d3010a022446184d71c7a1b3c00f84cf0a2e38e405c8db5009e0134716838d1bfd1b3e04f81b106d6230c26b851b0d9d030e23b857e817302e4000849b018601da367c085011238f4267803108a611641298e371c7238b433cc49312b6091446042d3810a022413e886d049a38b2061c00d01861cb43df84808373007400f82d101d2133a081c10303620dac43341039186135c01892e0813f06c410b81b71186135c36786790d2a06e408481050c3e040c08380d5036e19e446184d70116021404487d7013e0b4c7718ee11d561824465883113410b4e06a81b71eba0b44169822f0f1621a23ebc0b90002022c04488e1016e007402a82d11dc63adc76d8dd71dc23aac43684a120f621720dcc1b70cf2230c26b80b300a602d454c8087011606e41fe92d511a21f5c88388c9105e1ff42e391030aa6161446341b989ae02cc02a804b016a069438280b9000202fc043808b010a02243fd8ee31d263adc6eb81b910da3aac03987330eea07ec30489708ff7135c059801d10cd1f5e0ca85d48d9f06c410b81b71186135c36780d7021213442678031003e114c22e85d30ff619f405b81bb0b0a230c26b80b7110e4b5412987d68ff71a44050888b07fe1fea367c8c309ae0dac54c80b50166007400f80550d9e134c26780e90a1e0b4444392d50fad221e0ca88818ba61bd41f547d79186021c04487d7110239fc75e8eb90372187c7538609134211ac4bf48819102256c232898291030914440486d8486090446847d7810e022c042808909ca3a3c3eb87df032a3f743c8880f12290dae33c81b79186022c0428089036e0ff41b5480f810e022488b46cf803e014c89284d28cfb035406b82d10062133a10bc1b11186022c04280890f16085c0db836b936e0914176878f0fba13942338962842f06c43c5808501121c141b582170d9e08fc38691370cf91b3e044808b1d6e021471d88c30ff6135c36780b700a63982367c08b0112021c74980851c7606ec730421786d606c4407878b0ff6022c0428f5d042e035416882d3003a08bc43486cf020e3942434c087011602144348e351c4638bc72183e104fe21b4444810b117921a646184d7010e022c08180b710d23a1c7418887111222f636082aa90d306ec1f08868842f06c43c587fb06d6203c0458085042e22e63608e5091531484449c32501d521b604580851c92390c715844308664b6c45e42179eba230c26b8087011602d4059801d0096015402982d106460c644348e871d06221c10b888890d306940458085011206e44368887042e22a444988891391085e382808b01120aac3318869042d222645482451125221e4438dcd050e3afa443c27f05063762436ceb31da239747668ea91ba60a347aa436b8362230c3c587fb0e0a135c05c800d0002030c043808b010a022428c84cf09a200c400f845308b2173412988671c3e39fc7478e91016645341b581031d2a3a346e28493051a01dc39687bf090621a6315910890cf0c94168480f91861e2c3fd84d70d291fee38286911376221c883478b87fa06dc33ec8c30116021433c88d1220e20bc3ee84e508ce230233cc8c30116021434886119376441c41784f38fba13942338966836f273434888d68363230c043808b0112219c33c85db0f1606dc0d885c5133219f43ed880f0ff60ff496892d311ae06542f489110a5a18440fa81c305ee02840538e931d2a146427947fb8cfa1f6c40787df0eda219c043808b0bb61e2c0d885c513321fec44492d9101e176c43388c309ae021c042852d0c2220f40fa891b1172335c76581091a491fee43388c3010e02140d98131027226242ad858111ea169c488852d0c1919f643380870116176c3c581b10b8a266449f88c28363219c4618087011602143fd87ff0fb61db489084e31222148c2db862303ea086496881b1111106de33c88c301160214044868d0cfa21b43838869119226540db824508d60bb449184e490d319e433e886d126a1a343c588671186135c04580850112173445c8d6719ce21a405a92d3020a041c1f08442836f19f43468085011223244ca897b048a44e40db49238f221f7a45cc867118606542f492d32242244233ec68d0f16176c433808701160fc41fe92d11172248c3eb87db0fea203c2e288c9032a24ac463855b0bae19f4497c41307d124ae43389551186135c497892b122214b430685ab11b924ae10c862303860424765492390ce255434688c30116021427281b7110311ac463486d9f7621a646186790f1602140458867224224442718523043e40aa0dbc08b010a230c271852309ca117c433912112221a3404380890b72188c2c3857f03ca3e4c2ad81b71c4619f470f478b90ce230c045808522b224ac491868d0f161c3441e87910fb64474440478b90ce230c8ac892b0f16248c346886d1222022c0428707126a21a4272845f03d6436c2f492cb033a11ac091858512f521a63ef8791223a21a2436d1210fbe1db43c8910b223a21b2491c78b1256219c8ac88c31112248c38389990bd24402491c8671186021c04580850e1a20f43b687db0362442c27181f51222148c815478b90ce45642ed88c3010e022c042878b0d1a248c48d883d10a6)) (q (ReplayFast.packedGroup 6 0x44b4889513788421c52896cba3192e447e1df8bf8a23b0efc5ee5117a28e15ea889cbfb077e3262885c52910a944261bc877aa203116428b84cea1ef065472450f381c2221c43b50db87660efc5aa50d987662d52866c3bd154d42861d98a0c92570ecc5ad487781c221dc76680930e2a1094352892aa11f0ef44f3505587ca07a40ce493d8e0a18a47ed492b8656415243bc4c101c2024c25682c30e2a108c209905510ee24f449590738e0a18a490950558b9e45e40755051847e0e42533c3b70782299a822c4d50a1e13fa806c9cd1c6d064e0c98c048aa3183c2a88702a007024c2bf858108a6414275cc9cd19313a1e1db8b6892ff0fdc1f88b7491c73a1c4a083b711c50386070897f1d712e0e1f88b829f8f0c6416b4fc3843248627c9c3f707e22e127bdcc07077a2aca6b3c01f04a125fe6b380e112fd3d961df8f55876e2c724e6c3bf13993c961db8b1e97db0efc5f64ecd804a3b32771c34d061125fe16280ad0126146c26a802508a649244bf81c302263b8610180ea9db7083c0e14ed18db21c0a766c0e309a9359e0708d671d713afe2bc8ebd8fde207275cc51b064a0b5c01884d49d6f16ac2d68c369d670eac0f3812503393aae1d98b729d53044c2a74ea7884238ba6b3c0e11acd3a561ff83f714493a3e2d3859c9d170efc5fe4d679d1e1c542128413056612b428d84d51d16114c05284ff022a0c2411f914507fe0fdc6b38a209b8b37147094e938a461ae2747c7150826108471a4e8b89aa00948c04e7f91aa06d2730c6271cf9394629788549a4720a466bc8350d712e8e3158dd296fb14bc35c49758c5225d25bcc11506d1272618b88ca92cf159437b4963874e05da49cc56502be169233ac05d08f10b0e212871483270ef41df8ab081c3024c26284c112ce02b473f8e51031e064c07080ad0126272474541938126131426080ad1cfe39440c98ba30586398418442c38126131426080ad1cfe39440c782c301c240bc088811522d213fc098893908be060415984ad0cea25545bc467592aa258c8a283f70cea2df441587eb1d21258e5de8d23170924e622f81810566335c74783f11272445c3d487eb12c63a462d5857a9d1f0efc5c04e8b86120c648178207243939460e281c30ba615a47458309045e01647284e8b81c20444101902e9cc308bc16b8e5101aa3982161ce7f01c202b426084c501263a2c1618215040a40bc21f4e8d87e2445a66bcbc107e2335a161c0e1015a45a416181c29d1703841918e8b03d208140e140e18046038416b4e6180ba153c92442c38326063c74582c3063239847284e8b85ae03ac117835306113a1e1df83b3120d3a0e1fb90730871398602c830897473a0c7304b799746348c5bc4e838126130473f80ad031e26ec011822f0b9e0c2273fc1951cc33c742e94e5d904a20ac33b496792ce3922728c2d701c200ca724cf2f0ba5390e1ff83f71c8328941db89fa9c7b0efc5f34e3982723dca71bcbff07662daa71ace2f122b0efc48a4e2f980a38b61d98b70939f0efc64d493d927a0efc4e74999948a04e463b49678982024c4bf899912cd287e1ff83f7143d38ae64883bf17e92ece1df8bf0927324e45d94e23876e2d726ecc3b716c1375e0318fc69ba71c148844dcd83ee21526e2d1131ef936d636b87249acf18a433b862d8c5a20aa69ac5a90b5628c2692c5a90b563102691c3f7127d2a0e1e08a829a3716a42d58c4a99cf0ffc1fb8a2299af24e45e04a1b87fe0fdc50d4ba58a5e1afa54cc1f7035d21de1ff83f710ed283e5ff89cd876e2c8a4e4c22f13770c9416b49b786aa10fa3b2c1f70c261d940d749a1846a0c8416b499981aa034c16b802d0335265663a83b716a126260918146930728d41db8a0092ff0f8438a497b9a6e36bc3048da492e304e4477c98b076e23ba4b3c9670e29244648886050c1634d24b3c323233a07a401080ea92c72e944aac3f1127124fe3828629221124e6384912c926b0fc41ff83f7141d24ce1b8911f036524ae49983bf137d248e1ff813923e9246e6028915876e2c9a488cd330c1236a247acd2d0c1236420c4c1d503111e160ea878491b3125c95f48d78e1e48ea468c0fb1f85232e1449054919307ac91748c788ce3a2a461c507233d230607d90f6917b16d484748b983b643ca207c315081d222e0ec90cc91130c3c806486d8a4649da434c3f51ef52176346928c813b010404e485780ca49ca38cc0650e31214693392689077075c915483183b63e7a407c31d23351fee2db8e888faf0454801478b83b2436215ec31505791bc603388568497017412546cf83d649fa04dc03f01351b3619491868cfb0794850414b80c6052a33cc10d10a11946077883a8c230fc440744f383d648c2269c6510de1012e025904486d707ac86d42d58d023d92169c3211e4906de02e847683631a44344868f036206dc06b80b50166221c00f84d2836f1a44344868f036213442678887003e02da0d8c67d037202ca04fc09f0d1206c44dd88c3010a022c044868d11b20ff412282ed09e61e3a05cc05504a5027e0d881b7013e021404586111185027e04f80b90116021445c42178cc6124205cc1b11186135c1b586950a36027c04480851186135c10b81b106d602e4081870f099e00c400f845308b2094c71b8e391c5a0b4c3668e4085a7021404486791c79) (q (ReplayFast.packedGroup 6 0xaba982c1e303814c0e1f383e901220e02980c5db11494bfe047809107d14bf62ac86f687030dfc1c08032a5f7023c04681c4a5e30fa404892f0a5f3104c22052f78e0e1c1464352f58e0e1c145ac52f394d20ef45955045a08a13f2978c4131ed20c941f442d587ca0b5437b52ef90a61fd478a52ed8a5216bc30652eb842a110a971c1431fd12fbe5f783b7077e2c8296ac1810b8d44de1bc92e294471044511916aa0070de421083e69d9b09141fe8f4c910f1c1c4434eb986f210849714bf98a5a025c271476788221102070cecd01c21be43b3855b0ba642648014767914a1d9a441c6e107211d9e070888317f2339c96a86f9226e497c34f855b0ba6060448a8c9918c2290c6028c91160e32745b882451d72189c1b78f550ecd4a161fe824525094ba6122824314a12fe65fc8ecda5aa3b32973c79f0dca0e42972c3fd13ed4b8e51183e4a43b0fdc1fe8adc8c6318c437b4befa43a2fda495c92b17dd4b7e1f583e706460b424fac3ff07fa27d296ec3b70782298a96dc1430b094b66294860c9e433c8438152d581c24b4e37c9098a50b21647aac79f10260e447aa863c97f322945fc4fef8b72455275cc0971fdd2fe6070888317f23ae4942511387662b1a5fcc0e111063ae45fc89ed095a1c1442988210d3e384c64b4bf99d720384889888313da0efc5fc8883250b27b486dc4ad20e52fe63828bcd17f2436c5f84bf990b2211c2d78f7d0d3e2fe2889ceb901c21c142ad888313da0efc889857f2286114c23e511390b2211c2d38f7d0d3e44dc889518f84de374286dc53f25c5400e86d84cf0062009400f85b92005436e28792e29eab117c09885849d731a447c180e1914a038248dcb4d09ca2af2070c0e1226e246c7aa8be89237038489b90da82070de41f640e181c2229489b891b02061a7c89b88a501c23ae48c78c9d16e2321c31386ff0e0e1554942518f914a038489b8914a29b3a5c8f9512d88d247fc74bce9710393b3635284d0858709141218a4a81c3040c89680e10d4a229489b8ecd095a135422986a70586403483989ed87ee0ffc1fe89ec85871a3c38887150dde0b0c8c785431efd038634781031d9a024c07082c30d4a173a896c1030a361342889c3b7164943ce1fe884097bb11ac8db4a098b5211a42b9499588d235024c1c2130c3d221e2aa91b691030edc5604877876e2afa3efc46b22750ea613783a889cb0ff487940e190ee038447f443988d22f52175c02d05a106e62d58b5c83630efc5404103895a10e4348868f036244dc08187150826286c4ca8983037241cc63841b9a29a2af41dc8ad6836310e43478691095a44dc38a8413020606c4504891518c232643ef8b06836310e4348868f02061c5420981b103720ff434784ad05d628fc2728a3285d70ff434784ad05d644b4272c70509c9040e081888685d744dc4e641b98d3e1a4425681b913ee2c1456e888707ee0acc5d141b9a26e1a440dac3bf1c6906c60d28439226e1a3c0d8809f0d2212b41ff81b9036a1c5420990f317b906e61ff913720e62b0c1db8b02836b025c09c83fd0e0a444c256883d1082248c3c687db0ed6060427181b50ba622040e580ff08ba0acc7ae81b9099e2e8c17582ed028e140492e8dfca5a304e43739190a33f467c40e50f7803a3fb271ac3b7156d283e1df8a0c887343dc45291370872283c50490f7114a44dc2568e3525a227b41fe9072a5a30fdc8394e35940e0ecc5104a0f895a229450791371c693ae689b8eb8941f44dc50752cf86de1bfc3914a0fa59e0ffc8398a0ea59f0ffc83983bf1c6d4b2e1db8b4aa57f0d6c21f528d863e1b5293fc56124ef05742cf527388d215ea934c0950369499e1a58444a4770efc55b5231864a0f92917c53f0c3548ae1ae834901d5288e7ae83a8941328241d98a228fbf11ac04b87de97bb2d0c1d98bdca427015405b519b876e2d328a6c3ff21e638f289ac3bf14411396235884110b224fc3ee881309ca0b8c95647df82720ffc27287d90fbe1fac3b685791952154c0c085d2a1e7091449e4ad9877e2b6286cc6290e0a39f2850c3f707fa2b5a753c37908220f9a720c055016110e621c9137114a1eee7b290d917d11b9e40e881f0f4a1fbc373839088731c5489b88a508721eea717c32d06051eee48a8ea6887343cc71790f723361c5421287bb114a44dc21c8e4121e638bc87b919b0e2a10943dd8439226e3a461df90a08f77024c35284cf004a03ac2e78545226a0c1221cce2f114a44dc8799101095a48ac3dd843917ed1eee38283ff10821fbc09c87bb24263a448a6522b914a44dc25683bf087248761d98b6494ff0f0453f50cd877e43328cdc0d501d20d142678305003e02c2373c6e70af11eee38283bf17e21eec5ed44398e0a10e45ff8be30f7711ac1ff8841107a1f7440d919a88731c141fd81f70e1a04e43dd876d153206d40c0809507d20c142018438a42716ac3828841139a1fbc2ba8553223110e619684389d2311ac748519f8fde15ea8cdd2ad09ca08fc04a8306a30f16a462351798a46186a8accbe307662d228a6c3b716352a0e1df8a82a28f0ac48738308a28b0ef454b512d877e286253dc3c114f5444e2b481990ba538be4528e2e918f14a44634e2f856643dc25691371c86444c49f912d1c5d44e63d187a50fde1c3436f8578a25b24fc48a51138d3e) (ReplayFast.packedGroup 6 0x439421e447580b611d29ded0b927621c4c30f53bb82263f929dcc32514460fa4095819ca76f08849d553b5843a44fa9d9c70907ea1c9289fc6a5227d4ec610f8b27964e0efc5b853af898217429d6d3ab0e2a110421f9197863e465a9d5c41d083603aa9d4c41b063e3faa9d3c2210885269e2dc89a6a74b17a430f460f83ee183a636ceb7184216bc63653a380ae016c0df53a1811a024c27e539f811e024c2eb539d90a237ca0afc15f0b424dec2cf539ba6ca259a9ccc1550759239e47391bea72f0d2419482ae9c7f034c1078e3ea6cf01fc9b353958de60eaa9c9c7590e5d4e4610c81c6a71f15542bc538d8ba2175c87181eb01d54e2e10a844497cb056c0be4b3396662f929c4c55b0abe3e2a351c14325f51a5e34b86a305ad4dbe0ef8f8aa64f0de47c04fbb877e0f0453c4ed98a52311a760c2b712a90ba615b82e89d77023c04883ea80bf050402f4e478a524c9c27086df1f7538fe7c581c29c63024c9b742e383e20f9a16fc2df1db2391c1718ec085bf0b7c16d82e71c7d0b7e71882df1d753ff60728ffca70f07a47c5536f88a600ca5d0d36f171a16b45d0536f8b564dba9c2c11b02994e0e1aa8308a703147c2d2508787e2421a987c45d09992cce98785af16654dfe0b083aca6fb0c9c13b537b8a3a12429bcd32f0bad063e0c785d296672cbc59985ab16794d9e9b386d4a6ef2a3c54e85a9154d4dd69b286f6a6e70efc53c537186e208f29b7c5af17114db657285ab15c14d961bd9364a6d72bac58085a915ed4da69b4817702b63e2a9b4c15702ed4d9e28a8548a6cb0df401953638a2615229b0c32904ed49ae032926aa6bf14a43095335877e2f2a98bc15d24ee168c2b18490a61302b427d52f582ba0eba977cbcb252f0efc1d98be5a62e2d525e5cbcb17aa2fa42d48bf697972f942d685ab17954a5610986208e8b019c3a25231877a2a72770c20f1dc143360e18171038929fe8668a7f17ed48461158784a33711a462644bf89f643ec25f8f4aa32711a486c4f158b4e3c52889c6291fcd3d9615984ad0ced3ca61228b049e4b09141218a549e2b084c3114eb98c5219c257fc46b15fd38d60da8e2d8b6e376610991d698f7104c85c4bf5848a2c225b1d33510a52d669a482ee963f10940c683e695ff11a460b4af988d611a46054ad984324be2511c4232461266e2a0853901d521de9088f1490530edc5ab47f9876630122e2c671242217123fbc70525dd0fe637b82e18c5e4a5a16ec0ff203506d67b681b505ba0fe417083b714462d721fcc2dd05c24bc40c0819507f21fdc51182e08fef22942ed85ab08261fdc58f43f9836a0b8416e8a2323350b8616e81b5077e0edc75c8b2285bb06d45818c7119321c141fe82dd25e206040ca8c831e524c0498f42dd9d7238da0dad193036a31ec1fc82e110524bc420988a5011e06040c685db0bfe288c16e8aff15f22b0431485550dfa1fe216ecc7b05ba37623fcc36f0ff10b7616e887726124d6a414c3f9036a2b640da83f9077e20a243bc3b716c520a62728bf4836b464c17083f90b5620a40da899b25e2229451181810bb61fdc43b499b877e44dc71a41b5882610840da482985c20fe44148b59077e266a5acc2e107f2464c97888a5144606042ed83fd076e4bd499b84e516b11fde3fb931e933744dc94a482987f20efc1fc841308420edc2728b2688730efc79243f990520fe48e38add1d72444a1fcd19325ee0b844cd843907f221644098e2d048a0ecc8c884691d722cf2716c3b31d722dc24cdc2e11052266c2aa919325ee4bc445281810bb6170c3fe90f29337464c4cd91371255266e8c98c87133e266c97b92f1114a06342ff935b05ba3222414c413084220a448dd11315b920a621082e1105213947164829882610e68c992f7180a0ff4122862910b2204c21c863c85bb0b743928853127a20d441086bb05b64d32170d35d1eca288c1db891b16a10b7616e8835102e20a46e382e126993d969af91371ec94d7e2108f64a6bb2bdc2728c74a52b09141fe929509ca1bf4593535b8d4e0d2c9acd2eb01d53056235846918294d5e2d387ef25014d562359354a0b7416c40a535588d230329a9c15d1e3249da054c0a9038d4d464099162a69f154c7aa497383020702316c5a912e50b96296885485bb18a435d82dd05ca18b49a6c6290ce54d2e1fb83fd15b54d263c8881ea68f050405481c4a68b20dc35f4c7f8e0e1c1463f49738a5e25ca66bc52f1dba335a72cc83d0c5239629a1d2110ce14d061229162a67f12d4839514d88d6453299ec52b09c14cee2b186f6a6730ccc41c53379e524c7a99ac7f50b853dc67b89280a66712d470953318aa6175a978c41325e14cbe28c84ce963f0edc1df9321163d4cb61088918a6574c042e053298aaa12d4993c5a908ca14a42b984e10fb61fb2992c3b317a94c8e1df8b18a643104c8e3531f8aaa170a1d8c15d07614c762aa8f14a09b00748264c7b8e0e1c1463d531b8db646da8c9c5f723253196383870518c92d3e37e86fb169d4c661db8b2ea62f2d942d48b3ca62b2d541da8a9ca6270f041db8a5ea6230edc5304be597ca16bc5e3530f969616b459952f394b24bcc1d983b5150929661df83c1076e296253ec3bf078229f28eac08d0126033c06e91d4a61b0e041f2530b80d601a40bd5309876e23da983c06900da))))) (q (q (q (ReplayFast.packedGroup 6 0x365ca4080fb0a66452c2818d94a90f169c37c8603290d367e7d887bf0cca190446093df090e1214065850d002609846cf86551ab5367e37c847309d23d146cf548b8e5a01caa44c1310b4e15c47e9817a808b01141c68cb8a9031be4239925b0e1e1bb42ce8f450bce17ac25f86ab01d5011643e8ccf0cca190413e85a702621be43878297054205ec0bf8cbb197e01ac0f0830f1fa615c4661847300ba407c23c8cc5088e114c663850909121f1c7ce8fbd008a32f4a1d84fa9fa71be40ae87ba9fa313c4239404580aa09847de82251fa232f201fc27d0df200d40028039007e011c0228ccf198632bc65c866508e6407c8a58297054219042788cc5198e32ec65f8cc90a120c3c24c84871fa609828eec139147d21f643e920510fa477485c547d841617bc30e54798df2519e6128139146147762d3887d23ba4e5e37692978bda49da8eec5a710fa21fca338c6d11c644fa636c6ef01b63aec215487f841607c430e487da8ce169c098946910fa21fc636817928da44fa636c5a70dda31b4290947aa08b1be449e8c7099ab0edc6124c6da8ce169c43e887f0df2056c2d3946901d631b45e5841b257d31b637c815d252d25f651e813918dd21fe376802b01ba085c2d0815d04b521f637c94670b4e04c4375870f0dda477448c8d37179641140478091011a024c97d939f1c9625f42a48cd50d0e31b4a3e84fb10fe21f49948884a08b4e5ca3c9469251a41140755397869235ec2199480a3bb09f4098946d23ba4a3487a939702d20c94194832b1a2a35ac6af888b1b0d43d6a3694690dda43d407551dd8e1e4bec2a491dd044552061958d86a8cf169ca40854528cd5206a40807f0b4e04c437c9487a87e4bbaa42c6f926d60914a41cc711a4a3232634c5ad18d1520610d8918a8ff1be49f6cc331a4a3072822d4690dda51c49f645498dd61be43878091003200ac0468093019e03748e7868708f241142a4547d82621c3c36a835d06b651e4946808f011a4bec43d822319a94a36387928d28d21bb47a480eb28f7147c2ce547982b651b40bc4c698b5e31a2a3bc051203d51d637c901ea8e7150c239547181ce1c3c2898f48a8df3b8407581eb038151b637681e503c2167aa35c21102fd392e09886f925f6392c4c7425b8dde096aa34c6ed00d601bc2d0425b9d76096a954c6f918664aa4109861ca8cf087431145c5896a17121f1c371056e0f6a1b5c1e511490b561f1836b05a951961a78308a8c702841845461865a4f1a2e4c5d921be169222ec45d0b921352a2fc419222151761a6945b882610fa1d4c42107514a662eb92990ba1516620183d485d30fcc1745457a2764762842c01d21094e6e9cd8032a8ab10648d89453888210fc8cbc521232d51461478291268b4d1431f544f8c021c52171c1eb05c5370e030806300ce370a784c43306223c22a10d41f051a50829fad3f5083210f4a26c21b227d512e2ac944982ba1682a23cad1048629224b0c55912c1416e2aa862908d618e425a905aa88b47fc2d68f20a88747e42d9944180b615faa1fc15d02f51b3e34682cd07d20f94379812b0d9e1a1aa1ec6c921f150e61cb9438a877024419293baa8730c5c1324e998112021c74c54378d6a50d629087149d9f50d4140828b1d9d50d676182851d6950ce9d58714a863186c089861c99ab50c468b81ad19a950c60d581a719b150be4e1824511bd507e01d941ea85b00ec03a542b850e43a2a14c02b08ed047608e814ca84f08ec16754258caa09daa11c5bb033950868038336a83f0a3403946d18e2213bc36881150a95507606980e70a95505e00d9416a8370dcc1eb541983d6066a3c1ce011bf61e0c6ff5417805e11daa0ac031005e0e0c22b4ff3839a3fcc7cf541381120c3416d8f98a82308d41908274a81f1a44181540d876e0efc58d540b82ba05f2a04c69b20c9501e31793651f01501628185348c5f18bc2468660a36b46d436c86d71fb5500e37a859ea80314ac23393ff8d7220dc31c53fd9e4218fa9fdc26f075d4fe6104843ca7ef0ebc0b4843ca7eb082420b843ca787100c9e153c78c52206c41393c70c75348e6918670a7e7017471853f18bee4382960c30f25814fbe5b683b3180543d687a93ed8a2216729f5c1df033540660309018a7d3195c79b50c9873643229f3c1db27094f962869232a7c71414919503f821e01a40f8903ea7c3024419080eaa7bf142422684808e730494367414b81361ce40a553dd821e18549b153db875a241a942c62925094f661a88252a7af100c20253d581f201da9e9c37107e20f5a479c3b711e54f4624b8ef8935705f403580690042005c4d553cf828e05ea9e6c21102f94f2e09c857a935705ec1088146925b01bc03585610bee169247bc9ab279624b447b53cb876e26aa9e4c6f3075924b61df923d12591ca63948702a78f4d3411f82b306054f160588308a7870cb421f53c1864a08ec91b53bf8cbe4d8254cc3fb1531234628288d0881f075420748898736222286ec0ad21b90276079809c8e8f1c1c3a3524b80ca492a876c1cf21d90d8618f8360a0ff0c4c83f525780c6495a9dec39725394ec6250803d00e943a63be8733164f01cc00282609093234424d8f511092004400190e89207021c8d2434386a60d0c0754901a77a4ec44818901164e42e420e841b0a2a03ac08a8444a1cb) (ReplayFast.packedGroup 6 0x22345218941144a0ecc1de8a0d13ce046e7c0815d052e0a7408d4941887e086c10494088d37084434d83b31282460c602469b841e1bbc34d92291dc2413c03693daa4531bbc34e83291f022dc234dc6ed0d36147c290911916e1460e34e869b1dc12346684803f071a36ac6d28d4d02ea05ac66788d1090a0ecca3c821117a9121624d84a1090931b63368665245205ac6d18d77020231b208dccb91fa632e408d8d069a130efc1db8d090dde1be49748b23126e2f9c7c089c702720c9c510820f23054ba601f838b24ef0e348da52298dde48a41d64d0990fa10fc20c8d08a3071bbc7c0806d02ba078c8c180eaa45319b413786649f231bb47c851dd8dde1c3c048808d1d760c140994d0990fa342421f518381c61bb47a393809a13086c0f186ed0826106c8c1816b23ba3424376806f0e2616928eec70f238604ca8c1c6ed0e26167c2ce825b0a3e413a69fd1fb026531b6320827d0dde0e4c1378d5d075a0c3c13281691f62332c396909490fb00fc43e8dab071a460c0b5839318da01141498d07073234fa8c1c03f10fa36ac1c6816b02ea234208dd09502363e940a748d19b4a353468a8ccf0236053c07d8f510e6623449d88485890a366a822c49b1b3535565b4835b164534361d98b3c90fb21f4150803f1a1a0e346a44d0d90fa0a6c3778f8105420a9413e816b18da0114822835b0cca19046868d55071a34ea6aac3171aa9411643e829b02d61bbc7c085b70262238c8224d5584ca1df47d88f510e5a48a46598d132306341a686cd551a1a3f046604045808a35541cd8d0ca08b044437686c90cca194c2d2919703ca4bec1114c6d82221bb40f1843b18da0c744718d0981d617fc9c04cd58dde4bcc7c0806d272e477493b487d8d9219b2022c399072e342201fc03f10fa3354822804493b71be498a86f92625011609885a723ba49dc97486f9008a276a992c6ef0052024400c808d1d76235c09952e98dde10644e35277a8da4bcc111815d021605ea8eec6ef0dda4bec108820f25e605744e38f8124ee1684193851d28dd41162d394689fa703ec07c8d749f43401c19f4e899a8a1b4c69e4d35844e0a0c1314cd590fa087c01f85a7272e4bca43ec5a7026221f40bf4afda5d22bf41208aa0995b139c737863e90fb00fc098887d0b4e05e437c91d702ba276e59983b5076e2a7243ec03f0b4e04c42b8804b038e01143118f8d1a5a364c2b885a702621c3c02587c10cda071c02286231f1a1b4c6a0887d19c5011637c81391a6a28f42d6804490fb06b418489da8f83013c128822f049a1c3c0258f4106091c66369866c8d570d0c9ac466184321872105cfa10c7104d637c820a807f00fc43e85a70dde1be409a866100fe3a2435586650cae3cfc1528f81088a2ccc0b4838d1a760e6c68346ab8b4e1984744807d28ea47746c985710dde1be479a8f811b4a2ccc24f8cd48cc3169c09886f928d605fc10f943f166616c4667838d076e3534a3c84a3090b364c02e94748417411463a4135807e04d401f85a702621bb40bd817f28d2086ca1f859d04b6465c7a3843e826b04d42228f41054a32b209ac5a70dda026e0b485a0807f1be401f807d041611cca3a847909ae00c422384530cc212146cd8da127be1f048ee873b1abe50e40b48fd3071a34dc09d81351a9a026c38c825319de0bd46b5448590fa00fc03f807d041651d437c84790cc2111c13e86651e7e0a741528641071a34f469d8d43061e12143e38f9d04ca0edc9924661807e198414e807d041651d443e8665054a01fc79f86f908f200ac239845f00d2169c37786ed290e52240b48f810b3a056c9778e370bd6179c0758623064a1aac278830125ee4874a405489807e01f410594752871521e2d386ed0b5a3f4c2d04661807e01f410594750df211cc22f8d9b09323694278866123bb0a54656c38d1a9919866778cad02621bac330943902d23f4c69b81c70b5a06b474a91dd1cc22902a1cc5a70dda1682105d439007e01fc034887d0b4e04c437786f90e1e521c6c98571092a127c7e987bb1b3636940bc83ad1e6a14442a5820b04d64e844cd5487807e01fc79f829d071a1bbc37c8d410ae23f4c1d687baa87300fc03f94391b263cfc1c68d40a8731be42b892a9984a434e1df8bc69b3f128c2528d8a9ac7089c3f9c30f04c1011660d8139145500fe022887d0b4e04c40bd94891fa6367c01f85ad094a392c3f9947500ba358c1c68d449ac751d402e817b02fe0784035851102263ce4075826d0ca60ab23f9cd930b63194c332403f9b3e04c413e887d007e0114a4485a702f6521c035817f0df201e439687331f621fcc2d8943f0b364bbc12d92a9043a186c109851121ea152c8698d930cca195c3208d5728723ef46bf8ee51ac5434ea3a8f3909d2017413690d3054e10e41a0870713da52061c68f4c9b3f04c413e887d007e0114a4494870df2520439687371b3e1efc3f28d931b3611cc24e93df09ae36848a584e919de369407785050a65520637c807900e6129424e80ef1b2e36247e88ce49b3f21f43328641291204c42d3817f008a00fc13e872d0f7e367c6c4849d1182121c6c5850d1e8a36426cfc1310b4e05ec43e803f008a05fc3768d9f094a12746cb8f450b39367e37c847309ae1cdc3f2872d0cca521c0f0827d0b4e1bb46cf943f0b3a4bbc12d8f45043a)) (q (ReplayFast.packedGroup 6 0x5da179c35106aa348437683450042009c2e7904506ae1a4436482f3270147de6208243151d42be24b8d96a08b008401386ed109e41040ab85a4a0370d4400d8357010233d274cc6ef215d24466d1891114fd370e37783ac9a4305549794cf58d92333a179c021004e1bbc3768f4903de07ac09742dd8d221be41a8835724b611cc8c1904508f200c4017845304a24c240a394750056135c81a86b705ba173c2808ccf1b4a03ec29a87e30e6250b403a803919e90b7634884fb05e64c24223802f0056135c81a86ef06a20d5c1aa86b71f8221740d082dd0e2a10a497942dd83923d1c8cb81ef1b860b746908da51ad63a646c380fb0a0a0c5480d4d219b2e36546888cfd1a4236046b28d4301f6140c01c831504524a1a16eccc9198a331c65e8cc1196e1414045831505b9411637c847324b61bbc1ab83450d22007400c805d01560c1c27d851b0d0603ac82289baa3070144040514ba35e46ac18348d78062007c46b50bb87264bca81ad035209d42be1d692f2a09f1b2c6d2503586a20d5c29190350942333c040804d0172340a81ac351206a012c827909f9b26422e02b9474a09f148c63650358d22148c37786f906ae0d146c98473206a13ec183868324b6114c28d902f08f2007416b904585c6038281ac6f908e6017427d845308f137361fd8dcc9d6b1f0c92b80110901375675a828f1ba93f061f581e907c92a06560824516b90b0e1618a809e430fec1f78a109d57126c2498de49d47007473dc03108f1396e0fb8868924f0efc49348bf877e22fa72bce291b0a3422437c3ff10dd24c61df89309c97024c048908a9c7714b43094e37877e24a270fc8410ed606ba48ec2b701260234048808f012e38ec70f84b503062472437c3fd10dd243e3838709121d22ee1f883fd117538a60468091213d361600c802927b209426b6c8d510d135762ed91b09aab12d49a185c09a9709bc1574d2b812e139a684c08d01223a8a652cca511a133568fb8e56995738a473d81ab1cb5329e0468019012200a41288300994b104c5a5c34d0265278606d80d9026610aa4bdc0cf215d25061bc8eba91eb4bfc69f48d1a5fe4444099487d9fba4f4a378c6f1206a20ea42ec02f0ace0bbe2eb94190ba1083e79091f282970b3442e83070237041c05840b982621be408d838d01720edc107814b12f635741778b5312321eea177d02b0df23574597887d1695052e10780b907820efc1db838d0716046c01f8139026240ac177814b13ba234453042efa056357417791b516b90bbe19691b5166a32ac6aa420f81720f041df811b02621be4222820f14fa04e44a081c713c1083e08d813101720efc01f838b071a0edc2228ca5236a2c8a05cc38d0716046c09886f90e1e0bbc107844517fe2fa4815813917ee28940e3894117aa11a4653805511ea362c8a58479006202e4984847291eb071c02a86f9088a2fa45ff8bd508d21c3c294852f17c6301c8b486d501720a8c018817701ea11e447a4ca78df22fa45ff8bd508d2329c7a64ca59a1232946a649419b0a4bca107c2ef071a046c37c820f17d225044bdc14b13b5250637c902b18de24646128c7710fb14bc6d282a11a89083e08d887d041e04c414f817702fe0a8481585930b2225ec6368c38841f21f409c82ef071a046c0988d45041e02540e38a25205624644a08a44841f0e3401f8d4910fa04e409d82ef0716046c0988d5d1a5209f4815820f19aa05b42c88cb91a9607447ef4cd582ee341c14c839b1a75083e5b58b65167a11a4107487d82720e3408d803f026221f48158cd5076a28344688b6499ab40ac4f38aa711a3071c85d8d291a9235143048d4b0096234243ec38d0236052e1c9813102ba05dc08687c10102012c6948d451a0e014466d8d4109be052a177c11b02620ef4177887d1a5604e466a81c71ada36160ae804b02ed35b608d813105de357443e4d2b8df235749184cd5826235744f3487d85de0e3408d887d026232963778f8102ba05dc14a87c090fb34f421b8d2885df0ecc216838d0716046c09886f90f7638dc979902b02722d945068b3d038e11a404a820f10fa33546958ca51e99083e1968cab16e60d4456382ef041e1e449644cab8a5e32ac8a74d5d8dde3e040ae829902ed34ae21b86091ada1c4c6bc4d098dde3e040ae829d02ed335669884371ae931b666790451b4923462c8817690fb10c42178d2a8d3718240e881fe841f0bbc9a4863c826b32dc21b8cbe823704d44688d0910fa00fc37c811b18ee04e45228211180e31b4755411b807e21f468488d1026a0e341c5811b02ea05ac2db8c6d0cca19b4320869b128208445f7820f0a5e34324a0c6f928f214bc4be469b9992351468982971f82356a107c6f917fe2fa45fb8bd508d214bc6558f4c823700fc43e8d0911a20e3472581310dde51b4a348d490236083c34d843f138e361466a8b2b072e0a5c6ae420f8df2083c10d820397d204e4512411ba8d251b401f887d1a12392c098842d0766080c08d869b0272083c085943f141919467fd86508d370cac7a380eb0a3e3e42101cd77085e361209acd090df2080c4c5838d071621f4725811b128204d208dc38d11a2342443e86ef0df22fa43dd83b3077a046c91842039a12392c09c869b137e28fc1078203227d1a6e1c6838b127a04e41c6887d11a2342472586ef0d36) (q (ReplayFast.packedGroup 6 0x380a114c22906260a0c1305343822a382c282850724c6381a98acfa300ed4b260868db3007604446fc81151c1603b406a81cd259237f498a92e926b14c56076810d1b6604446fc92c91bfa073401d80d52686381c98a935984ee09ec13e839300e64d26396874d02a14d0e0888df9021a36cc08a8e0b01da212298ac03101ae1242974ccd10a0a141c70385951c1d4b260e68313119540f618682db284240f47fb52c583b607446fa8df902d240946d952a18e9a4a2c1c983a702a237d2945cf0b250f195470852638b36383a92dc8cb1bf948a624f8a86a3ef09f479f80811bf6007c8bb82811bf945de32b917709214726034810d01d545ee1c983a722cb3ed46fa515f87260f142108e030862102a8a5c7d10016097a8a4c3c5227b06940cd5037a06e01ea89bc089062a3f5a87bc66f0f0540c618783131c0240c46ff491184be3e8c03d433d88ae45ea01ac06d19a2507c0398dfb006a08b401e803308ae38120e5c0670a06022c07f81cb092612647028e0d00a2430c700907b21761f443b78793208a14bc21b833f067a0a1414582d91bfa24446fd50bb839a05b46fa41cb81fe019c281808b0396380483d90af1fae073c0e88e031a0b1c4c70741cb80d2043485d8e0f1a0a073c0e58e031bee023c7a34d05a176383c8618e05021a0a9407f81f5089a019c281808b21ee120c7ea87e31fae341418586b706d21c4c22050f78a4612b486184f9231a043415286411e7e02045438dfb003a0a049458dfca177430c8c680ff0a06182429987e3215f3f549ef50818e26380a827c08b1c22124c70290c31c0241ec68c8df901fe141403381d10fa2413a83dc30b061a0c3c6ff8dfd046a0a74a12504f9a3237e430481d10926381470890c31c0203fc8255035861e141403381010a42146c7078e09011640d46fc81d10c121f44825c76f208b10dc0ff503f82da383281ac08b0a0a019c68c93df1faa3f5c0ed8cdaa04b34647008101051a00ec03b872d0f7e406e28d8f5ba7be382277bc6571c2133d62868cf51c1d3a6614e8e109cd337bc6fe810b02ea460c7068e05061e0a141cd8e691bf641ac70593e30f8a1f1c7a88f9d029e003c12f4e698736089c95b92a10f021f249194def821601a423f83290caa0a7413b827902ea00a41bd81690b463d1c4e34de38cde0afc6ff4d3181f601da694c3111c05346624d84991b6605d47064861853243dc04042658112498a12ad0e90eea232c0fc8df5034a09941cb8e0304aa02240438dff1bee04948ce42558fa20954396800513c9099613288611f620004a454cf58a1214147048e0b012640fa66dc1691be932d63298e10975740946fa473983ea07340e58df51bee071c39c4ac999a21c42488c2952095235e2c0913d22bd1a861ae86d5021e0ac234bc4210d3244da325c64b1bc6126c77b464b8926125c6f741fb8e0a07ea2c5c58b0ded16562ca8f8486af0d5c13c453d8c4e192a20fc0f703f10d5e94782b085f34d941d542f382c2167a16ec3f707fa0fc456441fb8e0e1c245d541bb837639a426e8e0a8377137c26c8e0882a703ec83d8d04825f1b2416e8ccf06a20d5497981bb025e07ec0a9816919e600fc699415383f60d440dd80690dde0d5c3488179075a0eac1a281e302a6012c0409177060e007420f41fb86a206ec09786ef02ea05b41d683451a520e3467941bb86a20d5c8b2412f86a20d5485d81f505f21a5c0bb835506a20b7434b82f919661b2c66492f305e601b409786ef06ae1a441d581fb0a7a06ec8a5453d84e64efa0fdc6ef05f20d541a892f307560bcc1aa835125e601b429e41bb839a03fc37c808d1d1206ec0d28cb51f6a3f143b981fb1e8e1824666469786a20d54979835105e60be403686ef06ae0eac040801d277e14f629e81f11a3114f63769118883f1a8434b841f02a50d16027853c85f30be416e816d19e90be60fa835106ae0d1448888d705f234c43698daa922307d431182f300da336c4888d318df20574599491183ea188c1a8835525e624440ac8d198a42054a66dc34506a20d5c0fa88d7a2ca05e21a2c1f5068a05f229ec22d04a10bce179834586aa0d441ab806b25e605640a980dd227d0be603586230c3a14f40f7815285e70d441aa8e9885bb0d1416e835106aa0bca16ec34505ba0be43648cee85bb336c1a882f905ba0bc446b82d91a3234c426f86c91b2534c607d91c89a3303ec37c805d1a31336e364904e85bb34c417c8cdb068a03bc16c91c909be350429186c905b93a2602981469cc7015c37c91489a630cb47448d4c9a431be47e84d199cc6472268bc28900f5341e02d814685f30be43648d4c9a0b1364a0243458d9240d20a9c3570d22173c817808d1b0a0c1a097c153068a00b41a886ef025e04841aa92f3075a09dc32083930246406c962802f00361be435b8d05277e341c01d828f05e611e468b84a1215d345e68f900f1a1d341e37c8d071a3235146a18fb50a0a126c87587571a821f948408f5a9a0b0d441aa901b258a1b4c81a8d4d05e70a3c9b991f682a70d44377812f02420d5497983ab072604f4091901b258a00bc00d8021004e0d5c34880fb01ee03bc0a98d051a2e34c46948fb50da600ec1478f51206a1ccc03c41538df2203c0f18171044614f430d8ce908f2146427b80b0825f406c03886ef0dda0bcc0a9812f03be) (ReplayFast.packedGroup 6 0x42ca1e3c0df1bfa0f1c70181ed03d237d46fb90331ea24222819ce11078e380c0f88e0f03d2078c6fc80f7206a381c8378df7010e037c6fe806503921ccc8048dfb20660332837c50b096712cc704503381be37f40728313061e40ca81ac3c71c0607a46fb808703c637e407b81f11c1e07b46fa917f1c22037c6fe81c901ca143493c926b234a3d4470083130e6637fc80487d71bf50f1e70880df1bfa072407380d3062e40d46fa81e703de07846fb8e0f1bf2021c07b83c71c021b4c218906f0ede07fc301854ea0df037c6fe8065039246843e88e090a1a381c259c45925250f1e81a8df503c237e407b8e1101be37f40e480e701a60a1c21983c703fe180c25943c7a06a37d40f08df901ee079c6fb808703de383c06f8dfd062e01940e4876f0eea1f44874850d0c820f1c703503581be37f41cf8317039240d48b28df901ee232a81ac0df1bfa1d547ce828901be37f41cf8e1103920394928929d1f3603e46fd90339bfe38043ebc2f10fad1b2e365854e9fff3e9403d493384760b5a1e3c50b078d037e06f81c920de1d344998e01053236cc81a90331ffe380c70787330eea45d46fc80f7086207fc20586031c161b2c8bbc0e701a6153a8bac1e11bde4592499c933215b03f407c90499bf20ce46d95035a0de1d348564933926610dc2178df903c6380a499c9330f2e1cc481a4e9980621242499ce9920de1d3406f9049215a380c18883371eb60cb449980df1bf60ac416d8dff0caa3c2a856c1c903da07a46fa917f029941be39690359ffe36cc74cce9901bd3ffe06f8e1105360a5c7008dfb1fef03e4a0f493381be24cc7adc2971c2124ce06f8dfb12663d6a73fce051e72381a499c9331b6600ec1c99049039203e4039872d0f621d3443084091c0521860f681e91fed102607c842f0622508420482d905b62182499c0df0726072419c8299052a05646fc8df512661d540a849339c0237ec1c990490f6e1e6c2148e03126643bc95c88619bfe0f1416940df9ffe40d4069801d0102037c4308df481bf40d46fc81e31c06077c6fb904901ce039406f80d919a608dc11a8dff07da0f44770820913be29ac1fd8e7ea0cb00ec6fd5049a0924a1c13e80d301ca45d2824c0e51b66384494391a90d3540d60729380a06707bc0f28df5201721846fc4fff81ca056494382788f8b4f942f188050f891e2e396874d0f153d6e7008f3185363842734c2f106c921860fa87bd829205da34dc28f1bf5102e07d869a857f09f4291829d05360a5c32a8db31c0239146fd803b0816381c24d8d310e5a1ccc7f187bf0eea0afc81285211bf2383c0e8844b886e40ca15fce0106521ad433782bf1bfe43e47ad440b80761954291851f1e6e102c702866f094234c43968fe30f7a0afc6ff90f91c1206ec281844b0975102e194851f0d690e2619c8df901fe01a41c486411c22072c704840b021a38041878437256e39a43be440b8a36024c19580eb03d237dc043906f234a37fc187943d1c010e2611383391bf2073494f826285870e240fc8e03067237e40e682c31bfa4a7c0878069256e3e6c185830f1bfe14547008e1123020a9420e900a85873a64193810f067237e40e68f8d01020b0c702438983f2380c19c8df9039a09f4140828b1c2237f470090c3064e043443080811c0a33d41c982c3803a112413b864124f605420fcc2c31c16019c19c8df9039a141407f840d1bfa0e642188e691e621d547e287b70ee644dc0fc8dff071208d42058087019a0c447008299250e4d82205c1b30ec63f74746840a9e630ce46fc81cd02a139a619c8df901fe07346698f510eea3ed40fc83ff23e910361cc822705020c5c12f877d1fc23d447eb80091f3d0b0e1cc83391bf210c40e682c31bfa089c1408317081a097a499c0fd06220e64218823f039a0b64180905f05661e5c3c987991f8a1ec43ba8fb5081207e41c4893285870ce46fc84310806384414e9049087a3804145823f05860c0432a91ae9bdf0e646fa4cdb9bde3cc219cce110216336c7038e691c060ce470082a5063e1b241b4842d1ffe37f418b839702d237d40ec8151215a1d527ffc6c90caa199a66dc10b19b637f414e91771bdf007c0404cdb82163cfc6fd93971c06336c13e8397277a1df47a881691bea380c0ec815099b7042c040801f25250ce66f78dfd0672336a734d3d91bfa39a41528e0120ca145481a8e0a9cd3042c7ff8e0119b739a466d53dba56e37ea7ffc32b08763ffa9ecc10b27b23a6404053d99d3200741939381a50e09da846d08d02a10f1e8ab8e088673042c79f8dfb04fa4ef47f087970efa3d443bc8fd9054a38042178397062e089c19c8dff078e45960ef81e11fef45946fb43c7864a024408580692876382c81a80ea8673042c79f8dfb19a60b6c7fb8339066e0f1c08091c4a0cb042c79f8dfb044e095c03481e31dca37fc189906504fa0a94700830127020b6c12f87790efa3f647a88ff7078a0cac075808f13c237dc0ae9164a0cb01a408581e301020064832539780d2042c0f1832b2526147c01580eaa70337f41cd8cdaa4bb0f440c550cb83b2018c1cf800b1fae1d447f0800f04cd002e004800b219548e6044822b24ba48e46fd827d050e424c6d953739bea190411593730656380a327c64f1c214dce18581d9073e4a7c1335359839a073c130cdf5074e)))) (q (q (ReplayFast.packedGroup 6 0x30605e830b023200bc00d8021004e00b406f8dfd062e0c3c1898e031c0237fc06091c91b6609741e2838107c237dc21582d11eb2173c6fd87130d6a383c2f0856909aa382480493931075178666885df8c9a3842215cdfd062e380c6828dfd062637fc3418e09062e380c12e83e11bee0f141878e01004e0304010880f1bf2216c70580cb018e046430485bd10761d843dc85de84bb37f41878e0101be009c18580c1062e380c01080eb062637fc0168cd105ae3d7c3408353085603161be8966818337f428d8e090a3e381c22685211c1e008442d8e0b062637fc1878e01062e380c06580c7018a03041858119005a1ab416882d705e20f141f08dfb1bee089c2de883b0eb61d8438d87b9007617846d9860904b9216e06f85152061212634086f6907f146c33f91a28fc30c7c89f80eb06d21f5e29091b08f2737e40768e01039a0e4c19480df052210dc7e687b722be1e4c7cf8f510e66507c6fd8e110caa46a23c9c1cd0232000c8bf913d1fbd162e18a8dfe800f0764003934909a703ec6688075093612947038e111c1a134c2c5400783b2001c001803b1f3e37ec3ab91ab0f92190441f865f1c0d1e1603280fb05120e5c7cd8fe1226e073c0ec8df91bea05ac3c0d0831c191c5e18c87d68cf30a1c9ea45258a3e037c18f91c9003219e47084519822a0a9406f806912f613f618f8fe488bb03dc03a445b8f023ec43e4872d0906001c03c43c781be19041e38dfd06360a6c290920a878f0f1c6d986410a0a03ec03380df0a420c7c35a87130cde380c206902f01d637fc047822b0f0a37da206c31700d637d40ec88ca878f037c19c82a51bf225ec0e58e090a320a2e18f91c884b309643648e0084b3190412c83c7051637ea1e3cf3f01aa46a41428dfc84b341ec35b83391bf242ec320850501f6019c12c8dfb1e7e03540b691a9086e37d46fe833f07361e5c3c98fe12295096683d832d0d6e0ce46fc81cb1c12141407d806700d2334411f83c704b237fc11dc0d50a321b04341845d04760c2416843c78a32024c28280fb00ce037c0758f47064a380c6ff84332825096604482db1f2d07c692b848083770ce40f8845108b2384407e82590b3605e207ec01f0cf2380483d83391bf203f422c8e09011611447028e0b09f206ec281858f1c1a182c24f8533128e1f843e881cd0b3637d212cc61527ba3cd434784fc83f33bdc6fe41f1996a4dea07fd2931c21037e0e480df1bfa0f1c70580fb01fe10346d983391bf207e470781ef03e207ac6fa8e031bee45fc18b839f010e1d44292825883f30f1c705840d1b660ce46fc86090a0e03ec06f8dfd00ca07240fc8df503da079c7018df7062e021c06687750e8107e61e38e0b0a0e10346d983391bf203ec0fc8e0701be37f422d81e91c060c5c1cf87170c82455c704808b1bad116e06f8dfd081a36cc22d830f1c023d046fd82271bee0f1c70583391bf2182428381f91c0e07241cd908905021d543ab8f9d0f72098c32091571c1216f42ef445b9bee021c8bf83c71c16141c07d80df1bfa07241cd8750881b03fc1e38e0b03f2381c07384a11c0a429470840ff878e382c07f85071c1e07e4703840d0863163c706440d81be37f41e38e0b01fe141c70781f11c0607bc6fa839f03ca37e40f5917f01f6182c12cc4311fe503fe1e38e0b01f6096407f8df9081a36cc22d8e0303da37d40f88e0f0c1207a48bf8df701be37f41cd90891fe61d5421b8f9d1c023d046fd82270502098a22dc3c71c1603ec12c845b01fe37e406f8dfd00ca072418b80cd0eea1c5c6fa81ef1c1e18243a0c43103fd1c5e06f8dfd078e382c07d83172195116e1e38e0b01f6037c6fe8087018237dc0f381e91bea432c701440d878e382c07d80df1bfa10340438001001237dc0f381e91bea380c95e90d4881b384407f8df9078e382c07d81f91c0e037c6fe80e70ca63cdc702840d062e0c4c1878e031bfe38040f8943d1c1e4ec40dd8609202510361e38e0b01f6096406f8dfd03921d0207fc3c71c1603ec06f8dfd03920ce40f081e31b6637d44e48e0281f703ec07f904884bb0ce46fc42598c8209646d983391bf207e470383c71c16037c6fe80e70922455c228845b1c1213e4045918d02b637d49258e0303d207c46fb85d91c1e16f460542598c8207e470380df1bfa072407382590922455c2288e091c0a022c01e82892031096606f8dfd062e097412c8e031ffe21821c4c2890e2d07e60fc815b1be907e61e38e0b081a37e407f850503f2380c0f48df71206037c6fe830f1c0207e470183c71c1610346fc850501fe21246d980df1bfa3d046fd828107360e220fcc3c71c1610346fc850501fe21246d980d31c223cfc0fc8dfa881b0f1c705850501be37f419c81df03c636cc6fb8e0301f6216a1e3ce11078e36cc19c8df901be37f46688ff91c020c3c07e840c9ff3034c07282a50da60d9478d941c881b037c6fe8ff91c1e41bc2068087001237dc0f381e91bea380c819839f20693fe67fc81ef1be93fe60f58df703e2380c06f8dfd073e3fe481ac753206941be286906f1c0d40d606f8dfd078e36cc83593da881b0f1c6d9906b1bf6037c6fe8065039203343a48f511f3a40d42068df4a06b037c6fe81ed1c060e5c95b440d878e36cc8358dfb01be37f403281c9206645fc0f4840d1c0540ce06f8dfd0392) (ReplayFast.packedGroup 6 0x15a42404103818237d40668dfd0736380408180cd1bfa001470380c11bea008401380df0316380c0ea85010a0a33d4075918b1b66210c6fc41d59c0242b40ea418b820642b40668dfd03aa001470380c11bea008401380df0a0214140758e0b021e462c6d9926f1bf1040e85680cd1bfa03046fa81d3000a381c05e8119005e03a419583251c0637fc1cf83d1020607540c585090b76382435784d483f3001470380c11bea0464010802701be03b407d80eb1c16144c2878e0f11723822066c02d250e03348568e010636196a066c087018237d40e980bd00c64a1c0fc80cd1ea20464016832904f60e4c7cf41f9800a381c0608df50042009c01680df0a0214342828e0f1c160ca49dd904104f603ac08787931b6507560608df5010e074c065c119017a1d42002c0cb03f203046fa839b0009032e0178491000a0e4c0608df5005a03a413d80c5873637f2002c0050a3a383c0608df50a02076c2888e0b01f6046405e85171c12022c3a84005818237d405e802f0036037c2488641000a382c0628db3067217840878df90102073413e826d211a37f2062c0c51c0242b401784910c8202f40ea8f51285607e2062c0051c16008401380df0017045427e4005805e124432080bd01f6002c707858f1c1a06ec6d980cb03aa129470087551ea203147ce87331bfa01d400282668197002c707858f1c1a02f40ea87551ea23e74252873302520af46fe400b81f600bc24886410aca03046fa80bd023233440ed85070ea2021c0058df71bfa04ac0654129a15a4ec470293e91c210316013802d01be3344094831b2052213c0628e0a857b0a1c33c800504bd07560608df50232053a094c0c11bea0464017812906360c7418c8dfd1c0637fc248864124461d4c9124129818237d405e8119005e008401380df19a203ac07681111bf207343a880871bee04ac096864e818b140c704865f018a0c5a093c0c11bdd040e3af87b70f0e1d6c7f0822b073e0af412f832f20d9030605e8119005e33440928127025237dc04380c102060c7c1958325065238047018dff1bfa42b41e8806503aa381c2cd8e0f0ec2382441d850b1f5d0756060831f1c020ca46fe82850656380c1928dff214e03041948dfd00ca04946fb832b1c060c946ff83d104560c7c70090ad020603a404380bd023200bc3bc8fe11fb21d647eb82c10316142433785bb09aa3822081c0c101aa04946fb8021004e075c0ea8e0f1e8e380a060c02f024a049c094839d004e008406f80eb19a203046fe8e110c9a196407681031c0601946fb8087017a1bdc3898e0f03ae033440283a11c1219fc41f43a183ae16f42f2439d8206380c0608dfd00ca04946fb8087017a009c06b85010586147c70390670a42146c7058e0f1c12075c2b490af1fad06261448db282ab147c7034103818237f403281251bee021c09380bd023200b420181d50586162c3ae81030a02147c290851b0e96381c7078e090faa16f441d844d07a2055425e41038252049c66885df004e008406f80eb0b161d7416181251bee075420180c11bfa04a40938119005e00b432c8849031238243e981031e9637fc2dd925c831300bc16181251bee021c05e81d5018237f403281270252009c01080df01d619643a487870b161ed43ae8403023200b46688681020637fc11583d10312103c15e86f7031610041d0839d0c4a1d1a340c06519a219bc37b86810f31212616181251bee03046fe802f024e04a4013802101be03ac32c858b0eba100c08c802d19a2383c42d8e0910760f446ff88490205216e6fb87d3107f174c26a47d380ca19bc3418799a42237fa32cccd10cb2383c2858e090ec320fc37b465999a2166c70385051c1619642848e088cb31d842a18699265d162e16181251bee07540608dfd00ca021c0948127017a00bc06686591c1e162c282859b1c0d162e0178127025204946fb81d5010e02f40608dfd00ca0b0c06680270042037c28080eb0cb2383c3cc877d080600b46688e0b231641040878df91c0236cc2198287067e1adc2c58e070a1238243b086411f7a37fc34181028ec31ad438dc67f0ded162e668858a8cb333442868e070b17196485f42c38042009c06f80ed01f603ac28a8e0a82ab19bc6ff810387ce0b5a060c1550181032e32e86f6818333440948127005a097413d40bd8616040c01680c11c32040c354837d0726162c70381030cde030406580bd061600bc00d8021004e00b4668827704fa3cc4700830d062237fc70186810d060e9c37b8e091bea3c3c096844d1bee1c6c6d982951bf645ec3a787d3058611e425d918d1c151c6e807803b0de337ec8d48e108cb73cc413b40c5805a1b3433f80c48bc30084013810f2085162e060802f0cbe42fa215cef704f5040e060830b023200b408185150a3e148428d8e0b1c0e383c704842b04f60e4c2b4858b1bea20c47a993de8b1700b4060830b085609ec668812502520e9c70193c10b1515a624d904f1b6510ae358810381820c2c0108027005a037c075810305ae37fc1868e01250e0c5e35a835d04ed040e013830b0042037c07580c1005e006c0168cd10702040c12e827b0d6a09dc1ae84211a52380212ec65b0ded040e01780270042006c1c083c501820c2c08c802d0ad204b426a8df71c12040c320865f1c0e0f9c3788d04820709ec21092370205)) (q (ReplayFast.packedGroup 6 0x34d401d9314839710ec6fc4011802238420ddd2631be9053616d833a81fb043c66d40c58812066a008c3391bf206ec6fa8063039a019470580fb002209f4152829d054638046fe8dfb20f610dc1cd92b70efa3f847ce8f510eea1e5c7cf81f9067e002429387488023019470580fb067237e40dd8df5039a018c1458e0120f6004470386532526455c07e8e091c1e4684304904a80230ce46fc81bb1bea019470580fb0516380483d8505039a495c0a68eb524fa375c24980110726381424491830c82035413c80c4829b0a2c700907b037637d40328e0b0a0a0ce46fc81cd01f6495c0f88e0d0396382428d8089001200346ff814d09120c943418fc50c821ad43b982590896383a0f8c505039a12640f8800d1d6907c624c81f0851725ec0328e0b067237e406f85250516381c0e58e08837706ec25ec0651c1507e6856904483770ce46fc81bb03a2383c2cd8e0703961ce470441bb81be06ec70082a512f60a2c19c8df91c12072c703859303f23832145c51b051507e670485230376380415290c3021a381427c918d23ee48a20ddc4bd01f607e470381bb1c1e141c19c8df9086e07fc3b788010376178c70741f983f2126481f41f9867237e421b850500ce12f483d80fb03f200347d444bd867237e4305903e83f30ce46fc84370a0a07e407d877303fd07c60e681f0890714142499076881f381c6fe830f00ce03ec280851b0a423824707808b089a15a420781d11bf20ce46d9903727bd116e0e88df888930cb428d8e090a42383c2b4844d0116019c07d8501045a08d46fd8dff061a4b14207cfd703f33f5424041038a3e098406f81028253037c28e812906360984081c1031c2104a628e8cd11c02166c2ca8df502521cb43a6832904f60e4c0fc815088130f1487743a19c020244134826b04de10dc14890ad0742380c1888409059e0b64a1086f088130e4c8568005078a0de487787b30e6200d21d0c1f500e2258a130c2611e624b1a1cec0f51c1d09868d58dfb007604446fc81151c16018407680d526b20a3c708807305361cc413b91af25d237fc89b92c904c10b0e112903d1bfd08ee6fd80d701aa380411d86b521f2378a11dce011bf603b406b8cd10d6e14dc29a860509ae383c267823b1bc50b0601d80ed08ba01dc6fc828d0222380215ec287215a408a07fc45101fd09766fa81d91755095624e84a31cfd062e6ff919d1bed04661948655241503de08986c70a2a416203cce011bf203dc6d9406580f238042918e1100ca462c6fc810f1b661454363811901ef37f40c58df5061e0a440308437215a03d4707906f03a203dc12a418b8736210a08cce01052237e421b80d5215a19548d486b51bf619bca0f87830e5a3c2c3d8839326b21e4c204826080cb3804363851501be0194706818b261603ac0488dff023237f4093c6550cc904661428e0d215a1b1c12e8fb1024e1cb421b8df90672046212ec0f71f79049e142830f215a049a0c5d0ad06160cac19283291c0637fc6fe8397085e0a147cd81279fc23ec43cb872d066e0b6c6fd906b023336cc03d84a3093a381470380cd88a24a4a032c6c70a2a153c70086150c32383c6fc906f03a210dc0668dfd00ca03de3208664819b380485680df00da0ca432a920b27c20a5c35a827d21ed019621b90ad01be01941878285247209546ff8db301220c9403480ea80f33844363851519a2045406686410a3219543298db31bfa381c2a5854f00f2383430a86191c1e37e483780f721d61b4470240798512127408c8e0509d23824284844d0906116c3e48fbd0e6e37fc03c871720c9046601e844901be0a2446c80791bea1cb403587bf001602f424141038536482a066ce110d8e1992065c0611e164a3c6ff8dfb01120c5401d8fb881830c6c9c040bd800a00a400c802b0126382470885091c0e194c7a7400599a200bc0028e07019a37dc095812d017a140428685091c1e38242e6871b09a902f60818e0f017a42b4093831f1c0102f60608df50206383c0fc80c11bea09746fe839b018237d405e81190196062c3a840cb819602241928dfe819703040658df484bb0ca40818e0f019a37dc096812b018237d405e8119005a3344093825d031609ec1c981f90ea109b613e807a83f3076484041278042009c06f80ed01f603ac2898e0a820703346fb812703f20e4c01681031bfa0c9c13d8cd1025a04ac12e41f9820637f40938327018237d40ed80cd1bee04b409580bd023233440fc87510112022c6ff8e0907c2268434286f683f300b485681f9057a3802093c1031bfa00b4701812704da42b4700831b03f20af6320865a84db380c0028e07023203046fa812710621d5c3e48fc5020637f40ed80cd1bee04ac03180bd005a1d4489b800d1bfe12241908641075609ea0eac641249d040e0818e01018237d40ed80bd02320c7c16187c3031703346fb802f005a02240458dff03163822081c0c11bea076c05e8119215a040c6d983391bf21f0c0168089011637fc70481d50d0626ea0eac0cd1bee03046fa8119078a0f84701839f1062415c8774103a15a040a0c5c51b0d060b5c0cc84d4820703046fa80bd03b6232a066c103019a37f40608df503a602f401380df063e0b0c0c591c9119636ca0c5c0c11bea074c04380051c0e018c05e85010a36148428a874b1c12383c70587c9089a) (q (ReplayFast.packedGroup 6 0x37f40328e0d0b2616347038f85093601e41368fec80f302f400681151c1604446fc80651c1a16447078609002637f43b780ed074e4d643a08e0280cb02f40088db3001a004c6fe872d022a382c07680d1019e001466884a505824ec46fd8e05052608b41d2833c80271cb40088db3051202f400681151c1603b40088db3210638342c98e07093601ea006c0131c0e164c7068e01001a37f418780111b660a1c05e80ed00f21294705806504aa1dd432090e880f3004c703859b1c1e164c70680111b6638040068dfd017a03b415e87730fc6019470585070c0a14cc07f918d09663842032c0131c0e166c70785931c1a380405e81131bf2074430381f88027019407d8e0d00f21cb43df80f527be3824700800d1bfa0c3c0088db3017a0a1c39b87e51f623f8c06a80d1000a037c6698e0b022e141491992c10902381432086450c86111c009844f1c22097c11d93f3045e086c6ff8395072e1ba470188271c2641fa07dc011017a01940b5811681eb00446d9849b097901e60088db31c0200346fe8287017a03b4039807b007a126c24e8e051c16462c7088e0d00f216d4a39400d817a0354668815d001a381c2cc8f85085500360ae8e01017a03b406a80111b660034396941f1bf608b4065cf5b04e900363df815d1c0203d4707800d061a4a2c6ff400d802236cc70082911fc602f407680d501be032c701800d0c820d5c8d48f0b04f60b0c6fd400d8a1a1efc05e80ed002236cc03084870912126c006918b08b61f42065c50d0f7e02f407680d5002236cc03081dd0fa2075406540f5817a03540088cd10b2e03d47c2918b1a3209ec2828641090d02f608c8e070a3e019470581191c0e01bc0088db301f6040c6fe8287215a037c0dd8e03230237fc05e86411f7a3ec439681550b261e020aac1031bfa037c08c8e0700de06ec70191811bfe02f40aa8df503a637dc047937301d502f60dd8e0302aa02f40f88df4817b019470580bd0232381c0818dfd01f642b40088db30b26166c7068e0f094a18148ab82bd1c121f8c29980ff231906ee0aa81191c0e07640ee81ba82ab072c6ff80910232381c03780df112604640aa41cb80ca382c05e81191c0e03ec0818dfd061e00446d98287215a018404482651fae1904398815320f238120a9c03d094234c205ec1cb1c1e03ec0818dfd061e42b40088db3050e054c12e8e030232381c03780bd1e8d072e07d81031bfa0c3c85680111b660a1c0a9825d1c060464703806f01be141c2858e0b1c120cac7e441538232381c2cd8e0f0a0e12f208cc4bd08fe03ec0818dfd061e00446d98287215a037c207849b0a0a04646ff8091064a03ac0358df5039621940a941cb83b207c47014119820637f40088db301f60a1c23f840f0232380c19581cb03e237d485e808f1bee075c68241f183b634120e5c1031bfa022428280111b66126c07d830f050e42b40a9c0611f2904660818dfd045600446d9849b01f6040c6fe830f050e42b44888103072e37f2081c329097a384432a81031c0e03ec06f811904ee112490541198206381c07d91a91bf600446d9828d00760a2c39a879b215a0afc35b814d1bfe0464785414d861a053208cc06d01f60cb40088db301be4f841d090251bf1040e32b80df067103ee0088db31c02384408c80fb1bfa0c6c32b810281f700446d982891c02046403780df045203ec7048093215103ee07d8dfb02a637fc70081cb1f7a3ec4396822903e20194705811900de38440088db301be140c3c28e03063a03ac32988ac8453380428f811882a707c40328e0b1c0204640378e11002236cc06f902f0676092c28b86b71c0a382401e84a102a503ee0328e0b1c02046403781cb002236cc06f80fa83e301947058e01023201bc0e58e11002236cc06f82a1053637ec6fe80fb81f61cb47d882291bfe147c81740fb802236cc07d90088233019412c8e070396037c70581f11c1204646ff8091205237f40088db3203a1f2439b849b01f6345a08cc1f11c12381c70582591c22037c16d8dfd0536046216dc1cb002236cc80e87c71f3a0a247de41f19c0e382c28280111b66126c07d82590396037c04990291bfa0b6c1c481f106c237fa0f8c1cb002236cc06f8319205e0d9c1b4806b05e209f46fa8dfb073607c21c4c25901be024c8148dfd1c0e03ec0e580111b660c7c0758023071237fc34182d70826103470143898a0a00446d9849b01f60d86189838886770c6473442db8d9238420c4c011031109660e58e0704b200446d982db06760a3c1268dfa867700446d98ac905f61a6a16dc1cb1c0e096470880111b6633440328e0b2156146c704901d0f921cdc145803b214637ea12cce1104fa0a8412c8dfa8517126c6984259802236cc01d80651182382a0e5ce11002236cc12c82db04fa0a846fd803b0516381c0e580650d920d84705849b1a621cb43df901b063e190466891050d690a2e70886410516382c36986648517147c0088db31c220b6c1508dfb007609646fe827d0c82037c79b8e05094234c43968fb1277a380c18e828a8673147c14541cb84b237f416d80651c160d6c21680111b6638441508dfb007609f424d83c71a62383c39687331f621dd49de840b0396380a16dce110d9219043348e10851701bc075802b092109663208e1101be0a6c18d920b01ba4b1c03687e083e3) (ReplayFast.packedGroup 6 0x4e2a218c6fb1ef110ae7bc87030dba480a20fd1af07c910568b38996881f400c1bc84211d6510360c18b62881746e422244098a2a00121f1c3fb10b108ce31382331fcd0f1e2db85a287573af431c43a5880221621d1c453248901d603a8efe874350c42a5861a873f017473d8252873b04e40d741939506064a1cbc39716520efc5b9439787660edc60343958a2a1b2a1c4d1970da90d861b883f107210cf6153833b864e09ea19cc4b510ee19c2189d4530e290bc6209945311490b6e201941a858717dc93f42c18bee47ba15fc5f7057b15844c342938a0a14d2147c5a908d244c2145c2b71d1909d660a8c2308ce313a136c6c50e21099e382915084cb4eaca27913e84c3378426d8dde84bf218c739425d84ba2a4c548825d08ca2a2a12ed2a7152102d608280b484b30a6413b425581f2279421b8fa0849741a438a423b80c20a1c1878fb88457033c06c82228453216436e863883f309ac20a92f483e3087c89741dd8ce63a141ea41d78d223e0a0eac3f51ad9072e091819c8377041402980b08317119c3148e711fcd062634383070a3613b20bfcd0d17a905566ea82890502373a094c5ab1ef104665ac863a82071a34166830681ff14b435c40fb88223a9c09283aa81eb1a441aa86d481bf1a7484d40cb88e21612064c6db0dae3dca063c563091a1682027c059009e05ea062c6930611030620c90b8817f2c24580852d15e502f60f58f8a80f31bd41d540758c9612846f440658c4e4ffa01ac37107fe09141f182b7223606ac1c840138b6a40b2008c34d0889003e34682cd0d0d00363458693036900263839336800f1a4c984400586564662001c1ad1e1100060068df500221ef400080bd002236cc0888e01061e37f4002828d000637ea002c001017a044470083111c060c346ff830f1bfa031c00380bd231600446d981111c020014703849b01da01ea002c0010622380c1868dff061e37f406380bd01da033c0088db3000a3c4c1d18035000f4a843964001801a37d405e80ed002236cc00080c90012001c8c54009801a37d4008900a800f496c0038e07002236cc2838e0f0cbe04a2003c00d1bea02f400885052316402a001c22d04fa00446d9829101823802000c0111b6600046fe800304fa0a441478e011bf608b4060400380f2001c0008dfd001200346fa80bd01da00446d980611f72000c01d87511bf60e4c032400999a202240438dff1bee08d41f0916f220a2682000c189000e00346fa80bd01da00446d9806119a60024700800f085a000439687330e6a02fc3ba879b1bf20cdc0e6841f0fa2100404391f48003062405e80ed002236cc03980750002004a05fcfb10e9a00346fa80bd002236cc0028215219242240c5400f8312001c0068df5001e07c40094079801a37d40ed8e0f0e26001a03ac0bd001a37d40e68df92316076c70780ed002236cc03d8d19094a10c47034013801238040068df5002249ac6d9400f801a37d405e80ed002236cc0448087017e37fc6fb91710efd00260068df5017a03b40088db3022237e40e688ca800f00346fa80bd01da035c0088db300c2380c0ec80131c02045470580071bfa0e7c8608e11001e37ea003c00d1bea00446d980bd002638040888df9000e380c07682931bf600ec03a885f00e600243c54075802236cc1498dfb007602f40068df5022a382c0ec80ed00c209f47f69411046e37fc89b873109a5004e00380111b66004c146828700ea37ec1168dfc802702f407680111b6600346fa8e0303b2004c9288dfc8027001c0088db3002600ec6fd8065845a02f406a80ca802700346fa8e0303b200446d98061017a03b47dc80071c0600346fa8089000200246ff80131bf608bc03a878b00c901d605e80d5002236cc13e828704ea37f2032c0bd01da00440398db28027380c0088db3001200346fa81d9017a03b41cc8078800f380c0098dfd000e01947028005011237fc11a808b1c1202f406893f31bf600241c9800d1bea076407680111b6601d470080799f3e3e94a0f4075801a02f4008811102ed0196003800900020e4c0068df503b202f407680111b66019470081151c1612848d6807480cb001c0438df700120e4c0068df503b202f40088db3000a037c032918b1bf210cc7cf8ff50eaa06943db80c480cb0e4c0068df5249a00446d9872d0522054a003c393001a37d40ec80bd01da00446d980610fa23f5c3b78fc5000e00346fa81d9017a03b40088db300c2001406f8e0b231604546fc8e011f6a10cc8768df72292107a003c00d1bea07640088db30726001c38e8e00800f02f407680111b6601840068df503b23f5c7e28393000a037c0888df91f6a001c6fb8379227a3eaa007c0650fa23f5c3a8872d1fc2000c00793b100ea099c702849b0c823cdc7034065817a0454705800d1bea03b40088db3011200246ff8f9f04963d4470287332761004e0068257075d00360ae800d00f237f2006c0bd001a0444008806500261efc05e800d022237e408a8e0b01da00446d9849b0a0a4f7c2438e090c823844a1e8dff06261d140e8839c80f3004c3df80bd001a045470580d5002236cc6688261052619046fd803b00f248b42cc8e072686462203cc0bd002236cc00682610c820454705811104fa2304032c17f0b26381a009c0bd001a045470580ed002236cc668872d0026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92a03ac191074d01b638a8403241e0f52035c7071e5501a6088831906d100961308db6804720dc8b140218b5e46d200bc80510021ef400b923d11dd005e40088f700ea00943de806d00d601a4010801701c6051c0bb81f508760ebc0fe86db0dfa055401141fd91ee16ac202855081c723dc03a85ab0f7a01ac034821102ee04c401186db0e0621143f481fc804701d42d580d1004a008c3de85750fde213438186fd04020d3407183fd1ee508063de923d112d038e3de923d1169034636b86df0e5101d6012832d00461ef4035806911620d6c1a689d511b6093c2d383fd1002262c03a821102ee04c42db896b11ee14bc35f914f106a1b7c9574075911a093c01287bd00da01ac0348021002e262c0a3813902ee01d421d88f7075e241c01287bd004622c41ad89d512d6034429780e283fb24b43de923d0d3623ca012c023004a07f498388b1049e0a041db8897247e0802140c7bd00ea3f3c938424f8f7a01ac0348801135507f6012824f0b4e148c01187bd05020a140fa821f01a223dc4008613101620343f4884703fa22c443588a123c61c0a0fec80b0fd2198c0fe888d12d6262c4df813924e50a1603580690042005c0bb8801028d0a063de8211088a1ef2127c7bd00d601a49e68281004a1f4c127428180d6196a127d23f1f0507f6406884710161fa47be870312be26c44c286db141101be22f8f4c804b200401287bd0042005c7db8146804b01bc0128285076e23a2012c7bd00d201ac0bb82112486009403787bd247a0edc0aac97110e101d63de806b00d2087c0bb406f8f7a01bc7db888c80df262c037806912d6490c03a87bd02aa05c422241558272009603780691b7a399c73284971b81008e01187bd078225ac13e8025002e26fc140824f03fa494c1aa8f830e22262c23c88cf1329008e13e806d00d2005c011866d04a20552402c5b70fa520062da92408fc7212c39380fe84ff09fc65d47e187ea1032144d15b0369080610087108503005c0118250840301b40358dc283fb0a041448dc88177080405d81fc849f1ef40368069002e008c6ed824f02a91f4e3de806b00d2087c0be47d18a0a12023e3c70710b11f0e05680c48ec721a40c1887d0ec51ef6471828580d601b486b83af00de1c4c88c428180d2372414082851b95038e036806b1cbe0e6c72a40d181c6034482c47b7876e27f23dac815103e3f743c887a500690bc620992ff05e11ece2fd929a8f63025c294846709cd1e661ac87988f171e2c6f893d11e011e6610d84448f2b0cac21f479387e60fd44f74569864615a23c5c86d1d5637aa3c3c23f2369172e1ff85ca8f0b10a4a2747818d3206d20d3c1a719a919761df8a168473060c4aa4237876e2cea0d3ccab035a069c70d40e98f220ba2040c74726d50146028947508a2020432f849101d209ec11b823925fa39ea040c0510cba0204134947508a209bc7a7837d26f62584848465d88a20144a3a8069019e035c9b2849104e619743c047839df63c0c2498f048b974f2c09c85ca868b26ec1824295852a0d1219ac5a124aa1bd43c0432f865e0cd45844781a6764e6a3bfc5370b0500261fa800884bf218c12f8e1709be39e23bcd14517c51dbe5598a5506662a120f2c62303ca186a3b2c62b1aa91d8638a861d0812186a3afc7071cc11d7628d800e8eb70fdc1ff8a188eb3119c99e47519e160a9a3a6c2cd202d1d2e04888a88e93126c9604005887e111410d80048c6b18cc31a85368e8f16b42d58ae48e8b07440ed8e6c8e830fc44f543a7827a06fa19dc3a706751ce62b0859e8e6f465c38a4733887e4edc222472191aa2a6238ec46b233e481a38dc3fb1c3d1c5e27d928909ed1bc68478a248dd3189c7f346d38bd21c52270c5db22f21382368c07f054d1b2e8ef91e6873b1ea43d687eb0ed61ff48f3839d0c0e4c7a004c55503061c240048f730c0e075235cc09d0f2a1c8234ec559002616d4287853708a215fa34dc5ab23cd078e0f1944e8d0b042c84941a18342067c0f489c68bdf0064a1442f38bde0bca340c08d060119fe7c6940a8cd300bc00f81468cb7005c0108069279d192e32589c68cb3017480f464f848e0924019464d81de3a82325d0cf0812475a322c3b72645190e392880b08ca14a42d491170c2606b4712463195560ef45ff4625877e29ea306c3bf17c1182e2b085f72566437c2cf45e1a82e16122efd40d22b1172e8ef83908b83165c8a945bb9ede4f2a2ccc9cf17f9165e2c890df22c116565e6858d877e31022c5c181136515a637786f51265068609581a08a7b0fc43924537827e05140194535a5fe3da2204c11308110e761ff839c8897418422540fb86fa03ea299c4c510b9149e37d853c872b04541ca425986360962292c5b728f914661aa940e8a1f16d4a2541bd8d224e0a0ddc1bd0375079e2ac94428347079c0d1450188464ee227ec561271913b61fd876489b70ffc96844d587fe32a221cc37b0c61074e21c892a823b074c08e406380c607643a444d380b2094a03ac0750c96127424c84951bc101d603a84d30946127c6f344d39dde12946ee407580ea3bc225ec32704f112ce23585ab28ad122642c8f7910261b647f344878b5e4b64405880d102e211c7688fe688b718342e08523095a13da227c5f7256a44041ec444b9e3606d2224c6f5114a172c7ab444786b2) (ReplayFast.packedGroup 6 0xbc20dfc12d08e6083c14080ed040e06fc1f8855508d6436400b846b02aa259462591b70b4e455475b42078aaa11ac0aa83ef107a46dc40d85a708d647cc6258eb70bda0ee41e18b3926a62a320dfc46b070903b600b81551852257461e895912b6310461f8555096a06fc5e683f10fee20f44298f2d030606144138fdd0bb628b403691b10e2a081c15b82b90d622cd420e854718662b9c268943307760d0c29685dd01da3e6477441bf987e30a425a855502aa0fbc3fb883d10b22104796818103061f6c3f588110bb628b41038c330b561a6c71d910d026207d404a81be840f005c4ae86b10e2a0cac90a8207283a486c2a542f1802e1ac438a832b1d264852107c66505020bc400b846b07420f244a98c31185630b437d84b3079e083a1e4c46b074215541e48c43188e416c8a690d90b56176c2d383f5186a198451743c98aaa11ac6df83c91d3a0f340d18e7687430554218855107422f22218cc43179e0fbc86c43a182aa15441c2cbd1067312d470e42f1985230f46208c3f1876155425a8dc50c561d9419c8d230b4e34942ed81830a4630cc94a8a2c85032e4c5c78b8b04eb12d42358e1c825b1aa413a8181025a302c60b8b871812304437d815507e24cdc7bc8129074104b613a82f1025a30941f880170302023c0aa88531fba0efc5e3837107ae100c189412d84ea0bc433284730502068c2358e77030210c41c284f3025a4e1c38a4431802e11ac6c98181011e05542188c2b188e15541e692070db212cc61a84af236e16fe2d39154895f0fcc388868d15d110c600b846b0302023c6df881b10960f346188f7d0b560f3e2d39155184d0f3640e87ef102a1fd42aa91032502170c2bc84af03b64f9c3ab87b90bc6230c30185471df10e160aa83cd18562f3c2aa83ef236e0e1499b43cd82aa36fc2a88815103a2f243fa87ef0aaa170c1c2928085030a0417843858b4e176c2cf4281987631040aa864b0dda0a045e683f108621feca3f42f182aa2e3c5c48b8b172e2e4423585550df6189c2df8385041509d635482750aa605541788c17170e303c1e68c1085e3199413a82f1079e30746128c1f07e21bec2a98155079513860c1809703650f3e13a866505e21bb42a984730c9611ac2708e9d0cb605541e78c47236e16ac3fd8c348cb7055432d8e61179d196e0aa8551236e30ac62385ab030630d47168a2e8c9744143de44e18cca0fcc4bf87110d1a1ef4574846b079f0f2474e42f188e62e3c5c48b8b08d61f4c17886ad261d0f3637d83f107970dc447c43c982aa189c6df8e61102a05541e583c90e463bb437d86ff08322cf2140c6fb02aa0fbc21881290b4e0ee46199297166909d614084ad04ea302c60b8b8718120f3437d86a918210f361f8855502aa04a40358f79074330342ed85a70d5a0e8213ac6a905023cec23981550cca09d45c58c29183230ac57c8e9d1cc20f343418ede84eb055434182751712308c60e8c1f07e220f440d9163047e0f3c1228ae0879f05543468e2f107109d6341866508e605542aa83cf172a31346228c3f04ea1bec3138e9d1dbe0f4c10543cf8aaa1a0c33284ad08e60554325846b1d3a3b7c32d83cd1c2a0f3c61a8841110e01ac3ee85a709c1196e2358b910fa636fc40e93570b39192e2aa866508e605545c78c4118761ef437d868d0e2235ac6938d931b360f340c28129086201ac8e285070f89165e1f983ef15a90f4600b93ad06b21cca140c01705021aa40aa8e9f07a2302c60b894b170e302456f8c0f182215541f986270df63c9c7bc812906da0dcc2d38c0d0c962cb21e8ce9f0d5211cc0aa859702aa19943de865b08d63b7c1788e9d0fa60f443898eec8fa72e5c5c886fb096617b45c647bd802e05545c7895d183a2b9c6208c3b07e61bec21881290b4e30cc33dc5ed0ec115461f78e60879f0554730428185021aa40aa83cf0aa2305c5c38c0915be304437d83f3025242e4606455185020f3c2a84597971630a460c8c2b15c62be41f98e608aa31aa423981550cca15442cb865b9712307c57083f30c1320f440d93408b2f11ac33d85968b7f1d7c5c8455182aa2e3c60e8ae7188230ec1f986fb025242e461943cf8d1a1aa43328155079e302c60b8b871812303c60885550df6189c3888d27202a361a1e7c6a90cca11cc0aa83cf171630a460c8c2b15f23bb474e83c91cc10f3e34686a90cca11cc2a8868d0d5205543048b89184a307c37d87111a4e36846c385bf079e0f2447c46098d1a11ac2cbcd930e2115463328155171e30fc3888d271b42364c6c384d90792471228bc3f508610c8e2358e6085030c8c140870f0d1a509a178cefd1dea16f474e428188e61c4438986a90cca36846938daf1b2616f46148af9183102de05b88e100a616120aac705050205545e8870505e111666128aff18810a0614085510b4e15842fb92b50ba2116428b86a90921154614085f70d32154414081550d5219942cb8db1057e454c8f7854702d6369c69c860917dd165e3328dac8aa30a041d3c5b705090c6637b801720c50bc61df8c4a850b005c2f48e810ec10a063838c310e0e0554130c3bf1791055600b82f102a9093e00b82f082ab1c245cb87090e0a2e4c3838b8b02aa17dc30585970d52454a100c3b716150556384815516ea07f61db8b0b032310648e341558e120efc5cb40e3831e)) (q (ReplayFast.packedGroup 6 0x211c1dd40ed83fa02040e281e506ea011c04081c503ca07f42aa879304c203b400b887b0f6e0f049fa835b13c509864ae826081db1a64076437598822baca33824506e9098600b83b707822cd4545820b86b64fd20fec08103fa30c41db8191166107f60238081038a07941f8855502aa3dcc098932d042207040e3804b26d107960aa8b8b172e2b2c0fe8a110802155471c41c5808e02bc04040ed82aa03b46ae87e081db055442c88471efa1a7c59b8c430c52082a057c01723f626dc897841d289902069548261002a011c13a81c50b2e02bc0aa80ed01020dc40f282450e1a1e941c885711e9907966928c3281db165c0aa80ed17aa216442381e481db1554347859702aa0efc5758c3906e2221c429884108be1fd4408845b0bb61c5434c840301d907160578275008e00542ca897f078609840e28699074230e4a33800914610f0e78d812f0f8623fc1178699137507162aa81550786221c4298f7308be1fd409881c528cd0f0e2aa8155077e221c4298f7308be1fd40988139142e071605690dd038a12b496a43bb9efa1a7c61543a18d4a169c2aa81550b563adc515862910b2103410585db16661a7c98b41e58d3e3df45e740af84ea011c00a81e50d3202bc1e18260815f14fc34783bb0b4e186c31184bf020a1c5c1d080ae878714fc78a859702aa155429f868f236e117c27b84ad00d6176c4c143a1803e3d2a0f2c015008e14fc13a83a103ca0eee1dd826083cb005c8f6853f0b4e07949da8622877715541dd81830272479c3f387f10fea1db42e188690bb645021ddc65d14610e8629f868f015a001c28d869921f50e161df8bcc86eb1b2c1b0418586ea2f42096c40327a503a60748dc6808f04b40238c252632005c20c8951062503b611e8c4a808f04b400a804701da0614618838515d60e8400b896d06250e861f882bb167a09140aa840307421c343d287af04220d849e9813112e50e86518946703060d843ce941a870b0fc461881550e1a1ebc1c2933727ae4f4a1c2c181030628c405691ca8577005c4b69454830b005c0968047030a0aec4b483b728aa2cea15dc0170576254c1db945516610bc63cf83608577055441e872705760b6e20c889a85770edc2aa81550ff62ccc16d4185825a011c1f880ed82aa2e2c5cb855501da061437e8b0b083242e45d082da830b005c486815502523de42df8b8c81db0ffc0fe8a10808f04b46148b8f188230fc1f8855512b625640aa883d10821c9c3f782f1187a03b436c86fd166a46c42f685db18664cdc03591c50d7621e42d5869b0a6212e425b830d0576221c023818485e31aa407686fb187504b6954812d04c30984618412d802a04b413a859512fe0bc46268bd5189624f411f838486ef1a4c056830685e300544bf812d0b2a05541df8bd317a220f42728ad50d261c9ca3086ba84eb2e5c1df8b74825b04b413a82f118622f241bb86a918550dde0aa83770df60fbc2a8856d1ef10dde0aa86fb07de0f2a178c015025a0ddc17883bf06e90dde0aa827512fe20f440d9163047e0ddc6268bd5070b0554420876b107a1c9c99c86bb15d60cb43e180c5146202540c184d486ef189c2aa81550df60dc479343758d522f3a178c6a9188d09d65cb82750d522e4216dd2771ee509d600b890d02aa1bec4bf8f790b4e19ec5d0412d979a04b43548c3a825b04b461f4207815a0712096cc410df62e3c1f780ed82aa04a47bc91c51866169c29190ce81d303a440f401581da04b46058b87181200545e2869f04ea15546078c171822189c37d8699040e304a13ac94b06e606fc596420782aa2094391882b102a4d346e382b3056e08fc28c8ade802b302c5c3869f182e0fbc2aa8c0f1292251c0aa8c110c4e1bec34c8c13127a4364420885311f2081c02484630ffa20241bb8375002a171c32387c927bd04b607682db05e21a7c096420b86e61bf4412412d802e0e140968953183230c461586fb0966309c35282650bda151411085b70c4104b61c286990416309460f86fb002e308431484b5129a25444a7842d0d4a0ce475c84d108c211b4415882f102620643ee91630c8e1924113812d0aae005413287c901a60d7c24087d10a1a138c2e28183144e3f2c775935a825b05540968d548417082c13a8c4a84171554235833908d6055462186270df6082c2598373186e030459c43859852307434c8c3d070a1a7c61d43858aaa310431586fb096a05546aa86710bb620ac8d8882506e62cd2178c2db01da0bc46148c1915f22f241f7869921b230b2178c2db01da0bc41d092a90d3e11ac1c283ef08d60ce40aa8e6118850e8634c80ec85e30b6c0768155183a31045e6855507de1a6461e84b50fee1a7c61d86fb0c5640445d142db81da2e3c5c48b8b0d3209d45c942b9848624f2140c1311ee5083e00b8313083a4eb41a1938a825b20942ed837323622cba076c017025a05540768c0b182e252c5c38c131812303c2aa83f110a63f741df8bc5041e081c37e94551659083e0aa93370bb646c438a82db1659081e31481551e4e0f4c72c41bf802e5152076c12d01da30645c48c21183a12d40c3c3f120e506160c281870e8503b60968473041e0a0407681bf185e09d462441bf802e04b4239820f050203b423581bf12a630c461690d923e60fbc1fa8817179228a441a945516621bf42598c270bda) (q (ReplayFast.packedGroup 6 0x1c9c1e082db02aa214c7ee8a5b11d61e6418988eb0806104c2988b0b27a606040c187b316611dfe43d83b7037e27f23b2c0510e2e0fc41ff887b1422104c189476188b60c02325c81510424d321e7cc3f18821c5c516805107fe05541db83c1166a2a2c20c91b10a420f3c293c32d10710f3e4ae93f9087a086c0fc80ea85df1e64323405185de2f54325805085df165438b80510ec200540bf83bf07ee05541de8a8f0752311c730845f22ba103a028c051179a2dd438b8a17079e1d8400a815517aa4ecc42988231fba0edc58c83c114f20bbc1618bc885df060c9e984030a1e4bd423f825704de149c5e741458ab20fe2028c717079e1d8400a81550b2a0efc5cb8a31241230e40fb88531fba05fc0a28c31030607549e981310806143c2c3943f00a24bd20a2cb970df205542ad914322ba04fc0a2845f05de154425f8439188d1d862da80148eaf032c019474b86820d3c07543cf9e420f3c5ba474381aa3d0a0bfc64502fd0d1612383448e6f17fc0754025804a37b426c84df1b7113ce0a184f28e6710644f085308b0b0c7c221455f8be61c52279c6f90e2216142ad855f042213cc0e045858b0a13d47f444f3a70e13cc38a4723a70e513c7c543d18d620f4238bcf6d00291b2ea0a84768d570c7c1b3410786060c1c08383688d3b09a4019469b848a2baa0f4c1e926090eee2f9865d274e13f200ac015049e0eea33dc4130cf6082489188a503d61a64978467b88264bfc32e8443043613f2338c36b25f119761af84fc81f7193c75391b101f617cc0ce42658d4a099232dc41325fe110c975820509f9193e2f488a487770eec00a8bd50c970edc0c78b18877700541df83ba802f005c3a54335802e0cd2323c017275918d600b87608c43005c3bf4005802e00122f1c0170c69177600b869c8b9f005c39b45c3802e193a29bc0170a6d102600b8408882b005c20a4313802e0c4a1c4c0170711170600b922a85c3005c17043f9802e0fe22dfc017280d037e00b80de84cb005c1324597802e3f22005c01700150be600b82f88b1b005c355457d802e4dd22b8c017207115b600b94708aaf005c9fa454b802e50ca2a2c01726190d0e00b83428a63005c9d5450d802e455227ec017227d139600b919689a3005c77044c5802e13f225fc0171c6112e600b899a896f005c9b244b3802e499a1c0c017070112be00b93028903005c772446d802e203a231c0171fdd118600b85ce88b7005c87f4431802e43f2205c0171e8d0f4e00b909c879b005c820434b802e0d2a1e5c0171e9103ae00b80ea8067005c01943c9802e3c3a1ddc18f02fd0ee621090b884970ffc50b418f86f210844e340ed83ee0fec17240e39e36418471a4015802a038c1e48017031e038c076868f002a3cbc9cf86a527e2099434f84c522ae150c10a80a31efe4ad42be81c6831f005407183c9002a038c2b085f727e2063c34f9157049503b607180ed002a0ee41dd8c1c879317dc1e543bb8d3230841f890db27e10ee600b80e3002a0ee42fb91cf0d4a50cc1af80048773038c076801507920f342ca83bb079e1a7c0aa8859108e102c1e983b91795102e22c90d918950ee61dc83d39efa30440fe8c34879f0fbc1fa8a16879b0f2400a85e901c60f2e34f85c10c150f2600a83bb0ac217dc9f8818f2202092e88c824a87771a6407143a18422102a13ac211088a0cb40f2c6bb0e4e4b5a0c2d0d10ba904a641b80fe81c703b400a8129030a038c2fb83f104ea3c6c0f28aea84eb1bb44c385d121b6312a0f2c561057e174462584ad056e24fa071c12901da00541d080e30bee07941db827483cb46c41f881e52631038e00a85f701c50ee61dc827481c7005409483bb0b4e158430582c301c50eee954897f03c90e8600b8015030a17a474083a1243e0eec29c94328777087c9d243a1a1a600541d085a705090e864bf812903cb05548da8f790db60e347b9418581da07946118c09030a306c296815506eb0fc48e2418583ca30940c280ed002a05542f482852362169c59786fd07e23de20f2c18508e604a400a81e50a8e0dd460b8c4d08b230e429683a1002e25b42fb8065188e1ac43cc9432874319b477c437583ca061409480ed002a05541ba85a70b564ad49aa851f074243647308eb70d5230d21d0c5ab12ae0fcc1fa8747041e28aa1bac3f101020dd20f2c015030a0a142d385e9236204a40f28375182e11640aa91b710b21b8c409920686eb055442c8f7910261b6437e9207165907961f880ec808f11ac0f28046830b061495442758b4e0b0c5994185825225fc13a8155077e2f1423590d91cc2061213ac0ed02aa11645ea855110b2311c40986a923e6312a130c0170d6250ca094c0ed183a16345e68c4112ba06fc59a86fd04c230cc0aa83f1025109862c68bcd187e310400a82610bd225740df8b350dfa03b40aa87031ef2212c1fa8727145a086445185230815098600b895d0b7d082e41a80fe83fb11ac25981e58db21b6c74b863881db2e5c00a8275076e2c2c040c5f72361011e3ef91d8802b011c0408015184a005c4a883b707822cbc1058a88802b005c0408015008e1a3c07686a503ca16ac4b681fc83cb005c0f286a50d1e255c0fec2650a860d7c10d86d50d3e246433541e58b4e14fc7f841c5814638fa076c1c50102011c0aa81e503fa1e4c0768c3110b2) (ReplayFast.packedGroup 6 0x601c803700010cf619e843e90a321449304949856e21e24a3c469233e47fa49fc2b715ed24b62948c6292573aa4222454d8226153248ac31f0d69244629584651a5524360b791d2920720f440d846911e718e437191b68ef716dc0ae82ec8afb156c47984530bad0b863bd82e10af921ae1468060819303247bc460f8e12453a0bfc915139a240c3dd817f0c1e16dc1db8dd910d5240e4e683b70c1e3db443590d908be0daa0bfd19302fd183e48187bb0c1e2734461817e9207273448190d9120f117c2c5490392061be478d873290d70fdc1ff89fa885f21ac7bc42e9885e0ba20dcc1b91699240e481870507ee20f440d940d139a444c0bf4903876e2c6c591890713f60ffc48190d8920f2c840fe8f6d1639240e2338b1891ff16dc31a4229908a211c40b822891f318e447bc6e30af10c1e048808d060d162e2da90c480eb0ffc50e4055815a1a3c1e190990d4a1a9c436812f0b16134439c88ff00aa01d411780068c1f2fbc2d587ba8b1738a4230946301d50d9e307858b1531072e0a18ebb039614da164c0cf01b60d9a026c04d0c45072e1bf82c907d63f040e548f38ab64de494d40698f8601a41bb44bf860e3f1c1844007a49212fc00348ef957a479c55f48eb8c6e1bda474d2b511c7455c9f848e18c6a03740f748a98a5e315239bc6010e6d1cce45489ec8adb16e411b456988261cca0fec5ab03f90f8606b856c87bb0f742b442d587c20b52206c709081921e6382887883ab1c240ea406180c23ee211dc0f904750c5e19483168a03039428048db88ca391a148d1d125550956148825491b31c1472c48d7a712235a0a5c68d0295235608990f48a1b16dc28648cf90c64fba3a3c74726d515b606e856c8a8b4bfc2a248cb86ee3d9486e4747a6da1d1c2d78af49187511436d912c91831a4c0529464917311a459f48b58bfe0bba458c3fd07ee292a456c413286d22a60da82dc91430fdc5c1489b87ee0fc45bf48978e0a2402449c313088a1ac41ac8732911b1c243828b1290fb0edc48041efa22a42e20f6c1ef03da1c5243dc6fd0df62d9a1abc01d048e4f12157c357055d17f62fe83d890ef513c27e48718e121c1453a486b8db61bf437d8b4f10d62d12436c425289d21ae5ee8b6690cb15548f44863876e0efc592486187e20ff455a485f8bb6438242ec6e30c79216e382870c8cb70d5432d47898f120c0a424c1050609210e0f99142907f1a4c7c141458df2051241dc5b5079120de2018312906316dc11b482587fe0ff44f748198dbe15ca407d1110f321ac4298480987e20ff45684805843612ca400c43f088208241a547e78be203aa3f0c34f00fe0ac23dbd1af0f6d01661a193a680ab015402c81c68fbf13440e347d38e121c145c047d18f0a1a8635286a70d4203aa3e2c5f722a50f1e0ae83c682bf15940af42f185e221623dccf89088218741e986228f6f09dc18d83028f53469c7b5854c882f105c0ac479d83ee4d7a3c4ce41060903d607a8409136d1ce62a1853b01d51bfe06b80e70445157e214855e883f0ffc71c43b186f2107c1d8469b88c21b52059c01b0165105638484148abb0f04550404d82f205f40268f3288e316e47f843af840a11020f9c55b253105860b081f282b305641d7446f8e1e1b521e4c3c90b0215fc2378536879315741e4853708e2161a100c30304020c1223bc1e708ed19dea20858088ef11dc86246358bda18d2327c35908790df61be93988bc3108491a458d8a42163226ec6b30d6203aa20ac7051771077620181dc84970fdc12543f9876e2cca1f9c56307f10f6e2968e2686d716cc86242ed8bce1ce2144c53f0c4509b61a68f88846f08648f584150cc1080602a8250802b08dc00a86f900a2080417684130f6e09b4144869925e20dac59e92bf07470ed4547436b88260dac8d842ed84020e8c51887b715d62e5c6208237002a4b4c60b869b0f3a0dc404b83f30c520adc17684dd0f120f6c4108181030619dc61884ad23790e8e10087b715d62e5c6208051046e005437c8f8325a6456c60b8c4b0d360e8c3e88b3c87470adc26e869f188e0fcc0aa837307b6060437f85e11862156c3d985d707464b6a2f0c2b70c520fcc8f084b510564d3c72e44dd8c521ea43d588130f1a209c31e899109ba19da1b5c2d522d5080602882010cf608da136d2d308264bfc37c864f22b64bc4136865d1fd63c440ce81cb0bc109b6209836b04da110a100c0510fa21f143dc8237002a1edc10083b702aa2cc455c86990ab60dc49428b388f8b1f1402887d1846e106400a86f904da10fa3e2c7c50f6e0fc43dc8237002a0edc37c81551572456c969885316722cb441091e08f931a7c33547c580a224340df82008f7b17a44d343bb88320eec8d847b9971e1edc573837107e208dc00a86f902aa1c448ad868f187a303c15b895503021a7c61d86fb174618ac25684b51e4e4cc461447b7846e075c00a479d8d32312a3bfc1d705131be4144476588be04c42c34717856e4d321e7c18316150b6e21e82bb86b20d1c07542378576313411b8051057625a40df42bb802a01441e781550eca20f440d88531fba1c5c16d8a3105762cf44b6877f22c60ed46238a8f0f271e6435886468eff25b434d8243151e44443cc8403082614c45cb941b0302060c3d98c3085b70edc00a80510eca1c5c3bf8155107a)))) (q (q (ReplayFast.packedGroup 6 0xc042d380fb048a1c048d982570e123f6c7a686e30c4e117c2358a3b18d645742068c7884af20d44118bb517621aec3138649065a095c52d488181f6093c3fbc881048a0edc5af87f7161d209631382450e123f6a3fbc70912091d8618080fb06b6516c00a85af0b5a1d842ab88cd110a25bc4898e21132647944c0476186b6516c09987518d4a0bba231c5af00290c06180834d08c61acc33fc7990b734444222841d0d621d82231c301046a0c04a2f834d0a321d440de4301860246d41228229076e2aec208c15d067710649fd4301a36a09141148aef118a27c47be86fb108a3de49d98705159a2bc497c879904121aba11ac665069a118c15882a9087e439c1808f0b082226820ddc5a7037a439c28c835b225e26dc07a82a70376198c11a833b02f5122612291b488571224233842a88c70d343469146819304e4064436b8c4e0c8c09c898a84532a2c11480150e061b5c24440fb818203ea142c5b90cfe0daa07dd20901f60a141e083ff076e2772142c0fb07820edc52e887514bd03ee904826d01f627d43fb8a4b050a011c37e83ff13fd0a16525882523b103ee1db80fb169a21d45a140fb876e03ec136846314c61aa44808015050a225c86c84891171220e89c88831e99298e5a98b4714162b142358139048a28a637392468ec312043b0487594f20052231c94f043e28a42318441082621d2518c245012e38ca514c94f07820edc52f8a5d14ca298c4ee846b0c4e0ffc09c8e6113171b7c4c5494f84da194219ec34d0d1a253c1ab90e70679224e20e84408c671c0c7bc88450e0e1c244b38ed7173d07c61ac8347194a03aa07dc1f10d4a03ec10f8d3f0c660d7c3efc569088118ce352800482bf00bc0af4505850e14122d9c6330b651c86452889287f70fec3904059819e01623a4d2fb0fbd10361fa840c8aa31c242a845058a0a1d223bcc6250ef10e7609c839c862f035c18b49df8386071c091938690e3161c54d475d95462ab407f8a948d9f322c64a80ff18b519763848871151a28a2266c6cf0e29052e1ff83f113bd03ee20992ff01f6516c32e80e71511014e166814b1462014c00d801f224a1334379905513891336007875d0999284e1ff83f114252a3637c91049517119c00a48258fee3b5c4124a8991ea1104106834a950707d43a04a7b9f7629e62d6846504e129d688c873714e3109c13592f4814f006426893a280bf029c02f4107820e1eda2b9c57321411f4e1df87d2913b0efc1e0889c8c4315642da862094df10841d8427184e2211438186d7263509c63f4827093c7286c2d6824a83df07bc2f689e294db05742db817a8c5718ac4a440b381663f0a530c2191d951d060ae81768b4b0ff41ff874087e70fcc01986f5091a169252dd3f7054d294638387091619289e3588a2693f30ffc1f889f893d30ffc1fe89e8949720942d687f694730f0498849f387820edc53085af14b51fde1ff83fd13e5194663d83cf82661432142c5a7050a0f3c1db8b3f0b5a2cb21e7c65102aa0edc429890116622cbc4fe87f5096a15543fb932b079d19462d6852b18ca47121e8c13307a11936328864c9463052c02b810292b307ac0754819a306042c0bc427190321c92083d1af04e2041a42bc1c910ad1dbe516895883130b2c0c4432f865e1dba508c6c9142128be2da858692b70054428c851218e256c00a4a118d8e045c27e432f865e301c1978a10945b317464184b5193128ae5278a5301fe2942325c64b1b8d1abe35786ad01d528a65378a7314e207f45364a278e6e152a50ecb6916ba03fc5a14a17802a16a448145c9857e15842fb871506561ad428f851b0b9128461988adc8a2f28e46458517175d2016189841d0d4a2014323467d991a28fc0fb8bfe871319f41c449ef8e0e1c2456748e1897213ea31ac5b711c247f431a49eb88d200520b0c0eb0e6e10a40b0406b8aaa01aa454c52b1151256664c8c97130a2e8a22cc95908b1278e28f83c6930b261464c491d8e0e1c245bd48eb93a6224449088df12f224744cf45658aca23aa4eac52b1959273e194827a93931c243828bc0937f2c1c86c8b02937715544c549b383d61c52029c14b00a6040a4d3c019134d26c62af84fc935717b42db9316934f00ac23c93a08da31b44075499b920600524cac0e505a23f024c5c46b1d7e481a1f7cba707de2fa2068cf4101a110ae36b842a930b2ef415b8b028b2f45dc2cb493f98ea24fc5d3456f907a445c8db881b0add260e9f68c692905087603f821d02f91e0e3c189831df212647794983893e1254780495392a60ac24bdc7ed0fde206c42687030db218e24acc95912d631c23a8d0e70ea125c603f82ae859f0b3c85a496b88ca11a462e495988ce11a462842a39e0e2562068c2a326cd032606880c892d31c1c3848bac92cf1c1c3848ba88b67131c85a44778b660dac228847692cb0adc50a49638562195c153495d92ba16924afcf0718c614a4649495d82ce1672428c85127390fce4b383f30065256e4ad895d0946127c6f8495d9bca129477c495b9df63c142508df292b3313460b852d187110262228409087d255e29890e492a7195415349518cd603d607a912e929f1a3477148b991722d0a167c325059d253602d847881eb47ec07a433f81e23ea2039c33f200e01ca3cbc0f9061e0cdc3cb87311fc22c9a4a5c78b0029) (ReplayFast.packedGroup 6 0x15a44cb4189a3d61a2c0c485f30d5e035405185411efe4e44470805b098e11e2123d1eb0432228c90f82610a72255a0c4d1eb1146487c29c854a826f00c46b340b38e1214f2055ca6101663e2a01ac41d09f9008601a824717de118c1db8021026e00d4123817f058602ac52c817f0d1616d434c860b23aa0622161c03513da122491d4137806a1eec0bf802105ae0b0c055c6a90156233c11f8136858700d44f682c285af00d449a87bb058727ac1384247806a00840bf9133004200d40bf91fd11fd00d61db824f0ff6008401a82470df23c6c16b80210b4e27e419e8a510b16005422f85af05850cf6264884285af118c1ab42478ff60fe401ac9f905ae00d45288f79107a1b6440d89070c7100d63fd82d70df2008478d8015067a0d5c123888d13f220f442c870d0f1a1e7c3d7871f162a282c5b7803515890d5e5b08b0f140a2a040c58ac0867b0afc01042d785ae29444fc91b51ef2216436d87eb048a0e347b988ef11e24c4c4078b4e85af008415f89f9111a4fc4256801520e6240c5a842479a7e20120c4c68b0b1640b441d85e3048e0622161ca811e99092e2aa840c837716940dd4103848a3c7a055c2cd020602ac05285b3011a0e047e086ae846b189c96741bb8e4a46cc12289ee81f700bc0ce4021837603ec1db8051047e2d044ff83ff00422cb20ddc0fb281a03ec1db88ed0a19062e3da8dc681f70efc0c580fb07fe05fc0dd868d0d52218c1b58f830f7506ee07d8051076e062c11a817f24262adc354809707fe06ea11ac69902fd06ee11f88630c4e3f6c3328cf0831703ec028823f07fe0edc1e0818b113246d428689f283170edc1ff8051047e253c0c5834d28b6005423381bb1e9a1c24587418b929e0ffc1278133002a1e4c0dd87f681f7062c1db83c113f627749048a0501f627a4a2e89f883170edc4fd88730a1a28040fe8a0482971ab417740fb837627f2028c08100a244741df80fa81ff09a47c040fb8102014451083ff01f627344b085db01fe2fc45e692ed0b5e203440888470e061b5c42040fb8102014451083ff17ce29e45e6407582ba16dc10e823480a30204028875b00a20fdc040805113da24d407d8a1f03fa286c0298ce7049614a4243818b0bb612b425a83d900e903ee040805101f60ee449a4051877e03ec0408051058625840a585f7002a176c3128a1917b62f642d787071ef21b6c37d840d17be0ea45bb42c3810201440a59335002a0efc5eb846904e1052e040805101f616dc0ae86250bda0f1c2cf851f1e3226aa028c3bf029603ec04082290b6a014423381bb21b238ac1618beb0e0e08cc3548bf284534cd4114414b81f603fc0a5808114f629f20a5c3bf01f602040ae85b7043a0b5c0a583179e324a5a0a5c77b067a2a2c0a542d78ef60cf416b83230d520c5a19ec3b912390c5e49d823485af24a411ac55f0d5d082e2358578829743647308c0081ff11dc28740fb810205fc07d875b13da24d40298a1b13c6011a07dc0810bbe03ec5f781bb0c8903ee90480810bbe21d43dd408181fe08d41e080ff010203ec5508a9302962aa429691c50e12093c539414b810203fc0a588ab0832155c34c869f10ee4bd47c383168297020496e80ff878203fc040824f029503fe1e080fe837716bc21540ff8102082c07f889f037d03fe0dd808105ae082c19e80ff010203ec127865c81ff1c9441a81bf01fe22ba19ec0fb0102082c45381be8377020407d81bb067a0d5c527824500422a1a1abc0fb010206ec16b833d06ae1c2420b85af02a9105e8da8245049e511a1abc725082e169c2d78356882f20d48da824501fe294a1abca4d0e4a20d442c88130f3e07f412292471fb6117c3728391026203fc438433d95fa24f43548aa48417020407d82d704ee0f04127820b0e120edc52b420b94ce28e4392820a85af1a7c0ddc08103760b5c4a884190fae10fc18989150122023484b42d78376020407d8a3904ee25443338a670a5a47146d385150f5109de1e083b714b906ee04080fb04ee093c1e081bb0cce0b5c3848d4f048a292216bc8590e4a204c41a8a2b26821d720ddc4190d4e06ea13bc08101f60f041db8a47048a27cc8da41bba5ea3e1c13b40df81ca037a040c1bb010208d61278a128103020435981bb0d3e093c11a826f08321f5c20b8a5b0d520cb41ac8415107226f407542358c9202040dd80fb0d3e0d5c6da883506ae1bf450e4081837602044fa82d70469020607d81bb067a093c21e85170cfe02044b3467fa36210643928835087e0cb41ac83470d7626f439b451786b6155c00a85af134510f6127843d0a2e19fc38486d717762e6c3f187028cff3de439286fb106a1b3a28bc5170e122eba21ed1b10bb6093c20c835b0d32155c21e84151eea268a19ec1bb01f616e419e4649837603ec2dcc0150a3316bc711433d837621ec19e83578e063de442587090e4e095ca2d832d0d763a1a19ec1bb06b60c06a2d887b1ef21c2412bc3b7162106ee0dd82d704ae1acc3cc824f0b4a0d342dc42d7a8be21bc0df42578376095c11ac799069a444411a833d28b6106c348851906ae0b5a12bc24f0b4906ee0dd841103761acc12b834d0cfd095e0dd824f02661e4a0ddc257060206ec11a42578602118c07d824f04ae2bb462b88251731095e07d87611102095c46681be84af46c42ed824f0832)) (q (ReplayFast.packedGroup 6 0x3eec0348a7d0b5a11a46d58efb0152253402d8031091a0cd2054c81902f501a60f385bf04e6177202fc04d14fe011c7dd85af00d229f4461805e80d329fc7dd889d0df215644b085db0872121c41d877880bf1aa40c9404d808e1a7c023826f06fa09f4012815d062e18bc97a8f812586123c026808f012200640468093019e153c389896106d613e4493805f04be3b5476f90711d3901362e18160808f0094023815d0b6e034444e82f901521a440348213009901a602880690511034602385b702ba009410e80a90d22395c1a886d50a2a4c5c20587110dde271a054c0471c5a011c45e8635117a16dc0af815d00a24ac453682951f0217b4a014069871248ba023c025008e3db4054889d053a08a40238f6d01520a740568a7d113a069401282d900d204dc17c82611f7619d423483c1254501a6349806906ee09a408383dd1f0102a60548e5700aa011c0548e570d2209f47b681a5004a0b643c287d109fa0344239805f01424a8a054c27d008e3db401282d902a2135c05693351e3636ac67782610c9a333a053c0ad01ae029c00d80a926de4d1a06bc0d7038a04f43a440a78d263db4053873706d649242cb90dc82a3011c01281511282249c7b693350a8e11cc00a805f08563be429588a082a3011c7b68025266a151c239815d072629c400a805f1df639dc77c81e302a23bf42c7873700fe1e2a0a8c1db0a0e49b40a841e38a5e14a4306405f80be00520b0cf8105960ab2023c025008e22740b0822903c509a64e392f506f61eda114c6930f0a1a9c35287390d35078e02381610d26078c99383b11f1e041a0f1c047117a29f47dd846914fe16ac49a827082c3227414e80510b6a0be2023c04700520064013802b011a024c06780dd1282395c49a8f4f0a9e143c23c822909f2249a023c04700aa05820d0c4691b2505860238025117a0574160840f03420da43f0838104d209ac0b0836b003e01f40bb82b10dfe11b4248807922310586538826b02ba078c03e817502c2147c88c89390ac61a7486b426b8b1e162453a42698fc20b0420781a10d2605c40b982ad04d609a439b816101ce147c49c8e890d5e12fa1c0c15d02be0e040bc87430dfe1cdc98b43818cd2051c683807d12b50da6160840f126a0da43c341e382ee1d0c37f8ea903c50dae80f847908aa44620f1c0150f16455c27c81e308b50da645e9334808f22f499a8051047e46d4023875a86af1a640c942f982ba04dc02782f9096e3e3c7c0402586ae1a7c012866a86af00943364345837e0bce014801904a10a763bc8a7f03fa29f2012c025068a0d4434885b702ba087414e835700a20c0c78e922f05e6005a14ec5b704262694a05829d1f010d5e3488297134a3e021a2c665004a0c5e2db815d062d0096a2f802506ae198c72b805586a21a4c02a82c10f0a1a6427e840f014a0d144604357804a1a4c33291d5067b09bc0ae83ad06f61bbc9e4837d25ea3c640ac842705ae230453a848f01d50b5e1248380804b009472b833d0f0a1a9c35284fd09a2028403f8a1080bf0efc16b402582ba0d5c99a833d04fa19942a3826f075a0df49e486ef06f60da41a0834f05420a94239805f034a0b641b5808f011a024c49390cd00490da6332835704de05741d6837b0dde4f241be92f5084e0da4153827700fe01f41b5c73707e50da613783ad06f61bbc9e48dd1266a08fc124836906d6249c1c0c71307e50dae00a8a8b27fa1b64a004369914246d21abcf6d067b014411f8297264e0cf449a933523690cf697a871312c10b5e234846717ad00965458025230a3932023c04714350b2e03e84b6858f1be42ad8533087214dc3ab41598852056213bc0910d01029e047802b01b6037405393a082471a2c27d90b50146005a053c0a708f101a6056868b00d20ddc3e1916903860b1c1658b7902460da427d922709fd09860b9817522d107ee1028260831300844188277004208440c48445058607ec97182fd1f0509de0c48021042202b40e1808f238e4be420e8f1d088a277c1ab834283e31ab43234189804220c40c441a390b24b9c7ed418980423db41fc8021042211148e3841d031207ec0f886ad034507ee51c931303fa09da0d1c021238e10741088445063a4be44f081890f3207c4358851b098a07ec21783b710c106260c486f90042038c27941898312008410881a2840b081410a86ae834700840d18261a5f204cc16b41a38042110420e841b088a06d409982610152068c19e8f2f06ae10c42b88441027a232480f895c86af17ec9d7433d84c213ac9f841a38042110420e81b5026609844ef80a309ea14c4797833d0346070219ec021036a04cc29887130a3e2572130c02104c21a2c9d082d78d164be422084451ec23cbc18e841d05ae0cf4016813d059e130c2b842d79ec61aba130c021036a04cc1308441088a0d7c01a4261804206d40998441083a0b5c0e381c1014614c40d1d2210d62068c13042d7802a110420e844505ae07c45338a3919ae4c4a16bc0150d62147c28a86650f0605cc3c541418d26470c78d86ef05ae3c7405691690386048c19e814108850cf69c38713130d0b5e2098b1f1446163445242c3869a3eda0d1c5ff2442147c0d1928284c31c8c8be856482831c540f5831f079a3e2c2e684fa8153050405441898042062471a82470bd217c42f98fc30146) (q (ReplayFast.packedGroup 6 0x94792921d127a0d5a0ddca43027231d209fcc7302722902054c18f0152008c0128f9314fe06ec49e819303de0ef45c287091fb6189c09f41ef94ee1c247ed86270d522aba0ddcf7b048629dc059883516fa0052054c19103de008c01281bf14fe3a5437880a904be06ec801819303021c1449e8243071a0fec542425f80460094134813d804629fc0128e9504be20f442c824310361fac13140a9804606fc53f80251d2a07bc09e8a6f0376400c20781930332005486c80a908ce1de209ec02500461bc474a813d04d31c2453b83bd170904f60118025107a206c09e8243077a25d48b18193027f1aa4601413d8e1a1db4392880b004600945428a77027a2a7c09f8131071a01bc892413f8ab61be41fd83670302169c2eb915d228619dc229845f027e12dc2a882e1155d04f6386876d1cb60e342da813c825b060409642678486068a131ca9d051e2a3a12fc1a3040648c41de813913cd08ce1ff92e4844f04e454e41f995ee04e44fb41ef804a008c1268f25037e0d8c197866d1d85040e15b837107fa08f49e18102827b04f47a641d583ea49a20afc46b02bd062e2348edd0f96514425541618ab210e42ee415983064f4a0a8c45f02a1015621b8e508047008c02a89411176517c02a8023004a0fdc4a2405580aa008c18b80dd13550156011802502b2250449087090056009c00c802912da3d3c2878055131d056634f89af13b225b435489d304ce24f4196823f04ee50ba0a7c2450315008e011814f02b21a944d5415f9e9a21641c688130fd623e20acc14f004601d603a81ee829f0c5c011411f8a564d12011c1bf004503661f883ff142901e61fe83f115a501562348e61120616a46474023804a008c02a8161023e487434f811d029e189c1c583f717961c745f140558046009406c869f002a063c03c805502b2057c5db8c590e120c8a0afc46903f105662348c8f177e16a438481e680f300540c780250d3211a403c411d8d3e015206cc02302c2009461286a7031e1a943c28ba70b8203ac384807f01b231cc1198c510d3201549ae40d98cc6352a032c35104de198c2df82490551011e0238638804700940b08065004627ac08f402382b2019406c8161004a047401189eb004a2fa46378c2518e614bc31382c1031e29c44b48c67014e2e9c7ed914f146a0e3421b81d4804727ac5f48c6f184a2bdc639852f048a008c786415984de019406c8161004a4c9c19e811d13d62fa46378c2515ee2e9c29783330c1d04768cd8c7680cb05840128065023a047c0ac83f717ed05661fb8cd717a905562b786dd0dbe3a5c31e406582c200940ac822700ca05545fb8c8f0aa2063c5db415582aa057c730918680cb00946378c2518e614bc032422782c20094113825f1872464c3548c9084bf055441e881b11e608a62d4801482ab1b7436f815507562822113d0d90d5231d20acc161004a324c63b8c4d02b2327c0fcc5a903ce36fc023c6df008e20720acc025192631340b08c770b5205640f3d117071a15ba0acc70907522f0a0a7c3f71805047e1fb8be8823b0fdc60340d98a8e0584239815905b209f40128459038a078c320826f1da6036499388a107de25fc08e83f71795047689d87cb106a12ac35f84350f2d03660b084730a8e009422c81c503c609bc97a840302ba4f2473a80cb1da60df43208d8d1b16056413e839310b2214c3f58fdd002a0ea416b8ec5044e098c3be8f51029e047408f93d301b228245d341e38cca3be20afc83d10b2206c3f58dbf226231ca0acc02502be09bc00a818f05ba05620afc54702c211cc012815f08b2071477c415fa64e0b740b0802508b2057c33241c58546324c4968c4c83770de4210912682c3004c45e80cb0a1e123429b415f8d5201e603c89be82b3151c332806912be369a034c15100d220f440d815122c60914579846715d505467668e61160903665db837107ad01e64e48ecc80d3311c2338c5e804b009403480d9011e054475388bb02b247c403c85a7236905661e0889482a301a444e80d982a2009403480d9043e037406787de82a30544034802501b20064014825301ba033c049808d00560644028847909f2153c1ad8569087d054606c815d067622f206cc02500d203640ac8e3702be16b40a8415f917e00640148253011a02448e0805123da0b242db82de82b30c5c45e4151877e249206cc0691262036471b85ab00d2036471b8025239e063c16e890f13350366034893101b2033c8f286a3044605443e584630b16143c2da940b08be11fc00a8071095105460128069128206ea09ec7650345041e20c87d70abe0aec81340ff88321b4a03cc15d08323e1c97a8079277e512206bc1f9083246c439b821b0c9d01a60df88ff00d1034616092b304de0ea41be8159033501a6012804f266a0efc00a80d108d201a2068d0a109122b5a034c0690db21b5c36d8639103a206c3f785731079032e1bd80fe809f013c45e883b06f609cc7c0404f8ab216d47b686f902ba0144027907c80d31c0c42288170fd218fc034863881531be42ad82c70152442421c853681531be42ad82c701960de417040698dc60efc122838d0aee2b5a02fc69305f60142026c091011a0c12012c0250322013401280510d260c1c0df404d809a0d14012404da8be0092023c7ef141100960128047009a22740ae805f0b6e) (ReplayFast.packedGroup 6 0x47fc40e87ef265a09b45208c8f0b524f2a081cc97030e3272065cc97193a032c64f8103190a01a441f8c5f096a4b5c3ed8759188d040e0348c97019620fc62f8c9f193a156c08184ad0f7a317c1f8862900322db41b9870900d2323c4208dd325ae21643ee82b310363d548868975047e02542038aae8207156c1f88c9f0e120f142eb85d10bfa176c2f48c8f056a169c46b40cb83ae01a6135806901964b4c62f40cb992e040c3fd8c8f1db2032a081c0690e0a1a6464e40cb84d22c140818e27148101a60818a41160a10040a88c9700d22c140818a41193e054462f87fb191e14b413587070e1232140658bbe82a309ac37c81031482325c0a8870520c232720a8cb05080205442c5426b992e040c09f801916da0dbc5208b0508023ca4131839118be1e941358c9d0e1a1c1c15f8c8484d72c140818a410802216a134c467188d098e26b8c73027e4a941c886e70f4618f43f788f684a70ed455741039062325c7b68c73160a0ff40818c8f1e524a948c381548207040c00c89cb03f5040e5828c9d036a2efc3828103192d090611f824320ea0d34557421f80321eea10ec0190bbd07be506813916a9078e09c8882837f00644e641b18e26471a0c9c01904f5063e5b9818916d1058615d86d082bb3c9455582411605051e00c83a3167904f61da8b48823b006452c410780324bca027c73f0fca1cf47ea8483009e190435b866681ff06240bf40d7811a024c27d40d18032233a067d0d9127a20f422f823f104e232a065c4490826025c16c81a5114a02dc2fd8ceb0a9a1102007c9c50de6003a053c6ef07d50206122837107e20adc8c88815103e3f743c882e907a901d61da8b6480cb0f7c1c1404f89260a4a011c02d0036094a00cc019009e008c49b83bf1385006600c804f004622ac1e089c280331044027808f1d4e024c00c80290046245c4da89c307e20574a2f84190322094c469939501020b3c31589b880ab10ec4248788809f013c01181930046013c0df8630809f01d402785b702ba08744d8404f814e015403a804f0046035c5d985951eda019408e85af028e447c88e8f7d0a521194422884b109a1fa43e688110af612ac9af813100e22a0a053c0d700aa008c027807500ca447c89a8bb30b2a16bc7be8845109a1fa440880a7223a4bb42ed8961028e11949e540558196069403a804f004632349968bff00aa0fdc08e8d251882317429480cf19321c1499488db1eee320c256885e819f1a6403a40cb8046323451f81bf17fe31040538c5d019e051c4c18459031d029e03a811d009d01d603a80a702ba03fc011854701963db423981bf1d162ecc1c2911d028e04f42328a7903c6463c44d40cb814e03fc01181bf070a058488e8a79019e38f2053c04f014e032c41d80ff0046260c02781bf028e44d4068833d17da447c2aa86fb020d063e2dd879c81ff06fc07f802317fe0fdc0ae8599191a3174296804f05b20e4c6208547031e01542b58d2512d611cc6c68e75222e38948788854831f008c6208bff07ee3174067814708b211cc6c6864281ff013c07f80a7831e29c419e82c1014d03fe01181bf019620ec0a38599147e04e45ff8c8d147e07dc62089830a5e184c40587e90aea1b7c07f416187fe0fdc510415f993228b470941479c7a31c209ec8a90a5a303a083c1390e5103fe51f8dcd17fd013e0118147009e04f40b0404f809e0eec0118107028e057c027821f0ece202407f841912ce149c81341a7821a460a0a3c13d037e008c318413d809e16dc0ae821d136201d618b8074820f041c027c0150046051c027855d009e04f40a34193837e0582027c147009e008c0df8e8b0d3e063c88f86fb028e16bc38188450046013c0df8e8b26961a643e9872482c30f040d8415f87822aa20a3c023191a057c0a340cf8df2033a0afc023077a06fc5ff4147828e057c2b085f70d3e238c88c415f809e008c64d414780462aac02780231606320c64d83fd028e260c065818f10761a7c34c876e828f008c58186a70e0e0ff40a38c710aaa057c51f87850d4a03ac268807f05021d020afc5550e0e107a0a3c023160606fc38383fd1eda008c5ff8a3f25a607dc8858c5c809f013c1e08023191a013c011852f04fa1adc336824d1606090419883fd1a9e453a067c1611179013e02780231542013c067813d81ae008c5d940cf809e008c646404f809e06fc45880cf031e1c7c38483bf14d5033e02780231555015651f8f6d18e1013e0df80cf0b5e008c9a5818f02ba013c09e826f1e2e4bd41b684030d521f4c02a8adb17f608f45bf413d8046063c2d7911f0df60b0431940cf837e14bc06740558a5e01548a740cfa43a008c5ff8b030666033c1d4860f1779033e35b8665229e369c0128d7c815311442d04025822a1aaa011c023004a02a40478019004e023445982f304860ef44a280cf23d6087c44881a7028e0a1423840cf804a008c05488b3077a25140478ea7124222cc12182f3019e47ec46f869904be274a067c96d135e037406789d90cda153c2978ec8815323fc0f78023037e02a40128193027a075c1e187791f26098c1de923102be29da131cf93170a2fa40afc70902bd064e34f8a6e827b008c0df80a903de1a640c98705004a3a5435386910f0a1a94230893d027a08fc37c855912660c0a12fc2b70c9507be0548023037e))))) (q (q (q (ReplayFast.packedGroup 6 0xed40d1801904970ffc121cb6b04860ae45b882bf0eee2d220d1c70903d205120c7c3b500df0b1c125827d059a094c383827d0032040c5b58147048601bc0c7818b16aa3db450683ff03461d947a6406f80322dac383806f141a3db41088b55225e11a47668ac680df00645b582430e0e06941ff8267026207bc037858684cf0ffc383801904ce2daa166c27d020600644188a0d07fe092c5b582430e0e0b348fc81ef03450b360818019106228341ff81310347040c00c81a316d50b1e13e82c70f9219b2163c27d02060b1c07a8019076a2b1c1fe814716d6169c12587070b6a240c5aa42c7802a09f4081811b076a09f40818019058e16dc03a42c784fa040c00c8b6b031616d45aa425380320b745b2424b876a00641e08b5a831714bc2d4818a808f11a436e804683fb09b40ab41e9882605fa0e5c01501ea09ac7c4945b154e29dc297870906e9067e29780148333040c534417f820e05fc20291290206055c8e38241028a00cc18988910496263a0abc157153d05fe0bf8107088210fc10d825282ff041c00c88f50d4a20020abc019076a2d6a0a2c019162e0ed453b413d803204f208dc2c704d5045e21f810681f7075c234821e814f144c4ac409f8b6e1982045c3a71919006e0cf819d003603ea044d2010fba4432041c089077e020a044c0890032020c0c483b711f502260418019076e2392041c11b01060ecc4a14087859a0fa421286ae810b006478540839382027c04189d1220e20bc0a281168107027c04188dd0e22021404486f9131a27040a2878f1321020e041888f010a0224546868d131a05143d68611123e0b340438711014e337c0cc8e89027233da043c88f010e022c042899d22061ffc3b684d4828b020c4478087010a1dac26a40cb83d203aa041c0cb0432020c2db87b88197021c0458085019626740a2898d22061ffc3b68157123e104c26a91c7111d055e0458087019626740a2898d22061ffc3d78610828b027c7c1411b80322422065c087010a26b4895891f0c221eb43b580cb111e135404f81179f062632065d12b123e18443d588270fb61e3404280891382264488388dd13a2032c34c89772242275a054c2d70032062401080a901ff3db410f40a9802a16bc00c818901fe07f42348335057e074c4bd928080671be4882801f803e00647b6817f01620df200fcf6d00320df405891bf06fa02c42da81450792113c00f8033069e041a019c5b50ab200cc0ad85010e6e51ec07540338b6a15642cf85010e6d007e2da837d028a0f2422785590236007c019859f0c0202a439b403382b6055c01980a90e6e03ac245859c8153108c16280fa803f007c05492090396162c7c1869106d2004c0b2811683970df40a2811b0b6a0f242ac85a12042162a054c37d028a046c1c080330b6a1564009857f02c602a208dc5b50ab219da058c8a5082617dc30085ff25fe14041a1873704363ac200fc37d0b6a02340a283c9003e046c05881051d62072a00fc08d003e015c31043818b6a00bc0138620839716d41be8095011a05141e4844f25ee3a5490485590df2497c2bf81c508be389410e41458b6a156400e802d00620dfc2c081cb028a23a21bec5b5107e00642ac86f90cee1b2c2bf40fb8a8a03ec1f4437ba0020c221bcc355069a19b21b9c7090e0e319c8958ba6818b11cc23c805701890dae25c861a86d313bc2a34027804e505a1b3c46d0b9d0d96146815086c7017483e4357929a05da0f1c3ff03c50d165618189158d0cfe722810101e636ea013c02d004e0f24829433d8a5e3b748dd411f88ce047a19dc019141d0196095806481bf036c06f4335803250320ebc0192019061e2518186823b044c0eb410382060472198c01913b5074e00c81d2865f021419f4317807621aa17dc01925dd0306060865085f30a1c3cb405981a60162174c0191d0d09ae1358ab285c30acc41642df80322fba16ec01914710b5e00c818917dd0b2e83991c509b239f2163c019076a2dca160cbb700320edc58742a99b36125c6c9427184e22b1a151c52909ce39bc374429d8a8e33aa149c01905262ac214ac465002904f609e8a9685270ed45b84285876600645b842818556041a13bca0d076a279a110c699044109ce38886ef07c9088611093f084e309145b542218d1e088472487110dde1c4c1f342218b9a0382106c221041a1372137c2bf16b509ae00c8a6681a30344134c019072d098e63780192595094e18f83648483093c083407580ea2a9a102c3f11785075e30b9362830f00f422e415185ce19320a0cffb008504fe6818710820700640c492dc81d30dc41228dc7056e03a440a832d1fba516421f40d180320622065c6930282470c102406981a201a4065801902a22db2065c0cb08262efa065c0cb00d200645b682c304a5032e52080cb00d2006409f8b6c8197032c6398103190a060c034801916da323c1ce93d3080605468888252819701a454680ca820701a4065868d02063e0c639410381961a6403480cb1396040c356820e820715ac081413f84da094a081cc9707e2032c00c8b6d06e601a415f85610bee317c131824121f21742065c103095a4fc464b8c9d019605443148103095a0fc43848069190a12d462f813f1d36437209fcc8518e6290409f86350012323a0a8cc9d019631cc03480f5192e311c23480690cd6) (ReplayFast.packedGroup 6 0x1be410f81d70e1e0054234833d1b260b7c23985250b6e269c1b540b5816a199405a80dd065a1be447f80fd03ae09a410f82df067a005207ec0b500de017c196824f01fa046c0f28a7681fb02d406e88ff0dda0bbc45a83950a3e4a0c81d816881bb1bac38780910126036c06e86870d6902d60db80b500be04f205ac1b7016a03f40bf810d037105fe2e0810d87c2147c94140fd816a06dc0bf810d0dda03f41a485c103420f8481d40fd82fe05b405a81b702fe0434376928d01fa16741f081b98696041a0dbc1b702fd02d60bf80b5036f0a9433540b582fe043409780b504ca3ff205ac35b016a075c29280a8816b02d40bf81b7053e04bc0ad8d4d1abe34541cd8270836f1bbc9bf41a18b26213c94641699b4a333c0b4801482ff04bc0bf835b049a19ac6a6818d820605720bfc6c9016a04bc37c821f020e075c1568fa7002a19d40d0416998da41e42508d92827b04bc6c2942f1a99042e02d901e81eb005437c84a10936362405c8453129a33f205ac10b016a03d414d85b70032005418d86f904f600c475190bf072a1e2a07ac31b01e9042e12c8299021a45ca05ac31b016a03d600c8278816b0c6c14d819306ba1be40148031016a1704946853b002a413442840f38e1e0c1c16440b5a8da2f92055c6290595028607982e7066d021e043801508d2017c64881bb1a36335c2bd8ca10fda206c34f8dbf00d1021e02f8c74808f11a42d4804703cd003e050874d069e02ac0078093010d02ae050874d069e023c05540a1811a028404380ab831a1aba02fc0ab00bd02c62d6823a815738b400c8021000a06fa02fc005015206fa02cc6e9002901461378b70804701bc555401b8d52008c00d404d8e0e2d8a015c2451779008e34c86648037006c011945f069a1a34026911108361074157810b0d5d008e011821b0412006400d8ca50d5d008e10d801928b604cc0f8401b800a19ac0bf8413083212f48ca801b049a3b3c09e8a551556084413b80b51461006e335817f082610648ca800500de072a002c01b000a10741d7400580360844002801b004600ac02881b5003206244048c7f02062464222852705d1015610a8f630146485a028c02b0032006c127813300aa1aba015c01b042203d2011c01b0046086407a40238036008c20e89968047006c0028023132e104c02a80aa8047006c10c8005088247ac20d841309723f0c45180a30fcd006e002801b00b2017c0118413099a140445640238036017c01181b9016201440b481b7041e083428f90bf00560bba107c0590046006c0dc80b100a2017c0b481b728be092423986f90d95083600a894b02ea1e0a0dbc685026e42fc0db894a82d3145440340b180b202c402c86930372017c02681691e8a1454089854a82d3006402c801b02d2147c8ab8f3720b905a602c8693009a040c3ca81690d5a44443cc853082d3006c02f86b50a4206e401182af02d205d42d140c58cea03120dcc05901eb1114058c34d0205017e02c802301e9016606080190312006c43d801500b20cb42dc805f0e06040c425835b0e4e2e94174405f8312388a02cc0190312005428c801b003206244fa83008037006402c80b10d660014354805f0826229429a85f30035017e00281890d5231fc02c89f50162017c43e8257107a209c38687af056e17b4036405f876e0d1202cc0b10d621acc0dc84190abe517c02c80eb194e017c8e141b9831206e41db88fc837302c40cdc6b1041a11141a18353030902c600a80190312001434f86a918fe066c0588a130371066e4fa81b88047008c0cd86630205066e00c8189002a001412789671426066c0dcc5191ef21bf4174871f16b9066e011866d049e006413683d0830b17cc2a540238cca19ac00c835b28b634fc3a840058bee008c00280550d5a22dc2a54055888e040a002d1b1004644ac38a86ad083a0af402880550266093415d800480ab008c38a82bd0d5a1a3408180110f320152064d11102fd008e89591b103120e9c01181812536032445b81848193284c1db8a07037203245a64023a256008c8d881890e2a100c0cd8267116e083a133c51b21c5066e509819a804744ac8d88189101204cc011818503021c54201819b882a1c343d783b727a62c420c2c5d30baa159c28d8715099e3d8c2984023a25606140288fa70046066c97085610bb1066e0cd93eb112506168b081850d3e44ac86f9152830b44ac0c286b30b9106168d8912b02661c5420e8185098203ac3cc810284a719c412941e9882644440f442538576516a125c0a703d60f2a121c5af0b52319a11dc5af04c508c637c823106c6134c2c14237843e0b64060837307fa0b644298821046e08ec45292f1082644ac0da85010c02006e0ce82eb003508ee63a8ba70e2e31c211bc37307fa31c412289050d5201a2041c083062d018e04180628347020c11d4061810601820c7c0832031062e041926a828f020c7cb405589020152037c27d020609f400c8107046e0ed400c827d020e063c563806f04a62d540a381a306aa046c0c58b6a83470ed400c827d020e01bc0a381a3048608441258a0c848709f42228106846f08dc03a418f84fa090c0c78106848709f400c8107076a0ff40d18242846f09f41da81a3003208dc50683ff00de090e1218146846f08dc1d382c684a70ed400c82531eda2832129c27d028e)) (q (ReplayFast.packedGroup 6 0x9f4001804f090a199432080770ca6499203bc6f90e1e11cc829867500ba196401884531f4e13ec00382f50cd2359467e8fbd1f463eca027c0ef0075010e001800b1aea32fc00a84a1093635bc6b880cd1af500ee00580fd00de010c07980db000600ec06e804f0cda3692027c00b1fa61c3c1268201044a0b64320804f020e10b403d872d0e6a3ec43cd87f3066e0c346a8404f8cda1212021c00300160434117825100ba010c6ba8cbf1ade128400a40438086036c06e828700ed010e0868fad000608bc128805d049a0b6407980db0016045c19f8127199232bc661804309be333c02786531989049e38784ff0df2049c12e8d8a824f19040938d931aae14143298d88824f19040a9872d0e5e1efc39d8483008633bc3298ce4822f002c6ba8cbf19c235bc0a08152821b002c01d80fd8cda35ea01dc03b01bb19b4667403b81b600ec03bc66d1abd00ee07980db01ee03f401d86410006358c7d8872d0cf203743368da500ee054c84f40fd8c82036c0018cb91a7635142828d430ca6353207bc0f701fa32e41438d3a81fb0a3413f40f7801632fc69e82831aa503ce001866702d1036e005870f01b603cc33391af01ee3534181818c81ef002c387822d01f903ce00580f301b6199415840f3803208b406d89ce81a303445fa40dd800619b463640db8cbe000c32a8c6d0029029e3418f5c8127044c24040779a9a002c38783090319000e00180f70016005406d80dd0cca19b4320827d0126332c03b8cc3092a258c66240779972332c0058cbf0df21c3c23984f109ae269c1848caf00ee027429c85410e7a21fc7f080eb1ac602861938cba812703dc06d80dd0cda002c332896304fa005400586f9012602846bb80a71b3103766678d4d1b56016c05040db802a000c07b800b01ba036c079866d1af6353469b828d00760434154811713ca19040058d7b0e5a3ec46b1865f1abd045e288800b1af6163c24891570b2636bc0188da10e8a4df428581a31abd04360058d7b051a1be423984f109ae054467741098cbe3a6436640f381ee03be00582b1024e0a9a06dc0f7199e19b406d866481bb05ac06e40038016000c08b40dd82263d1430c854f0a224a0a001c00301ee036e0058952814f125c6c7847309e2135c0a88cec8143005400586f9094612746c48d7108e613c414684d702a23392049ccb91a8612746a44077802a1be4058948480b71c3c00a80f328ea016c01f813e8007000c38a4049801603e40778ce080071bac38780030122024c06d8687286d000e7a2800b0cca35ec66780f71a9a0a346c380031b26012469b844300ee029c39a879b01420a02053c1870b1e36aa050c00b1af6361c21983110dde4ae482f80a11ad60b64677832105a6042405383e680ef073c0058d7b06220a3407c8d9b055201dc0c787350a121e6c6d092b921f235aa024c0dd1986012465c40039e72199407b8d4d1b0e366c7a28ccf0076002c6bd828d06221be43878d37039e04342848da11cc6114c2748cef08ea000c09f410d999e002c6bd80f900c103f6100824c81ef08fc291810d02aa03f466180f708fe144409e80150df2075c10f863f103a1f3c3f784a70b4e0bec01f8cfb271e074c17685e702c6187207bc015001635bc07c806f0df20aa46c482970cca12746ab86411b1e0c3c07b90e9088a34b43ba826903ae087c21b8cd705be07fc30a81d11b2103f637c805d28ea0574662817f1f4e0b64239806f09ae03f20aec1a100ba0574663844d0a12002c65f8155047e1be4387801508e619d426b89a709e23e9c1828caf0566333c14b8cbb02220c9413481d7043e335c32582df097612e43ea885683431be4239815502fe3e9c16c806f0016135c278864d002a338424e8cef19da0a5c33280f719ba190466c843705f105fe02e925882bb1be422984e908f504de02e800b0df21c3c126813704a211ec278837a82ab0bcc0888106827b002c7c4892a821b117c3878515021a04bc9d08110825f1be40eb89eb043d04460058408821b002c0868f890f51043637c81d7043e11ac10e40fd89e2193467240f38946364a06ec03d0076350205ac05f08b101c60ae8d48804b0e64595400b816a002c06e8025068e03ca012c07100de040c1988aab002a11a40128ccf034e364a012c00b004a10ec198806f02062aac00a84690df20de438c8a5502ba40ac1fe937702a901c607e8331002a01bc0818aab08d2002c012843b00321be4086847f00e202e4815807526ee15ec3f6881b0f9a491c2538a550a5e04bc1354071816a0434246848f01fa0cc400a806f02062aac2348025063a002c21d807101ba1be408a8719217a0d5c6c9410d804a0374005810d07a64b341ca410d81fa0cc400a806f02062aac234800b00e202e4636837914aa05741fe8a2881fb009418e80dd001602d4079c359144d037600c800b0dde3aec5a59324804b0064005802511a24c92012c00b0882082408880b5004a123c18f80ea804b002c22084e51f21002e05a869f00160c7c79e8025065a005481586f903ae09a410f833d05bd002e083832d0df2075c134821f01ba0a84079801501fa0cf416f85250b6e002c30d40fd8df2087c0eb81070bb61484316874b0a4a0b7a06ec6f9043e09a40eb810706820cb438780dd0bb60054234862d1b260b7c23985250bd6269c3a540dd84d2) (q (ReplayFast.packedGroup 6 0x169c000800300161bb401d85a1007e010e23780cd1b3d00fe00380150072169c000849d007605ec00380150072169c37c86ed0002127401d85a100b6144c058800300de0bec0be9377042219a410b403b807e1be42cd804319f900e600380030df200ec01c8cb3009214fc01f8cb10087010c17d4049807232cc003801500021be42398cc3092a166c6624039807200ee00380150006002c2378cc90932127c66280cd198500e60a480070b4e05f400c800100161be43878617023a0bec59989a711aa10fc1cd80a0800f005400180071996017466280391986124c66786c7199100e60038ccb000200e42c88cb280731be42398007199601746628067001632fc0248039009e018427880571cc6332423c803b00ee018c187830d1976021465e40639972331c281827d001632fc00080030d6e01ec0418cbd029a1c4c3cd80631981020e0188003064a1a64168407b84fa000400186b700161c3c16c88c10606051c0e4801680ef1be402b84790e1e11cc01c827d134e414c0008fa7052e029405682f51976102c6838cbd1982222c6584061809e001c024803904fa32bc37c847309ae002c65f80030d6e1c3c36384fb08a619d40628cb90d720c3c1868cbb014e32f2027c007199d00e63358cce800f000400586f900721474027805d1aee363c239908b08a23cdc26b8ced0cea001c0a88d4880bb163c000404f80720054250804f0002000c2c786c71b55013e000858f1b4500e600a80030df200e423982a9007a128424b805c807b005437c8473007900e600a8039009e125c00182a9094201763638d96809f005401ec2a900061b1c03b403989ae002c37c80391b3235c401e84f119ca013c32682d905ce0e7c6a1404f801635c413e828d026e350a01ec00b1ae203e437c870f134e0004001846f1b2e1644688803d09f6365402b850308f200c40278d59050e49d40c58d81039a102c0828d2e809f0ca432a8192807b03d46cb40398df2005424d803d09ae00040058591007235d4689804f1b3a114c731867519d20d946a2404f802a126c00580030e1e11bc37c8001095a13ec02b8479006201240058fd30cd6017413e8d5b24ea1c4c6c140498d3e000a01cc6f90e1e269c00a849b007a00042c880030016150c27484f1009200e46bd8cef1a2a368420580370a12361c18881d9010601846a6827d026d00f66d18dab00731b1c0014007851a03dc32b8d4c800300f4003801904b6044437c8007009e00f4049800108e600e40b5816300e7363c01f8cfa8073002c6b78d910df234b40e88437007233ec0b3861d05f6363a01cc1d700de006437c80391fbe069403d40018006001c01e809300161be4376853f05f600046bc8d6f1aee059c82984e909e205ac2e88d73038e056c0e9819d0b7a3472000c6f9000e000c29f82fb0a86013c01e809300de036c000812102ce363c6d48d3309e2341c0e8843719da06948024001800e013c01e806f0006024c2a1853f0df20bec06d80150032096c0ad873900e600e400084f119f501ce18581d70a7e02a42a186f9043e01bc35b825500e634b4679843509e2464c0e380df0375036e07c84d702d607840b18d8f1a02088c27880392522069485b8cec812704bc00c825b022100f6027800700061adc00586ed0b3e4a0c288801501b6037401e806f0b6e1524077842d087e111410d8209012605c4075830b064e01cc6858d5319f235840ed93850ea64322039c0f900e503be37c80fa81bb000c003804f2506036c288800b01ba35bc00c8d0f03b622240848d5681bb000c00392830d3e3ce206dc6c71b5d027624e8014809f1bb4027859f009e333400392830b6e00542888cb303b61be42a480db196e05c47df8cb109ae4e143a787550e763e7404e8cc301f6044c037800b087e082404980eb197a0c9c8588cba813b002c65f86f92116114433a8caf013a32e206dc01500161be40fa844502ee087c0eb84690216330a027cccd000e013c665803f1962010c0b18cb70c3a181c16f404f8016059c0b58445009d01ee0108202809f075c37c821f001604d465885b7002a02a4234820319863f440e34007800e013c03d8cb3199602e40b38cb080f7002c001846f009e01ec00380db1b46059c05c8cfe81b70054005800308de013c03d80070dda126c25080db019a257405c8cfc81b7363c2c9807680f7344c9418015019a128468740779b12362c24d8cc2809f1be4387800b0006013c237866302924a0c8ab80cd09ee02d40058003009e11bc0a49283252600c406686631b16330c6b78d910a0e076c0c58d5700bb0ca40c9404f8292000c005846f2506194c33540078dda169c00381490b3d00ee005804e800f001c01d404f9fa6040465f403b8006332401d803f19fd00ee005846f0dda00546cf80cd12b9001e2d3861b007633346598007007e32c4021c00b02c6111201dc4a50029001e30282de8007005401d80db00160a9c37c8043009e330c829847300061c3c33a805d0062114c7d384fb000e3a2405c8cb0809f000c0218cc9092633142d88cce8087000c021804f1b16125c6cb85b11b49013e00180db0086356c0058fd3007609f437c870f08e6414c6d286650c82013c33a805d0062114c7d384fb000e0bd46838d6919fe3ef47d190948087036c250849b0086357c6ab80cd1ab1010e24d80430076) (ReplayFast.packedGroup 6 0x182c098800306c2060c9068954800f093c5de8005160600d464d842d18ba001c64c8071147e025c01180891d8212b451681812399008e2168005000e01c451f802318e204e45818035049e2ef41fe808b0109008e002842d000e01c451f8035049e2ef403180c11919001e00c8b6b076a2aac00d89c30f3201dc220400583d20014646826d004500165de8709000a00d40358083001628fc62e8063000d01ae5de800300d628fc0c183710e12001438687af07ae100c064406b800600d464d8bbd0e1200144e1800b18ba14b442092d70fba1ff441380811932057c516806909c6025401986b118e201ac98e85db0302152c10d81c28103002c00d8080810b317404b8c9b0006060c0d98769002a1f6c488403580460d6c4e1843f0f3200d2003c00718e1020e0eb807d810a01f4646808300c23e0c2ad92e309ea4b6a042c603011501f603e808384220206008802280fb075c4e1842d00322dac03883b5155601ee8e3879900ef1074357406b80d631c2038c07117fd01ce201937080e300e434a82111232008a031cc9b18ba1c241e281a507ea018c03884ad07b2210c2ed85a7056901c638483f510821f742968bf91c2a2c0c22f915d0b4e215403781d703ea0044555406399361c2462e83f50e1a1db429680030306018c713807080c7117c031809700e300cc5814063836604c4517406180c628fc0308bbd1606270c00c81d7238e07ec20193711931018e58183fd18e2180c0d2813900c619f41278bbd0e12002496b88530006209c7ee82bf0bee32644c2806c80c731c409c8b0307fa018c386876d035e06040eb824f177a0024033d2b30005018e3848bbd049e075a030c1d700322dac20989c3286a0ed41298aaa800b0fc444d8005177900ee01d847c80bb0e9c001400180023d9a02dc0012209015e0008318809f0004071404980024182023c0010895011600082d48087000492f403f80023e1201ec00105fd00ee000845680730004388402180021bda001c0030032074c1db818916ad000e001802103a60b0c0ab40218042000c0e9932d02ad00866418afb048a00846298c890072005408f832d28b6074a01ccc8315f60ff40108c5312d22164409801508ce491a010c021000200e478d8afa8073320c5d683f1133e000c16c801903a607ec0748c86804300040718002802f000484c400383a60064001400b80023c6a001c015002e320c005802115f600e400b8afb0006320c51b9133190e093c0a78bac8073091451b8c5308ce025c4ea40218066000e00b8c83146e319c001801508d2078c1228afb008e07f463e400b801632240108c808017000c0058017146e2d6c6418c6706de04e401c8c7d00762bec00a824308d24f2c2e581570fe208fc008876d03aa06f201dc139048a0e443d087a310361fbc1478014807328dc63381fd15f609144f581e2804b11ac42e820a8017002c00bc0211051002e641803302ae481451b8c7d15f6091400a8699190e18a49698c5308ce14a431e8e6f1a55001e321801480070ffc51b8019076e280a000c05f0002002c0018f89020e01fc03e86f9043e005407786ed000e00e4109801702e6059430e840b004a407c2d04017800600e410986f900163e2410f80070002041c03f801501de071c01d816d002e187c28a8d21004a0cac0654017800200ec0b680030072084c0e081c70df2002c7c4821f000e041c03f81d7002a03bc00c86eb0e1e148430a840b03d60094075801708e6398c194827304c2048c0228b1712362dc40408b2a8077000c01c821303821be40058f89043e001c000810700fe1c3c30e8179081607ac09280170bce09cc05e403980061be40058f890002041c03e86ed0076407c01c8175013500e637c800b00063e2400c803904060ecc0f740398df2002c0018f890076414c68380390032390c2db800b1946000c7c486230512148c8e282688077000c37c800b1f12087c0038001020e01fc00a80ef1ade00ec6968437040633ec0b981650c3a102c012403b8076000201cc0010df20054077847321ce338c01c8d2d007705d40b780728073002c6b78001020e01f437c84370406289467d81a91312347a003c6f90e1e269c8e085ef0521000e00a800100161bac37786f90e1e1bb4003817302ea111416f81d7043e335c054826900064e7c75d8d09134e392c97d88ea80071be4003800102da000c941800b02ea11140eb8015043e0b7c66b8269020e01fc2058876804b00640058d6f1a5a343c6bf84370049000e0058001000e05d422281d701520054077816d0032147c00181091aae35bc6968d0f086e0e6c59540078032000400586f90dda001c03f803905f610fc22291dd0816411a01cc019001600e405481d723ba00ea01cc6f9002a00e4046803b05be075c10f803d243a011a01dc00100160444222816f007500f6000800700fa005437c80ef1b1e11cc23c80ad09e219a401dc0b91a0100e60058001000e01fc3878ced007600e4184403b801635dc00c800100763524173891b071a11140b78d008077000401ccf3f1b55001e037800100161be4387804b0f82040c184937700e1000e00086f928ed000600080030b3600fa001c03b000e005401c849d09461294001803d0a7e365a01fc03b000e005401c85a70002000c01f861702f900fe00580428077001c00a8039093a)))) (q (q (ReplayFast.packedGroup 6 0x3cc09f404587fe0fec0d980bd012a0dbc8288308808706041fd4035849e0872018c79f072200a6122800480430ecc19d401d82ba0e4200bc7070645005600a80170052010c3c0401580fe008400c8035003a08840228031002e02a407b808301c6025c00a8047000901fe00b8019006a00741108021008a00c4002801500fe1ba440e87dd05be0ecc00387b1067501fe1d980ee80431a7c034401d80421c4c00e845f006201144f680050d32436400f401d803200d434c80e10d32007436386c1003e000c02284f7000a0874545833880431c5434c80210062006401a86a70a69008634f81eb0d320082022c0190cf600d2018c6990d2200640838351003e02bc0028e430e0a4f1c41e401d803a00a600c8034803b00740478691029e1b5200ec697011e1a6435380310d4a1b54014801d11ce02448e4401d802e023c34c81b500621a9436a8029003a08ac1b3401d8482023c01886d506ba00a434f8697003a1bd401f837f055a134c0bb81ed11ce13f2018c6990122093c12086970d4e239c36284fd00fe1a7c1574029811e1b54353869908264bc4452835f25fe092a00ec699003a219c34f8017036a4b7c4ca83e500421c4c07093f0803b090401486a70d2e1a7c00e897100620b8c27e401d84820d740148031002e1a640da8151003900c60a88714803b00c400e83e5008a12ba047c019011e1a7c35389cf06fe1b0c072842513660f9a072c69f139e00a413c928f0d41023e436808e8123109407289b30a69023e12786990086023a010c19d1e2204ac010408f802e1ccc048801f011e0454002893d047e0aac0c6408f811e13f2048c08f021e13f2047c091011e24bc4a088e6804318dc010403f807e273a02cc01b088900d601a8699003d00d600a804302be05340b3805906b63edc00b80ad000a1a7c034866f25a603a446384b5006a000c86f87c482bf0534002805902ce1a7c0348017048a4cb400a9163103a1f740af82c101021ec496980a0829b05a40b380590d3e01a49968015000a09148b1881510421c5c045814d010105a600b804302ce016405c8005265a00543a3812f128d059e0ad80430d3e01a4079862b000d057e002824526a20adc415934c82bb0dc41b7808c82b702341d980f882af077438a41178bee000a02cc059020e0632079c135015e01e202cc06f000a1a7c03486270c76206c96b807c802f005c904805901e6001434c801f02ae03a41228e2d0196045c26d415780b202bc00b821c80b30e9c00180050d3e1a64034801f096a3ae4415881300b10556748808282a70914074403589ae12b425a800303e600d20a8c42509f9041e0578106829f0d44120414d88d2078a0a4c5590b6a167202fc3b3011900de02f8036828f017c4be400780be001a002c05f0009014602f80508057017c015414580be08da0a1c05f0289050602f82268237017c08d413f80be081209ec05f04e101d602f8074826f017c0f7406980be01a209ac05f1f2501e602f8078825f017c0fc412780be08ca06cc05f01b1049602f89988247017c0e2412180be272208fc05f127d02fe02f80be823b017c101411780be2bfa089c05f2439044602f8e94821b017c4bc410b80be242a084c05f1121041602f89a88207017c4d7410180be263a07ec05f13b103ee02f894481f3017c5c240f780be2fda07ac05f180d03ce02f8c5081df017c5a440e980be2bca071c05f17c5037e02f8c6281bb017c62c40db80be279a065c05f1465032602f8a3c818b017c52240c180be27da05ec05f165502ee02f88b28173017c57b40b180be2c22056c05f160102a602f8adc814f017c46f40a580be324a051c05f16c9028602f8b9c8137017c569409380be2f0a046c05f162d022e02f8ba68113017c490408780be2b1a042c05f16e5020e02f8a248103017c50a407d80be29da03bc05f152d01c602f8a5480c7017c506406180be2a7202ac05f18ed007e02f8061180a001402a801f048a2c1c136806280d709b4060401f80be0184602801f049e2f0200fc05f003e01540028061180a290c1ff89d30e1224143c9806880c7017c00f8a4307fe0014043805500c230144e9945f16e20dbc88887990806106c209841d01d627245e087a70302060c3d9800280ab017c149404788ce0a8a00fc05f003e2f041f889c913a600641498b7107663014108801103622c1c39080690c120012011c3a7007248640518694803f017c00f82851809007e56c8023003e017c0238c610046000c64881b525ee1dfc32d800518ea3014235855507ee346c8db402380be17845b8824f0ff1007e02f8005003e00e4030804f180a008c34a401f80be007c1fb824f1809007e0da801f00be324497b805518e9018602f828480ab005468d89028097156c0014041857a000a01ec5d1000500de0fc893f027225940dd40358afa4492011c56d0586002c011806f04b9008e2b6800b08e60b0c10c860305b2069421680430cda3ab405d80390ee61dc4398873b00464e4472780f10132010401b8ec7121a3792011c04b007a0bf46f28ec71fee3b9a003c019123500160eb89c3000a093c5de8007004628fc03e8049130a084401a8c8d00c225540a18972806b012412385f10be64ea402a80ea8047270c01188ff1919008e003824f177a1c240028b0300c243cc1d2876b0f3e06941fe80130b6a) (ReplayFast.packedGroup 6 0x2c4037826b006b06c403d871500e6007a013c01b006a0304084806f01b6009c0a5801e804f001c96b88270cde4dc42018027022e1c5201ac01b001e14b400380b3106a0e82014c02906c1006e0008007078a04d4007860300ae0054091801b003e087410f80338e12214c7ee88590fd620f43ed808f04520a5417282b5222e4f2c70a84e7236e074407885db027612b425885e50aa6200c08a873b03020a2c04c401b801e180c00a81230a8e11cc05a8ef90d521992007c015001e09a400a800f014a42e420185ed01be017400383c5008e041c00d809f016203140ac910f09c1006e00a800f014a09b408d400f801e007c00d8033000e0014037803501ba0fc438480aa806b09b403580bb033500ce00782df003e0014003821d00ba12d41e2813520e5009e00f8007056e3c8a00dc00f002a1a5401c400f801e016c00c8007078a0f3c00c8026801f0b7c03a80070206006c008807b019202b43848015000a0374091814c800f003c0098089003202341d980f9000e14341604007800e003c03c80a1002a024c41e872710821f742968019011a0ecc07c803301361af41968fb701022fe425a8059003d00ce050800f00f20054049800700ba0b0441e852d0e4e00cc00c808d07660e8407c4033800e003c00a805d0126026c16080a10102053c1ed4007800e014c00380890e0a007c01d807b002a001c04980a10e0e0174160852d001e026c01992bb242600ac6a34033800e003c040815d002a024c050870700ba017c1604007849e1c1c02e82df002e00840078007001e015c01a8017000a091401980970dba1c2c19981188067001404b870700ba1b8400a80f5006614b402580b70539017e296829c801f016c00780a100be04d400f80051516436202fc05b001e017c136814280bf016c00f800f0142005404982c1000a017c03e812912e9017e02d801f001e0284161801501260b04296870501b24712007c24f000200640078111003e1c1402f805d002a087416f8063095a44043dd815500ca021405e80ed0122045c7474065802a0ecc08980f480c7024404e405f801e044400f8005267e087202bc01504d1014e07c801900bd00ee12081428027005c0094033824e02a408e821f004b09140124013802a004a012c46b07221b9c3d187ef0049004e009824f04d1004e00c8127049e00040138033026e021c03180a3017a004c0fb83330dc20db438d883d1d0606043c6838708060b841f64033849e001c1b7824f00260082017c7070e0a045c020801e802700040a28027024e004c383807f005b0bec20f401385be00040a281390122045c033803d030212b4016821d0082007c3828012805b025c8b68bf8804f009c08588fe804f0ecc07d88fe802700c442c4001806600042ac85b5046100060008523002a482400981228003009c000858b09de00e2013c001241200542a340018002004e00985b50b16009c22f85590cee3db400280330256436400f868b01ae20ec2f1805706fe1aa4016875f00d100062c58001006604aa000c0c708e200bc00080cd0291000622f800521b2007c00087071cc203fa000d0850bde16d47b6801901c2039400980c3012a000486f816300a612cc01d80ef00ca0b6a063c45f1eda16d40178559006603342ce8117022200143e38813248e001a000c5b50186031c0008664805f156401785b50b16030c229809d822e00f2017cec9000a054c0b5802f1d9200145458ef908a200cc7b685b51e0a3c0404e8df121ce394c0028559048a03040b48e6b02ca16820b5c5b50185054e019815282d306b40d58eaf1d4a077ca11412b80f2005c0934113852a3852071c0810272022a010c0210105023e14a808e815f137435780692666007a027c135002f02bc0078e2d036a013c990800501c6044c7b68145002e03fe3548068802f1c1c00b81531209030e2ac86770185038e071800d95b200e40719301001e3db4057800d01d206d434480bf000a02e423580ad0e8e3dc2077c66d0a8e06341268ec881c7003c0034095812a03bc095407f8aaa051405c400f8032002c7b6807f082638b4007801501c602be057806681c7001410e8705096a038c07a80f7043e155423588331c2a1f6440987eb255a0e3c10540e385be12d413483f70e0a2a2c70a407f83d2002c0b482b3000a003c3148673105e1ff403f8181015e038c1fb88d881c705ac071407f800a003c0b482c525fe19bc38a807f0bb603fc070803909ba0bdc76d40ff8c520acc339882f0ffa03fc1fb887881ff038c43280fe82d74c7407f416987d202bc0c08005001e18a401c86930e2a176c2e285de801f007c0078240811f08a4443406b82d2002c035808e82d301ac002806f00d2189c083807700ba48244dd8060811f01a40028107031a458c40f87a500de063403883fd07220dbc047416780c60564046415d82ba026a0afc9eb0009057604b80a0820f01ac08340eb8be214c42c280ea8283039c0698184820f041c418806f0282036a0a8c0910079041e09891f8805b041c167812b007a00b4a0c414f951600120a6ca8b1c4d04fe08380038baa000a095c5d7000504562ec8002821f130400141078992000a079c197000503be265800281cb17d400140e18bf2000a057c195000502562b3800281231584001408f8032066203fc015286d01d600c8074808f)) (q (ReplayFast.packedGroup 5 0x304256800900050036006801304ea004c00380170022005416040118016064409982110092091c0a08010802b001c00b800b01160124090812b142e0012006c0150026006c02383ff07fa0034062401b8026093c003800b0126006c09280050e120344178401b8126001c0098005001602c40248371003e18a415b81b102ad004e00d802f0222020c08e80130152006405e836f004a00c41d2401380b6004a00dc21f005e004c337800700320ecc010813700a21c1c1f187eb02be4e3a009c21f002600bc00f87050036155402e802900420b7c0218066805300bc014401b805e00a400f8705005e04447b9802305f5004e00f801b0e0a00bc088870d0f4a1db408e8083043e03ec0038023002603dc349802d0aa615540338117003209040c080f3007a0114087874a805b00bc0888023010600b410f401b8e0a00bc08888410fde047410f801b02be15e200dc21f005e155400d402f8032005c00a8397000e00cc017800b015100be0ad8033005e007c0278709107a206c01ac005268203fa017c02f01520014122825e8067013c0ad8709107a1e34019802f0766021c15b8035105900be0178004806b0b6409e4033809e1c2438687a5107a1e34003801f076600cc1598955030200d409e80398016001a01ac361105a04c410380868067001c384804f0d5201a40198905000900ce11f8377027900be3148709009e033c003402982720082012c02f000d006e06c8023000e005408b80910036019c090818121be167c2d38025004f1cac007402581c6024c04082c101f2067c2764023802a01742db870711fe433c8ed80fc801f045c00780668037045c02040118016005402491eb004603aa007c12d0e29001e00a800f01fa006c0128001000e0f1408d91110022100c20e81f505de22d4161851b018a0494868876300cd003e012805b000201bc013800f020200a4030400f803e003c296800707e200ca014c00700de009c96b88270036001c1e2879905de22d416180e70a3602bc8688002804f001c38483f110a63f7400d810d00ee0bbc45a82c32222146c065840302b20542012c007078a01e4384802725ae214c4138fdd0052007c01282b70472045c03640258052007c0078025000e0f1403c80010c06005407480b9017e00ca014c0070e12003c00083c500f221643cf8027034a006c35680290172029c09781f100120d8400c806f01aa034c048823f00e20584354803e8053001c384800110b21e7c0a281390051009601381a5000e0dc41e280790002005406f8125016201540128004804f006c0038039004e043406580e900de00d403b4039800e006c00a80fd018a) (q (ReplayFast.packedGroup 3 0x1e1278012800b00140128003001a020407183fd074a1e7c00c801c800b00ac001c003000a00340098107028d00161f8800500460fc4006870910821dac4298fdd0fea000c009842d04c60414064855510d208e40c18159009a171c0e783151246142c197400587e21c240134003800e002c1f8870910a63f7400780030bb6004c384800d07e220f440d807f081a0424060883706e208f401a801e80070014003800b0e1200341f888531fba004c38a840327a606048d88007078a000c00f86a9027e01a403f823502cd000e384800d07e2214c7ee871508064f4c0c09087107a209c1e2866f0c52252475c8037023e) (ReplayFast.packedGroup 0 0x40028003000e00e404d4005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34201 : (runProg 6 (evenMask 217) (s34201,get4 s34201 0) p34201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h54 h64 h76 h90 h94 h100 h107 h110 h114 h119 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34201 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z784 u12 12),Z4956,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u62 Z1520 62),Z5643,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6890,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨(R Z190 u100 100),Z4091,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z972 28),(R Z5121 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1787 u43 43),(R Z5825 u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u119 Z2758 119),Z7309,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u7 Z344 7),Z4354,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1123 u94 94),(R Z5296 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1977,Z6154,Z1977,Z1977⟩,⟨(R u28 Z3081 28),(R Z7825 u52 52),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z599,Z4564,Z599,Z599⟩,⟨(R u121 Z1280 121),Z5517,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u110 110),Z6574,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z804,(R Z4985 u114 114),Z804,Z804⟩,⟨(R u127 Z1592 127),(R Z5668 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2505 u128 128),Z6921,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z287,Z4150,Z287,Z287⟩,⟨Z1009,(R Z5172 u114 114),Z1009,Z1009⟩,⟨Z1831,(R Z5869 u124 124),Z1831,Z1831⟩,⟨(R u119 Z2857 119),Z7383,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4416 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z5436,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6266,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3326⟩,⟨⟨Z650,(R Z4651 u114 114),Z650,Z650⟩,⟨Z1359,Z5544,Z1359,Z1359⟩,⟨(R (R u107 Z2239 107) u123 123),(R Z6666 u52 52),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3839,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z875 26),(R Z5049 u124 124),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z5696 u100 100) u114 114) u124 124),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2613,(R Z6980 u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z309 7),(R Z4207 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,Z5215,Z1049,Z1049⟩,⟨Z1899,Z5994,Z1899,Z1899⟩,⟨(R u119 Z2905 119),Z7518,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4462 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1209,Z5457,Z1209,Z1209⟩,⟨Z2071,Z6370,Z2071,Z2071⟩,Z3382⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4687 u114 114) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z5582 u124 124),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R Z2316 u46 46),Z6743,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z5095,Z940,Z940⟩,⟨Z1718,(R Z5748 u124 124),Z1718,Z1718⟩,⟨(R Z2663 u123 123),Z7112,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z328 71),Z4316,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1081,(R Z5248 u100 100),Z1081,Z1081⟩,⟨(R (R Z1945 u46 46) u54 54),Z6058,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2944 57),Z7673,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4495 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1229,Z5490,Z1229,Z1229⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6450,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3449⟩,⟨⟨(R u71 Z736 71),Z4908,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1487,Z5605,Z1487,Z1487⟩,⟨(R Z2425 u63 63),Z6858,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z790 76),Z4962,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1574,(R Z5653 u100 100),Z1574,Z1574⟩,⟨Z2463,Z6895,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4107,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z978 28),(R Z5128 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1791 u43 43),(R Z5835 u124 124),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2800 126),Z7328,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4363 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1128 u94 94),(R Z5310 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),Z6182,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z620,Z4575,Z620,Z620⟩,⟨(R u28 (R u26 Z1299 26) 28),(R Z5522 u100 100),(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,⟨(R u107 Z2216 107),Z6602,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R Z4994 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1598 127),(R (R Z5681 u100 100) u114 114),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2512 57),Z6932,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z291,(R Z4167 u114 114),Z291,Z291⟩,⟨(R Z1018 u92 92),(R Z5180 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z1842 u52 52),Z5907,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7417,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4432,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5440,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2041,Z6294,Z2041,Z2041⟩,Z3337⟩,⟨⟨Z654,(R Z4665 u124 124),Z654,Z654⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5560 u114 114),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2253,Z6690,Z2253,Z2253⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z902,Z5059,Z902,Z902⟩,⟨(R u1 Z1663 1),(R Z5702 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2635 u52 52) u55 55),Z7003,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z315 7),Z4223,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z5222,Z1054,Z1054⟩,⟨Z1905,Z6010,Z1905,Z1905⟩,⟨(R u119 Z2911 119),(R Z7559 u52 52),(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨Z493,(R Z4471 u100 100),Z493,Z493⟩,⟨Z1215,(R Z5462 u124 124),Z1215,Z1215⟩,⟨(R Z2078 u100 100),Z6386,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3388⟩,⟨⟨Z705,(R Z4703 u124 124),Z705,Z705⟩,⟨Z1450,(R Z5590 u100 100),Z1450,Z1450⟩,⟨Z2332,Z6793,Z2332,Z2332⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3955,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z945,(R Z5100 u124 124),Z945,Z945⟩,⟨Z1726,(R Z5768 u114 114),Z1726,Z1726⟩,⟨(R (R Z2715 u100 100) u114 114),Z7158,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4322 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1098 u54 54),(R Z5253 u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1951,Z6082,Z1951,Z1951⟩,⟨(R (R u57 Z2948 57) u58 58),Z7718,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4504 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1233,(R Z5496 u114 114),Z1233,Z1233⟩,⟨(R u121 Z2128 121),Z6474,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3455⟩,⟨⟨(R u71 Z745 71),Z4922,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5615 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u127 Z2430 127),Z6865,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z796 76),(R Z4967 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1580,(R Z5658 u100 100),Z1580,Z1580⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6899 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4116 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z987 28),Z5138,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1814 u100 100),(R Z5848 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2813 126),Z7336,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4395,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),(R Z5425 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z6206,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z631,Z4623,Z631,Z631⟩,⟨(R (R u26 Z1313 26) u58 58),(R Z5527 u100 100),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨(R u107 Z2222 107),Z6618,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z5000 u100 100) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u28 Z1612 28),(R (R Z5685 u100 100) u124 124),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2548 121),Z6955,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z295,(R Z4182 u124 124),Z295,Z295⟩,⟨(R Z1022 u92 92),(R Z5188 u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1874,Z5958,Z1874,Z1874⟩,⟨(R u127 (R u119 Z2868 119) 127),Z7490,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨Z440,Z4444,Z440,Z440⟩,⟨Z1195,(R Z5446 u100 100),Z1195,Z1195⟩,⟨Z2050,Z6330,Z2050,Z2050⟩,Z3353⟩,⟨⟨(R Z676 u46 46),(R Z4674 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1393 u123 123),Z5567,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6703 u52 52),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z914 u90 90) u114 114),Z5066,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u65 Z1689 65),(R Z5715 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,(R Z7025 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z319 71),(R Z4231 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1072,(R Z5229 u114 114),Z1072,Z1072⟩,⟨Z1921,Z6030,Z1921,Z1921⟩,⟨Z2920,Z7599,Z2920,Z2920⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4476 u100 100),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1221,Z5469,Z1221,Z1221⟩,⟨(R Z2082 u100 100),Z6402,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3425⟩,⟨⟨(R u7 Z714 7),(R Z4715 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1461,(R Z5594 u100 100),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z6807,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3661⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,⟨Z954,Z5108,Z954,Z954⟩,⟨Z1756,(R (R Z5777 u114 114) u124 124),Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u55 55),Z7233,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩⟩,⟨⟨(R u7 Z336 7),Z4332,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,Z5264,Z1103,Z1103⟩,⟨Z1963,(R Z6095 u52 52),Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z7799,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4531 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5504 u124 124),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,Z3470⟩,⟨⟨(R u71 Z751 71),Z4926,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u62 (R u26 Z1507 26) 62),(R Z5632 u114 114),(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,⟨(R u127 Z2435 127),(R Z6876 u52 52),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,Z4980,Z800,Z800⟩,⟨(R u127 Z1586 127),(R Z5664 u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2498,Z6912,Z2498,Z2498⟩⟩,⟨⟨Z268,Z4132,Z268,Z268⟩,⟨Z1002,(R Z5151 u114 114),Z1002,Z1002⟩,⟨Z1823,(R (R Z5858 u114 114) u124 124),Z1823,Z1823⟩,⟨(R u127 (R u119 Z2853 119) 127),(R Z7341 u52 52),(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨Z387,Z4403,Z387,Z387⟩,⟨(R u71 Z1158 71),(R Z5431 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z6238,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3319⟩,⟨⟨Z644,Z4635,Z644,Z644⟩,⟨(R u28 Z1347 28),Z5535,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u107 Z2230 107),Z6638,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R Z5036 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1630 u64 64),(R (R Z5691 u100 100) u124 124),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6975,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z4199,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1038,(R Z5210 u100 100),Z1038,Z1038⟩,⟨Z1888,Z5974,Z1888,Z1888⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z7507,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),Z4451,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1204,(R Z5450 u100 100),Z1204,Z1204⟩,⟨Z2058,(R Z6343 u52 52),Z2058,Z2058⟩,Z3372⟩,⟨⟨Z680,(R Z4680 u114 114),Z680,Z680⟩,⟨(R u28 Z1401 28),(R Z5573 u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u76 Z2281 76),Z6725,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,Z5089,Z924,Z924⟩,⟨(R u65 Z1698 65),(R Z5736 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u119 Z2651 119),Z7064,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u71 Z324 71),Z4243,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,Z5240,Z1076,Z1076⟩,⟨Z1925,Z6042,Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z7639,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4489 u100 100) u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1225,Z5484,Z1225,Z1225⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6422,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3443⟩,⟨⟨(R u7 Z722 7),(R Z4724 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1471,Z5600,Z1471,Z1471⟩,⟨(R Z2347 u125 125),Z6833,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3674⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4072,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z968,(R Z5115 u100 100),Z968,Z968⟩,⟨(R (R Z1762 u100 100) u114 114),Z5818,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u119 Z2748 119),Z7278,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u7 Z340 7),Z4344,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,Z5285,Z1114,Z1114⟩,⟨(R Z1972 u110 110),Z6126,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7810 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4548 u124 124),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u121 Z1274 121),Z5511,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6522,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3500⟩,⟨⟨(R Z779 u12 12),Z4952,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u62 Z1515 62),(R Z5638 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u107 Z2440 107),Z6886,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z785 76),Z4958,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1553,(R Z5645 u124 124),Z1553,Z1553⟩,⟨Z2454,Z6892,Z2454,Z2454⟩⟩,⟨⟨Z194,Z4095,Z194,Z194⟩,⟨Z973,Z5123,Z973,Z973⟩,⟨Z1788,(R (R Z5826 u114 114) u124 124),Z1788,Z1788⟩,⟨(R u119 Z2761 119),Z7314,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 Z361 71),Z4356,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1124 u94 94),(R (R Z5301 u114 114) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1981 7),(R Z6162 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7828 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z609,(R Z4567 u114 114),Z609,Z609⟩,⟨(R Z1282 u90 90),Z5518,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2186,Z6582,Z2186,Z2186⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z808,Z4987,Z808,Z808⟩,⟨(R u127 Z1594 127),(R Z5669 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6926,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z288,Z4159,Z288,Z288⟩,⟨Z1012,Z5173,Z1012,Z1012⟩,⟨Z1833,Z5883,Z1833,Z1833⟩,⟨(R u119 Z2858 119),Z7384,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4423 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R Z5437 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z6271,Z2030,Z2030⟩,Z3327⟩,⟨⟨Z651,(R Z4652 u114 114),Z651,Z651⟩,⟨Z1378,(R Z5545 u114 114),Z1378,Z1378⟩,⟨(R (R u107 Z2240 107) u123 123),Z6674,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z879 26),(R Z5052 u124 124),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5698 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2629,Z6986,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z310 7),Z4211,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1050,(R Z5216 u114 114),Z1050,Z1050⟩,⟨Z1900,Z5998,Z1900,Z1900⟩,⟨(R u119 Z2907 119),(R Z7520 u52 52),(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4463 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1210,(R Z5458 u114 114),Z1210,Z1210⟩,⟨Z2072,Z6374,Z2072,Z2072⟩,Z3384⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4688 u114 114) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 Z1412 28),(R Z5584 u124 124),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2318 u46 46),Z6757,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3914,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z941,(R Z5096 u114 114),Z941,Z941⟩,⟨Z1720,(R Z5750 u124 124),Z1720,Z1720⟩,⟨Z2699,Z7145,Z2699,Z2699⟩⟩,⟨⟨(R u71 Z329 71),Z4318,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,(R Z5250 u100 100),Z1082,Z1082⟩,⟨(R (R Z1948 u46 46) u54 54),Z6070,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7675,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4499 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1230,Z5491,Z1230,Z1230⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6462,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3451⟩,⟨⟨(R u71 Z739 71),(R Z4909 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1490,(R Z5606 u124 124),Z1490,Z1490⟩,⟨(R (R Z2426 u43 43) u63 63),Z6859,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z791 76),Z4963,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1576 u63 63),(R Z5655 u100 100),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2472,Z6896,Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4111,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z981 28),(R (R Z5132 u100 100) u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u107 Z1802 107),(R Z5838 u114 114),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 Z2806 126),(R Z7330 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4364 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,(R Z5419 u100 100),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z6190,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z3183 62)⟩,⟨⟨Z625,(R Z4582 u124 124),Z625,Z625⟩,⟨(R u28 (R u26 Z1300 26) 28),(R Z5524 u100 100),(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨(R u107 Z2217 107),Z6610,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R Z4995 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1600,(R Z5682 u100 100),Z1600,Z1600⟩,⟨(R u57 Z2518 57),Z6940,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z292,(R Z4168 u114 114),Z292,Z292⟩,⟨Z1019,(R (R Z5181 u114 114) u124 124),Z1019,Z1019⟩,⟨(R Z1844 u52 52),Z5935,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u119 Z2864 119),Z7428,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u65 Z430 65),Z4439,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5441 u124 124),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2042,Z6306,Z2042,Z2042⟩,Z3341⟩,⟨⟨Z657,(R Z4666 u124 124),Z657,Z657⟩,⟨(R (R Z1390 u92 92) u123 123),Z5562,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2254,(R Z6694 u52 52),Z2254,Z2254⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z911 u90 90),Z5060,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u1 Z1666 1),(R (R Z5703 u100 100) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2637 u52 52),Z7011,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4227,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1056,(R Z5223 u100 100),Z1056,Z1056⟩,⟨Z1914,Z6014,Z1914,Z1914⟩,⟨(R u119 Z2914 119),(R Z7576 u52 52),(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4472 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1217,Z5466,Z1217,Z1217⟩,⟨(R Z2079 u100 100),Z6390,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3390⟩,⟨⟨(R u7 Z707 7),(R Z4704 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1453,(R Z5591 u100 100),Z1453,Z1453⟩,⟨Z2334,Z6795,Z2334,Z2334⟩,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4050,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,Z5102,Z948,Z948⟩,⟨Z1729,Z5769,Z1729,Z1729⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z7165 u52 52),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4324 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1100 u54 54),(R (R Z5256 u100 100) u124 124),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1956,Z6083,Z1956,Z1956⟩,⟨(R u121 Z2951 121),Z7720,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4506 u100 100) u124 124),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1234,(R (R Z5497 u114 114) u124 124),Z1234,Z1234⟩,⟨Z2136,(R Z6486 u52 52),Z2136,Z2136⟩,Z3456⟩,⟨⟨(R u71 Z746 71),Z4923,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5625,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 Z2432 107),(R Z6867 u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z797 76),(R Z4973 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u127 Z1583 127),(R Z5659 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6901,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4123,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z997,(R Z5142 u114 114),Z997,Z997⟩,⟨Z1819,(R Z5850 u124 124),Z1819,Z1819⟩,⟨(R u126 Z2818 126),Z7337,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4396,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z5427,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z6214,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨Z632,Z4624,Z632,Z632⟩,⟨Z1341,(R Z5528 u100 100),Z1341,Z1341⟩,⟨(R u107 Z2224 107),(R Z6622 u52 52),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R Z5010 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,(R (R Z5687 u100 100) u114 114),Z1614,Z1614⟩,⟨(R u121 Z2550 121),(R Z6957 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z296,(R Z4184 u124 124),Z296,Z296⟩,⟨Z1023,(R Z5190 u124 124),Z1023,Z1023⟩,⟨Z1876,Z5962,Z1876,Z1876⟩,⟨(R u127 (R u119 Z2869 119) 127),Z7495,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z447,(R Z4446 u114 114),Z447,Z447⟩,⟨Z1197,(R Z5447 u100 100),Z1197,Z1197⟩,⟨Z2052,Z6334,Z2052,Z2052⟩,Z3355⟩,⟨⟨(R Z677 u46 46),(R Z4675 u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 (R u26 Z1395 26) 28),Z5568,(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨(R u107 Z2269 107),Z6713,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z5070,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u65 Z1692 65),(R Z5730 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u119 Z2645 119),(R Z7029 u52 52),(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4232 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1073,(R Z5233 u124 124),Z1073,Z1073⟩,⟨Z1922,Z6031,Z1922,Z1922⟩,⟨Z2923,Z7607,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z520 76),(R Z4484 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1222,Z5470,Z1222,Z1222⟩,⟨Z2083,Z6406,Z2083,Z2083⟩,Z3427⟩,⟨⟨(R u7 Z716 7),(R Z4716 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1464,(R Z5595 u100 100),Z1464,Z1464⟩,⟨(R (R Z2344 u110 110) u125 125),Z6812,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3663⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4064,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z958,(R Z5109 u114 114),Z958,Z958⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5781 u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2741 u54 54) u55 55),Z7266,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩⟩,⟨⟨(R u7 Z337 7),Z4338,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R Z5266 u124 124),Z1105,Z1105⟩,⟨Z1966,Z6110,Z1966,Z1966⟩,⟨(R u121 Z2962 121),(R Z7801 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4535,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u57 Z1248 57),(R Z5506 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6510,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3471⟩,⟨⟨Z754,Z4927,Z754,Z754⟩,⟨(R u62 Z1509 62),Z5633,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u127 Z2437 127),(R Z6879 u52 52),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z801 76),Z4981,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u127 Z1588 127),(R Z5665 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6918,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z269,Z4136,Z269,Z269⟩,⟨Z1003,Z5154,Z1003,Z1003⟩,⟨Z1825,(R (R Z5860 u114 114) u124 124),Z1825,Z1825⟩,⟨(R u119 Z2854 119),Z7366,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u1 Z389 1),Z4407,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z5432,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6247,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3321⟩,⟨⟨Z646,(R Z4642 u124 124),Z646,Z646⟩,⟨(R u28 Z1349 28),(R Z5536 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u107 Z2233 107),(R Z6646 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z5037,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1640,(R (R Z5693 u100 100) u114 114),Z1640,Z1640⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6976,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z4200,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1041,Z5211,Z1041,Z1041⟩,⟨Z1894,Z5978,Z1894,Z1894⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z7508,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),Z4452,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1205,(R Z5451 u100 100),Z1205,Z1205⟩,⟨Z2059,Z6350,Z2059,Z2059⟩,Z3373⟩,⟨⟨Z683,(R Z4683 u114 114),Z683,Z683⟩,⟨(R u28 Z1403 28),(R Z5574 u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2295,Z6726,Z2295,Z2295⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R Z5090 u100 100),Z926,Z926⟩,⟨(R u65 Z1700 65),(R Z5738 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u119 Z2652 119),Z7068,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4246 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1077,(R Z5241 u114 114),Z1077,Z1077⟩,⟨Z1928,Z6046,Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z7661,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z4491 u100 100) u114 114),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1226,(R Z5486 u124 124),Z1226,Z1226⟩,⟨(R u121 Z2115 121),Z6430,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3445⟩,⟨⟨(R u7 Z723 7),Z4904,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1472,Z5601,Z1472,Z1472⟩,⟨Z2401,(R Z6837 u52 52),Z2401,Z2401⟩,Z3675⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4076 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z969,Z5116,Z969,Z969⟩,⟨(R Z1763 u114 114),Z5819,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u119 Z2749 119),Z7293,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4347 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1115,(R Z5290 u124 124),Z1115,Z1115⟩,⟨(R Z1974 u110 110),Z6138,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3020 57),(R Z7813 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4559,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u121 Z1276 121),Z5513,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6526 u52 52),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R Z780 u12 12),Z4953,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u62 Z1516 62),(R Z5639 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u127 Z2441 127),Z6887,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,Z4959,Z787,Z787⟩,⟨Z1554,(R Z5648 u124 124),Z1554,Z1554⟩,⟨Z2459,Z6893,Z2459,Z2459⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4096,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z975 28),(R Z5125 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1789 u43 43),(R Z5830 u124 124),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2764,Z7320,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z362 71),Z4360,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1126 u94 94),(R Z5305 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1984 7),Z6174,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7844 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z615,Z4570,Z615,Z615⟩,⟨(R u28 (R u26 Z1289 26) 28),(R Z5519 u124 124),(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨(R Z2187 u110 110),Z6586,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R Z4989 u124 124),Z811,Z811⟩,⟨(R u127 Z1595 127),(R (R Z5670 u100 100) u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2507,Z6927,Z2507,Z2507⟩⟩,⟨⟨Z289,Z4163,Z289,Z289⟩,⟨Z1015,Z5174,Z1015,Z1015⟩,⟨Z1836,Z5895,Z1836,Z1836⟩,⟨(R u127 (R u119 Z2859 119) 127),(R Z7390 u52 52),(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4424 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5438,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2035,Z6275,Z2035,Z2035⟩,Z3331⟩,⟨⟨Z652,Z4655,Z652,Z652⟩,⟨Z1381,Z5547,Z1381,Z1381⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6682 u52 52),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z882 26),(R Z5054 u124 124),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5699 u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2633,Z6987,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z312 7),Z4212,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1051,Z5219,Z1051,Z1051⟩,⟨Z1902,Z6002,Z1902,Z1902⟩,⟨(R u119 Z2908 119),Z7541,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4464 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1212,Z5459,Z1212,Z1212⟩,⟨Z2076,Z6382,Z2076,Z2076⟩,Z3385⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4695,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1447,(R Z5587 u100 100),Z1447,Z1447⟩,⟨(R Z2319 u46 46),Z6767,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3927 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z5097,Z942,Z942⟩,⟨Z1723,Z5764,Z1723,Z1723⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z7147,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z330 71),Z4319,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1087,(R Z5251 u100 100),Z1087,Z1087⟩,⟨(R (R Z1949 u46 46) u54 54),Z6074,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z7707,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4500 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1231,(R Z5492 u124 124),Z1231,Z1231⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6466,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3452⟩,⟨⟨(R u71 Z740 71),(R Z4915 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5610,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6861 u52 52),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z794,(R Z4964 u124 124),Z794,Z794⟩,⟨(R Z1578 u63 63),(R Z5656 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6897,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4114 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R Z5134 u100 100),Z982,Z982⟩,⟨(R u107 Z1805 107),(R (R Z5841 u114 114) u124 124),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2807 126),Z7332,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4376 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),Z5423,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6198,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨Z628,(R Z4583 u124 124),Z628,Z628⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5525 u100 100),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R u107 Z2219 107),Z6611,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R Z4996 u100 100) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1606,(R Z5683 u100 100),Z1606,Z1606⟩,⟨(R u121 Z2544 121),Z6947,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z293,Z4172,Z293,Z293⟩,⟨(R Z1020 u92 92),Z5184,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1871,(R Z5947 u52 52),Z1871,Z1871⟩,⟨(R u127 (R u119 Z2865 119) 127),(R Z7466 u52 52),(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4442,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R Z5443 u100 100),Z1182,Z1182⟩,⟨Z2044,Z6318,Z2044,Z2044⟩,Z3351⟩,⟨⟨Z663,(R Z4667 u124 124),Z663,Z663⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5564 u124 124),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2256,(R Z6695 u52 52),Z2256,Z2256⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z912 u90 90) u114 114),(R Z5061 u100 100),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R u1 Z1672 1),(R (R Z5705 u100 100) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u119 Z2640 119),Z7012,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u7 Z317 7),Z4228,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1058,Z5224,Z1058,Z1058⟩,⟨Z1919,Z6018,Z1919,Z1919⟩,⟨Z2916,Z7582,Z2916,Z2916⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4473 u100 100),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1219,(R Z5467 u114 114),Z1219,Z1219⟩,⟨Z2080,(R Z6394 u52 52),Z2080,Z2080⟩,Z3422⟩,⟨⟨(R u7 Z710 7),Z4711,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1455,(R (R Z5592 u100 100) u114 114),Z1455,Z1455⟩,⟨Z2336,Z6800,Z2336,Z2336⟩,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4055,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,Z5104,Z950,Z950⟩,⟨Z1731,Z5770,Z1731,Z1731⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z7200 u52 52),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z334,Z4328,Z334,Z334⟩,⟨(R Z1101 u54 54),Z5261,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1957,Z6086,Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R Z7774 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4508 u100 100) u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1235,(R Z5501 u124 124),Z1235,Z1235⟩,⟨Z2138,Z6498,Z2138,Z2138⟩,Z3458⟩,⟨⟨(R u71 Z748 71),Z4924,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1499 u125 125),(R Z5626 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6869,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,(R Z4977 u124 124),Z798,Z798⟩,⟨Z1584,(R Z5660 u100 100),Z1584,Z1584⟩,⟨Z2485,Z6909,Z2485,Z2485⟩⟩,⟨⟨Z247,Z4124,Z247,Z247⟩,⟨Z999,Z5143,Z999,Z999⟩,⟨Z1820,(R Z5854 u114 114),Z1820,Z1820⟩,⟨(R Z2821 u114 114),Z7338,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4399 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z5428,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z6226 u52 52),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z635,(R Z4627 u114 114),Z635,Z635⟩,⟨(R u28 Z1343 28),(R Z5529 u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u107 Z2226 107),Z6630,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3546⟩⟩,⟨⟨⟨Z35,Z3827,Z35,Z35⟩,⟨(R u65 Z849 65),(R Z5019 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u28 Z1617 28),(R Z5688 u100 100),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u121 Z2551 121),Z6965,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z297,Z4194,Z297,Z297⟩,⟨Z1028,Z5208,Z1028,Z1028⟩,⟨Z1879,Z5966,Z1879,Z1879⟩,⟨(R u119 Z2874 119),(R Z7499 u52 52),(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4447 u114 114),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1200,(R (R Z5448 u100 100) u114 114),Z1200,Z1200⟩,⟨Z2053,Z6338,Z2053,Z2053⟩,Z3357⟩,⟨⟨(R Z678 u46 46),(R Z4676 u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 (R u26 Z1396 26) 28),Z5569,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6719,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z916 u90 90) u114 114),(R Z5071 u124 124),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u65 Z1694 65),(R Z5732 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u119 Z2646 119),Z7048,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u71 Z321 71),Z4235,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1074,(R Z5235 u100 100),Z1074,Z1074⟩,⟨Z1923,Z6038,Z1923,Z1923⟩,⟨(R Z2930 u128 128),(R Z7610 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4487 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1223,(R Z5471 u124 124),Z1223,Z1223⟩,⟨(R u57 Z2089 57),Z6414,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3428⟩,⟨⟨(R u7 Z719 7),(R Z4722 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1469,(R (R Z5596 u100 100) u124 124),Z1469,Z1469⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6816 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3670⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4068,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z964,Z5111,Z964,Z964⟩,⟨(R Z1760 u100 100),(R Z5784 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2743 u54 54) u55 55),Z7267,(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩⟩,⟨⟨(R u7 Z338 7),Z4340,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,Z5270,Z1108,Z1108⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨(R u121 Z2963 121),(R Z7806 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4539,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u57 Z1253 57),(R Z5509 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6514,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3472⟩,⟨⟨Z758,(R Z4931 u114 114),Z758,Z758⟩,⟨(R u62 Z1510 62),Z5634,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u107 Z2438 107),Z6884,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z802 76),Z4983,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u127 Z1589 127),(R (R Z5666 u100 100) u114 114),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6919,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z270,Z4140,Z270,Z270⟩,⟨Z1006,(R Z5155 u124 124),Z1006,Z1006⟩,⟨Z1827,(R Z5864 u124 124),Z1827,Z1827⟩,⟨(R u119 Z2855 119),(R Z7375 u52 52),(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u1 Z398 1),Z4408,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),Z5433,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z6250,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3322⟩,⟨⟨Z647,(R Z4643 u124 124),Z647,Z647⟩,⟨Z1352,(R Z5540 u124 124),Z1352,Z1352⟩,⟨(R (R u107 Z2236 107) u123 123),Z6654,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R Z5040 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5694 u100 100) u114 114),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6977,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z4203,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,Z5212,Z1044,Z1044⟩,⟨Z1897,Z5982,Z1897,Z1897⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z7509,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4454,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1206,(R (R Z5452 u100 100) u124 124),Z1206,Z1206⟩,⟨Z2064,Z6358,Z2064,Z2064⟩,Z3375⟩,⟨⟨Z689,(R Z4684 u114 114),Z689,Z689⟩,⟨(R u28 (R u26 Z1405 26) 28),(R (R Z5575 u114 114) u124 124),(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,⟨Z2310,Z6740,Z2310,Z2310⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,Z5091,Z935,Z935⟩,⟨(R u65 Z1703 65),(R (R Z5741 u114 114) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z7101,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z326 71),(R Z4247 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1078,(R Z5245 u124 124),Z1078,Z1078⟩,⟨Z1931,Z6050,Z1931,Z1931⟩,⟨(R u57 Z2942 57),Z7662,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z4492 u100 100) u114 114),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1227,(R Z5488 u114 114),Z1227,Z1227⟩,⟨(R u121 Z2117 121),Z6434,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3446⟩,⟨⟨(R u7 Z725 7),Z4906,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1484,(R Z5602 u114 114),Z1484,Z1484⟩,⟨Z2403,Z6856,Z2403,Z2403⟩,Z3677⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4080,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z970,Z5117,Z970,Z970⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5821 u124 124),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2755,Z7303,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z342 7),(R Z4348 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1118,(R Z5292 u114 114),Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z6142,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3022 57),(R Z7815 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4560,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u121 Z1277 121),Z5514,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,(R Z6527 u52 52),Z2177,Z2177⟩,Z3503⟩,⟨⟨(R Z781 u12 12),(R Z4954 u100 100),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u62 (R u26 Z1518 26) 62),(R Z5640 u114 114),(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,⟨(R u127 Z2443 127),Z6888,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z788,(R Z4960 u114 114),Z788,Z788⟩,⟨Z1565,(R Z5650 u124 124),Z1565,Z1565⟩,⟨Z2461,Z6894,Z2461,Z2461⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4103,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,(R Z5127 u100 100),Z976,Z976⟩,⟨(R Z1790 u43 43),(R Z5833 u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2770 u125 125),Z7326,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4362 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1127 u94 94),(R Z5308 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1986 7),Z6178,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z618,Z4571,Z618,Z618⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5521 u100 100),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R Z2188 u110 110),(R Z6594 u52 52),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4992 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1597 127),(R Z5680 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2509 57),Z6928,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z290,Z4164,Z290,Z290⟩,⟨(R Z1017 u92 92),(R Z5176 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1839 u52 52),Z5899,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z7399,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4428,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),Z5439,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2038,(R Z6286 u52 52),Z2038,Z2038⟩,Z3335⟩,⟨⟨Z653,Z4659,Z653,Z653⟩,⟨Z1384,(R Z5549 u124 124),Z1384,Z1384⟩,⟨Z2242,(R Z6683 u52 52),Z2242,Z2242⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z891,Z5058,Z891,Z891⟩,⟨Z1659,(R (R Z5700 u100 100) u124 124),Z1659,Z1659⟩,⟨(R (R Z2634 u52 52) u55 55),Z6988,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z314 7),Z4215,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1053,(R Z5220 u124 124),Z1053,Z1053⟩,⟨Z1903,Z6006,Z1903,Z1903⟩,⟨(R u119 Z2910 119),(R Z7544 u52 52),(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4469 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1213,Z5461,Z1213,Z1213⟩,⟨(R Z2077 u100 100),Z6383,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3386⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4699,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1449,(R Z5588 u100 100),Z1449,Z1449⟩,⟨(R Z2320 u46 46),Z6775,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3947,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z5099,Z943,Z943⟩,⟨Z1724,(R Z5766 u124 124),Z1724,Z1724⟩,⟨(R (R Z2714 u114 114) u124 124),Z7153,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z331 71),Z4320,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,(R (R Z5252 u100 100) u114 114),Z1088,Z1088⟩,⟨(R (R Z1950 u46 46) u54 54),Z6079,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7710 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4503 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1232,(R Z5494 u114 114),Z1232,Z1232⟩,⟨(R u121 Z2126 121),Z6471,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3454⟩,⟨⟨(R u71 Z742 71),(R Z4919 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5611 u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u107 Z2428 107),Z6864,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z795 76),Z4966,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1579 u63 63),(R (R Z5657 u100 100) u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6898,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4115 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z984 28),(R (R Z5136 u100 100) u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u107 Z1808 107),(R Z5845 u124 124),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2812 126),Z7335,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4392,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),Z5424,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z6202,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3204 126)⟩,⟨⟨Z629,(R Z4584 u124 124),Z629,Z629⟩,⟨(R u26 Z1305 26),(R (R Z5526 u100 100) u114 114),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u107 Z2220 107),Z6614,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z4997 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1611 28),(R Z5684 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 Z2547 121),Z6953,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z294,Z4180,Z294,Z294⟩,⟨(R Z1021 u92 92),(R Z5185 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1873,Z5954,Z1873,Z1873⟩,⟨(R u127 (R u119 Z2866 119) 127),(R Z7481 u52 52),(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z436,Z4443,Z436,Z436⟩,⟨Z1193,(R Z5444 u100 100),Z1193,Z1193⟩,⟨Z2047,Z6322,Z2047,Z2047⟩,Z3352⟩,⟨⟨(R Z675 u46 46),(R Z4668 u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5566 u114 114),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2259,(R Z6702 u52 52),Z2259,Z2259⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z913 u114 114),Z5062,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u1 Z1674 1),Z5714,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2642,(R Z7014 u52 52),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z318 71),(R Z4230 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1070,Z5227,Z1070,Z1070⟩,⟨Z1920,(R Z6022 u52 52),Z1920,Z1920⟩,⟨Z2917,(R Z7586 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4475 u100 100),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1220,Z5468,Z1220,Z1220⟩,⟨(R Z2081 u100 100),(R Z6395 u52 52),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3424⟩,⟨⟨(R u7 Z713 7),(R Z4714 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1459,(R Z5593 u100 100),Z1459,Z1459⟩,⟨Z2339,(R Z6804 u52 52),Z2339,Z2339⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4056,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z5105,Z952,Z952⟩,⟨Z1743,(R Z5772 u124 124),Z1743,Z1743⟩,⟨Z2719,Z7232,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z335 7),Z4330,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1102 u54 54),Z5263,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1962,(R Z6094 u52 52),Z1962,Z1962⟩,⟨(R u121 Z2953 121),Z7798,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z583 76),Z4528,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5503,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2145,Z6502,Z2145,Z2145⟩,Z3469⟩,⟨⟨(R u71 Z749 71),(R Z4925 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u62 Z1504 62),(R Z5630 u124 124),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u107 Z2434 107),Z6874,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,(R Z4979 u100 100),Z799,Z799⟩,⟨Z1585,(R (R Z5661 u100 100) u124 124),Z1585,Z1585⟩,⟨Z2489,Z6911,Z2489,Z2489⟩⟩,⟨⟨Z267,Z4130,Z267,Z267⟩,⟨Z1000,(R Z5146 u124 124),Z1000,Z1000⟩,⟨Z1822,(R (R Z5855 u114 114) u124 124),Z1822,Z1822⟩,⟨(R u119 Z2852 119),Z7339,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z386,(R Z4400 u114 114),Z386,Z386⟩,⟨(R u7 Z1146 7),(R Z5429 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6234,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3318⟩,⟨⟨Z641,Z4631,Z641,Z641⟩,⟨(R u28 Z1346 28),(R (R Z5530 u100 100) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u107 Z2228 107),Z6634,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z5034 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u28 Z1623 28),(R Z5689 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2556 u114 114),Z6974,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z298,Z4196,Z298,Z298⟩,⟨Z1032,Z5209,Z1032,Z1032⟩,⟨Z1885,Z5970,Z1885,Z1885⟩,⟨Z2878,Z7506,Z2878,Z2878⟩⟩,⟨⟨Z458,(R Z4448 u114 114),Z458,Z458⟩,⟨Z1203,(R Z5449 u100 100),Z1203,Z1203⟩,⟨Z2055,(R Z6342 u52 52),Z2055,Z2055⟩,Z3359⟩,⟨⟨Z679,(R Z4679 u114 114),Z679,Z679⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5570 u124 124),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6723,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z5088,Z917,Z917⟩,⟨(R u65 Z1695 65),Z5733,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2649,Z7054,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z322 71),Z4239,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1075,Z5237,Z1075,Z1075⟩,⟨Z1924,Z6039,Z1924,Z1924⟩,⟨(R u57 Z2938 57),(R Z7621 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4488 u100 100),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1224,(R Z5482 u114 114),Z1224,Z1224⟩,⟨(R u57 Z2102 57),Z6418,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3430⟩,⟨⟨(R u7 Z720 7),(R Z4723 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1470,Z5598,Z1470,Z1470⟩,⟨(R (R Z2346 u110 110) u125 125),Z6823,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3671⟩⟩,⟨⟨⟨Z164,Z4070,Z164,Z164⟩,⟨Z966,(R Z5113 u124 124),Z966,Z966⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5786 u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2744 u54 54),(R Z7270 u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z339 7),Z4342,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1112,(R Z5275 u124 124),Z1112,Z1112⟩,⟨(R Z1971 u110 110),Z6122,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7808,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4547 u124 124),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u57 Z1254 57),Z5510,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2160 u58 58),Z6518,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3498⟩,⟨⟨Z774,(R Z4935 u124 124),Z774,Z774⟩,⟨(R u62 (R u26 Z1513 26) 62),(R Z5636 u124 124),(R u62 (R u26 Z1513 26) 62),(R u62 (R u26 Z1513 26) 62)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6885,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z803 76),Z4984,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1591,(R Z5667 u100 100),Z1591,Z1591⟩,⟨(R (R Z2504 u110 110) u128 128),Z6920,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z284,Z4148,Z284,Z284⟩,⟨Z1008,(R Z5170 u124 124),Z1008,Z1008⟩,⟨Z1829,(R Z5866 u124 124),Z1829,Z1829⟩,⟨(R u127 (R u119 Z2856 119) 127),Z7379,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4415 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5435,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6262,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3323⟩,⟨⟨Z649,(R Z4644 u124 124),Z649,Z649⟩,⟨Z1358,Z5543,Z1358,Z1358⟩,⟨(R (R u107 Z2238 107) u123 123),Z6662,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R (R Z5045 u114 114) u124 124),Z864,Z864⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5695 u100 100) u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6978,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z4204,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1046,Z5214,Z1046,Z1046⟩,⟨Z1898,Z5986,Z1898,Z1898⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7516,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4455,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1207,Z5454,Z1207,Z1207⟩,⟨Z2070,Z6366,Z2070,Z2070⟩,Z3380⟩,⟨⟨(R Z699 u94 94),(R (R Z4686 u114 114) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 (R u26 Z1407 26) 28),(R Z5579 u124 124),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨Z2313,Z6741,Z2313,Z2313⟩,Z3642⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,⟨Z938,Z5092,Z938,Z938⟩,⟨Z1712,(R Z5745 u124 124),Z1712,Z1712⟩,⟨(R u119 Z2658 119),Z7102,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4248 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,(R Z5247 u100 100),Z1079,Z1079⟩,⟨Z1937,Z6054,Z1937,Z1937⟩,⟨(R u57 Z2943 57),(R Z7665 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4494 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1228,Z5489,Z1228,Z1228⟩,⟨(R u121 Z2119 121),(R Z6442 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3447⟩,⟨⟨(R u71 Z733 71),Z4907,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1485,Z5603,Z1485,Z1485⟩,⟨(R Z2423 u43 43),Z6857,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3679⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4084,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z971,Z5120,Z971,Z971⟩,⟨Z1765,(R Z5824 u114 114),Z1765,Z1765⟩,⟨(R u119 Z2757 119),Z7308,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u7 Z343 7),Z4352,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1121,Z5294,Z1121,Z1121⟩,⟨(R Z1976 u110 110),Z6150,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3033 57),Z7823,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4563,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u121 Z1279 121),(R Z5515 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u110 110),Z6570,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3505⟩,⟨⟨(R Z783 u12 12),Z4955,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u62 (R u26 Z1519 26) 62),(R (R Z5641 u114 114) u124 124),(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6889,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34201 ok34201)
