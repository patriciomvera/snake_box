import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s22155 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837764096744439852) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 6051207673089068548108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 44535388872717) (lf 3195173)) (node (node (lf 352267) (lf 8486367067296275890234) (lf 352267) (lf 352267)) (node (lf 132503030833297) (lf 855765297221861396) (lf 132503030833297) (lf 132503030833297)) (lf 2089119) (lf 3342673)) (node (node (lf 1220629) (lf 131949449314390) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 7305649328194964455450) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1957999) (lf 3539327)) (node (node (lf 1335331) (lf 7231799291609604079624) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 909834889216999492) (lf 13624729795) (lf 13624729795)) (lf 7986667575) (lf 9060679752))) (node (node (node (lf 1597573) (lf 1144008871808794668) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458404) (lf 792710503452639244) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 7449731143) (lf 3244337)) (node (node (lf 81605370723245044590002182) (lf 1144016568390189114) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 909828289731313684) (lf 12282388643) (lf 12282388643)) (lf 8634112179769926238370) (lf 3457381)) (node (node (lf 100615985488019) (lf 891787500862357512) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244535) (lf 891806189405683744) (lf 35738356244535) (lf 35738356244535)) (lf 140203773485263) (lf 131950455947288)) (node (node (lf 1351717) (lf 6125057697579801018376) (lf 1351717) (lf 1351717)) (lf 15369543813) (lf 17114783935) (lf 125352379449355))) (node (node (node (lf 4630618117) (lf 1053941276905127988) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 8781442889593360089100) (lf 3154468903) (lf 3154468903)) (lf 6107619411) (lf 3522875)) (node (node (lf 1187857) (lf 112158239719496) (lf 1187857) (lf 1187857)) (node (lf 12148056213) (lf 855766396733489174) (lf 12148056213) (lf 12148056213)) (lf 13208400242012121219142) (lf 3408241)) (node (node (lf 120407194820755) (lf 130854232694894) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200686117047) (lf 1071957877390688292) (lf 140200686117047) (lf 140200686117047)) (lf 16175186096) (lf 98965106901044)) (node (node (lf 15369281669) (lf 7010555456314998652936) (lf 15369281669) (lf 15369281669)) (lf 1035941177349128326) (lf 3211529) (lf 1144008871808172056))) (node (node (node (lf 188423) (lf 9371864823832450269238) (lf 188423) (lf 188423)) (node (lf 35737416622125) (lf 7305586274501646270484) (lf 35737416622125) (lf 35737416622125)) (lf 1540295949585891350) (lf 3293511)) (node (node (lf 1812111379) (lf 112158239801420) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 101165136740374) (lf 135802505322663) (lf 135802505322663)) (lf 16108011748) (lf 3539321)) (node (node (lf 2214846491) (lf 6493920521460625080328) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 8781505956480817807402) (lf 175926222913568) (lf 175926222913568)) (lf 1859763) (lf 102263910219834)) (node (node (lf 1450151) (lf 8781541966586139164680) (lf 1450151) (lf 1450151)) (lf 129206509478091) (lf 3227927) (lf 8053653528)))) (node (node (node (node (lf 155655) (lf 94566053642284) (lf 155655) (lf 155655)) (node (lf 129205167038635) (lf 7305586270103599759372) (lf 129205167038635) (lf 129205167038635)) (lf 1495239061920055308) (lf 3227943)) (node (node (lf 1400971) (lf 102262635036730) (lf 1400971) (lf 1400971)) (node (lf 8855301943827497320592) (lf 1071938082556870676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7181475939) (lf 3490135)) (node (node (lf 12147925139) (lf 1080983765390327898) (lf 12147925139) (lf 12147925139)) (node (lf 12550758555) (lf 7305676349792728727578) (lf 12550758555) (lf 12550758555)) (lf 62129856897071) (lf 9060679691)) (node (node (lf 3422871587) (lf 693629111553441800) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 111063023091786) (lf 15235375299) (lf 15235375299)) (lf 139654554501302) (lf 112159515148364))) (node (node (node (lf 1204363) (lf 864790090273521716) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 891789696731185164) (lf 97318390292645) (lf 97318390292645)) (lf 1695943) (lf 3424565)) (node (node (lf 1433745) (lf 918839885153534016) (lf 1433745) (lf 1433745)) (node (lf 6863008549520194945170) (lf 855765298430066708) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 13134604253569890156580) (lf 3408231)) (node (node (lf 819742003734659206) (lf 101164465954828) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956087) (lf 1071953475719790624) (lf 69823350956087) (lf 69823350956087)) (lf 9372026984762366017742) (lf 139647037456408)) (node (node (lf 55528894341157) (lf 7305649318299359805448) (lf 55528894341157) (lf 55528894341157)) (lf 56629748359235) (lf 3187075) (lf 126451891093515))) (node (node (node (lf 10000343173) (lf 837769592020877366) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 101164465651724) (lf 7449468967) (lf 7449468967)) (lf 1728707) (lf 3350935)) (node (node (lf 2214731785) (lf 126450683002952) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 6272631657866327261206) (lf 30239992635415) (lf 30239992635415)) (lf 16040911047) (lf 3539313)) (node (node (lf 981886983952621706) (lf 5682227753418909384712) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 140200551833775) (lf 7010555472807673069606) (lf 140200551833775) (lf 140200551833775)) (lf 958515) (lf 98964099989515)) (node (node (lf 10846928735012479320070) (lf 855785093397463048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 44535120437257) (lf 3326217) (lf 837769590141796376))) (node (node (node (lf 1237127) (lf 100063611895862) (lf 1237127) (lf 1237127)) (node (lf 62126769446957) (lf 6051225691885624573972) (lf 62126769446957) (lf 62126769446957)) (lf 50033349713947) (lf 3457353)) (node (node (lf 3422740499) (lf 1035940072535146572) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 882787995705966614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1630363545429098538) (lf 3391869)) (node (node (lf 4228112411) (lf 7305577260705321746440) (lf 4228112411) (lf 4228112411)) (node (lf 12953526449) (lf 101166881570864) (lf 12953526449) (lf 12953526449)) (lf 958565) (lf 102263642062906)) (node (node (lf 12416589989) (lf 6051198665889813790732) (lf 12416589989) (lf 12416589989)) (lf 120410416439491) (lf 3195163) (lf 119854821228568)))) (node (node (node (node (lf 286739) (lf 1080958476085805100) (lf 286739) (lf 286739)) (node (lf 8633913991695816810634) (lf 6272586616372495335436) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 112713499443340) (lf 3162411)) (node (node (lf 81000834017446539126980612) (lf 1144016568389910586) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 7305658332095684329492) (lf 3557187619) (lf 3557187619)) (lf 15504023779) (lf 3473755)) (node (node (lf 30238247673875) (lf 1144039658134372452) (lf 30238247673875) (lf 30238247673875)) (node (lf 1581243) (lf 7453376403172240179226) (lf 1581243) (lf 1581243)) (lf 140203907735787) (lf 9060286488)) (node (node (lf 12013838499) (lf 738665108095631368) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150531) (lf 8781541996272953114686) (lf 55530505150531) (lf 55530505150531)) (lf 25233924212) (lf 131950724382806))) (node (node (node (lf 1597587) (lf 98964100153396) (lf 1597587) (lf 1597587)) (node (lf 11879686285) (lf 828753600296828940) (lf 11879686285) (lf 11879686285)) (lf 62127843418185) (lf 3359031)) (node (node (lf 1695883) (lf 981890279936835648) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 909808493958610964) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 15369543845) (lf 3359083)) (node (node (lf 18143619751945) (lf 765694407877148694) (lf 18143619751945) (lf 18143619751945)) (node (lf 96111964126363120197550110) (lf 891817184522125344) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 9372026984762097385646) (lf 94567060389932)) (node (node (lf 10773348927598900822020) (lf 7010510420318724866056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 56630687948871) (lf 3318163) (lf 128651921129578))) (node (node (node (lf 11074117765) (lf 864791189785149494) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 8781541968785162420236) (lf 16040468655) (lf 16040468655)) (lf 1728709) (lf 3473729)) (node (node (lf 5436088337) (lf 119854821228616) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 828753600967917590) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131407143526567) (lf 3539315)) (node (node (lf 2214813709) (lf 6272523563778688778248) (lf 2214813709) (lf 2214813709)) (node (lf 9371810785588751548574) (lf 909828290939273254) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 811091) (lf 100064618528822)) (node (node (lf 12282290339) (lf 1071957875511640072) (lf 12282290339) (lf 12282290339)) (lf 1663051) (lf 3162383) (lf 864793387331960856))) (node (node (node (lf 9739988966106397196292) (lf 9371972910223507357750) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124826914795126800) (lf 828747003763834900) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1558295504352788506) (lf 3244363)) (node (node (lf 12013707411) (lf 1144026463994839116) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 765696601867157530) (lf 106115288719541) (lf 106115288719541)) (lf 131407411962027) (lf 3506557)) (node (node (lf 1302683) (lf 5682272789415183171592) (lf 1302683) (lf 1302683)) (node (lf 5570601027) (lf 882802289357127728) (lf 5570601027) (lf 5570601027)) (lf 8121147495) (lf 918839886428602432)) (node (node (lf 1351817) (lf 828743704692031500) (lf 1351817) (lf 1351817)) (lf 8634004080183119200394) (lf 3375389) (lf 126451891093528)))) (node (node (node (node (lf 1106053) (lf 1026915281094344748) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 7305604284502109274124) (lf 26941055131685) (lf 26941055131685)) (lf 5436465223) (lf 3457325)) (node (node (lf 7527046280383705464964) (lf 1035930176930496570) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 828755799856988180) (lf 12550840499) (lf 12550840499)) (lf 15772475619) (lf 3514795)) (node (node (lf 47832447000599) (lf 1080992561483350122) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581229) (lf 891803990382395424) (lf 1581229) (lf 1581229)) (lf 140203907735759) (lf 125353386082328)) (node (node (lf 15235080355) (lf 882780298318970888) (lf 15235080355) (lf 15235080355)) (lf 13758931139) (lf 1720444884563640382) (lf 1035947767908483083))) (node (node (node (lf 1409359877) (lf 98964100268084) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 828755799320117260) (lf 3288719403) (lf 3288719403)) (lf 101553901283135817486237712) (lf 3391803)) (node (node (lf 1433759) (lf 9371981922920320254016) (lf 1433759) (lf 1433759)) (node (lf 12148170917) (lf 828747003898052630) (lf 12148170917) (lf 12148170917)) (lf 61029808365607) (lf 3539307)) (node (node (lf 6107127827) (lf 101166210785318) (lf 6107127827) (lf 6107127827)) (node (lf 106115691405495) (lf 1071965570347876384) (lf 106115691405495) (lf 106115691405495)) (lf 202317723713616) (lf 94567060668460)) (node (node (lf 125905692565667) (lf 6494019600652427411464) (lf 125905692565667) (lf 125905692565667)) (lf 113263053914246) (lf 3482023) (lf 131950724448368))) (node (node (node (lf 13221798021) (lf 9371810780636921724982) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 6272568606372032331796) (lf 12819226791) (lf 12819226791)) (lf 14094467220) (lf 3227973)) (node (node (lf 11879456905) (lf 128650914381896) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 828759098526138390) (lf 101717107859607) (lf 101717107859607)) (lf 16175128805) (lf 3424633)) (node (node (lf 156132798840844) (lf 5682263782215928414216) (lf 156132798840844) (lf 156132798840844)) (node (lf 1581121) (lf 891803991053746214) (lf 1581121) (lf 1581121)) (lf 2023651) (lf 100064887242806)) (node (node (lf 8486322024707295297670) (lf 8781505937789120135176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 99739700883462732043010058) (lf 3293455) (lf 105561169854488))) (node (node (node (lf 9731907717) (lf 1080963974181027894) (lf 9731907717) (lf 9731907717)) (node (lf 16174686383) (lf 8781343814799604269076) (lf 16174686383) (lf 16174686383)) (lf 120410617757850) (lf 3490125)) (node (node (lf 14161207443) (lf 126451891093590) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897460) (lf 891797393312579610) (lf 105565532897460) (lf 105565532897460)) (lf 130857656139946) (lf 3408255)) (node (node (lf 2214846489) (lf 6272568599774962565128) (lf 2214846489) (lf 2214846489)) (node (lf 13356277955) (lf 891817192172601406) (lf 13356277955) (lf 13356277955)) (lf 8523800663) (lf 105562176946240)) (node (node (lf 828759099600830600) (lf 7453151215494289850380) (lf 828759099600830600) (lf 828759099600830600)) (lf 1679437) (lf 3178785) (lf 139646433427480))))) (node (node (node (node (node (lf 155653) (lf 864785691287486508) (lf 155653) (lf 155653)) (node (lf 90068884532267569981440010) (lf 6272568601973985820684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1495239061920104516) (lf 3227941)) (node (node (lf 614411) (lf 864793391090106426) (lf 614411) (lf 614411)) (node (lf 12953460881) (lf 882786895388737556) (lf 12953460881) (lf 12953460881)) (lf 139652608147614) (lf 3359063)) (node (node (lf 3556941843) (lf 139646433427542) (lf 3556941843) (lf 3556941843)) (node (lf 1414162721943142426) (lf 828753601236353050) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 62129856929895) (lf 9059893259)) (node (node (lf 2617548835) (lf 7305586267904576503816) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 107764488208452) (lf 14161600707) (lf 14161600707)) (lf 17114783975) (lf 112159246434380))) (node (node (node (lf 1204359) (lf 819754096281436212) (lf 1204359) (lf 1204359)) (node (lf 1351106279510458380) (lf 101164465258508) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 13893198023) (lf 3309873)) (node (node (lf 1187979) (lf 105558888218688) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 101165002522644) (lf 12282388627) (lf 12282388627)) (lf 1876069) (lf 3506533)) (node (node (lf 86871553228934) (lf 909801899371872264) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244527) (lf 891809487940616224) (lf 35738356244527) (lf 35738356244527)) (lf 140203773485231) (lf 9060679704)) (node (node (lf 29140078338083) (lf 6272631650169745866760) (lf 29140078338083) (lf 29140078338083)) (lf 1026932878448541828) (lf 17114718399) (lf 125353654681700))) (node (node (node (lf 2483200005) (lf 1080962874669400116) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 855785093665898508) (lf 4228243499) (lf 4228243499)) (lf 5839151171) (lf 3244351)) (node (node (lf 1140957193) (lf 1144026463994478664) (lf 1140957193) (lf 1140957193)) (node (lf 828761849185206420) (lf 882787994900365334) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040911075) (lf 3441009)) (node (node (lf 120409073868947) (lf 108859503542342) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117039) (lf 8781541981979301953572) (lf 140200686117039) (lf 140200686117039)) (lf 974965) (lf 981883683873701940)) (node (node (lf 125905692565637) (lf 7231916385199915925512) (lf 125905692565637) (lf 125905692565637)) (lf 44535120453701) (lf 3227913) (lf 98961818288152))) (node (node (node (lf 319495) (lf 1035927976699150390) (lf 319495) (lf 319495)) (node (lf 62125695688749) (lf 7453160227091591118868) (lf 62125695688749) (lf 62125695688749)) (lf 12618104419007622332438) (lf 3342663)) (node (node (lf 3422724115) (lf 1144026463994560588) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322647) (lf 1071957876451164182) (lf 135802505322647) (lf 135802505322647)) (lf 1925227) (lf 3187075)) (node (node (lf 2214846487) (lf 828743704423596040) (lf 2214846487) (lf 2214846487)) (node (lf 12953575609) (lf 8781541985277836836906) (lf 12953575609) (lf 12953575609)) (lf 1728691) (lf 981886982408585274)) (node (node (lf 12416508041) (lf 5534689831825006821388) (lf 12416508041) (lf 12416508041)) (lf 120410282221763) (lf 3277079) (lf 112158239719448)))) (node (node (node (node (lf 155659) (lf 1144008871808401452) (lf 155659) (lf 155659)) (node (lf 129204361715875) (lf 693631310576697356) (lf 129204361715875) (lf 129204361715875)) (lf 112713566560397) (lf 3260711)) (node (node (lf 1663115) (lf 918836586618650682) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 6272631656766815633428) (lf 1466419) (lf 1466419)) (lf 6778806339) (lf 3359067)) (node (node (lf 12147925125) (lf 1035953266674679908) (lf 12147925125) (lf 12147925125)) (node (lf 105015911276715) (lf 828759098794573850) (lf 105015911276715) (lf 105015911276715)) (lf 69826438324327) (lf 94567328481304)) (node (node (lf 6644097059) (lf 6125012661583527231496) (lf 6644097059) (lf 6644097059)) (node (lf 8338874188302428700867) (lf 7305793463174249873470) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 206716307161204) (lf 126452897726550))) (node (node (node (lf 1335435) (lf 864790092555223092) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 76971182915596) (lf 97318390292621) (lf 97318390292621)) (lf 16040714439) (lf 3473717)) (node (node (lf 1695889) (lf 1080969471202082880) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 7305793440084505690132) (lf 1482805) (lf 1482805)) (lf 1603345245796859940) (lf 3424615)) (node (node (lf 18143619768341) (lf 76973666336780) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956079) (lf 108863999754272) (lf 69823350956079) (lf 69823350956079)) (lf 9372026984762366017710) (lf 810742500255236140)) (node (node (lf 55528894275589) (lf 6272640657369000624136) (lf 55528894275589) (lf 55528894275589)) (lf 47834058006599) (lf 3195139) (lf 126453166309478))) (node (node (node (lf 11074084997) (lf 8412553067204515938358) (lf 11074084997) (lf 11074084997)) (node (lf 11879702699) (lf 1071957875780075532) (lf 11879702699) (lf 11879702699)) (lf 1728659) (lf 3375425)) (node (node (lf 3288473609) (lf 131948912230472) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 6493992586751244533782) (lf 34638307581975) (lf 34638307581975)) (lf 16040911015) (lf 3359091)) (node (node (lf 981886983751221386) (lf 630578716770140168) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551833759) (lf 855785095410728998) (lf 140200551833759) (lf 140200551833759)) (lf 974947) (lf 98965375615028)) (node (node (lf 10847144907794593103878) (lf 882806691161735176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1477224663142154308) (lf 3178765) (lf 864791188308672536))) (node (node (node (lf 1368199) (lf 1144014369366655030) (lf 1368199) (lf 1368199)) (node (lf 62125695672337) (lf 6125012668180596998164) (lf 62125695672337) (lf 62125695672337)) (lf 190221619183690) (lf 3490121)) (node (node (lf 5570224147) (lf 9371981929517390020684) (lf 5570224147) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 891795194960723990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1630363545428901930) (lf 3416479)) (node (node (lf 4228112407) (lf 7453151213295266594824) (lf 4228112407) (lf 4228112407)) (node (lf 106115624272048) (lf 1071957878195994672) (lf 106115624272048) (lf 106115624272048)) (lf 958517) (lf 102262634921995)) (node (node (lf 1450149) (lf 6124985642184786214924) (lf 1450149) (lf 1450149)) (lf 129206509461699) (lf 3244315) (lf 125352379449368)))) (node (node (node (node (lf 548883) (lf 94566053756972) (lf 548883) (lf 548883)) (node (lf 8633913990596238000266) (lf 6493947545257412608012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 13758922892) (lf 3195179)) (node (node (lf 112711552868493) (lf 981886981401952314) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557187603) (lf 747678907372978196) (lf 3557187603) (lf 3557187603)) (lf 15772459235) (lf 3490139)) (node (node (lf 47830433718291) (lf 1053968764695822438) (lf 47830433718291) (lf 47830433718291)) (node (lf 1532085) (lf 891797393983979546) (lf 1532085) (lf 1532085)) (lf 132507192090831) (lf 112159246352408)) (node (node (lf 15235063971) (lf 747672307484590088) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 1071961172301447230) (lf 55530505183301) (lf 55530505183301)) (lf 3113076) (lf 9060679766))) (node (node (node (lf 1597603) (lf 918833288083767348) (lf 1597603) (lf 1597603)) (node (lf 11611185293) (lf 7305658327697637818380) (lf 11611185293) (lf 11611185293)) (lf 44535388905489) (lf 3424567)) (node (node (lf 1302663) (lf 1026926276210622528) (lf 1302663) (lf 1302663)) (node (lf 11363716796102272647188) (lf 1071938082557263892) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 125909249589412) (lf 3391851)) (node (node (lf 1261025489527685140) (lf 82471224475670) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 96114251527134608856891422) (lf 891820483057057824) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 9372022478413690945710) (lf 94567328825388)) (node (node (lf 11611185315) (lf 7231871349203642138632) (lf 11611185315) (lf 11611185315)) (lf 98530627489893313900199942) (lf 3350935) (lf 128650914381835))) (node (node (node (lf 13221601413) (lf 8412580088802280210486) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 1071933684510752780) (lf 11745452199) (lf 11745452199)) (lf 1728661) (lf 3522881)) (node (node (lf 5436219409) (lf 1080989262411497544) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 747680006884605974) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 135805726941383) (lf 3252619)) (node (node (lf 1812111373) (lf 6493884492663606050824) (lf 1812111373) (lf 1812111373)) (node (lf 9371810785588751483038) (lf 101166210482214) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 811059) (lf 100064886964278)) (node (node (lf 15503515811) (lf 7231979435594699227144) (lf 15503515811) (lf 15503515811)) (lf 50033081294923) (lf 3211535) (lf 102260353220632))) (node (node (node (lf 79791760533807327459983364) (lf 1035927977907241014) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11216124835161333678096) (lf 7010456383720266088468) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14698569931) (lf 3342667)) (node (node (lf 14161191059) (lf 1080983764853276758) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 792718200034033690) (lf 12416639157) (lf 12416639157)) (lf 131407411765419) (lf 3539325)) (node (node (lf 12819095703) (lf 675614713043927048) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 891809488611885104) (lf 5033746499) (lf 5033746499)) (lf 8121147479) (lf 981890281211904064)) (node (node (lf 1515697) (lf 7010429357724455305228) (lf 1515697) (lf 1515697)) (lf 8634058124478226456714) (lf 3440925) (lf 1144040757645852696)))) (node (node (node (node (lf 1138821) (lf 1035922480349102124) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 693631313797922828) (lf 26941055131661) (lf 26941055131661)) (lf 7449747535) (lf 3522861)) (node (node (lf 918828891648401546) (lf 9371981919621785370682) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12148170915) (lf 828759098391920660) (lf 12148170915) (lf 12148170915)) (lf 15504007331) (lf 3375461)) (node (node (lf 84022336846697872777953286) (lf 1144042956669255786) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482925) (lf 91264834125856) (lf 1482925) (lf 1482925)) (lf 140203907735727) (lf 125353654517784)) (node (node (lf 12013887651) (lf 891787497707929608) (lf 12013887651) (lf 12013887651)) (lf 15369543875) (lf 210015244697662) (lf 119855828107354))) (node (node (node (lf 2483101701) (lf 981883682867068980) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 7305676342096147333132) (lf 3288719399) (lf 3288719399)) (lf 12396716465226540220432) (lf 3440955)) (node (node (lf 1695903) (lf 1053947873974894656) (lf 1695903) (lf 1695903)) (node (lf 12148170901) (lf 7305604289999667413014) (lf 12148170901) (lf 12148170901)) (lf 56631493189671) (lf 3285391)) (node (node (lf 6107389979) (lf 1071950177655177258) (lf 6107389979) (lf 6107389979)) (node (lf 140200686117051) (lf 111056043720736) (lf 140200686117051) (lf 140200686117051)) (lf 202317723713584) (lf 94566053412875)) (node (node (lf 15369347237) (lf 828755799051681800) (lf 15369347237) (lf 15369347237)) (lf 1035941177349128326) (lf 3547567) (lf 1144046255808168048))) (node (node (node (lf 7231862348606289805445) (lf 1026920777310076982) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452263) (lf 6493929535256949604372) (lf 16040452263) (lf 16040452263)) (lf 47834326425623) (lf 3162439)) (node (node (lf 96766755176584) (lf 131949449314376) (lf 96766755176584) (lf 96766755176584)) (node (lf 105015642841255) (lf 792716003158392854) (lf 105015642841255) (lf 105015642841255)) (lf 1892581) (lf 3449251)) (node (node (lf 156132396138508) (lf 666607513789169672) (lf 156132396138508) (lf 156132396138508)) (node (lf 35738356162593) (lf 8781541983078813581350) (lf 35738356162593) (lf 35738356162593)) (lf 2023635) (lf 1144014369970962486)) (node (node (lf 12416508069) (lf 7305793433487435923464) (lf 12416508069) (lf 12416508069)) (lf 99740291179273090748661770) (lf 3326223) (lf 1144019866924613656))) (node (node (node (lf 79174032212100) (lf 1144014369366933558) (lf 79174032212100) (lf 79174032212100)) (node (lf 12953460909) (lf 765693303332274196) (lf 12953460909) (lf 12953460909)) (lf 1794255) (lf 3539277)) (node (node (lf 12013756563) (lf 1144040757645852758) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 6272631660065350516762) (lf 1531963) (lf 1531963)) (lf 130857655943338) (lf 3441023)) (node (node (lf 4362346521) (lf 6493929528659879837704) (lf 4362346521) (lf 4362346521)) (node (lf 13624713411) (lf 104465953325118) (lf 13624713411) (lf 13624713411)) (lf 8523800631) (lf 105561169854475)) (node (node (lf 1400875) (lf 666609716033650700) (lf 1400875) (lf 1400875)) (lf 44535388921925) (lf 3244321) (lf 810742498980167724))))) (node (node (node (node (node (lf 286725) (lf 864785694508711980) (lf 286725) (lf 286725)) (node (lf 129204361732267) (lf 6493929530858903093260) (lf 129204361732267) (lf 129204361732267)) (lf 1495239061920104460) (lf 3162407)) (node (node (lf 1155211) (lf 102260353335354) (lf 1155211) (lf 1155211)) (node (lf 16174817457) (lf 891794094777696276) (lf 16174817457) (lf 16174817457)) (lf 1859683) (lf 3408215)) (node (node (lf 3556974613) (lf 1026940569861783642) (lf 3556974613) (lf 3556974613)) (node (lf 12819325099) (lf 7305658335394219212826) (lf 12819325099) (lf 12819325099)) (lf 69826572574827) (lf 9060286475)) (node (node (lf 2885984291) (lf 7453160220494521352200) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 108863999836230) (lf 15235342531) (lf 15235342531)) (lf 17114783927) (lf 1035940073541779532))) (node (node (node (lf 1335431) (lf 837768494790950964) (lf 1335431) (lf 1335431)) (node (lf 1351104630041640972) (lf 855760899175350284) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1695947) (lf 3375413)) (node (node (lf 1187975) (lf 1026926274868215872) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 1071957876316946452) (lf 12550824099) (lf 12550824099)) (lf 1603345245797105732) (lf 3539301)) (node (node (lf 100065692762246) (lf 666609718516678668) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356244511) (lf 909823886718533664) (lf 35738356244511) (lf 35738356244511)) (lf 140203773452495) (lf 8053260299)) (node (node (lf 55528894275619) (lf 6493992579054663139336) (lf 55528894275619) (lf 55528894275619)) (lf 1630279) (lf 140204243271870) (lf 1080990363466727526))) (node (node (node (lf 4630814725) (lf 1144013269855305780) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 882806691430170636) (lf 7449468971) (lf 7449468971)) (lf 5839151123) (lf 3277119)) (node (node (lf 2214731789) (lf 119852807929928) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 891795194289324054) (lf 1499191) (lf 1499191)) (lf 15504007367) (lf 3457393)) (node (node (lf 837756402512576650) (lf 5460866824533992112136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200686117023) (lf 828755801064947750) (lf 140200686117023) (lf 140200686117023)) (lf 958563) (lf 98964099989511)) (node (node (lf 8412526040113556504708) (lf 7305703361494888349704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 40136939708425) (lf 3260681) (lf 98964099989528))) (node (node (node (lf 581639) (lf 1053942375477067830) (lf 581639) (lf 581639)) (node (lf 62126769446959) (lf 675621313334919188) (lf 62126769446959) (lf 62126769446959)) (lf 12618104419007622332438) (lf 3375433)) (node (node (lf 5570207763) (lf 981896877006602316) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 7305766419586253045782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 61030076604459) (lf 3219847)) (node (node (lf 4228128799) (lf 7010429355525432049672) (lf 4228128799) (lf 4228128799)) (node (lf 12953575601) (lf 855785096081817648) (lf 12953575601) (lf 12953575601)) (lf 135255098540210) (lf 981886982677020730)) (node (node (lf 1515687) (lf 5682263784414951669772) (lf 1515687) (lf 1515687)) (lf 129206375243971) (lf 3293463) (lf 1144026463994478616)))) (node (node (node (node (lf 286731) (lf 8855355984270085161004) (lf 286731) (lf 286731)) (node (lf 6862972516324592599178) (lf 6051225687487578062860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 13758972100) (lf 3309863)) (node (node (lf 1155085) (lf 1080966172667199546) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 6493992585651732906004) (lf 3691421747) (lf 3691421747)) (lf 6778806307) (lf 3391835)) (node (node (lf 98966046916740) (lf 1053967665184194660) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015911211163) (lf 909828290133966874) (lf 105015911211163) (lf 105015911211163)) (lf 110620845065368920025317422) (lf 98965375057944)) (node (node (lf 11208532131) (lf 828747002958528520) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 882809985938522174) (lf 1613893) (lf 1613893)) (lf 206716307161204) (lf 126450683002891))) (node (node (node (lf 1597579) (lf 98961818452020) (lf 1597579) (lf 1597579)) (node (lf 11611234469) (lf 6272640659568023879692) (lf 11611234469) (lf 11611234469)) (lf 1958095) (lf 3506485)) (node (node (lf 1302667) (lf 105561170034752) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 7453376399873705295892) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15369789637) (lf 3457383)) (node (node (lf 13745439023113) (lf 792714906129793044) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956063) (lf 12348686368) (lf 69823350956063) (lf 69823350956063)) (lf 8855513644349823500462) (lf 819749699509993516)) (node (node (lf 10773132750418740527108) (lf 6494001586253917896712) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 56630687899719) (lf 3227907) (lf 1144040758250029158))) (node (node (node (lf 13221568645) (lf 8486340043499488362550) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 7305766414088694906892) (lf 11879702695) (lf 11879702695)) (lf 14698569923) (lf 3408193)) (node (node (lf 5435957257) (lf 8053768264) (lf 5435957257) (lf 5435957257)) (node (lf 65425170161703) (lf 828752501456273430) (lf 65425170161703) (lf 65425170161703)) (lf 16577781959) (lf 3391859)) (node (node (lf 8043618172539877081226) (lf 6051162634893771505672) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7084410014100092207262) (lf 882806693175001126) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 974931) (lf 1144013270459334708)) (node (node (lf 10847144912193109417990) (lf 891813890416492552) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1477220814650114056) (lf 3195149) (lf 100063611633688))) (node (node (node (lf 1630343) (lf 981884782378696758) (lf 1630343) (lf 1630343)) (node (lf 62126769446929) (lf 6272586620770541846548) (lf 62126769446929) (lf 62126769446929)) (lf 190221619183642) (lf 3162443)) (node (node (lf 10134659219) (lf 1053954471044661324) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 738675003700281370) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1630361895557480490) (lf 3441021)) (node (node (lf 10671579287) (lf 666607517010395144) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 7305766433879904206896) (lf 4765294659) (lf 4765294659)) (lf 2023543) (lf 102263910498362)) (node (node (lf 12416491657) (lf 6272559594774731063308) (lf 12416491657) (lf 12416491657)) (lf 129207314768067) (lf 3277083) (lf 1144039658134208536)))) (node (node (node (node (lf 548899) (lf 1144008871808516140) (lf 548899) (lf 548899)) (node (lf 8633913991695749628042) (lf 828747003226963980) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1695823) (lf 3391789)) (node (node (lf 774698310208405636) (lf 1026922977675739194) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 8781397857995132813332) (lf 3959873587) (lf 3959873587)) (lf 15369789635) (lf 3539291)) (node (node (lf 30238650343447) (lf 1080990362460094566) (lf 30238650343447) (lf 30238650343447)) (node (lf 1532077) (lf 90165322481696) (lf 1532077) (lf 1532077)) (lf 132507192090799) (lf 9060401176)) (node (node (lf 11476983971) (lf 792708304429383688) (lf 11476983971) (lf 11476983971)) (node (lf 11953832472922519257092) (lf 8781541999571487998020) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2089087) (lf 9329115222))) (node (node (node (lf 7158066364012550996100) (lf 1053941275965440052) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 747674509326467084) (lf 792728653582860428) (lf 792728653582860428)) (lf 62127843385361) (lf 3522871)) (node (node (lf 1433735) (lf 9371972915721065496640) (lf 1433735) (lf 1433735)) (node (lf 1387172460461588500) (lf 693636808134836246) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1892455) (lf 3441003)) (node (node (lf 1269787) (lf 96764875374624) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 107757508788256) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1974385) (lf 981879286095626284)) (node (node (lf 12148056227) (lf 7305658325498614562824) (lf 12148056227) (lf 12148056227)) (lf 98531217785703672605851654) (lf 3416479) (lf 128652189565034))) (node (node (node (lf 11074183301) (lf 8486367065097252634678) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 5682272796012252938260) (lf 12819226795) (lf 12819226795)) (lf 14161584277) (lf 3547567)) (node (node (lf 9731940489) (lf 125352379449416) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 6494019608349008805910) (lf 105015777091751) (lf 105015777091751)) (lf 135805726941351) (lf 3375481)) (node (node (lf 2214764557) (lf 7305541231908302716936) (lf 2214764557) (lf 2214764557)) (node (lf 9371810785588483047582) (lf 1071957877524906022) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 679987) (lf 981884783385329718)) (node (node (lf 12282355879) (lf 7305766411889671651336) (lf 12282355879) (lf 12282355879)) (lf 50032947060803) (lf 3244303) (lf 102262634922008))) (node (node (node (lf 9740205138888510980100) (lf 9371981917422762115126) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 132503030849709) (lf 7305604288900155785236) (lf 132503030849709) (lf 132503030849709)) (lf 14698569883) (lf 3375437)) (node (node (lf 10403111059) (lf 125352379449430) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 101165404782618) (lf 12953526455) (lf 12953526455)) (lf 129207851638955) (lf 3359103)) (node (node (lf 1302679) (lf 6051207670890045292552) (lf 1302679) (lf 1302679)) (node (lf 5570617411) (lf 8781541988576371720240) (lf 5570617411) (lf 5570617411)) (lf 8121147447) (lf 1053947875249963072)) (node (node (lf 1450121) (lf 7231790286609372577804) (lf 1450121) (lf 1450121)) (lf 8634058123378647646346) (lf 3490077) (lf 128650914381848)))) (node (node (node (node (lf 1204357) (lf 1053936878858616876) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 8781343810401557757964) (lf 24741897609229) (lf 24741897609229)) (lf 5302214727) (lf 3178801)) (node (node (lf 918828891447050372) (lf 1053944575440011322) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 855785094202769428) (lf 12148170899) (lf 12148170899)) (lf 15772442819) (lf 3391845)) (node (node (lf 84023517438318590189256710) (lf 1144046255204139120) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105565599989932) (lf 792726996127137824) (lf 105565599989932) (lf 105565599989932)) (lf 140203773485287) (lf 126452897726488)) (node (node (lf 15235113123) (lf 909801896485847048) (lf 15235113123) (lf 15235113123)) (lf 15369609413) (lf 17114783983) (lf 119856096542810))) (node (node (node (lf 4630585349) (lf 1026919679140855860) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 7453250294686092181516) (lf 4228259887) (lf 4228259887)) (lf 12396716465226540187664) (lf 3473723)) (node (node (lf 1695919) (lf 1080969471739166784) (lf 1695919) (lf 1695919)) (node (lf 12416622741) (lf 792716001010778134) (lf 12416622741) (lf 12416622741)) (lf 61029808136231) (lf 3342703)) (node (node (lf 50031738740763) (lf 855780694075883568) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372719) (lf 828753601907441700) (lf 106115691372719) (lf 106115691372719)) (lf 202317723467824) (lf 94567329103916)) (node (node (lf 12148056197) (lf 7305676339897124077576) (lf 12148056197) (lf 12148056197)) (lf 126457193447558) (lf 3383707) (lf 139647305891960))) (node (node (node (lf 1105927) (lf 100063611781174) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 828744804740546580) (lf 16040583343) (lf 16040583343)) (lf 65426780905495) (lf 3227975)) (node (node (lf 1204243) (lf 139646433427528) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 855785094336987158) (lf 105015642841239) (lf 105015642841239)) (lf 1974503) (lf 3473785)) (node (node (lf 156132798791692) (lf 6051198663690790535176) (lf 156132798791692) (lf 156132798791692)) (node (lf 175926223028272) (lf 828759099868315690) (lf 175926223028272) (lf 175926223028272)) (lf 2023603) (lf 864793392365174842)) (node (node (lf 1368229) (lf 7453376393276635529224) (lf 1368229) (lf 1368229)) (lf 99740291233317385788735498) (lf 3162391) (lf 119852807815192))) (node (node (node (lf 106507) (lf 864793388808405050) (lf 106507) (lf 106507)) (node (lf 16174686381) (lf 792714901499150356) (lf 16174686381) (lf 16174686381)) (lf 2089179) (lf 3211601)) (node (node (lf 14161240211) (lf 1080992560946430038) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 6493992588950267789338) (lf 34638576050203) (lf 34638576050203)) (lf 129207784521898) (lf 3473791)) (node (node (lf 4362346513) (lf 828744803935240200) (lf 4362346513) (lf 4362346513)) (node (lf 14161584323) (lf 1071961177267748926) (lf 14161584323) (lf 14161584323)) (lf 7986798679) (lf 105562445381696)) (node (node (lf 58827831877675) (lf 8781316788803793485836) (lf 58827831877675) (lf 58827831877675)) (lf 44535388921869) (lf 3277089) (lf 819749698234925100))))) (node (node (node (node (node (lf 548869) (lf 1026915279751938092) (lf 548869) (lf 548869)) (node (lf 129204227498147) (lf 828744804203675660) (lf 129204227498147) (lf 129204227498147)) (lf 1495237412451287052) (lf 3211559)) (node (node (lf 1269899) (lf 1026922976333332538) (lf 1269899) (lf 1269899)) (node (lf 16174686353) (lf 81369229426708) (lf 16174686353) (lf 16174686353)) (lf 6913040483) (lf 3424599)) (node (node (lf 3556941829) (lf 1053962167626055770) (lf 3556941829) (lf 3556941829)) (node (lf 12819325083) (lf 828755800259641370) (lf 12819325083) (lf 12819325083)) (lf 69826572574823) (lf 9060401163)) (node (node (lf 2886000675) (lf 675614716265152520) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 1071965575314260038) (lf 14161633475) (lf 14161633475)) (lf 16577781943) (lf 112158239719435))) (node (node (node (lf 1597575) (lf 864790089333997620) (lf 1597575) (lf 1597575)) (node (lf 1351106279510409228) (lf 882782497342226444) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 16040714443) (lf 3391797)) (node (node (lf 1302673) (lf 105561169920064) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 7305766418486741418004) (lf 12550824083) (lf 12550824083)) (lf 1603345245797105700) (lf 3359079)) (node (node (lf 100066162565254) (lf 792710508083281932) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823350956091) (lf 96762392346656) (lf 69823350956091) (lf 69823350956091)) (lf 140203773452463) (lf 9329115160)) (node (node (lf 29140078338053) (lf 828752500516749320) (lf 29140078338053) (lf 29140078338053)) (lf 47833655337027) (lf 3162371) (lf 126452897874022))) (node (node (node (lf 9463472261) (lf 7527109351664846848054) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 909828289194442764) (lf 4228243495) (lf 4228243495)) (lf 1794259) (lf 3309887)) (node (node (lf 3288473613) (lf 125351037157448) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680295) (lf 82468741054486) (lf 34638307680295) (lf 34638307680295)) (lf 16577847527) (lf 3482023)) (node (node (lf 981871590588432522) (lf 5534653800828964536328) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200551866551) (lf 828759099599880230) (lf 140200551866551) (lf 140200551866551)) (lf 958547) (lf 98965107179572)) (node (node (lf 30239724199971) (lf 792708306576998408) (lf 30239724199971) (lf 30239724199971)) (lf 44535120453641) (lf 3293449) (lf 1144013269854748696))) (node (node (node (lf 1122439) (lf 1080963973643943990) (lf 1122439) (lf 1122439)) (node (lf 35737416605713) (lf 8781325800401094754324) (lf 35737416605713) (lf 35737416605713)) (lf 1794139) (lf 3408201)) (node (node (lf 1812127763) (lf 1026932873280389196) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 7305793441184017317910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1630363545429098570) (lf 3375485)) (node (node (lf 2080595991) (lf 7231790284410349322248) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 891813893100847152) (lf 106115691389105) (lf 106115691389105)) (lf 991349) (lf 1053944576715079738)) (node (node (lf 1368201) (lf 666609712812425228) (lf 1368201) (lf 1368201)) (lf 129207314784459) (lf 3424537) (lf 8053768216)))) (node (node (node (node (lf 548875) (lf 918828890037256236) (lf 548875) (lf 548875)) (node (lf 8633859947400709554314) (lf 6125012663782550487052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 13758972044) (lf 3326247)) (node (node (lf 5167751181) (lf 102262635151418) (lf 5167751181) (lf 5167751181)) (node (lf 3959857203) (lf 828753600833699860) (lf 3959857203) (lf 3959857203)) (lf 7181492323) (lf 3440987)) (node (node (lf 1237015) (lf 1080989262948466788) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 7305793443383040573466) (lf 855786745484361882) (lf 855786745484361882)) (lf 132507192090855) (lf 102263909990424)) (node (node (lf 11476967587) (lf 7305604282303086018568) (lf 11476967587) (lf 11476967587)) (node (lf 55530236715075) (lf 891817185193279550) (lf 55530236715075) (lf 55530236715075)) (lf 206716307161204) (lf 131950455947350))) (node (node (node (lf 1335443) (lf 1026919677798449204) (lf 1335443) (lf 1335443)) (node (lf 11611234445) (lf 6494001588452941152268) (lf 11611234445) (lf 11611234445)) (lf 62127843434569) (lf 3522869)) (node (node (lf 1433739) (lf 1144019866924793920) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 891794095449096212) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 15369789605) (lf 3506535)) (node (node (lf 18143619768329) (lf 81371712847892) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705591) (lf 130854232637472) (lf 69823216705591) (lf 69823216705591)) (lf 9372026984762365821102) (lf 864785695783780396)) (node (node (lf 10773348923200854310916) (lf 828753600028393480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 56630687883331) (lf 3293443) (lf 1144040757645852683))) (node (node (node (lf 10000375941) (lf 837769594302578742) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 891789697402585100) (lf 12819243183) (lf 12819243183)) (lf 14698569875) (lf 3440961)) (node (node (lf 3288604689) (lf 139646433149000) (lf 3288604689) (lf 3288604689)) (node (lf 65424633159703) (lf 738672807629848598) (lf 65424633159703) (lf 65424633159703)) (lf 131407143526599) (lf 3506547)) (node (node (lf 2214813717) (lf 6124949611188743929864) (lf 2214813717) (lf 2214813717)) (node (lf 9371810785588751548590) (lf 891813892429758502) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 974899) (lf 837769595577647158)) (node (node (lf 88859811120685952352403462) (lf 101164197216264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1477224663142137864) (lf 3244301) (lf 1144014369366392856))) (node (node (node (lf 1122313) (lf 1026920778652483638) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681342992) (lf 6493947549655459119124) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 190221619118106) (lf 3195211)) (node (node (lf 10403094675) (lf 1080976068808933452) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 747682203089240090) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131407411962059) (lf 3473789)) (node (node (lf 12819095707) (lf 8781316786604770230280) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 7305793455477668479024) (lf 5033730115) (lf 5033730115)) (lf 8523817079) (lf 105557948629003)) (node (node (lf 1515685) (lf 6493920523659648335884) (lf 1515685) (lf 1515685)) (lf 8043708269824413548682) (lf 3293467) (lf 1053968763756265496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879284820557868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 7010456379322219577356) (lf 1417261) (lf 1417261)) (lf 5436465227) (lf 3440941)) (node (node (lf 918813498284261508) (lf 9371972912422530613306) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282405043) (lf 6494019607249497178132) (lf 12282405043) (lf 12282405043)) (lf 15369789603) (lf 3318163)) (node (node (lf 47830836387863) (lf 1144040757646000230) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581237) (lf 101166210138144) (lf 1581237) (lf 1581237)) (lf 140203907735783) (lf 119855827861528)) (node (node (lf 12013854883) (lf 101164196823048) (lf 12013854883) (lf 12013854883)) (lf 97926681079912863791333380) (lf 210015244697710) (lf 139647037456470))) (node (node (node (lf 872488965) (lf 1080962874132316212) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 8781397853597086302220) (lf 1433647) (lf 1433647)) (lf 12396576851988690042896) (lf 3359035)) (node (node (lf 1695879) (lf 1035933475465379904) (lf 1695879) (lf 1695879)) (node (lf 12416622771) (lf 6272586621870053474326) (lf 12416622771) (lf 12416622771)) (lf 61029808365639) (lf 3457387)) (node (node (lf 6107160603) (lf 108859503460384) (lf 6107160603) (lf 6107160603)) (node (lf 96114251522628260181950494) (lf 108857020432416) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 62129856716849) (lf 94566053412871)) (node (node (lf 15369281699) (lf 747672310303211528) (lf 15369281699) (lf 15369281699)) (lf 98531217821735768159698950) (lf 3449251) (lf 131949449314311))) (node (node (node (lf 13221666949) (lf 864791192066850870) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 6124994653782087483412) (lf 16040452267) (lf 16040452267)) (lf 1613973) (lf 3195205)) (node (node (lf 11879456909) (lf 126451891093576) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 828755799991205910) (lf 105015777091735) (lf 105015777091735)) (lf 9076870067985174806694) (lf 3408249)) (node (node (lf 156132798840852) (lf 5534689829625983565832) (lf 156132798840852) (lf 156132798840852)) (node (lf 9371806279240076607646) (lf 882796791798988838) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 13651122103079349665842) (lf 100064618807350)) (node (node (lf 15503646887) (lf 855758701360300040) (lf 15503646887) (lf 15503646887)) (lf 58829979623499) (lf 3260687) (lf 1144016568389681176))) (node (node (node (lf 9740205143287027277830) (lf 1053942376416755766) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12953460911) (lf 693635711844433940) (lf 12953460911) (lf 12953460911)) (lf 14698504347) (lf 3457357)) (node (node (lf 12013723795) (lf 1080990361923141718) (lf 12013723795) (lf 12013723795)) (node (lf 12953526453) (lf 855768595756744730) (lf 12953526453) (lf 12953526453)) (lf 130857656139978) (lf 3383707)) (node (node (lf 1564831) (lf 6124994647185017716744) (lf 1564831) (lf 1564831)) (node (lf 6644359235) (lf 882809992917844030) (lf 6644359235) (lf 6644359235)) (lf 8523800679) (lf 105561169854471)) (node (node (lf 1515657) (lf 7305577262904345001996) (lf 1515657) (lf 1515657)) (lf 8634058124478159274122) (lf 3522845) (lf 131949449314328)))) (node (node (node (node (lf 1335429) (lf 1080958476622889004) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 765688905285763084) (lf 26941055082509) (lf 26941055082509)) (lf 7449731147) (lf 3211569)) (node (node (lf 385055) (lf 1080966173204283450) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 891813891221798932) (lf 12550856883) (lf 12550856883)) (lf 15772442787) (lf 3424613)) (node (node (lf 84023517546408279781031942) (lf 666607519493423112) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 101166478606368) (lf 1564735) (lf 1564735)) (lf 131407411994799) (lf 128652189450264)) (node (node (lf 8338730055520019054755) (lf 74772159660040) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13758931077) (lf 140204310388927) (lf 125353386246244))) (node (node (node (lf 2483134469) (lf 1035926878395613236) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 7305703363693911605260) (lf 7449485359) (lf 7449485359)) (lf 1728595) (lf 3506491)) (node (node (lf 7600842271574581133446) (lf 1144019866925072448) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101716973625493) (lf 101165136347158) (lf 101716973625493) (lf 101716973625493)) (lf 65427854647335) (lf 3375473)) (node (node (lf 85232590957989897410068490) (lf 96764875636784) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691372703) (lf 828755800930730020) (lf 106115691372703) (lf 106115691372703)) (lf 16175194289) (lf 837768496066019380)) (node (node (lf 15369412773) (lf 828759097586614280) (lf 15369412773) (lf 15369412773)) (lf 126457663250566) (lf 3178761) (lf 94566053412888))) (node (node (node (lf 73735) (lf 918834387595395126) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 7231799298206673846292) (lf 1450033) (lf 1450033)) (lf 1540295949585891398) (lf 3260743)) (node (node (lf 1543675923) (lf 1080976068271849548) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 891813891356016662) (lf 105015642742935) (lf 105015642742935)) (lf 1974501) (lf 3506553)) (node (node (lf 1302559) (lf 6124985639985762959368) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 1071957877793341482) (lf 175926223028256) (lf 175926223028256)) (lf 1859795) (lf 102263641784378)) (node (node (lf 12416589991) (lf 891787498379329544) (lf 12416589991) (lf 12416589991)) (lf 113813212455107) (lf 3211543) (lf 125351037042712))) (node (node (node (lf 221195) (lf 8412580091001303466042) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 101165002129428) (lf 106114751766673) (lf 106114751766673)) (lf 2089167) (lf 3244369)) (node (node (lf 7748434236364146507923) (lf 128650914381910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 828752501724708890) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1071985919098699946) (lf 3506559)) (node (node (lf 10625612834976808763408) (lf 7010438362724686807048) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235326147) (lf 891820490707484740) (lf 15235326147) (lf 15235326147)) (lf 7986798647) (lf 1144019867529101376)) (node (node (lf 90067113590792198824411146) (lf 5682272791614206427148) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 42336231399437) (lf 3293473) (lf 9371765739143089799212))))))
set_option maxRecDepth 524288 in
private def p22155 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164e37985928da31bc42c946cf8dde164a2abc6d10aad1b2e36785568b5f1b2c2ab40178b5e005a2d6c5ad002d16ae2d580168b4f169c00b466f80c619ba627c56b189d2fa60448be897c702245f14be581122f92116c08904590fbe04583ee813b021404e4099810a02621f8c08b07e10fd604583f483b301ac0ec421581120852106c0890419083e044820e842302241084bb181122ec2109c089042504a60348128812f021404b4095810a025204dc0850135048e03481229747021c5d14147810e051a0a2c0870289052e043814a877b01b41de43bf80da0efa5e6c3811799322e24e8034987f03b4092c06902491a5e31586198d8e1862323c2bd0219187e0658c3e824f01a409346138c3e184a1ddc02300620eea1e0c06d0781183634b86468bdf17bc30646738c9219ca621c01718861832644c0df0256046a623cc4704052ece0448bb28c3b095c29940a1814214dc30e446988d22ed20e5c0630395175e2eb80a0990f09dc05f4c8584f202fa640c537087131b60408c4498ab196c2df46c98d92195432983608ba7028432e85d2985b31540bf4c2b86e631b2609cc2b014119be1208c128cbb1b9433743f381160fca140c281017d17560508c2d0239174605085d10baa1b8c36985bf0cba32041d943f781160fda641c3c9086d31f60b4807f18f93206003807498ff0b2c2f24c7d81ce0b2c6224c7398e60fda63dc4b9176931e60f0854098eb105c02f837318e931de02f8c75878e0ed2639c027017d176e2ed80a098e302842e886e30b7e01d2637c05f025e0472636c4e507b931ae2e1867e98d31744050461d8c3a09ca60bcc1703951b3637586cd0aad318e02f8c6298cf170c3104c65819201de02f807698c700ec0384c31825e032411d85e4983f017c60645e580be179434b860d039200440028c1e8bcb017c2e385e5186130ae61581cc8c8b1aec322460b802e028430585aa98c303b462fc06902ea048a32cc6d30cb1198e32486628bdf1a5c2f74c27984e028262ec5d30141316e127835283ff02040ff4c59864e0d7262bc6f90c731bac31c4c558bc217ea629c6d90c9d16c62d8868098871a5c2d7458d8b1a1ba62c986d70dd61ba25ffc56b18851a3637c86eb0d1918de5ff86368db31b6c36c45d98bb20282628c56b02560ac2627c28f0561192e1ae864b0c6d313614782af8ad60aba625c5670ade1632624c295065e0c022d9c0d50b65310e1478c42988f028430586128c231b8c30846098da618222e1c6d30b8530fe0318c3e988b01840508c2d023d310e15781990601310637b8636987f00e403845cd8dca1732607cc0f04e12ed62ab8593176a1b2a61ecc050b352ef62b38bbc98672f4425342018102018c0c38c330402181c61dc6e50c2530ae61586089873018c6194c278ba21b8c2e54605818e087c13845b3810a011c04a45b1814216cc2ed45a98c0a18342d485b10b7e19846134c378baa0282613cc2700e930d6369865c9867061c0e54c3180e2000c08d4c2f8b9a187e372861e985330a405045e18da61782616c5e118571b4c2ea4c298bae2f6408d46238b62188a613c00707692fe60428bf88bbb1b8c2ee4c2580c200ec064812f181b01c40508c0d0b7d17b635d85ec983b30743024c238dc618122f4c6e50bd1308621284828cb71b8c32d460b8dca174a0a4c0870291178e2f186bb0c15307e08d80710bba307637185be982b022460a4bcb81162f2a60dc5b10c19300e60186b098331be4359c6eb0d65305e30680a10b62176260ac2550421304e0c381c8982309bc607c0a10c3b1874606c6e30ba12fe60278094974f029c05483568d8b14ec2dcc5b90d8916f62b785bd0b311bd66028598829b021c0a643518ade2e9a1a7c35101720d3a31ac5170b4916ee2dd863483332fe431b4197832e06642b242ad8202068415645bd8dea16f436a858a977b30145de4c0b8ae2162a604c13b02ad2ef62b7859a8c4f1bac31346ed8dda2ef2603c57d075a117a602c6f5180716f4373c6e70b2506460c880348c9716f43254c018af6166a5ffc5bd0c960d7a5fec64b0c631bdc3184bfb8dda164a314c44108d916de314835f0b6e193a5fcc6f70c492fde1588bcf8b262f3c3144bf586be19342dac5b50dd2164a168c11905a11a2e34586f70be12fce34986990c7d2fc637b868a97df16dc31982d08d071bdc34145f38be62fb636d862897d700bc01884a097d3067412b820e97cf160408c846097cb09541064be384a6083a5f0c39d08192f7e1f3840c8d7f1bd437b86be845b063c116820c97870e045e14bdd8116108c1c083f697b71814371861c877301b41dc4bd98d76178a5ebc3bb098b1314266856497ab02c405b803497a715a42558bd18b261a7c5e7c6db0dd906460c881930ac92f36036842307712f2e21283f6979310b405f407b80ce01ea5e3c58309c12f1612885309787022c21183ee978301b41bc83ba977f164c1ae86e90dd619325dec5670b252eee1eb8bb988d62ede2c9868b176b1bdc3734bb384ae08425d8c19504192ebe1eb84ea975b1b5c34ec6eb0d3908861108bab8b26186436386ee97530f5c2384ba78b1a166436a8ba58dee1bd22c7c5670ae6163a5d1c0fd028d2e862b385750b1d2e7e224844b00692e76134853c97370a5419082fe973311042354b9784d208822c5c5670b15) (q (ReplayFast.packedGroup 6 0x414158471f851a0ac238dc02900360bdc086470d95de1c34387c74f0aea0bdc387873f051a041415886250d06351c3b2876102321104230470d8052006c17b810d042e34d40458085011200ac0438a1f03fa289450b8aed13fe282c095871f0e1a32540e2871b03522832512c2f70052006c0868a1f010a0bf41b18a2495db086c10e815515e607a45764a17810a021c4f2821b043a29bc0f48a68941f27fc50782cb142d2ad60428087156a2a026a6cbcf18992bc60458a7b810a103a50fc08915e2287c0a8815314f5287e5788085011227b40a78a1e95f7021404480870276023c57d8a13043228426a5c3d709cd35261eb846a85a316041684aef8eda2bbc09d879d1a8f022c0438d4695fb12240fe83d709d92bee0428089010e283457d821b15f9351e223847895df2bbc6a380850052006c044808705ee1c9c086874b020a2794534821d14d9351e04280290036022404381e905ee1c9c086874b020a2794537821b14d92bbe18c873c956b2bbc1658a55156a05544ff4d4589861592577c085010e2bbc5358155141d350e36785b90a7135060fe830309d234fe35b863c8d8b1b143674d3d8d9e1a842524af1810a02240438a1115e205545364d3b8d6e13a2601cc0309d134b6045808919412fbe24484a6950302140438a7394e628966968a8102a6289257bcbef0df529ce5398af69a732edc2364d2f8c5e34ba69bc28f17ed34d601480ad025134ce2dc86ce9a6314442a04d2f8dc2162a539ca7302aa285a696c14f02a227ca695c54b0aa2117a694c56b0b69349e0fe86e718820bfa692c19b033a1592115c0630306169a04cc0d704560262691c16f061a0512690c5770b31347e21583be8453092c1148d1d831e083268dc50711b52eb62558bad0b15346624484a89743159c3748ba09a2f09a45df4d1599b22e8265accb507651a36346846c952b08ec11f8a94945b08e411d8a2c9a27022412a80be9a2316ac2e045d580c21752687c21b030e07fa686c5870ac9184e11c826f0c2607fa685c53704e534260b680f5025133e62118cf89a0f05bc1868255069934161868be48dff1a4c37f86910d6e1414273854b0b2d340e5f6864e96c307f42828b60978b10b45e24d01890e129a67fc6a70d3533f607781448f5314142cc478d8f1a1ea267dc56b0dcd33e61c083c099ef129434c86b499eb15ac3674cf38d9e16e429e4cf1851a33be31782ae85db0bb42034ced8aa61292675c44708b133a61ce845899cf0a5c1614ce5873a12ca3d7c63b17da313a3c6c78d0f5e338e2b78ce18ace1632275c50509d5337e24984f699bb09541a94281892e125401a427584ea0a023c6c78d0f52159c5db4cdb8a3602fa66ccc5306bd1e6613482228f1b1e3423e87988cf719ec66bc61b044933561c6840c99a703ec0a2478d80fe020c23884410f19334662085f08413082427c4ccf8bee164a666c56b0dce0a3c6208302999715cc2c64cc98cee1a42663c28f060533162b486e69987020c040848909d919860318661186a306c660cc37001a072a65fc053012d32f617e833699770fcc1fb837b082531561da8c5500e932e624c84f6866308f41ad85d90c1a0cc265bc03d078a0ed465acc5500e5011e02380969967021c23f847d017e32c60118146974705b407a814488eb11d45d14caf81f60a640a24cad82d60b2c08d4c439886072a645c1730245134e24f8c8a899f133c2698564995711043658462870b0e141c18564988f020412182fd188d307660e81ca9953060c6318c1d0391329e06b8bf8994b01a40b980be994708c404a4ca18a2213ea64fc04900f509161228c36979305dc5e44c9d893213f264dc513017d326601883b898ef10b463b4bc984ba2f2264bc429077d325624984fc99270de4648c4290771323e06a8c1698ef168c63b4c8d851e0bfa644cc410dcd320e1bc83b898fb00cc1d145578c82155a63bc25d0a6131be1ab831106a931a60b981269863170c03a4c2b88562f02612c5af0c49305e023807a9827168c12e835497af2f4425446cb8d121b2a37bc2fb06b20d32379c65306bd0df61bf837d0ac90bb633c86d081db03b409142e585ca157417646f180c6305a377c06318251bae0368bd68b5301942d446e582c63092371c0cd19051b6e0418c2a8da7091c63e46c782c6322235ec16318dd1aee0b18c308d57106463b42018482080203ac05f00e901c602f807080e7017c03944a98ad212a20e4c0630391024603e8090827f01fc09f43b580ca0ed21edc08307b50ece03283b2876f01941db41cf80c6073a0e6c0630399047e030811e823b018408e411b80c2046a1ecc08307b10ace2b582b2856315ac15842b58ad60ad2101c08104050f7604183dc8b23159c2c844ab8ad212aa252c5690949129e2b484a68d3f1b6c35546878db61a1a319c6db0c65179e36d85e68d331b6c34f46158dd618522d6c6d30b59180e36986028cdb1b8c63445a78dc6169a32ac6e30cd9194e32a86528c831954320462f8caa18ba30dc6550c3517de32a85f68d271a6434946898d321a2233cc6990cf119ae34c866a8beb1a642fa46b78d8e1ada356c6c70d5919de36386768cd31b1c33446a18d8e1a822d7c6f70b5d1ac637b86b08d4f1bdc35346498c921af2340c6490d0117f635d85fc8b571b942d546578dca195a300c6e50c01) (ReplayFast.packedGroup 6 0x12e415f89a9008a060c08844b98e820be4627833b0ebd044e036806b090a12e426b878a81d7019c036899b01a201a44c18163016e02cc07589d50906019c0368069130602cc0118d5f0b461684383875113c21c4420d814d188a039c4c740eb80ce01b44cd80d100d626d40348983016a02cc0118025063e03ac3a8860f0b0a1c443af814d131e1b4c17e8417137a2774279821481d702dc059848281d312fc033806d13360344034898302c601ac4da892100ba11f43cf81130f261e5c2b78c4b0dae1b545d2859b0b2e091c165841b188a30dc00880e901d6182436684b9039d044e03384bf00da01a44c1806b136a266c0b180d108fa1b7c08c81130eae1c4c0bd87788e27019c03682f51399044e03384bf00da01a44c1806b136a0d444cd816301a211f436f845713b615cc2c586d70dba1b5431386ad174a1a0c6958d6508be110c033806d00d626d44e68113047607cc4e2411380ce01b40348983023211f44e681130b361d6c3898c510e991c4e178817b0efd044e033806d00d2260c08c81130f3e11f4068816306a2017438987ad0bae19140bd83348f5b106c21784c10f7613743d647138f3e03442cb841b0e251e7e0368067010601fc4ee8477131d1c4e033806d00d2260c0b1806b136a273402e8c370e260afc4d48045030616b2389c0230032043236fc05d0e061c8c38a87290ae6312c36a8ba50d06166c2cb845f048e0b2c20d8445185112fe036806b00d212fc1e483c516b22bac59b80c9025e058c39187150ae6162c36a8ba50d06117c220871708fa1ca463f859a897f0d4403684bf08ae2dfc5c144bf9ade0d421bbcb33078e2cd21a8c35100da019c4b48aaf0792033452e806914c22a14097837700ce01b44b4806914c22a14097806b15221c8c381805d073a1c5438c85730b161b5c36a869d0d0634ac22f84a90886111401d81831a22318a1bbca5d004e00641d187130862137c390435186a20f1c0348a8701921c74497806b152601a453287150e061c8c1d6845b08ba0eac2c586d503120dd4124824715662aa42de8d6a86a3019c035895f00d2255c4b180b712b6058c4b68a5d08320f0c0688351075a116c22e8377097e0dd403e808300fe25144b5895908ee204225fc06700d6257c11d81f312c10dde033806b12be247c0c1818b0312257434d86d5096212a42c5879e86eb058c3784189831606242d7435180ce01ac4af806912ae247c02e87070f260dd41a88247059630dc6228c35002603a407583b7097e12ec36f435180ce25bc48f835086eb12f41248c37186a0edc009837706ea311416782c90dbf162c2d786d486a325941a885a30f2d19ae2c883cf0cd61b7a6b7c0230032191a6b6c65d0c0d31fe1238c7e9ad7168c3944d698c4e0ad26b3c3c517052be618a81449433286457c8153145128660aa814f143135962aa854f08bd358e0368069158a04b45424d6187ce13da6afc06b00da019c4da8249048e27842d189d49abb11dc6584d5b830623ca2e9c5d307b135661b983d8996302cc658498983e615023c2c5670dd31ba42c847838f060eb43c249499292252c0a98988929305540a789489aaf06a42554d5596fe27326a9c5b7189d315600a800518a92aae24384a494bb01b452e83c707922aaa52ec06d00ce259e4b483c312cd0456034806714b9044608a81110c152dfe1e383c916fd32de1b68cb69a9b1d84252474f8e9e34026a0c31f05dd29762f18a5d12c601a40338abf825625f252ec0690bc6019c4cb45e38bc604bc0988a5c8bc729fc0968abe823f073c2f1811e99df261c095896c98630ca460088fd86ba23de32987008e3b04bc0988a648e2301ac0348347053e0bba32fc71d0e220eb438a43b38b8a197c1e383b3000e01ca479c23b0de116a62d481ca91bf085418a820e82db05b409148ab8306223612481ca90cf30c433f442b88560f02408c40b0c930dec1f7460f8b0a1692135c3890ac9080625e808309ca061c37881cb0402183c135850d8c9214323c8c3a100aa12ca2a6c5730a9a11f4479454d8ae615d4433854f0a9a1e4418f8347111a04ec180863f99de18fa3c8c5730a9615342b6854f0aea15c46a688ab11ee1e443c785670b4a120423f85010a4e147405f88fd11be22341898315106e20442c986cf0dce194c31786b717e20abc15884e908da08640a78360975f2ebc348c6b70d21237e47e8bbb11be23f4233813b1a8220446a8c0931a9f32ec2074d4d91ee219c1a085a50a02147447e8311111a0c64408813b1a8134be358862499ef1b5c34e84a499df1a4c236468b88da1a2c0ac4ced89121292665c393094932761f384108d4719e43514c1d811e2bfe367867708112bbe5f6869919da0ac2576c505156f122467b84e6956b140c24784e69503014c04e4a258116022464e4a1f8ad6353250bc6990d851d3e67786a485ef0bdc3b68ba10e9d1d4e60e80748e5707f408c8ab685ef1cac17b873d15e202140438789011e351c3ce813b142918d62c186348e6b087c51c4733886214e2396c3730c151cae2b38ba119961d4a38dca15043a2bfa387cba50b311c3628085988e1729fc538815113e10bde69a870d0e1e0c643968d470e6a0bdc395870b010e1c6c082813b14aa04643994a0d9a5e0ac2505ca1f15020bf455a4765894e1d86350862a8e1f1c3c577473f851a))) (q (ReplayFast.packedGroup 6 0x38c3664019846601b400c8027078a0ddc08a8233004e0f141e3801900d62d5c00b812d00ba053438340278032005c013812b0e85009e3918703003208cc00b8101016e01b40358067004e1c5432f83a708ba11642c5855b0abe111c36e86d509ae16e45d285010b2e1ca428b851d0e420fdc29c853b078610c42ee80d11331006600b838d0032027c09587230cd6027c0648017007204ac3918703071a037c119805d0e2a197c1d3845d0b161b5c34e807109b616fc38c85a7091a129204fc017003202941c6809f0cd20f3a04fc0170466045400c809f014b019c096899e8033005c00c8155014903460958419078e037c11d85df075a117422d811c814b005c00c812b022a1c8c2b3870301a2058c1198419078e037c02e8715075a0e9c22e845b0b161b54370865303de029402180eb031208ac3ad85f9048e0d740bf418980d6019c16440eb82c604ac05a806b00ce00946ad894f031603ac363822f041902960358067134207cc0c489a504760dd200cc1c70466045400b83c7014a019c00c894b012e0f1c033830700861c5a183c067078e252c205899d06e60fe420c80df17c2020c033806b132607cc4ca823b01a60c1c29a843b0cfa07bc389430780ce01ac4c9805d09c212d40f787571321071e11981c7004e006418383a309be136c3c184310f1e0eb43d24307811a103a0e3c01704660f1c0468d5d038d0b260f989ac8317058c06f806b00ce01742fd8c2902fe0b141ac835b029e26c4183898a823b03440b1841901be019c02e85d9023a30a42d88c1b0cba0b2429b814f11e630e40c5875f12462ed23afc3d907b611b434884e88eb703440b184190bf630a40bf82cb06b91d5e0c18c428ea311dc0a3471783de2642116c30504591c4e035806700ba19742d583db09c61c4c38b8187030a268238bc06b00ce26ac0c189a28e2702d4012822f041d1b1e052801906a9177e0b180cf0ba904762ef811d18b917ee2fd85f90bc219b408ec3ab0239177603580670e2e26ca0a6c1630192037c30f823b0b7e170c2ee8c230d7a0eb41d58cc0813f0f141e3803901be01b4035805d06ee2c6c0a68a2b00fa030c0f78b150306027c63183a71a2105360a681ef162905360358b1b007201740c1814d081607cc59d8b2701060dcc688861e813f060c03e80c318c616fc2ee8c23045604741d4809f03950d5618a8094838f019c4a44115838e005c0808114838f1d4403389cf0466106400b806912fa037c03589af016a02cc052805d132e1c0c0b180d10e26178465686c7023a272416283a7038e175c2fe817f06b2053c1aa8cb31319071e381806700d225f406f806b135e017411d81c7137e16b402181eb134d1c4e033806912fa058c03589af00ba008c61b82470482053c4e4871313751d5604684108ea31d440658233078e2da43a880c304660f1c0528019194629223a8c017007201c400b80690e0616fc2ee85c104660f1c01c806b00ba2cb45708b530d8e058c06f811d074e0eac2d581c70cd91b7e1888144857f09a41b0423380da08cc59582bf03e62c8a15fc01700da01a41198ac501be01ac58c8101057e358c05980230c3e08ec2df86110bba32b459886df14522864691814516420bec68746df802e0afc119806d00d22b1406f81011ac601ac58c861f0b7e177465685c70c4608ec06580a50032025410b826f06be194c03689370b2508ce15f80170262032403680a500d601a400c8755029e1d441e486df14322c145878097012a102c117823316222c245808083082e2aec12086e48ea301b4527875116251b7e036806b00d232c43a8847d146628240b186de860f02d4059830706991d560aa80168ea302cc052802300322be404a42bf80da019c15f80168e9b02cc011830702890afe4cd806d00ce05544aa80b3014a01b403380230032053c15f80948e8f157c22c474380da019c3a0c999133e0f0c4cd4717878626da389cd2313191c461e189868e130b2c35d4091843e0242334c6690e461b742c8470783e62dc2369c2c50ddd16c62d8843a8c8f07f45cd44bf8a0e130225cc50706523482221c963153e0f1c55143cd830e1bc21b8c1a9056a0d463b084aa85e3090461c42cf83f62e6a15fcaf9131d05360528019012d04460528019012903ae0358067047608e44d540e988f2120a00bc351097e005c07483c300ce35bc22b89ca81d30d4425f80670046006432389ce802f12fc036806713be03ac07484bf00ce01b44cd80d106a201ac4da8069130602dc05980230906115c6af89db002e044438487230f361d1c08c84410eae1614388814d0ed2263c627828f0c56189435b8c410d0634ac60387a7057e140420d85a506ea0c7c0c382fe857f01b403389e10b4614744ea87b105fa13a2088c5730b161b5c36a86270d06117c22087170e86046462787550ec61614388401780ce01b405980b70906357c06880691306058c03589b5139a02d4052805d057e32cc4d4898f008a060c03f80e7022215cc2c586dd0daa1ab4341845f088611042d680170e2e30dc60d81190836073c089cd2b09810446391811902f61d5c178877881d71e4c07484bf00ce01b44e6899b01a20d4403589b500d2260c49080b70166017407582c5059e0b24165858b13aa1b5c36e86270cd20f3424187070e2a357c2d185a113c2106c08986cd06e2) (q (ReplayFast.packedGroup 6 0x310e27e8515041930e614d829d006930961508c24986302a40558532984b0a8c01a4c1991060cbc42b4849864e0ca44244c13864e0bfa3ebc3210fad303e2c48564980f0ca4193884e81e703c40798564976b15bc5da4c0585460b9a2fdc1870bf52ba62188cf291f715c447d476583521d921efc40f19760f7c5e5435186a20aba573cae913020f1c5734bff8202197a5fbc57711f12fce40d81a9107d2fbe03d81f897d30de41de4be78912139a596c42716592d662bc8b588dbb140c36e4be3903e06a442147198d3a1c625dac5790af621a2346c8f70b31165e2bc84410d1a165a5d8c0ab09052cc62b48b30975315a40d48c328d231a445d44b598d062e9422084610b36043c6a04b5787321162164c553059112a65fd869917da0ad415781010aa612a422c4b3183520a345984b15836a06f401a478b8a0a1e2a3cfc5690f3d1e2e2b485b50dce1e2c36086b10a76086458a4b3b81a614dc11f8c0e966f15a43744a919522189259accc908052676158899d08c12cce2bc84410d1a166a47ec26911f92cc62c08c250f752cb60458c72964f34a43264b238b6a193415f44a9871a12a2590c57b18792c662b485b48dab1b5458ac48909d12c4e2b58c3d0a9e262a588c26918612c3e3b08bee961315ac0d48b0597f62fb434c86c9855e154c253453d8d9214f2567c269173a2b3c1ae4b018d9e122469d4aff9a060ac257cc42704d60fda347c4410d1e18a256dc38507812b4e2188402959f16e43284abb81f20492559c5830b492abe1e8840c95270f4466a46c584d21b12548cbf108d92a2628189a894bb141c29d4a2b884a0fc2514c4911a1928662bd859891e712f44794a1784d233ca504cce10ade15d42b8887493bf048c17249dd892e06dc25943f3884a0fca4edc48f0a0613a237fc3d70dfd26fe2188afe937b0a344c542a5854a0a9c01a49bb873a0dec1f849b7980a165a4dac1eb09651d6e21f85550eb526ce47e8598936314146a14815980a20524d6c2190a751bfe22086ff08d51d6e3ad84589357263c0ae49a984d214ea4d3cd57142e2e724d0c21f0569267631386848d1f1a3c3438be68e2b041438a498f8ad6333a4c6c27903f1262e2b58bf68f4f15a43d345b7820a05ec2db49878b0e25f624d856492f3353438f43d9851a04141ec815a92e30e3408084588ecb1d9415a496f819e356a075c58701d51eb628587ad183234824afc29f061d25763d68c191029256e0d48bd2902b142c2bb85968f37075c3cd47ff8ffe205408c87c092ab1a64680494f851a15fc2d7494b891e142c36e49498c3618bc1b0822702aa0ad249bc761056924ce2c382ea925f0a142a04923826a0c3a490c2871909247e0d484870eca1eea351c57f0b1b15a42c64407880e1a8c25448118ad62042446c5010a8120460d4878a8f770a34157426b870e09aa3d8c1a905691eb6247850b09cd1e9e2448d3c8f4b023c203479f99e2164a3cdc587060d0bb604782ec8b6f0ca42db4797871212823c9ca79151205444fe478f999e055a379c6f30e011e2e2448c328f0709742a047158e2a162a3c0c5791879116e0458035021a116a3bfc2f505c91de6077810c8ed3159c2b4883c802f005c3c0476397e60c0a3afc0bd07ed1d6e08082b08eaf15ec19485988e870e241fb473984ea15020ccc19919191cc62b58d368e53160c26b4723834212ca2dbc5b70e3d1c862438d3c8e331b0429c47178aee141c2cb427d84fa150238acd690dad1c4e38f8d0306c11c1e1b08c530b151c0e21385408dc3331c0cc8c4c8dbb0eb426046db864e2252275c4eb0a0a1b5635b86fd0b311b360e184b28d8f141c69046b98c722e6a335c32717fd19a62b8858c8cbf2f3c15a461f805e0512301cc570b31080611c82008bf705a462344bf8aee12fa1d9c0cd0765177e0698d0a8bbb090c65e418b8ac2062a048c03f0121173e20e86da81a3105c06845b182e21d420b6c0f502d916a61948c008a5705dc609422d84aa08b223ac17108e914a61298bb0891b01440e2445d87e60fc4223845b86f611620a6c4bd029910ee03f8081198d083e05480ab041e00cc1f843d98be60ac21e7c67719e90ea60d4822486ef15cc67042239756088a1baccc30352335c35c43098c3615ac2c94307853e0b9a164c699094d08ce2bc859684570cec2d241c78682183a0d8c31f0c1d062e187831517d106262b182ea829b31542d4411d8afa15cc2bc8916822b060c12381c8808f0354023411182e233f2075c56506fa126c01a40d186de0fec1ec40b7899210aa05ac19517c502ce24e83e509ed027e0c681d880d714a405e852a80bb060c0e481b10c02181a021c0530129009e026807a804b15c42438cf70b15006625e888c802f01a400c8067004e005c0598023004a0c540a28973029e25c2012c019004e08cc0348067022a005c0f9897b00d625dc0f7897503060094021805d0222251c10f8739013e1cc2052c5cf0c0606ba012c0b500d2019c012808100fa01fc4bc894712e208bc184820c813f08ec1d683a70ae6072c2c586070daa16ac34180e508c1009e119801900d2005c08083c7158e1c740648019046601a41e381150e46009c0f98ada804f1c0c00c806904660f1c0358ad31266005c01c811500ba08ec30f85bf03de308c56781831952072c2ba83a90976162c2d386d701ca) (ReplayFast.packedGroup 6 0x8f42e945df8fc6023c3df45dd825e1c741e38a60831f05540a880c506b21f84418888910120b7c62783690c4a31046638c490436063a06fcc9306b2037a100c0c50012115c2288c9306b2338c188831901bf17740aa808d02e205b40a4814508fa11dc00e803101ba03ec20783a30bbe08044b4896d12ae25ac06f83fd1452238c1d688ea8403055406285ff14ca080416280de8bff0f1c5308aad025e0ff43f245df9016023c46145dd82aa0544062808d00fa29d453b895914e2168420c803706d20d8c5378a73047a0594638404b803a012a2d0ca7514ee0f1c4ac445b852a0c0216fc5e302da29c2100c71d14c629920cbc1710289063e537817102da05140508a5b01ba298a073c175024d02866a6897b12c100261ac804d004e029c06a80d91926114422b800902da35ac09182c506220bd4151802f00620dac18c834105c60b7c5f28bb118aa11e425683a307ce1e5c25a84c301ce02840a88b070472086c13786210c120bc40aa8a6a814328b407580a102c22852075c08100fe2842050c0a1146e294c52884190ddd028607586ef146a28cc03280a081d7106c2108a4e81cf039c5098a3f148228bc03f81610842092437740e782a22c2a004c1f70011028611f80a081c3061410c861281bf1ffc04788610fca0464471404b80620e8a004c027009a035422b845101b2029c054836b062230b4004804b0b46177c1ab82a301fd012e1ac8a0702c635bc0bf85ff0c46012c0a789ef13f617744fe404b9436284c2ee8a1c8013013401380d501b2324c2288457185a0c4418c831706d602ac05380a900ce0024162835708fa16842d1854101be08340258649101a01840b1815500fa05443c98a6f14ee29b420d8d7281bf06040cb8d2514ae058c0aa804b0c9205443c98a6b14de29dc5368a75161a106c100404b881e35c41ef400980fa013401380d501b2324c2288457185a0c4418c831706d6019c07580dd0022177c2a080e7009614a40c7800914aa038455c4009801201f406f40e78146116c01a8479176216841a082a906f9012e00480dd00fa013406c80a300ce00cc4c385a10096065c52c80df82c6037c0738a6f14ee29e4534841b043e2cea4c3c0ab014e02a45d8835708f20a844c38d711376138252cc01114af01f40aa8a548bbf029c05480a3009a019c2d18bb106ae11e41bd8cad184a07442ef82eb0ab22962075c04d004e035406c845108ae30b4188836b0156029c05480a300ce2a841bd8a570b460d5c61280ff195a03ac0e885df18e613bc52cc1f1033d295e01380d501b2114422b804d192630b403e831106320dac52c8be50a52060454f8ad915722b7c5718ae115a2058420c88f294ab29945308a5b14aa299c52b8419152a05846ba4a9f80fa058c0aa8a9b15462a7c5528a8f152a10646bac4bd0de1296603e8a5900c2058c0aa8a9b15322a8c54f8aa50436106459d4a5980fa05545328a6114b6295452c8a6700ca10640b08d7384362cea6b8c4f90ac2127c07f845a95430c4418c836b01520d6420784791762168c1a08541033a13ec432880d14c604ac54c8aa109ca2a92616c31106320dac05380a906b205240a2847d08ee00bc01880dd01f60d5c207820d07460b145148c95186215046b8807d101a01840b1815515362a645518aa1154a086c20b8b3a94c7058c616480d82aa29945318a5b14b2299c1fe8537043620326b8ca0702c635bc616cc2d023535be09589f096f32d3c1658b789ad7049c09280a7003a01ea007c00f002a1bc26b4c37b1455358e1f384789abf105c21c43898abe11e41c48a2a9abb10941f74c01867e0daa02cc05919592c062b48b0095ef15ec57b8c009903034c6404c7180be31c20cec211041a067427b4d4d826204bc52d4d41892613e269dc51109f1082624c8208802f1e1400b444581be11142304d2f87a213da688c28f0601343e28084c0996b18e417f4c298ac227362ac82ea8b5f0a3c2d74769935e12f44e6461d8e8e12ca2efc4f3085a00cc150819d07ee11cc2b289870b3a18722eec23f0bbd031e0b485dc8123031c04843b38ad61da2198c061185106460b2833080270f2401e8072800704bc1d983c717b21af400980031969012e0258190934316d45fd864d17da26841b0486590ca0ddc43b4d0d8b06149c2d24d0b888204ec23645f38be6313a334c5670cd1283614781051419336e28c8cda868b0d141a180be95ff2bfc5b94d03815202ac2974cfd817202ec2974cf789f214a426b49b3864e26ca678c0850116104266bccf9081933562ad855d01fd25ee098812b12f5315e2b0855905d12fde0e8819e957f15bc5fb44d589aa15923e4c3270f91265e0bb835291f7315c45f411d823a23ea4b1cc310a81178e2f18997157e258a664cd2f09d11eb61eb87ac99870eb44814cc1873a104a65ec21906b92d761cd844908b12cfe28784f88e6b2d7439a8b3e995b022c6564cbb84960842659c24b041932c60c78212995b0dec01a4ca384aa0852645cc510ff50e1e1c383ee831b11642ad856308962e7c0c68c8585d6322c1734bb1814e2ec25fbc11d17ed31ce12e8532988f311c4104c5791420c8443d4b73864e0d7a5b8c49319be13f40c78c42938f271c5b883c516e530662c38c250ac9301e6038c1898ab0bac629c0f90ac9314641281fd1081311e48d81fd1141)))) (q (q (ReplayFast.packedGroup 6 0x107c00689f3018e27c416b815e818f105416c89eb00c603d44f2807f039e00742ec8c37183630d421689fd0432108c4fb89fb097a28dc05586ab018d086607a89e500fe073c20a82d913d6018c21689fd186e30d4055801d13f210a44fb89fb097a31d4063c07b1289003610c842d09a217b410c841f01ea279416c89eb01f203dc0178709001a12d426789f702d2031c4f6416982d2073c06e8031030e0bf41e682f1027e1074303846713f230ec1fb84e30405031e46f84f109e6159423c8a74801b13442f68219083e03d44f2816905b227ac06e8031005e22d406389f914ca237c5e589ed08ce0032063c031043210ac4fb841f01ea279403f81cf02d20b644f5806301ee03e445a85db0ce6134432285ed01ba00bc49283730bf6237c29989ed0b2a167417e80c70aca04fc16682c7090a11a22fdc0630e12138c1ee846714ea159427885fa94eb16742414a7187ba0dcc52c4a6580c6138c27985fb8bf627b252cc42b13ed22d621586d393ee135620c89fa89a3086420f80f513ca05a416c89eb00c601fc07c80f7039e175c4fd8419082e27dc4fc84cf19f1086610c841f94ca27ea10cc9fd09a2086401883bd13ee039c16c89eb097a03d44f2807f039e05a436942198842107c10c44d18e1213442c3812689a312d44fe80f513ca05a416c89eb01f203dc0e7802f0aca126446f89ed14b60f3216cc2d903bd0b560f38945048f078445a41df8e12049a0e7c237039e27f4017824703be132c0ec411b823629644f341df848e077c4f7823d05a9073e0e7824684ff134426a40b5862a02d4187424793d6091c12089f313da0c144f5823b13de1c24014823714e2091c4f98023017e09044f6824913fa00bc5f2827f0b463372538c9eb049229be21689fc94db1c240914a65819a299a531c1f71add1c26533870902ee27ca384ca6314ca225c4f582cb048e279c0648709195227a40f589ee94d7349410a40cb8196299a534cc8313ed0b5616a89f294cf21c44a24a6593ce04bc531c17513c5296e210841f13ee2f344fc4a59825e047e08f8944839f08fc0e741df83be27c252bcc8313e929560b98128947b105c1b783da839f07844f7411f83c627c2008c9ef03e627c2006c2fd027d002e0b580610596002c61b8c450c1200440e7400b8016003408f46f78a6e034c11b825904aa27ac4f68a3d13d20bc45ed82708a5703dc629421993f233e44fb41ff86ce14aa06fc2390432037c37b81fe81d305dc2d184f301d1076e4f881db13d107b60f689e894a712d429f853080cf019c06c80be94a3059411e866c848702041218c36949f106420b841b13ee27e44fe84c919f12906066807484e3086413842d985b227c216ac2d513e10f3604083cc947f27b468389e4947b284447d4a37802a0062508c0d304920f1c0a64a0584761bc46ad818713d208b44f648fb928a07b60f689f08ea700040068752916b27bc11f80d3078e053444dc9eb112f07944f8415f82be049a43fc01913ed21c60fb89f08f5f1ebc688484d898e3512385c3910e151b6e36d88b2804b2134429864b004a23ea325c64b11360c8443a485390e222d41908896909b301c3ed80251097212c429832f10fd212e194832710951f6e3258329064e21323ebc7c90fae1f6a3e4c7c90f9d280660388fa915f22bc10e8219140922be500821b159522465398891072229fa448c35b07222a6a433c86715620ffc4fd486788020fec4fc47cb819a219c1fd8d5e8f931f243e54775912221ac19088ae88bf110422f4713820a1c4a3aec48f1a951cbe3ae872e8ee70a541908d268ee307f42ffc2690bfd1d763ba87730ee21d743b3c1fd011602140448087011e28f450883d702761d9a51ac39d19e128ce10e821b151910260478408944304b454e49a5851e2bfa4a9c17b14fa28840a98af28e5b107439649518ad6345a4a6c951134a253410c8952934b086c10e89a485ef02bc05682f7069928be57d879c92bf0224043834712bd26e6045808909f9268e188897a92a325444d1821f137128b61ce874719c925f62c1897c944700c42268a1d832e11e250dc413081e0e341e88aec942b02240458c948d9b0e8436641b9892e06e46724a1383763392346c3270d1a2dca4ddc29302060ac24c3cbcb081925ee18c82f68e9f06a43a7496b830608ec0e54013819a004a4b4c7c503521faa4b0c58705dd256614781fd06051bd62bd832f0de9255e24c84f891d7126428e84f891c705b417748c386422efa45cc34b0245220617382eb02e631540914111822211e2430c01f18f92156027809c901b14740e3480b885a109465c47ff85220ac206fc0df18c51f96197829505fd1e4e2208d488bbb141427445d389322cfa1c8c7930ba617720d7c21f002a001c30385cd0c0202440d7848b072234f23cbc50f19711e4e0aa85dc8c9722e4440832f10a90536210814c8c2710b429645ff97360c8432545dd9446053c50a45d382a62bd2052c03f043e029404845a1805e04321bfc02d07450d8e079810c85bf3494106426f884a11dc3244201884a19220c7c37f074505e66928be481bf319c13740c5806e01ca004c0c50012114422b820102aa324c0a880c5011a01f41888319062e037c0c785a102e205b40a4846708ee103c2ef817905be17741b4836312d225b44b5896112ca019420c837307fa) (q (ReplayFast.packedGroup 6 0x19c61b8609039201d6165800c80cf0004384816b0019008e1e488670f960dbc52085030b7e19541ed4019847e30da00ac9f713d610b44fe8a1114cd003e24984b2801b048c4f1400b98be278a003cd2313c9000e536800181c227dc26a89fb001600044fe8019083e001c07089f7001a278c0e780dd13ce058c00185d514c62512000c0e113ee00044f584bd083e001c00689e3039e019c007400b800e00044f580e113ee00344f181cf083e00544fe84bd001627cc12789ef0dee27ea00ac007000227ac00689e3039e037412e825713e627b40b582cb18d9001e20f800d13c6019c00089eb01c227dc03a89f3000e093c12a825d13de27b44fe8081030e23ca003c0070032031c4fe4007801a278c0038119058a01d44f980e113ee01840e78c370b86008c00089eb002a279400689e300c2073c01783cd0de227b40c1830d1a0a341c4f48229042e0d6460889ee80470eb403b8a66800f01d44f9800d13c6073c06e80230052001c07c89fd003210b42d18bc9066203f44f38a531ade07dc06d407581c227dc00689e3000227ac03081cf0596001c07c89fd003230dc2e1860901fa0eb408a807511f627a207ec1cf00021bbc4f540f9800e00044f580e113ee073c25e86ef018f03844fb800113d612f4280801513ca00c401180290e120204041878d13da27e4212847707ee02fc5d884f50e51001e00089eb002a279407089f700621c2405e80070102020c4f689f904ae11dc1fb89fd090613d425e87290f19001e00089eb001a278c03081cf186e182400389fd04ae19bc4f6400781c227dc0e784bd03990006000825313da096c4fe8081039e09344f780cb001a278c030825913e605ac2ed8673000e19b42fc85d90c1a30dc2f080bd01ba1c244f3835b018e175435e8d6f03c62512063c16b090616540bf81190669001e00a89e501c227dc23384770b9e27e2000c01513ca03f407d800d13c6073c06e802f083e000400389fd04fe00640ec82c500ce3112003c9fb03ce2514070824713ed00064fd80e113ee000416a89fc800300344f18001022e046420f8061039e037400c85d717b2046a000c11f01c227dc00689e313f6107c0e780dd005e0004003806782c6279a000c0e113ee0f1c00a89e50062020c00089f900e6109423b83ef0b920fe43408436800f018419885db183e0b14331800703b212d43554019802a2794018802f0102020c4f689f9084e13cc10a814307ed003e330800f076d005600c801513fa225c4f5800d13c6059c03f80e113ee073c06e80290e12094420f80c700ce25144f389fb025e10644f88331058a0b2c0ff89f2818f00545374019801a278c44b89eb018e0b2c4f982c513de006400a89fd0e12168c63740c793de031c4f9801513fa008c0148bc910e2036a063c019019600544fe800d13c6059c03f80e113ee01840e78023005200bc38480c718ba17640af80f90cba18344f682fb085a085405f84e309e627e41b983dd08ce2ec42ca81db0669031e07086d28033032c00a89fd112e27ac00689e302ce03844fb81cf01ba00c438480bd04ba095c4f989ed05960bf4063815f027e107423389f907ee148c2414015883e03844fb8421112e27ac25e800d13c6059c03f8061039e17642ed8c1b0cc606440e589ef03da00644a28015000a0edc08c8c0c839700344f1889713d627c407089f70842059c0e7807f00c2176460d84bd03d222ac4f4419181c227dc210800d13c6059c0e7807f112e27ac25e86ee82d3168c5d840f9801a278c03f806101f1057e00689e300fe018417e80f98322279a070c429193101d603a80050391031e2f58609030e0b2c0e4400d806203844fe80f914b2003407089fd04b627ac063825713da19bc16281de818f003407089fd04b627ac03180f513ca09744f9825713da0bf40c3825113de032c06380bd00fe073c06e80310c0e182461d85e9186e080c09f841d09c6057a07cc00d01c227f412d89eb04ae27b40c3825113de032c12e89f3017a03d44f280f901ee073c25a84cf13ee05a42f781ca81c3003407089ef049609344f689eb0432181c16384b505e10b1e10c8607001a03844f7824d13d6092c4f6818710fe003405e83ba843303d44f2800d01c227bc12789f3049627b417e824d13d6061c06380bd039e03740188c3b0bd2080c09f84e309ca057e23383f713f103860af89eb01ea2794006825913e6094c4f682fd01c2076e1ad89e681c3032c07081da83db032c25e8d5b03d9057e52d80cb018e03d44f2807f039e003405e80310e120ee44fb84bd0dde0b1409340c781ea0b5c4f2400d81f203dc01880c7001a1bac4fb413d93f212d467c400d827a27f401480230e12031c05f80c1001a27cc16c89eb01ea27940e784bd08420b3209ec02900461c2406380bf018200344f982d913d6018c07a89e500fe03e407b81cf00620b1c23484e309a227e420a815f116a15942788c6f13da0b140c3866f0c0e182461d865d186e080c09e821882bf1c24006815f13e5105638480f701f200344f9846909a227e425a84cf082a27da268c4ef02be1592234c2c7018e00344f980f901ee213463944158052008c38480c7017e030400689f305b227ac07a89e5039e1074166c2cd05af05844f342cd80fe1bbc1628c68858f00342d189f28433138c24c8a7082bf167c1718c6e818f) (ReplayFast.packedGroup 6 0xafa384c49d1ab9008e0fd80228e0b19442dc89a88a5714ac09146dd891e1b721cac36d07291bde04782268de70464146899c8de31034377c3d117311bae2b184588dcb15ac5fd46d3864232f45cd46c98a0226a235ecb7915c91aae2b487208d4f13dc27e825705bd108e12a84228d2f0d1c08d4047881a011a339c13b1999198e22082d888e711cc21283868cc304ec5994353815a0c4c1a943e38ae60f8a227cb9f08b11136227844d006918fe43c88bd0642227a31bc5a50905188e20d853708791846249851f049518363fb8077113e22f442184d51239181e51089c88c0b06a450f46019466000211cc081047230da0c1c1ad030517ee0bd868c8bf31bcc36345f38ad2164a021c40f008610320ffc13b03fd127e2438cca840f081c24f8bf68bdf0f9c65c45ed869234322f5c19109ad09c61d6857d0d361a9c44682708bd3124c50945e5827617622f0c17102911766190863709e117560488c2f0c09174628e8cb886ff006c1bf44f5827613d22e7c0850469093e1a9824f0f05171e2b58bce8b5700a4086451f8a3e32e22cdc13b1522313a2b7c63f08b515562f981568a9705ec66c453d820a135203bc0770fed13d66448c4889e30c8422d44e996f62d9429b8b7c89ab05ec4d244d18966003c1c444cf8096287225ec14f16e511a64258852884f0c9c68844238aba158c535442181ee295220fc0fb029510561bb8ce107c715d42b7886a87bb0f8c51143db883632021e6c41d1ab103161fd8a3c8187030c06243bb8b2a2afa075c07d01d504762b7811c876f2f3420743a58ace15ac41d437980a60dec20583a286df11dc5e541898ab606221b3cd5517090d462aa830084cb0994284853a866b0c8417f430d8a0e350a13fc27f10810bfe14a82d085fb15e41938c5911ee166a178c1d503ae14b216cc13b1a710b5e5e6840c85ab124467242cd82f62dca163c1d70efd0ace193878082df05bc0a442ad8ad2037a149c569090e2f44665427f86ee20d2138c4870981097604983de84b315a45fa421b894e1d8412341af96be292c10d8b6a835b06b448a850b123106b628285071225060e48b891d0a06246a081cb2f15c604bc4e8403f8306018c10f803f00fa181c0d786010b5606b414981031315094e0478bab044d09462c282e711720baa10ac49909360852126c5050e3233b2125c4fd09ee095c29841c9839222bc5014247851e0aca114c9371a01086658b8ad1025e26ba10bc25903b1080e09d817b06423024668845a83ff0f5c34884e683db04ec22d41e9820a26f20f1c56b1609077e0d4869d0c4e1b220edc4850a961c3427c4015802a157c6b141cf89a613f20e6c0c709422fac00f810c83970a3c1a841138afa1a0c35381128197109406541c9811a22bc564821f15a906461c283b8831f020c396418783fa276a0b5c4e91a7e0bfa04bc04f012d057e1c283bc828730e42b2413f9092214209ecc0710f504a6218853c816700cc106821304ae02ca08fc49f0029046e28885a4822b0c8407ec17b1a2903e628a8c9a81c30e7c22c40df82f62fd206ec1051315032e1bd83f6818f00c4010810c80ef041442140758932124c270407187ae2cd43c9406d99be063c27b4069851e06a44ac81fd0752054c15940678d2e0aba01dc553090a0e7467282ad08b1008e2808d40803307f43f2401587ce13f2008c17b04d22c9459484e51639002e0678018800f1f243eb8329065e1f42002c0531959000e0358531084e13f2000c89b13e2000411d81f313dd00060008a4f13f5000644d80150006278c00280c1015221c44a280010e12019c4f48183001616fc3088c2303920b14008802313de037c4f689e70dca01fc003400b80ce27a443889450076000c4f180050182002c038406783de27c2011c0150006278c00280c110e225144f381630bca27c416283670046020403f8a3e8047000c4f1800513ce058c4fd80c1015621c44a2805f0cda30342df803d00ee27d41e38a68802b226c00189e313e605ac00280c110e2251463f80118006278c4388945001704bc4f34005801627dc214800b13ee004444b89eb00ce00144f1816b13e61c240b389e5010e01b45e489fd13f614dc68989ed0476032c03485c70c4609c44f881ef13d100164fd8015001627dc0368011112e27ac11d8871128a00043848129058a01a42df8c230cde07240e689ed000a12d40448cf9178202fc4fc89f504ae008c4fe406993f6002c4fb8871128a01a452b406793f6005400589f70022225c4f5823b10e22514065806713ea00f41e48c710ea6020c09e4067801627dc1bc800b13ee0ee400a800b13ee004444b89eb0196108c4fc8083077a12d40338a0513e501a601e83c91481019e00a8011112e27ac11d80cb00021c2403a86ee802b296c4fe800b13ee00362648d1e801727ec1d28011112e27ac11d8871128a032c3848a11002a0f1c20c89fd001627b40448257017e01a44f1800d0e0a017c3368c3718e217442df8609000a01dc08c81c8801b05ac06389f28017225c4f58871128a004450889fd074a0054000806713e6003400580c784ba1c240b389e5010e1d3405f400d912e27ac0c38081083221c44a283c7002208ec065805f00021c243368c370ba216fc3048077039204640064067912e27ac0c38081083221c44a280110476032c02f80010e12))) (q (ReplayFast.packedGroup 6 0x1c524e5cc4309ed01b64358c4300d927260188740938b02e4053828886e31fd43f387e90faa1fac3f183710f7d270e047813b13fd268648885051219255610689248e830fb450e43e587ca13f2303c60715b913d627a8876878b1d044aa83c507922e3a3a0cb8d13a60f1c5c547118e821c424b3c84b0a811d064d087410256259a4d2c6490495268609689a1134925b61e483c716dd259e4b3896c934b2a0c1e28a84934304c40978a5f078a2982108c211033d267608c81c892ab27541e189d6929f2f4c3f544cb899607e24a2cbad177a1fb249bcbcd1a3e337a27ac91b121a227427a890691a724dc4d7471195ce234c388898289eb15a427a4937969e0f1c5a94925800613e2490cbcd0992337a47dc4f909f6022c26948df967a28c410e8b44899b13340c848db93860f0c4e248d387920f1457548c78fee240440f88790232232a1b3c367118e359c4e748d1823221ba463cb7f0786272a0dcc11903710e2e64b838a8ea7114c2b241b995c62b8429b8ad880a328b451a839d16ba104c02880170372025405583f717c11ace34e86b30ea633b225ec427097a313a391c4850e4523160d0822484b7096c2d241c3945a0e740dc81c3002d2306220888691730e7467548ab8342040451647618736219a311c8df061d16be6728a350ec228b2070c56301c1108e2b585ae86770cec45c425d88fa0972069c0d30c4510862bc845e86170c2c21142dd85ba1082452c44916ad228e2b589a0849315a45fd418f80ca063a074c42d01d1033e0678a50829b09240a648878ad6253a36ec57d0db922162188b9c8e5b156c2f543f18e121cb41f8486388aa159242dc5630896112442882c286a702bc1a948378ac62d5c070c29b05d20384433482f865e0bfa413c50504651f6e2af856102ea03fa325c7db0c9515d62b885730aea218a403ccb50df1200e14a83508fbf11fc05f42ef8b0a0bbc0ea854c8fa30d2428d860e84af095c68e479b838206dc01a4763867a0b923b0c495092e0ba239cc42500851cb621287088e2b067427d4709888e0442378c7dd0ac91ba622385648c37012422c421584aa0852183c349017d0ba6085861a816b0a7c18382e901691a4621681c68d170ddc41b461b821200d2309c2f505060daa293c29f068e0bbc240816d02460c3c01788de8a4b149c29280be8b1f05b44b0456f86720bd43cd456790a615920abc1570012056a2abc13b088215ba2aac7d119710d460fe835089e3349410942758096005a034c06904e90dc609d84410c350d461eb844102761d8c238427584ea1f8427885670b6a1b5c60584dd0e71097623f825c84eb13c43a6827506a20c542aa88a7101222ac41888cd02f6041415a86250c5a2fc42fa815d011e2304378838d06e115562c788a31006209c2b981a90e290d4613a8351114e20c4444817b020a155c2aa427586360c4c13a458f8ad205ec2da8bf50dae0c7c2c78c0b0c6a232213ac74d06a211f44448557114e05ec466880911a2110413a88d90c36230423f8d4f011a1a2a13ac8cd11a2110444488a70ad213c430984dd0b0a235c13a885c86a31d341a884f08c371a4457e43518ad216d436b858f18162214464835108fa2312309c51108fa1e34239c11b08e61c222abc13b08fa2342278c4f100d30c5c3a685690d9e1a842c9862f0c361b9c620855710620c4418c8889101222ac0348d0111b2235c2e8c51d093217442c187608a9b184c2d244f190b615343a684f10ad21ba42da87e10c9a05ec403454d8a9a236a278c72d09e11c1e29582e489e3221c46a88d3114a231c3ef857302f620bc383826909e1216e4528b37114d20be46a88c70fbe20bc2b98a0c8e5b1cb42b48785119a11f433188d08e5b15a43964115822a15a442d48f381fe038401a485b97f61e1431988890fc2233442e88f305fd045644388d5114a1f7c08a885a91e72224453832110b9130e26584c31101232e5038acd043a2b5a1ffc3ff11960ff41fd8a4491972e042008a4687ff29245c483ff170522e61a082f7068922d62b58bb68f231e4446d48af92aa2fea379c5810de522ae45588308bd7157c2b185ea915706a4404487f850621fa44dc0d70135113e1828708802f005c227444d802e113244bc0171241073e00b81ce8287005c0a140f9802e03e2002c0170009016600b8058911b005c60c4281802e0a0243fc017190d0d1600b834490e3005c66d486b802e32b20c6c0170319219e00b8c3890a7005c6124851802e2c52152c0170549212e00b8bc8817f005c05f4035802e00d23eec017173d1bc6209808d02ba05ec23e86f10fb921060f58540906b05ec1b042e982da0ba2403c2bf0faf0c54404454d8a9a33823e8cbcd09ad1f2e0bd81051aa51f2628086c48b1b15cc2c6479199c215cc4654557966e1d32278c31b100d09d624382950afe155c278425d802e2bc424082750a82144412e8cda86a31b9c620813b0c6a0c7c1a88d388f1b005c57885110a82120423f89208f07126467b477f83f613e23b0cbcd19ed1d4e5498be68e9b1e1446a473986ee2322396c6e911111ca600b847f0e7111ce12a819d02f311cc0bc470999421c2469d44ff8932147427f472187421e4422c4719813a2a040278458854f02745408051001d0a6615382990219134e00b84d284131474104470d93522c6436047058e0a) (q (ReplayFast.packedGroup 6 0x136c1f284930116001c0fb81e503e6088c500814d117e033418d8820829b0c5c00383130446016426d81f3078103361348acf06ba2d244e08b6d0ca203341e385b9029a26a21e0c3c114020d3c18d814304d224f468b41439036141c0a143c194021f6445b885711061b1c14a86fb0c660b44456422380b2136c50441459a662a220a1c1450f9a050c3fe4145865212e42fc86fd02f616e44d487be828705ec38241298d7e26a208ac7851176215c4028019110503863c288211142247445f887b188e17fa05bc08f0445016602c84e0811733e461584f680b3001c0fb8007062e07bc0f283f306260d3c20a8a01016e05142288059109a33f46818caf011632fc539408b8626229404580e080b30514189811500b211441c68313022a012c6b48a1d09ea0c6c094405988a20e34189834f14022294045839f01c20c6c262896513b2133c1b780e702861214252869b188201645da83e08287133c1e083131402050c2b683c501fe04d41f088a1117e21ec0bd85d887c315a461e43c594020d3c01a8a1d033e0f440fd83e3158204c44bf436f81960dba0a2c313069e280408a8459028a13241e241458abe156c2f5842909ad02de18b800707e60c4c1a78415140204540f280b708a20f840258861028a0adc426414589320c4c500834f063613e4540820d01720512224c4990aa90f8624c8313114a0e7c512831b10ce213465c84f91ac2102c1f084cb041a00bc0a5834f09d102de24c84590ab611242aa80b70789133e4d0890e88d3275c3fb43e387c611a44eb84eb10ee046447f44698fea0f0436a87ea87c7240c1f187f882531e9c09443f3857a001a045c31b01150f8e08c887a87831fd43fb85050ff1064e6b484ce813f33e41e080330ee90096678813e800f147c003846909be14bc1cf88a5071a0fcc18b8313069e04545788be90b12039c42d88670aca0b0c0c984a10342210428a809f03e200942f183e30f9a1fc43f383ad0d7914be28f838d08d20fcc003831706260d3c18d84df00960094540819714e5147e234831706260d3c09f8785010e0214274ca0114e511a622b83f3062e0c4c00384df022a042c1a784690f0a28042748c97078911a6003810b02120aec23481f500f61504051845313b511a61f98589062e0c4c00384df022a042c08482bb069e253c22984690aca23ec04484d289d307d44b1807a88d3347c1e243f389ba001a1bdc20f08b206d40de87f280b31e1441087851236228445f864710f5001e02c81bf000e13820e9cced15561fba02cc007062e0c4c1a7805903a6275214ec3a10ec1074e003807509c226e41d0839b10ce0b0c22a8c0e80b3001c18b83130636083c085810900b2022c27082810965016600383e509c1001e1898317000e136c08a400780b207c418b8313000e0c6c0458059058206d40df81bd0572216c0e9801719621e14500834f053a2874073804b0c0e010c68189e2853b0c5c18980070636022c02c82c1036a06fc0de82b910b6074c00b829d00960dbe5d88042853b0b040de81b5002e0e340df81a106260c5c1f941d3802e0dec6b480e706de23ca045c785015e02c4297405989b6001c189831700b2022c0e9804d08ae0b0c2b1829d143a0ffa0e9c3130f0a28041a7831b08ae0b0c2b1829d143a049430383710e4e20da045c45701160b0c41b8d6880b3136c003831700b2074c10743ff976201ea107c6eb0585074e189831b0202042c3848785081a02741ff837080b30c5c18980070f0a280418d834f01162f341e28059027f216c22c40599ad616cc3c28a01069e042c4f4807b1a06083c06c84e9118d001e26d8a2506260c6c09f885b08b2001c0da82b903a6016402583e107ce132c68e8468899702e424144698932213427c41d38932147c68e84fc800f04fc512885b08b20c5c1898499069e0c6c161855d05360a7441b86a7024a2a044358bcd009a1e0c26589c5195e178c0038a72827f0c6c15d82c1062e0c4c08589f103a626741a789ef0b1a04fc234499d88ae26722c6c86116ed04fe18983171402163409f49ef8582042c189831b057627c40e98499033e0c5c08a838d133a27bc3c2812991ce243c40c88b30fd605ec134812893df0e4c2b489ee933b26744f481f893df114c692856d13dd27c624c8a250fba213427c8529041a32cc0548bee93df164c67085bb11161f8c454885f066a23824f6c89503fa20624f5c7f308b121261d1804b10d612744244965954e2aa41e3896493d316cc209499d994e104a0a2c14514e5065605e80ab124a0a240ca81f8870b0e145ea8ada928b036c05f47bd90ae1f64402899d115914be29787bc87c70f8c4a247bd81120d3c3da873d0eda1ef43dc8a0116c1279e10e881c93b32e445c983c713b127963d3891290fb121c2608cff094d0f960df800e816702cc1f24849849602f44aa4531815202ac2984775893a272a09fc775027e0cbc424887c8eaf1e140c18917116e1d5c439445d9a02346448943e9914a272450e83e908b9192e334864a93c71fd43ea87f70f7e2d843fc47f38abe26e43ee46a38d461fca4edc4d30a1e303a4ebc879023224024eac06b0f0a28040c18b7c929f1e1450043ff87fe274a1f9c125069e1e145008607129d0e2e1f9838a93a7222c42f88e5040622a24e7c0a903b110ae2b48c3287830f042158cf9017a) (ReplayFast.packedGroup 6 0x80a057c09d004200ac057829719ce077425040af815e06f40da809d0f0a0084015831b06e207c410780171a6a178a107c02103e21e141b8804b024a178a0e4c56908b902be18b8785063600840158515013a0dc4161820f083e2a0407385e303ea009c24080a9069a224204ec31b09be06fc010809d052e339c2c2810904a2042c08481bf0f0a114c2b2828103c21db439e8a2f0f11027601580af062e1e14080809d0216042414081bf025f115c25940af837e00843c2831705862d7410785630aba0fd414e84f1015d00ae23e802b057600ac14d85610aba158c010831b04aa0ae435384f9041e1484324402b88fa04bc010810902160724144858504460944015838503ce01a41bf8366851304bc084810b062e1e14080809d09a60c6c14485111a760f0427b428989c20726097845707c904be01082c3037e0c6c09780fd09c104be27481c881632fd4097863e815f028c0578289016111765e8845c8a3f1c74677425b83b2085c12d451b872605ec0478457144d14564028857115222b444188b1100622ea27dc8d111e9080e459886f120a080c44a44f5923223bc43c8901103e2424401889e8393156c2ac81c908b213f41d183eb0c9113a62ad855903921164025886110d6083429184f680430af4010449d89020d32234c0ff0d56279217bc9190f4e243a038c81d0f4e2062010c31b05e6016423e82b703de0c4c010878500e2137c1b882f300b207dc0f9831705ee039c0af847f090201a42a087110a360dfc540894487332ecc60a85a485ef01a42ad8459071a2a040258861024a084c3de837105ee03fe0bd80fe85ef1e9c0a5c91311fe09c455540ff920a22542f2886e80e30c6c03840cd8faa1fdc3df87cd0fb21dc43fa40b1815e02c4393877d0e7a1ed43dc852d002101c6189802105e601643c28317056e07dc0f281f303de11f4270861d095a2d741d083bd00e21784073844b01fd01c65408125029601c40cf803505ee1eac3da87b90a060332038c14b024a2a040fd8c150a5e147c03884f5100901c6540838d00e202841cc8555070d0e66496893502aa249a038c2690a6e203c40e881300e2205a010c31b00410e1e68b854b17e909561068be5017202f42918636825f164c5fa8653057e200419087fc813b1c9c3b687590efa080c3ce4075900a20043df87fd0406205a010c1e505e61e1418982bd004234d417b876d14161d62010c31305e6016404e847d0042007c1cc81c900ea16946ae8be509f501d603a812e83930084274412f8042007c2918521041a0fbc27e409d86260bcc02c812f013a11f407e409d825e0adc04e80750dd10276097831305e6016418b809d0b4a05dc1a680bd04aa13e427d849d07dd027617980e705e6016429085230a020c4c09785e1013a0af415b81f703ca07cc0f78785062e2b6c0e480cd069a11a42b2838709f911a63ed84d2819b1ef406685148393138418982f300b2148c16f845107c904be08a82f300b20af45e38b5d08fa13a2066c54b129a0724234812f019a15563ea83210f9913a62ac84e88a3f1454297851f100a152e0bd87be8a3f147c27a452f8c7e29ca27ac4f51151147e13489a901421b043ea86b90f99145628a880510021ff42f288168a2b145447787051151145627a8705121211a44e1889e89eb215c44188b1011e13d2050c0a114fa26540968abc832b104c0278095081a02ac3a14057852e06fc1798ce707ca124c431858500ae137c50a831704160e6c17489a5015601ec0ca44f58276283a275c601151513a62ce842a8423263410844d7852e161425081d1055a077467342ad8216042415644cf88a21592264c48110e1131614389628973025406b8962894316141288beb110102ce1a980b282df062407f816f05c911ce1d1804b10d61dd2226c1f90b66103a105cce70212042c269829706260c5c22389c905d207440cf820b082910ae6ae84f6882b265c1f9c9df02ea0b921f6cc8503f2156429f84f88167134c059803487c700d41f681ce878b1504653845708250f062888541196600cc6ae43998a2203f42a08559196634ea1a9c0ad06a626e40918c56869f16141a481d505cd04a62838128859f06d4226874110a10ab615684a1006a159422a8cf0855b0e64135840c844716142698565110207443ee414d8a0e26a20a1c5830a3a126455981430902135c1a68bcd04aa13fa0a1c52911d5045617980590a22262207ec51108e5016602c84df062e03f418980591402137432540fd863604540a180fd029a0ab4437414d822a050c18980fd029a05ec1af864d0c9e18cc17f8b1911e905361568894822b03f4189814300b21f543e687eb0f7e137408a87f081fb01640a184dd19c603f43e788750a96302a07ec0fd0d461fb20a1c143062e22cc45f88570af60f820a1c31719c62e8442c4115890e15a42da85930c9a1904369842a81c32434473890b12221eb4482408b91b2142c46b4059862e0164045878501c21fdc45e8879123a15ec189889f09b6060c2fd40e1862e022c189814d06361e1450080e1022a088c36387010ca60d741348142822b1e1445d8857022a14142bd860284471e14439875710360ca447e414d89b60162045c059062e136c189808b044624543fb88bd10f2247444f857702f62dcc346864d0a0218e41678d4081170c5c189834f00b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5a097c51d1565048622381930199046e5408855013633ac5d841158a0e1cca085c3a10736214c2674109825a2b1207fc73315a6140469740cd816633aa065cc0507e502ee17a85590ac20d041a7854c8167031c1f840af87ce3584216824a813b161405c834b0a99025628e8d4081171fa41eb87e280eb148c29080be80e30d0c6864059891e07fa028c05110d215f443940518afe160447c402591720142008c813011e2382003c313012a009414b800703ae24cc2c382e702e6136c18d8785062e2e8c00886e9088e351c24284990712085423e847901da04fc62d83d10816339c12781a100b222cc45f88bd143622ea02cc05900e201d4253869b0d6213b462381fd1436207a03ac90f1032057c3f5817b04d22c72038c81d12321fd4134895280b3225444f88a114362272008c785004a0c5c0038587052e02540eb82e7126605cc26d831b11023214076855f0936126410a8029003a339c22c827503420e34065836f0b0e075c1738933069e11fc26e8ca5081e035c261801117a622ca008cbd300e20bdc48680110fd5009600380590b06039c04e84db0636174418b847d0bc21e141cc84dd012a02cc2b480af071a0094080807501161f6442b88ad110622c445d813b0e55022e2c9864101160452059c15f0fd613ec4988202816314744ab8ab3040a127204ec31b013902be2b485930f4e16ec45d889d10ca1fd419a88fe813b1e1418b800700b2136c26e809c812b0adc00384dd05e6016423e82bd012a02bc1798059000e11fc18d85d1114a0fdc20640af85e6016400385830bc20c6c2e880e706fa115c065845112fa29ec4794095862e1e1400382f300b2025418d809d828611f4066851509ea03fc2b4808a812b136c0034033938e25b446d4007862602c4160803300b202c404a82f3015e07740038025071a02740de831b0f0a0c5c26284b903d621040218501085a0f4463982e5174602cc55b814b11b102ce44888b2816302540198059063602bc003829705e6339c084810b0236156405880b30242075405d83dd1a8e0ba205dcc79186214cc02180bb165904860fc8287194e010c43584128167074410840b188ae27a204ac03300b20c6c0578007052e0bcc18b80950212042c1a980b309a606d40e8819f078a13cc29f844c812b001c057803300b20a5c179831b19ce06d40de87f3012a0f9c6b189cb03ba2e8c4e64095806601641798ce7036a06f4003831b015e0c5c14b80b31082144c0ee816f0242120a036ccc311b900ce18d809500da00cc2c280af0162046e14b800702120b0464285af03a20ab2058c2970b0a144408d834b18f203b41754095806601b405784df19ce001c26b8511108100ce057806d08fa001c05882c108ae104c0978033012904be4c384130a22329c2a040b195e220dc01282c3036a21040588511014e032c0214115913e18fc43c81ed121103865f88b98812b16cc653804f03f2273c04a40b190b620dc4528127029223ca057c4e1000e02760df85ae80db0c6c0f7806c811702c41c3817b0aa901b604e8007057a01b41798785062e262408a847d0a322294034808b130e353c1c6839f012a0a1c23487eb0fe21f9c13881d2813b01b4270408b91661f6442b88b7115a220c45885690afe121c08c83ad052a32aa036c5af000d015e051807a800f0c4c003402b94560442010c3ad10f9001e0368317004200ac003831b052e1e1464b808b10aa04240858057013a02bc1f8856d0066084c070812f03ba15a422b8415015202e403d89df063e30f41b388dc825f239c40c88f51216057c46a808f075a28ea070c06d004200ac084810b013a001c02b831701c2075410684e081c3105427080a900f6263204ecd47000e0b3c10540578216042403680210056001c18d81bf00ae0fc41cd820e811701b422380210056001c673822308b206fc0c9406d862e1e14015806d013a06fc0d0808b039102763c2802b0042001c18d806d013a04bc140825503aa0832045c0e10ad209ac2da83bb0d52022c1c988e911da252c470408b8776022c14d420d841a31e212ac25508a6042c010802b000e01b4262807b02120a5c18d8c850ab208441c582e88503115c12a426b91e223741498916825f095403684e1021604243c2831b013a0a040974255804200ac003806d19ce1e1418d809d037e06f40da81a1062e005c1c681c983920382106c42d0a65038614480e0813f15a45eb406d804200ac0038317052e088c084810b06a6134c04f82c100d9027e440856503a21fca036c0210056001c3c2831b00ae0954111810b062e04241a984d3052e15b4135803500da272c1f5820d0a5223ec280829b03ce027a14dc8d511ba15a44db409f80420c6c04f836685131b6c488420d899608341ff83ec84d700cc0e8842b0a7e0ffc0fc425580560084003831b00ae1382128c1d103aa2552111c021000e0c6c02b8ce7036a06f41bd84731091083e26884b3010e0a02101c8b3121a225443787731031057e4f6890c815f0fc41358708805711f4015409d8f6a1db439e87890ece1e72015c09d005600843c2831b06e201a40578203052e1614250834f090211fc0af81d1052e079c42a8785062e083c05f872f0e7a1e2428d87a2841f028c174837d06cd080e18b8785015e040404e802b06360dc403a851510aa01a408089d30a36) (q (ReplayFast.packedGroup 6 0x94c5f9890b09be081a0dbc007107e0a3c0db898a83a302bc2c941c582ae0f443aa41bd8a021dfc3f240198af600620d7c007107e06bc0dbc1050fe106be1888899000e1cc441f419f89be242a0cec56b1806154c4c540db801e036a0ccc00704fd064610f84ea803f007c2d04189810209120b5ca15005b001c0014029800e000c003801b005200b450a810d15e226e41d1874682cf23a4477871711e1052e2b580b6828315cc07f413f8332313a09ec35f11ee348208fcd1b11ad0476197816a822707f46648c4e822305ec38940ff81fe232433488cc80330064197860281ff233426d8069119e312c36b80071a5220b2059c47f090217b405f40578036015a057c6530c5e190425e4043940e0b2c5184015802a11f44398043015e124c4378873008621e42b4847d10f602cc5da89b6808721a41f38141081e010c3fe80d70a82217428083ad02261a6c5f0886f00b6340200ac0ff09b621bc2b4831910ae02c443d8315027a164c4278641000e208c2138c8d026a04ec0fd801510d903fe3fe800709b6208c437805b03c503ae2a981bd03b5036e26d806a817b325405e8d1c80b706a402d40cd84121502065caaf09cd02e62da86d10d8219e407f40b38a02141428388770bde21ca03cc56b0cbd016e003882280ab105c1fd86e2809b00f4039801301922c6a01fc429032100ae543899f025a2b1a001c785009a137c17a804d09b6000c02a805b062200ac64781f503e20a5c18c80a9015614c45d880b9007e0334059403f858a116438584ad08ee092c0ce818312822d545af8b6b1682292c01f866e80b716141a080ca80570bd4026800306320c4405d805509b6137c05c811b00b606dc0e081eb095e12c4600801704a2031c109802a80b70bd426d84df0236015418881f904ee016c0668cbb00f1033624989550e42168202dc36505360b92001c1e70f0a0134001805a80f302cc035818316be25045a08a4b043a09f2015c02b01b5000e06382f506320c4429480bb03ae075426f81e103ba300405c811b019a0e8422a84ad04a2000c0158078819b003c06680db80d601e60c1894100f1016e0268319017607440f080db05b60b840ee8a2d0236016c25683a10de1016e02d801681b70bd41b54079830606bc13e406392d21efa02ac55b04a9013605d805505420bd4026833903ae0cfc031893303120a5c15180791762214c08683e880c70bd4647816d01da1c2a02ac2a1009a0cfc1b282f50632161c10881d703f20714246801d00aa1b7c385404d8542036c0fa80db191e013417a831906720cfc2708967015603044b180790a820efc5d881f1088e04440318be50c3e03a2031c2f502be214c1758c290a6a0d64162819f09fa0f8c23b878519aa03ac080811d11be1cd446580630cde090438d860902ce188461b827316d210645b3411d85ea20643fd821b10010446223816d05c6048c0768d630422052a06dc04d05ea0a7418c81f9045a13844b3896301b62ec408d811f091901360f381e106720bd418c82e105b60c7c270896712c62ec42a086e90a02036c277811b0e120444156804d023a16f42c587ed027e1f1a026c2f5009a1faa156c7bf0b7a1f02150c2a10327161c0c942a185ea0dac14ec28509c10a6e0b6870a852f01ec013861a849f157c36687dc82171614256810a80670b5c019421599f22fa4206420791ae206c48a88e904d22ba2088c0bb09ba0a146008111098a093c103833d0429094608680ed005e09420c6c8070b3102e618884db01760e7405c818d13ba060c035856b0426322c49d418d89b602ec1ce831104d627741de80b9030601ac109818d11ba240c48b8c47075a2d8a0c6c3bb136d02e61ce89dd062202ec249800f12aa09440e080b901da0632128c2510ec62552143c493124909c62478c028363310428081b11919091e28e8782843f0004300821f152d081e103804304d61d7a07cc1050f7d01361428c01062202ec00384a309ba0a1c19e80f91762057c675838d009a04443f887bf0fce1f841388d570f89013608d83a3009a036a10dc28506220a1c2a08501063e137405d8297048e086c31283bb0e1d0a5e14285410a02137405d800703522fcc3df88091026121c08883ad0226203c34d8cca850f0a141b542818276344213ec8171002198c409421b9142086c48b42758a562fac091426b818e229207cc0bf01f21c0c38a41b3854206ca10ac47b10fe0daa088c31106320a142a0836b042a212c22383e71ac60444207816d01aa178a10acc0117620852010c1a9004109562af85631101086e243821a849f081c618892e840f02fc3818042836706cc103422f80da245a0e3c5850d2e03f205dc1c706821a442408613099202ec05f422380aa071205ac585068e02d210acc210085022604485ce842300bc15081d11909083e0fc8027191e1042106c1fb11d5082e287827c839f121c443414195e20f9c5ef840f00a6024c118822f0a8200540e7814101f1082628086b2840b07ec1814203987e281a0ffc48100ea183c23f830683db161428e81d70891074e24085111a5a1ca20e4c499111906fe2338bc28163082405841bd83f6304a0dac487175102ee1a085850326071c17a852303aa02ec383419385ea075c1638c0518bd05be1418277134602fa0afc447139102f605e86108297012c4f5413f83be) (ReplayFast.packedGroup 6 0x12040b74039987e2aec22c4015802a21b201bc47f068900c628e80710b0600c201ac04f0ef100c604a880b0a521cb416f40238f860ddc3e2401d8ed22742009c48f0a16002a006c0230441002e0fe82950239001658b806d000a011c02688d2800b00c40068a8f007a26bc01c80c900e6172434085bf0b86004c0368b4f16a6011c5188053000a2b440b180370015001600980471462014c0428b5301fe01b45a7801d16a210741b98031001a2a3c01e89af0072032403985bf0cb60ed42be85c90d02170c0328083000a24e40ba800b02c2017c0b28b03169603d4684884b05c62d541be84b7006a06042d380e301ca1b2c222400b810a00745a8841d06e6196c1da8065010600143368237001602fc5a3842d16aa06242848b4500aa10e201ec03d002500de0b8803680272d3400e8b51001a2a3c0188b53002601044d7406d801a324c21483b90706116200ec01d1462011c58b401d962e00345478037000a11dc2d8801d0bc1018623383f680ab0fe404c404d9462001460b401d803a0d52023c00d00d901060aa80471461004e0098c6b00a900360268b5300c2001464f89af0082105c0064061800a327c4d78b4f16a61064020804d88ae2d32020c0310082004c63586e280170014005823d16aa212c5a54041800a0fe42008097146100c60188b16807b00140134031800a00c44d7803d15a204ac64f8a8e807b05b401e8037151d00f601889af0092001403d403180de036a006cbcd16a100160028b4d001a018404e89af009a172434085c50bfa00c458b805f16a603040208a3101ae2d1c01e80d302fe2d541ad8169169500f60208a31162e0244581814f151e013c01880f1000a2d34030809d007a00344d7804d0b7e19545a980a308ce03445a8838110ce0432048c005169a0034030809d135e01342df865500622d4c05380fb028e16c40484041800a2d340068061013a26bc02685bf0caa2c5c0188b53014e05440208b0316a203ec0a3846701a1018658b8031014e0354518815102aa2c0c5478cd300920a62002cb17000a06dc4d7405f82ca058c5a582dd15a101060aa80c2806f053c5814005962e02ac568816300de027402f803116a603046498b4f083200dc06b8b470082170c11c8b4503360184041807f16a22c0c07d800480c300c40378b1719262d3c01b80d7168e017c0558ad102c62d4c20c80c1013a01042e18239168a158c0308b4b00162d5418580e901f6348a030c06f162e324c5a7803701ae2d1c5a98419013a017c06785bf00c102ae01880f718bd027601885610aba029c29582188123119c0688b5080c326bc020c00d18c900c604e8b4f015628c403080c5169a2d4c20080d9168e00340188b5507b619f42e68090806301945a98419080201045a5803102d1010658b80d9168e01f406785cb012100c60208b5308020db4006846701de2c0c23b8b5101a219c432c803101da0e5a077c151162d03160e0806080632c5c5a98419001a03045d88467086e19f432e8030818703bc5474061815602745a78b17006f28c44d78b53083200340608061024619fc01b8b4d086e05441fc83fd160609bc5a84031814e05541e68030806f030c2e08657006e10041ca40ab801a03544d78b17024631945a9809d169e106400680c10b7e1724340843d013a0354091803d169a2c5c06b8b4716a62d3c20c8065001a14d429b8b5501562d2c63b8451109902ae18f835b019e0dac3b7403d962e035c5a380d5135e2d4c5a7841900ca003406080ab015200f465b8073096a16fc2e485c30caa1a040d785350a6e2d5463b852d1696138c0b28243018a2d142798b50835f2d4c20c800d018210f2091cb1701b626ba04ec0ab099a325a030c06f001a029c2e1809c80632a3c0778b50801b06bc0068b5516a6106c0d780c10156029c6498bcd169a2d441dc83c901060fec01889af01b203540918b17168e28c45688091047e01840b18c26835f2d4c4698b4f01aa0f0c5188b17035e2d320e0cb17036f035451881af82aa115c5474091812207c459e40ef82a22c0c077875081db128c03440db843204c46308a8e813b030c10c813101da2a3a036c155151d01766b683cc809700c40258ceb07dd011618c8315000e136c3c28017142612b424a8493037628b408081b7013a01141d6806d114e20c4444853d0fc1011626f87851426124c26d8495095a06ec0038cd700ba02740c18a2d020206dc00b8485094601140d7409d88fa261a022c57d09821aa435786270d12011202ec4df1426124c256800709b6125c2ac85610376036c04e825b05f211f42098af90462024c1074045800e2e1c5ca8b4303ee07940f982f9008a27845ad8b75058a08ec35d805d0eb6118a0d7ca13092612b426f878509b6335c0d7818300d62ce20d7ca13095a001c26d8cd7013a0be4595409d8376137c5098493095a136c51684970ac2027407681af082506de4478731107106be1778231011205dc1a38349194608d404980bf084a10320cfc785002f06dc44c8315035e22dc40d801704d224540cf8007107e2fcc0f14017800e20fc2b5881b035e22dc00b890b16322fcc32689490b25005e0ea88e9000e20fc2b587ab073a27740ed81a103822ffc00b41db83aa23a4003883f103606bc45b8a2d0fe204040bd88a313550756003883f0ad6206c0d788b707f2))) (q (ReplayFast.packedGroup 6 0x30da041c0570b5902062f1800280f7204c480807b11ea124c134856b0d9e186407f86c515d214044708d4103f62e5c0d08ce480f72404064881280db255c00b40218afa0082033c3151125018e0338b968047241c44e8d0b11fd003623e8910800701ec04985df0006003403687e3000e008c03184df0fee03bc21883cf0809018e003800300f6003404985df00da1f8c3fa87eb00c612240418406801b02043fb84df000e01ec00687d900060c44090408188fa1fe400187f50a0a001c011856b0fce15e44db407b801a1f6403d8081000e1cc40114081801a1f6400187f5000e008c08080250fd6020407880c50129020e1c987e08007056400380030342022a001c09300061fac007838d000e008c04187f70ad60e7407787e30bbe26fa001c00d0fb201ec06587cd00061fe405c851d0b06169418f847d0fd2155c3f340b981961f3400b800700460a3400680b90fb1032e00187f9001a1f640038023101a0c4400b80f1051e02e63a7809586321efa03dc31101e1000e00687d9000e1c9c03d80030f9901ee04187f716321be403d84990e2e005a03dcb190df217cc320807b01e206f4076407b800e128c03d80070f3e008a041c083001a1f6418c87bf000e008c26e81b5002d024e00680948117008c0408c4d01e10206006808a80fb1f4405a81e501c501ce26e8016801b01cc3f4800d000e008c2b583150fce198c078400d80fa1fdc041800d0fea1efc003810880fb001c011807d0fd6024c04080c90f7d024e00687f500e61fa400380230ad61f8c3738bf10f261f9a040c00d0fea01f43f5848900e61fa400380230ad61b3c36886b70d260c54078813b199a1f9c3d38441071a11c427280ca80fb001c011856b010201f45fd8bed0126054c18a808081270404074407d801a1fd40398007004615ac036807c81031efc00687f5000e008c2b584db028a005a03ec6e70d622ad40aa407b862a018a006c00d000e008c2b587e300fa1fdc2da86c100f603c418a87bf110a03ba03ec4dd002e01ec078831509be1efc0038023036a1faa03dc00d0fc601ec3f5807d000e01ec03980230fd61fa42f9813b015e333410687f880fb005c14987e080f7124c00687e3000e008c2b581150342003c1c680ef01720202006c007004600340788a1f001a03c40d0807d0aaa001c1ac807b063901f603987e90276001c011828f0f5e0c040808641145a01f203dc00d01e201ec3fc80730fd2001c011856b0e4e07fc049840f07a21f9c2208bb8822b001c0a7407b864e01cc3f48007004602bc09d866b0f5e17cc0d08101145a1faa006c007004604543fb807b022a1fdc00380230ad6124c18a8ce50f7e0684134800d0d8904560038023062a137c3f5806303c5020626f87f680e701cc23e87f880e7001c011808101e205943fb807300f71fac064816880e70204078831502ca1fdc03d86c100e61f8c26d8017022a03ba039c07b0d52020407881650fee1efc134816d06ba0ca43e6829f000e111c1ce8a290fce03bc03980170dba1fd20b6c007164e008a0b2c4df010203c40b28169862a1efa0b2c7eb000e008c0d4856b088e12a20acc0070b8e008a0aac4db002d020e26f87ea8103001c011807f8ad6074203ec5f30fd5016e419808f0ff5015e02d86d90dda015a02dc59100af015c2b5815480af333c02b877b00fe01f40ac817b0e49015e18c873b02d21ecc02d87a100fe020c03e8081062e0c443a4876b12b218f430c86770d6e015c112872309d9016e0b487b300b605940aa416982aa0c6439d807d01020c443b5843b0c7a186433b83a90f42015c462800e82cb01f4040837482c731046624155800e1d2202dc3190e75015e1c6808300fa02041d487a10f4a0e743c3404986220a14024802912f634c42a0836b174e212a00dc01b0b55012602484dd09be0a1418c836b00ae007c0e6822303f2085c17082db0ea5015e2f1817318d20b8c13a404989ba137c14281f1191e0c6402b836b063e30543c2804900b61c2c0aa8c8b026a200407c87ae8093073464f804906c62e9c2cf854082ab1cd40c8810518a1015e02b800282a7008c62780f081a7034c418402b8a3e00aa06ec0dd0fd1053e50f8022828f03e43fd41418b0e1122091c1f503e60d9a08fc00701c904765618999025a2a0a089cd2904fd0436688814f189d0426408802281eb001c17c40f18faa0ddc3e940ef8fc2050467040ed865e2862075c5b50df216a2026c571009903a651a81c280a315d402840e58d16210a071c5850a4d036e5b98bfd0669036619380ea81a7034c3a640d5914e09a440440d381a6137c3c288dd01b21e4418a80d51011036626d811e81ab0c44453856b0d89034e3c280d19112033e2b58d37020a1f82018c51d0b0608ac01840c9861206a413482270ad62f3c15a8155164503160d481fd189a1b84315861902a60ea2061c1fd189e044c0d88624817f2ebc3c940ab923a0c9c45e40a3820a1faa04ec88f0faa0464427409991460572020c0410ff9025e244809e812b0c643ec40918ad61b42045c3110fb101ee0038d29004501ce64e844719d600d46b1407180e2266c095898280e304c4084406f86222272036c08b0fe9017e003883080b72c7c51c8155153101560fd892280a709fc2858844809b15dc2be8902808f200441083271009010602d886e807b) (q (ReplayFast.packedGroup 6 0x6ec05140cd841a06d410740c389ba034c0cf40219602003200ec28f051a05ca00bc47d002e00841ef801d002e2bc406b827909021f7a00ec007003a033410c401d88fa019c0898017018601bc22080210006137c00680cd0a7e017c090838d03ea33b434d868308ae03544c484dd03c2067c10a801d0afa0eb408a84428243017c00b802108fa10345ee8122819b005c01084df001a000c24480cd0a821aa42808517033e15f426080ef875a017a061c4df001a0084408800280fb06a458787b0802f044c26f800d0042000c244801708fa019c003820d041e082403e81890186062422081a9091208442c084230c4a03ba03ec47d00ce005c10484410226083c003820d09be0034010800309122cc403e82108227097400b8007041a0c540c480fd8e6201fe08280d48043074c288801708fa019c26f800d000e1e341068209038e083c2208211035200842c1819f039e048200bc47d00ce137c00680170a02145c288819f00060f5c5f386b50d32127c02f401780fe000c497801680ff11f4033847f090213740cf84df001a017c24f869b0a822fc43c9822b112d005e0e9851107f211f400b80218b4a113c07e401787f211f40e385110ab213dc5e180f500be34c40fa820106cd000e08983150332000c010801703ce01fc0c841138386005c0f3824103ba03540bd82bf0c9a001c08942418386001c120827e848713740cf424189be08fe584800c847b136c0cf400d8f0a0032036c78500d903463c280d082b31e140ac40158f0a0052084c7850211016e3c2805a828f1e140a3407b8f0a01ea040c785010102ae3c280aa80831e1402040118f0a004204ec7850139014e3c28052808f1e1402341678f0a059a117c785045d08ee3c28c8a84731e145f140f98f0a03e211bc7850c1901de3c2807683071e140c141ad8f0a06b211ac7850e9508c63c28744845b1e1439b422b8f0a1e52114c7850f6d088e3c2877684431e143be421f8f0a240210ec78510d1086e3c2888e84331e1441c42178f0a220a109c785117908463c2885e841f1e14407420d8f0a20ca104c78511c1081e3c288a883ff1e1447741f98f0a20aa0f8c785104907ae3c2882283cf1e1445d41dd8f0a24620edc78510ad07563c2881e839b1e1440241c38f0a20720e0c785104106f63c2873c836f1e1445f41b18f0a24720d7c78511e1066e3c288a0832b1e1448141918f0a22720c4c785111506063c2880082ff1e1444f41738f0a213a0b8c7850ed9054e3c28844829f1e143fe406f8f0a204a011c7850ff500863c2891a802f1e14188889d000e054c13f40038f0a001c13f847d002e000c08282b50c4a2fc40108022802f1e1400b88bb000601bc3c2800704fe041423e8067002e22ec09d8c4f0c4a18b462085f50632331c4f3815a80431e140b8801782e60c543c2800704fe05cc0a7834702fe18d400b84df001a183c28088ff103a008402f417f8f0a053c003827f02e60d1c30785010ad6246418a86c51039053e3c288770f0a001c13f828d029d05ce3c2847d00ce23fc220878508fa019c44e800704fe15ac16c4171862222ea0a1c785108a050c072416f96b205b6223806682d70a7c2b2416199d6019a051c4130b660d9a006c161000605ac006816c813305ec0828098801b0034051416b820a05aa006c003000e20f4082816b0006001c41e8105001a22cc0bd816e801b23d42ca800d00ce11041888895000e20f400181050b3505b618888b28147028c0bd87ea814705840b680a302df263c0ae88a3062a20620b6c359112a0a24003883d0f961faa0b5c73111290586003883c80af058402b4169915a164436b80071a5220a20b2c47d00cd05160a2862482b3041441c40c7818e2d720aac921126d050e282827e822307b40a140eb8726017a036c5010a0e01b206ec43100bd019e03380d58f0a000a039c1a90451019e07581050f0a01cc398806680e71e1406e890501aa22c40bd80eb020a205c0d482b50c56189c350864d057e2424680807281bb03543c288b102f603ac08284df121203740d082b50c4e193415f81bb102d037606a8785116205ec075810502222394398898f1126057404780dc82230e745168ce5001e01140ca40eb800e03aa052c0a502b903ae3c2883a81bb0c5440b40d58f0a0c6418880d51212224c06e84df1209037640b80070c0a20ea06ac817000e20ec1d280d50dce0374358890502d6241c26d8017030e0c4444940dd97f62fb40d488af189a005c2b7889281ab1e14003883b10da0a3406e40d38526017a068c8a1113e141444e40cf84d226ca034c10500f1017e3c2806900bd03262b580ea80d3033c44487d701a2229c0348791019215ac06a885d0556034c1a387c90c1d035603480d10f220c5406a80d1114e044400140d1862e20c418880d082a70a3c0a7c14f131501a6003883109be1d340348809035201e40a7c105000501a602f8315111215ac26f80690b2623740578319114d04be4758305025d02ce23f847d1aa202ca0a2c6830c620a34460811905a612ec23141218c4a1eea08ac12d08c5005600a8876821321a4409891f11e903fe0fb81f506d503c621685a481df1eec6268846818b02bc2f940c3818a030a076c1d70b1d015e02b896e81c7015c30540cb80ae356a05cc0570661025602b85da8127015c2eb408b80ae) (ReplayFast.packedGroup 6 0x18945f8813b07b20714237400b80020bd40b2800701aa0024188800b09c6005401c815303e2086414a832f00ad002e188831902ca000417a80070006002c011815303e207ac00c80130485002e005800105ea0c4400480290c561a84001840d17c20e34676800c8017000417a8311001200e40af800306220c640b280070046054c0f8802f00a6137c005800c80030004013836a805f001c0364029803a0ac2013c00101aa01240038009063e05dc013816506220d042d181270052007401782b08053039410c81b903d5009e00380d50092009c036800906220c7c01640278002009c05480a706320dac1888028805f18943188c41005e0b44140821a805f0a040b94029863e03540248007001200a41a08039040100a618f8007001200b41ab802300520062013c00101aa0124003836b063e009c11a884b006e001c0a9806b0136016c4948a4b187a050c2bd8246804f00041b5831f00120c640138311005b1cc4589819a804f11fc19d401181b60602000c007050a09ec141801103e60004072809b00b9000613d8001001226f400487310ad62fec03c8bed09b6003402087b10ade0602008c027015a0c440168011000209ec1428009007a0da424c800703ea00bc65984f9098e010c0408abb024a03dc2b24043898e03cc1548453109900f6003803c8037021c042801b0e15009e003802710fe0a0c13d8738807b00e400c8022807300744c54027801208d4188873102e10046000828304f611fc19d819300790006021802700e600e4008827b0506026c004831106d2032c0c48171011e02ec000809d0405010e013803904f60a0c04d8277000e002411a805b017600040f5836906ca007c61f8a4303b2010a008c007043203fc008821c81ff08ac05d401184f6035400883110435036e04781888023059409d801107b100e6013831100e6001c13d819f050a002401c82190456086c10f80bb189e042431586b7030e000c1ce80da8073009c1b48311000e05940cf80d5001203fc11a81f1017604ec0f58119020617c40ad808d02ae0edc077803915bd040e5f8862881ff0594220819f0afa0c4400480cb02e202ec0b981450e3d032e0b284410012166a039c00704f6009c0b28009004606f405d814f0e3e18945f88311030204ec314806e804f01cc13b828304f60a140038bc50196060c01480db050e0da40138311005e32ca065c0d500120da41b28aa501fe31840814073833e0a1412f8007001a121c039815301ca032c10c86c30d3e03bc25f407384f60a1412f8007001201cc08b862b0f62313c1888180822f1a842dc8d0114ba08e2039c0730381032e0a98a5d01c9014e00380530485028606e8cf280af046457b403f81ca0374106400980120354024800905ea137400484df001a035402b8317007e03ac00b819702b2067c55581050d3607ac188863100e320bc0f84057862e03540ac800901aa04044528c9100ae0bd44c480e7049607dc0cf80ef00e1015e02480d4807f041410640098012001c01f8057063201dc06a810500bb083402d80dd1491015e0808009007e08ec02b8459071a001c674806d001a256c0f3405788ea0e4201fc1010012323c0408085005a039a015c1ff0a0a06ba004c00905ea039a004c10101aa002422c855b0ac600fc0fb802b00ae04740cc81c91335015e098812b130207244c1400983ee040464980d50056040406a800700ee05640e181bb0012015c0968117133603bc0f781e5132207cc4c980cb0141015e4b981b51589002606a800702b204c4095898301de067c26d810101aa001c0ac80ef025604c4004894700ee03740e181ef03ca0de44ba823b03e625dc4c281970142015c4b585370b2e0172125c0d50a1e0c5c08280030a02137c0068319002e054c01182150017122400582f503d508ee003807f046a00b406a815903d60594102c31103e204ec34741e78632051a0cbc10502a503ee03380fb032d077622b8080817b083426f823a80db01ac011831103e2054c072801903ba0e740078219017a0f440af813b0cc62e642cb85490d2a01b4320820483bb01ac0118311003207c40a983b3049607740f3424b8dea091e01481ea848b05b44b842418f02054a00cc143003108060f5820103e108ee075800c842b0c440f8420181aa059409d845b0c7618cc17f821883cf054c07285010286141c0cf815f19710786035831503e205940eec6630431017e1e5805e83a70e9c02f41cf8756017a0e4c3c300bd071e219805e838710bc02f41bb886a017a0dac3c700bd06661e4805e83230e3c02f414988ce0522033c47900cd057e1f38066828311ec03340db892626d2024c007009100ce019805e817b2dc405e40cf8b06091a035c315063207e40a981f100d60ecc2da864d059a0352035c31502a601ac18c82190af207c426f80e5088e033c249815f0d9a07e4193823501aa05ec06d85f903d607240cf40cf83f207c40a981430bf60352035c1f100ce0c640a981f9064e198410c40218922161c0b5401982a6000c0f8801903d608ec00181f100d6000c11d84db004101ae271814302a603940cf806b0aee09c44a080cf05ea07e2091c1d7028104862b5805b125504560a6819e805f00bc00f81250101018e0d4870d0a02255c0fd8b9700c60b2430b4113800e054a06bccb9033d028e1ce805f03de)))) (q (q (ReplayFast.packedGroup 6 0x5c00081b7001a15a41248cc517ea2fb4620810c81430c8c1928017001a000404480aa80c3018400b809d800e026e07e806a80c3005c0008315000e01ac032800d042e086c0cd832b01de073c0e9832d033e01840018089041605fa044c5f303c6194c31781a5035601d44dd80e280c3005c18a821b01de067c0cd800d0ad21e9c0e484dd136205fa00dc315002e066c10d857907c2003200bc0170036138201cc0070071006e0308007001a006c0448b09007300e40f84089804606040a387308037026c0038001000a15a40f0801b01ea07cc0f780890165006e04d80d5000e001408281e9003602cc3988172813700040f680b10ba10186030812f002e1382030c01709c2026c05a80e7062a001c002826b02ca11fc030840f081a16cc0ee409b8b06000407a829f03ae0d1c4b080ed02ea183c0c5852a81270f44040800281172eec001408783aa023c0ff40858d42001c1d986ce810703bc22f40818a02141c06b407f800e08e203bc19f0306348203ac26d02fa0d8202cc0dd1a85010e06e8b9c8073001c021402782be126465c84fd0a0207ec0c64011871a01c2004c00f000500160028017000e004407280770e61001600280030022001c00483b3004e05941eb86e717e204ec2374027800e009c10640098022001c00480fd04190026001823d02ca0f5c0088503156a1adc367854700b100160048005007207b40584039800a005c003819f004e07841d98219007e24dc0778942804f03f4008400986320016000800500220bec003801703f2008c1348111033e00fc5ce8cf3159e1b0c2a18545063e0c8434f81eb004e183c0778d0e800b00e40088017001200141034009807201d41348a150ad6004450f88c3034201fc004821080eb004400b820f000b001467a85b900ab037429c403980220bec003800d0222067c06980cc802300440b2402f802e161414f834702d6183c078818b05e2238a008c0390022005c0038081010a0a7c1a3802f045207540ff80e5043e084c2b584410c1e140402a826704c234e409a813702720c3c0fd80bf000607b40cf86e517721a1c1e9808280ab00440428347002e00bc01c821f0882001c072856b03aa07fc14f8d3900aa02da017c011010a257c1a38081000e00e4240860f00ea008c0e6820f045a01bc2b58bfb0dce110467a8bed0d0e2fc4358846b08da2eec2dc89bb005e0f4c09b8003018207b40cf8265010715f416285950126191419b80df017203bc2324075810622d403a40838102001c01c8017010d01d60088085068e0a7c040856b00ea0824103862919ea164c09a86190ca60c3c15f81fb02a21e6203ac011010a0d1c2c280f10c1e12044af829f058a020401c8595011e025c0b482230c522e643c98135026e04e41e983d500060c3c03a81ed03f603040cf8adb0136052c11282630c2e022c5f682b5055e041c14880828137069c0d481a30106003432182a7066603bc52640978ad601fa042c081000e00e400b808500460394043c1f9041a08641348441010e00fc04b889b127d025e0038120810f001c00b80e504d21b3c05b85b903f62ee45dd83d10006325427f800d033e1aac1fd8b9c810b020401c8085029e076c04885f501320352042c1e901a90206188801182ca062401c8181000e07c400b817f00220f3c06e8409080a0e3407583d107ae00340018c95001e095c66f407f84d2028201cc039062a0624001800703e215ac0b286e717e21e4c10d4039862a001c0f8856b17f62fb40b88081001a124c36680c700fe1c7c0b980390366093a040c189000e07c42b58bfb17da01fc00381f10e3e05cc06981ed033d01ee003806a80e7084c0d8817b027901c60af840c80db0c340cf405d812e000a02bcc1d0045014e2b48aef17f501460db804984d20702018c00703d6008c0a981f916220392009c315042606c42b581d102fd0026085800e800b05942808005001201240cf8ab300620c7c00183d7051e04fc15881fd0c4a03840374005800a004c001400587f20594280828f0ad60bec0038cdf1a82009c0df852900a611040678051033e03d463d800480a716140bc860e8093140428180031a8207ec339816480870bec020c001063900f6051800e807316142b34037843205a410f895100dd00be280852500ea067c3ae8002805b06c468b81b6805307ac19481f8804f00540b4401d800e008a00cc5010a0e0f4406b401580f60862009c5030479002e66f800280030c6400082f50026002c00a84df001a002426e819f090e1d94107814f01d625e200ac00105ea035400381eb0016004c003801702a602f426f800d09ba067c555869b0c620c4403882188027002c00082f501aa001c0098015041a008c0f5801902ca120418880e7043207c408c829500b605241a8813b00060a9c4ff4019800e00540058019023600fc0904019800e005400082f503d6054c00c832f0429005600082f50029004e00082f50012004c00082f5003a0594006800b01aa001c01181eb043216042208119041a03ac01f840908c21a0c33a401d8622000417a80070012007401c815303d60cbc0f8401d800e000417a83b3001200b400cc153164207aa005c00105ea002c00381eb002b0024009c98b06220072005c00b01aa001c00982050431004e18880090026086c22086f28027002438f862d0bea) (q (ReplayFast.packedGroup 6 0x8421f8bb917760f4400187970029006e220856b0d9e16e467d8bf1174a00145dc83d1003626a411981b1035e1e5c045401b87a20014006850119be000c3c984d90055002e002800d00de008c10781c1088215ac2bc89b717722eec28083d10015005e00684db0032005c011856b17f61a1c037819f0afa020a00cc4df0019005e00c801701ca15ac03f40178b7200341ce801703420b54007819f1512000a00cc01919ea039200cc651005a0afa00bc269001a1864113808d1981004600880170382060401180190009005e00684df0022005c00d8153036233d400c85b9003b010c0d7401b800a00e4008801700330a3c006898b1156287a00bc19b043607c4002856b0dce2fc43778be1001900460068595002e004410d81f10af211042b589b7177214041e88cdf09be0342008c001001a0c9c00884df006d0046159856b0021005e0378181004615ac1594011801a086426f82fd04d20392006c017006200440008017003a014402e804b0032006c00680470352137401381df0d4a1a143178d65055d007603d805c8023001c00b83150022006429a805d001a15a400e8153043208c410680bd00461b3c2bc805705da1a8420b81c700f626dc196832b012a33b4355850c803b08fc18a801100320034061820e8033006418a800700a6008c07c801c80a7020402e401d8022003410780eb00a50066003801900c6018402f8011002e00340d7801d01d6072a031c05d0022005c0118051007e2b3c072405f80320174008806100be082410781ff04d20bf202fc05d064e00342b48063001a03ac02e801b01ba0934001805f0cce199434e8639174a0364252406180ba00440068181031205fc07580dd134d006600b806b002e00342b4859317f616d436886530c5e1a643608679003203f40cd401980ba004467d8c41001a12f40c4817f01d633b406e80030a720064201405d8002017418a8217000e03f40fc405d801a000404281cc80970654193821a8023005c0088031862a006c00680d5000e01ac58c85f30d0a18bc0828c4f0562359410d4011800e006c00685690022008c03781470b6a262c3428d648023000406a800d002207e40d48068802300c40068011000603542b4805d09ba20540cf4031802e004400180d5001a054c0e0819700f9004600b801100620702008c03100de00c400081cd01aa00440a384d5030216dc0a7817b00360034025819f090e0fe42b48cf50b6a1e044c780790d5a1934195815d097e17541b0404b853e12642c3816b03ae05bc67d4031847e004600d8017001a15a40a982190b6a2fec3428699084234ac00884a4804f0034680819e8037001c0138001002e0c54035801b005303f410b401b804e005c035801b0052005c00680c509ba08ba014c02700360c54030821a8037005c0138315003600342b486e7174a00c4003806b00ca066c0bf821b019215e40b980290b321b1c28080d10246067a014c00d0ad2164c329807517f62fb44dd86e717e20c7c195832d0052075c06a817b020a0ac415a87ff0f1e0a2c0d5818f026a25845cc816d0282317c630804b00cd01960068569002e164c03280af032a02240e781d3014102262c9864117f62fb40868bf48063000400b8315013a085a013c00d000200c40138081010b001c58481f88103001c006856900ff035402ec17b0b26194c2fb82bf01320392013c001002e00c4013831f001a15a40e6804700de07040ea832b065a0ca45fd814f0bce0a7c00380230052075c4b080d5028e043c0bd8132805301940cf83b1075e0222013c01b002e00340138029035e070400e80eb00b9007600b81c1003a003202ec00d00ba01fc0cf8487013d01fe04787970ba60f440fd867b0f4900a6000800d0ad200a403dc00d04b200b60bd80d4804f006c000800d0ad2009c01681cd01be0352016c56900c615a40008d1700531e040b440278002005c00681b7035e06c40e0826906ba193430a86f7003b06a4089401b801a15a400d801d0102009c0148003005a1e2c031c781043d00b600b800d0ad200040164029804e000400b800d0ad200a40db8195045e06c40318007048100a6000878102d2345c10f4027802e00342b4806f0f02070200ec01b004e072400e808500f600346768003002e00046ab8aab033e001c2878153024600a200ec0270392106400d8065001a15a45e8800d0002005c3d380030ad2129424586cf0b7201fc0e681c103aa0cac196801c80ff0034555819f0956000400b8b0900fe001c0a9802903f21b240914027804e020600d8031801a00c4584807b80de0186077824280a30004003815303f20c9c0f84031801a15a400b800702a6164c3298001043207e42bc89b70a02150412f883501a9009e00d800d004e0754584811e804f003400d8001010a009c0c8801700ca00c40e6806f03820cac19681cf003b022400e40318002005c006856900a20c344d88d431612067c0018501024600c2028c001002e00342b48a17036d009e00687a700061294255807f0002005c006856919e601443738bf10aa2350c04083d108d6057a00dc0610036018400b8315001a01ec003806b051e028c27080a7004e000c3d382450e61009e0b68499004e057c2b680fb0ac9029e0b182808147005c03d800700d61374000800d0ad2067c07781d102d101ee030801700f6) (ReplayFast.packedGroup 4 0xad2007c8270466024c5cc4009801a137c0058001039a000410983f9000a06dc0fc8169044215ac3738ba519ea19dc00680c701ba10241c6800f0896209c3cd8008801f15ac3738ba517f62fb4006845902020ad40d0800f104e000a005c00d002a137c00d803f0ad6002c06e807f03a9002e00a800d09be005c005816d003600fc2b586cf0b72083c0ff80fd0192062410880210229006e00b8015001a137c002800b02da006c10680fd19f603240c48ba5042200840b3401b802e005400684df001605b400d8087011e007402d401b802e003426f800b02da006c01181d5003b03f42b580c90302053c010806c8037005400684df001605b438c892b00fd005e00a800d09be00140a981af0382025c0d84015801a3304006800b02da33a400f80d502ca031c0208019073a01c40018a350002323c5fc8ca7006a013c0548067054a188c01983d109b60c7c0cf818312ba01240394011801a05541ce803c8017005c002800b001a00440cf804d003200542b58cfb0d9e2fc42dc801b043e06c45cc89b707a2140466f81ac8037067c002814d003900560a980e502521c5a008c017001600140068011043208340a9801501ca09a437f8003007e0a9c0908cf2802b13640064011802e002c0028011001a15ac67d8ba50036065410485a9043a))) (q (ReplayFast.packedGroup 3 0xfe40748013020216d42828079131e0674398898b0d821be429d8185042e153c3d4835b0149002e00480050b2a01ac00083150052003400480050b2a01ac2b5831509be16d4360800b02fe06240688054801700142ca800900d615ac2da86f9001a137c19384db00ed00160068009000e002c022800480170354004806b062a066c0cb87308013001c00580010012081c008800100160024103800d004a003c0db81f90ad62fec5f6831d01aa1cfc229802f03b5003e000800b0012081c00c8213039a00341ce81f90ad605a40488bfb0d9e1b9c3498bed0d6e16e45d2800f02da01c40b0803b000604042ee8505135a) (q (ReplayFast.packedGroup 1 0x2c00480050a0e000c2ca806b0ad60c5402c81888017002400285950135000e00680090bd20024002859500d615ac0008315001a137c25180030016) (ReplayFast.packedGroup 0 0x1c00684db000200142ca800d09be002418a8237033e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22155 : (runProg 6 (evenMask 217) (s22155,get4 s22155 0) p22155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 23] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h76 h78 h84 h94 h100 h107 h108 h111 h116 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u106 := (R (R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108) u124 124)
  have u112 := (R (R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108) u124 124)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u111 (R u108 Z2481 108) 111) 112)
  have u104 := (R u112 (R u111 (R u108 Z2485 108) 111) 112)
  have u128 := (R u112 (R u111 (R u108 Z2486 108) 111) 112)
  have u80 := (R u112 (R u111 (R u108 Z2487 108) 111) 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u42 := (R u106 Z2136 106)
  have good : Claims4 f s22155 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5233 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,Z6903,Z1046,Z1046⟩,Z1937,Z3489⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5516,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1224,(R Z7073 u80 80),Z1224,Z1224⟩,(R u112 (R u111 Z2437 111) 112),Z3696⟩,⟨⟨Z440,(R (R Z5814 u107 107) u124 124),Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),Z7313,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2825,Z3886⟩,⟨⟨Z811,Z6756,Z811,Z811⟩,⟨(R u65 Z1698 65),(R Z7742 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3034 57),(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5312 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6935 u80 80),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u7 Z1996 7),Z3547⟩,⟨⟨(R u7 Z317 7),(R Z5586 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z7131 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2556,Z3780⟩,⟨⟨Z531,Z6001,Z531,Z531⟩,⟨Z1554,(R Z7427 u80 80),Z1554,Z1554⟩,Z2865,(R Z4038 u76 76)⟩,⟨⟨Z864,Z6793,Z864,Z864⟩,(R u106 Z1758 106),(R u111 Z3256 111),(R Z4687 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5413 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z6991,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2095 57),Z3596⟩,⟨⟨Z334,(R (R Z5661 u100 100) u124 124),Z334,Z334⟩,⟨(R u94 Z1331 94),(R Z7193 u80 80),(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R Z2634 u52 52),Z3827⟩,⟨⟨Z638,(R Z6565 u28 28),Z638,Z638⟩,⟨Z1586,(R Z7530 u28 28),Z1586,Z1586⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z4278 u107 107)⟩,⟨⟨(R u84 Z906 84),Z6830,(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z1817 u107 107),Z3352,(R Z4783 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5463,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1184,Z7046,Z1184,Z1184⟩,(R (R Z2212 u44 44) u47 47),Z3649⟩,⟨⟨(R u1 Z392 1),(R (R Z5723 u107 107) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,(R (R Z7252 u28 28) u104 104),Z1385,Z1385⟩,(R (R u116 (R Z2713 u100 100) 116) u124 124),Z3864⟩,⟨⟨(R u7 Z707 7),Z6737,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7659,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2962 121),(R Z4388 u107 107)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z6868,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z1900,Z3425,(R (R (R Z4847 u76 76) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5256 u100 100) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1058,Z6910,Z1058,Z1058⟩,(R (R Z1950 u46 46) u54 54),Z3501⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5530 u100 100) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1232,(R Z7081 u80 80),Z1232,Z1232⟩,(R u57 Z2512 57),Z3722⟩,⟨⟨(R u106 Z476 106),(R Z5835 u124 124),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u94 Z1481 94),Z7336,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2832,(R Z3967 u124 124)⟩,⟨⟨(R u1 Z825 1),(R Z6764 u80 80),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),(R (R Z7754 u28 28) u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z3069 u107 107) u124 124),(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5343 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R Z6939 u80 80),Z1103,Z1103⟩,(R u111 (R u71 Z2021 71) 111),Z3566⟩,⟨⟨(R u71 Z321 71),(R Z5606 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1282,(R Z7140 u104 104),Z1282,Z1282⟩,(R Z2585 u54 54),Z3786⟩,⟨⟨(R Z545 u107 107),(R Z6061 u28 28),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1560,(R Z7443 u80 80),Z1560,Z1560⟩,Z2872,(R Z4046 u76 76)⟩,⟨⟨Z882,Z6799,Z882,Z882⟩,Z1768,Z3318,(R Z4703 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5422 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R (R Z6996 u28 28) u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 (R u106 Z2117 106) 121),Z3613⟩,⟨⟨(R u7 Z339 7),(R (R Z5675 u100 100) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,Z7203,Z1355,Z1355⟩,(R u116 Z2645 116),Z3832⟩,⟨⟨(R Z649 u78 78),Z6715,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1597,Z7579,Z1597,Z1597⟩,(R u57 Z2937 57),(R Z4307 u124 124)⟩,⟨⟨(R Z938 u20 20),(R Z6839 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1831,Z3359,(R Z4799 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5479 u107 107) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1197,Z7054,Z1197,Z1197⟩,Z2313,Z3656⟩,⟨⟨(R u1 Z401 1),(R Z5745 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1390,(R Z7267 u104 104),Z1390,Z1390⟩,(R (R Z2741 u54 54) u61 61),Z3874⟩,⟨⟨(R u7 Z719 7),Z6741,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1643 94),(R (R Z7692 u28 28) u104 104),(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4414 u124 124)⟩,⟨⟨(R u84 Z1007 84),Z6887,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1908,Z3443,(R (R Z4881 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5282 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1073,Z6920,Z1073,Z1073⟩,(R (R Z1975 u110 110) u118 118),Z3517⟩,⟨⟨Z270,(R Z5558 u107 107),Z270,Z270⟩,⟨(R u57 Z1244 57),Z7100,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2535 121),Z3738⟩,⟨⟨Z496,(R Z5862 u124 124),Z496,Z496⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7377,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,Z2853,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u65 Z845 65),(R Z6779 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1718,Z7781,Z1718,Z1718⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z4612 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5361 u100 100) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1116 94),(R Z6961 u28 28),(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2042,Z3572⟩,⟨⟨(R u71 Z326 71),(R Z5630 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7158 u104 104),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u116 Z2602 116),Z3801⟩,⟨⟨Z557,Z6185,Z557,Z557⟩,⟨Z1574,(R Z7454 u80 80),Z1574,Z1574⟩,Z2876,(R Z4218 u107 107)⟩,⟨⟨(R Z888 u20 20),Z6809,(R Z888 u20 20),(R Z888 u20 20)⟩,Z1782,Z3326,(R Z4714 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5434 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),Z7021,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u108 (R u106 Z2164 106) 108),Z3617⟩,⟨⟨(R u7 Z343 7),(R (R Z5685 u100 100) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),(R Z7217 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2652,Z3841⟩,⟨⟨(R u14 Z654 14),Z6719,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1602,(R Z7591 u28 28),Z1602,Z1602⟩,(R u57 Z2945 57),(R Z4334 u107 107)⟩,⟨⟨(R u84 Z945 84),(R Z6847 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1871,Z3382,(R Z4813 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5498,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1205 u20 20),(R Z7058 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2320 u46 46) u61 61),Z3665⟩,⟨⟨(R u65 Z421 65),(R Z5752 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1421,(R Z7295 u80 80),Z1421,Z1421⟩,Z2758,Z3878⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z6748,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u1 Z1668 1),(R Z7707 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u57 Z3020 57),Z4428⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z6891 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z1920,Z3451,(R (R Z4896 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5301 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,Z6925,Z1077,Z1077⟩,(R u7 Z1984 7),Z3531⟩,⟨⟨Z296,(R Z5579 u124 124),Z296,Z296⟩,⟨(R u121 Z1268 121),(R Z7108 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2544 121),Z3763⟩,⟨⟨Z503,(R Z5869 u124 124),Z503,Z503⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z7416 u80 80),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2859,(R Z4026 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z6785 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u106 Z1743 106),(R (R Z3233 u61 61) u64 64),Z4631⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5388 u107 107) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),(R Z6972 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2053,Z3591⟩,⟨⟨(R u71 Z330 71),Z5646,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1319 94),(R Z7178 u28 28),(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2626,Z3809⟩,⟨⟨(R u14 Z606 14),(R Z6409 u28 28),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1580,(R Z7473 u80 80),Z1580,Z1580⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4246 u124 124)⟩,⟨⟨Z897,Z6818,Z897,Z897⟩,(R (R Z1813 u100 100) u107 107),Z3335,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5442,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z7041,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3635⟩,⟨⟨(R u71 Z366 71),(R (R Z5703 u100 100) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,(R Z7238 u28 28),Z1375,Z1375⟩,(R u116 Z2693 116),Z3860⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z6732,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1606,(R Z7613 u104 104),Z1606,Z1606⟩,(R u121 Z2955 121),(R Z4364 u124 124)⟩,⟨⟨Z969,Z6855,Z969,Z969⟩,Z1893,Z3388,(R (R Z4836 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5506 u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1215 84),Z7067,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2346 u110 110) u125 125),Z3677⟩,⟨⟨(R u65 Z428 65),(R (R Z5809 u107 107) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z7300 u80 80),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R (R Z2767 u118 118) u125 125),Z3882⟩,⟨⟨(R u14 Z759 14),Z6752,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u65 Z1689 65),(R Z7734 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3030 57),(R Z4462 u124 124)⟩,⟨⟨(R u84 Z1017 84),Z6895,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1924,Z3469,(R (R Z4903 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5235 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1049,Z6905,Z1049,Z1049⟩,(R (R Z1945 u46 46) u54 54),Z3491⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5519 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1225 84),(R Z7074 u80 80),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u111 (R Z2453 u107 107) 111),Z3716⟩,⟨⟨(R u14 Z446 14),(R (R Z5816 u107 107) u124 124),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7322 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2826,(R Z3895 u76 76)⟩,⟨⟨(R u1 Z814 1),Z6757,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R Z7743 u28 28) u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z3055 121),(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5325 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z6936 u28 28) u80 80),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u71 Z2016 71),Z3550⟩,⟨⟨(R u71 Z318 71),(R (R Z5589 u100 100) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R (R Z7132 u28 28) u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2560,Z3782⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6005,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1555,(R Z7437 u80 80),Z1555,Z1555⟩,Z2866,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z869,Z6794,Z869,Z869⟩,(R Z1761 u100 100),(R u111 Z3257 111),(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5415 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R Z6992 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2097 57),Z3609⟩,⟨⟨(R u7 Z335 7),(R Z5662 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1338 u122 122),(R Z7194 u80 80),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u116 Z2640 116),Z3828⟩,⟨⟨Z644,(R Z6633 u104 104),Z644,Z644⟩,⟨Z1588,Z7551,Z1588,Z1588⟩,(R u57 Z2933 57),Z4282⟩,⟨⟨Z909,Z6831,Z909,Z909⟩,Z1819,Z3353,(R (R Z4790 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5476 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1186,Z7047,Z1186,Z1186⟩,(R Z2213 u44 44),Z3651⟩,⟨⟨(R u1 Z395 1),(R Z5724 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1386,(R Z7256 u28 28),Z1386,Z1386⟩,Z2719,Z3866⟩,⟨⟨(R u7 Z710 7),(R Z6738 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1633 94),Z7672,(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R u121 Z2963 121),Z4390⟩,⟨⟨(R u84 Z1004 84),Z6884,(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1902,Z3427,(R (R Z4857 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5257 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1062,(R Z6917 u80 80),Z1062,Z1062⟩,Z1957,Z3503⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5540 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z7083,Z1235,Z1235⟩,(R u57 Z2515 57),Z3733⟩,⟨⟨(R u106 Z486 106),(R Z5855 u124 124),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1484,(R Z7343 u28 28),Z1484,Z1484⟩,Z2836,(R Z3984 u76 76)⟩,⟨⟨(R u1 Z827 1),Z6766,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1706,Z7769,Z1706,Z1706⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5350 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R (R Z6941 u80 80) u104 104),Z1105,Z1105⟩,(R u71 Z2022 71),Z3568⟩,⟨⟨(R u71 Z322 71),(R Z5622 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,Z7145,Z1288,Z1288⟩,(R (R Z2586 u52 52) u54 54),Z3787⟩,⟨⟨Z547,(R Z6081 u104 104),Z547,Z547⟩,⟨Z1562,(R (R Z7446 u28 28) u80 80),Z1562,Z1562⟩,Z2873,Z4192⟩,⟨⟨Z884,Z6806,Z884,Z884⟩,Z1770,Z3319,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5425,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1158 71),(R Z7000 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 (R u106 Z2119 106) 121),Z3614⟩,⟨⟨(R u7 Z340 7),(R (R Z5677 u100 100) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z7204,Z1358,Z1358⟩,(R u116 Z2646 116),Z3833⟩,⟨⟨(R Z650 u78 78),(R Z6716 u80 80),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1598,(R Z7588 u28 28),Z1598,Z1598⟩,(R u57 Z2939 57),(R Z4308 u124 124)⟩,⟨⟨(R Z940 u20 20),(R Z6840 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z1839 u44 44) u52 52),Z3372,(R Z4800 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5480 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1198,Z7055,Z1198,Z1198⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3658⟩,⟨⟨(R u1 Z402 1),Z5746,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1391,(R Z7273 u104 104),Z1391,Z1391⟩,(R (R Z2743 u54 54) u61 61),Z3875⟩,⟨⟨(R u7 Z722 7),Z6742,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z7696 u28 28),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4415 u124 124)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z6888,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z1909,Z3445,(R (R Z4892 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5283 u107 107) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1074,Z6921,Z1074,Z1074⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3519⟩,⟨⟨Z289,(R Z5564 u124 124),Z289,Z289⟩,⟨(R u57 Z1245 57),(R Z7102 u104 104),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u121 Z2538 121),Z3739⟩,⟨⟨Z497,(R Z5864 u124 124),Z497,Z497⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z7378 u104 104),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2854,(R Z4006 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z6780 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,(R Z7790 u104 104),Z1724,Z1724⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5371 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1119 94),Z6964,(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2043,Z3575⟩,⟨⟨(R u71 Z327 71),(R Z5641 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),(R Z7166 u104 104),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R (R Z2611 u118 118) u122 122),Z3803⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z6213 u104 104),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1576,(R Z7461 u80 80),Z1576,Z1576⟩,Z2877,(R Z4220 u107 107)⟩,⟨⟨(R u84 Z891 84),Z6810,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1787,Z3328,(R Z4715 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5437,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R Z7030 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 (R u106 Z2166 106) 108),Z3619⟩,⟨⟨(R u7 Z344 7),(R Z5695 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),(R Z7222 u104 104),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2656,Z3854⟩,⟨⟨(R u14 Z657 14),Z6720,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1603,(R (R Z7592 u28 28) u104 104),Z1603,Z1603⟩,(R u57 Z2946 57),(R Z4336 u107 107)⟩,⟨⟨(R u84 Z947 84),Z6848,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1873,Z3384,(R (R Z4817 u76 76) u107 107)⟩⟩,⟨⟨⟨Z163,(R Z5501 u124 124),Z163,Z163⟩,⟨(R Z1207 u20 20),Z7059,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u111 Z2332 111),Z3670⟩,⟨⟨(R u65 Z422 65),(R Z5793 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1422 84),(R Z7296 u80 80),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2761,Z3879⟩,⟨⟨(R u71 Z748 71),(R Z6749 u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z7713 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3021 57),Z4440⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z6892,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z1921,Z3454,(R Z4897 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5305 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,(R Z6927 u104 104),Z1079,Z1079⟩,(R u7 Z1987 7),Z3534⟩,⟨⟨(R Z297 u78 78),Z5580,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 Z1270 121),(R Z7118 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2548 121),Z3775⟩,⟨⟨Z514,(R Z5871 u124 124),Z514,Z514⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z7418 u80 80) u104 104),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2860,(R Z4028 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z6786 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u106 Z1746 106),(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z4642 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5395 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),Z6975,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2054 u48 48),Z3593⟩,⟨⟨(R u71 Z331 71),(R Z5648 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1320 94),Z7181,(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2629,Z3823⟩,⟨⟨(R u14 Z609 14),Z6489,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1583,(R (R Z7474 u80 80) u104 104),Z1583,Z1583⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4247 u124 124)⟩,⟨⟨(R u84 Z903 84),(R Z6819 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1814 u100 100),Z3339,Z4726⟩⟩,⟨⟨⟨Z87,(R Z5448 u100 100),Z87,Z87⟩,⟨(R u71 Z1174 71),Z7042,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2204,Z3642⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5705 u100 100) u124 124),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1378,(R Z7243 u104 104),Z1378,Z1378⟩,(R u116 (R u84 Z2696 84) 116),Z3861⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z6733 u80 80),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1614,Z7617,Z1614,Z1614⟩,(R u121 Z2956 121),Z4366⟩,⟨⟨(R u84 Z998 84),Z6856,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1894,Z3390,(R Z4837 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5508 u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1219 84),(R Z7070 u80 80),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u112 (R u111 Z2429 111) 112),Z3679⟩,⟨⟨(R u65 Z430 65),(R Z5810 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z7308,Z1447,Z1447⟩,(R (R Z2769 u118 118) u125 125),Z3883⟩,⟨⟨(R u14 Z770 14),Z6753,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1692 65),(R (R Z7736 u28 28) u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3031 57),(R Z4463 u124 124)⟩,⟨⟨Z1023,(R Z6896 u104 104),Z1023,Z1023⟩,Z1925,Z3471,(R Z5206 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5245 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1053,Z6906,Z1053,Z1053⟩,(R (R Z1948 u46 46) u54 54),Z3498⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5523 u100 100) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1226 84),(R Z7075 u80 80),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2507,Z3718⟩,⟨⟨(R u14 Z452 14),(R Z5826 u124 124),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u94 Z1475 94),Z7325,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2827,(R Z3927 u100 100)⟩,⟨⟨(R u1 Z817 1),Z6758,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),(R (R Z7749 u28 28) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z3057 121),Z4534⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5338 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6937 u80 80),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u111 (R u71 Z2018 71) 111),Z3563⟩,⟨⟨(R u71 Z319 71),(R Z5592 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),(R Z7136 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2581 u52 52) u54 54),Z3783⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z6029,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1556,(R Z7438 u80 80),Z1556,Z1556⟩,Z2868,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨Z873,Z6795,Z873,Z873⟩,Z1765,(R (R Z3259 u125 125) u128 128),Z4698⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5417 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),(R Z6993 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2099 57),Z3610⟩,⟨⟨(R u7 Z336 7),(R (R Z5672 u100 100) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R Z7195 u80 80),Z1341,Z1341⟩,(R u116 Z2642 116),Z3829⟩,⟨⟨(R Z646 u78 78),Z6713,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1589,(R Z7568 u28 28),Z1589,Z1589⟩,(R u57 Z2935 57),(R Z4305 u124 124)⟩,⟨⟨Z915,Z6832,Z915,Z915⟩,Z1822,Z3355,(R (R Z4797 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5477 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1191,(R Z7048 u104 104),Z1191,Z1191⟩,(R Z2215 u47 47),Z3652⟩,⟨⟨(R u1 Z396 1),(R Z5730 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1388,Z7258,Z1388,Z1388⟩,Z2735,Z3868⟩,⟨⟨(R u7 Z713 7),Z6739,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1634 94),(R Z7688 u28 28),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4392⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z6885,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z1903,Z3428,(R Z4858 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5265,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1070,Z6918,Z1070,Z1070⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3505⟩,⟨⟨Z247,(R Z5556 u107 107),Z247,Z247⟩,⟨(R u57 Z1239 57),Z7084,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2516 57),Z3735⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z5858 u124 124),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1487,(R Z7356 u28 28),Z1487,Z1487⟩,Z2848,(R Z3988 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z6769 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R Z7771 u104 104),Z1712,Z1712⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5354 u100 100) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1107 94),Z6959,(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R u111 (R u71 Z2023 71) 111),Z3569⟩,⟨⟨(R u71 Z324 71),(R (R Z5623 u107 107) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1309 u28 28) u30 30),Z7152,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,(R u116 Z2589 116),Z3789⟩,⟨⟨Z548,Z6125,Z548,Z548⟩,⟨Z1563,(R (R (R Z7448 u28 28) u80 80) u104 104),Z1563,Z1563⟩,Z2874,Z4196⟩,⟨⟨(R Z885 u20 20),Z6807,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1773,Z3321,Z4706⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5426,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1161 71),Z7002,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2126 121),Z3615⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1359,(R Z7205 u28 28),Z1359,Z1359⟩,(R u116 Z2647 116),Z3835⟩,⟨⟨Z651,Z6717,Z651,Z651⟩,⟨Z1600,(R Z7589 u28 28),Z1600,Z1600⟩,(R u57 Z2940 57),Z4310⟩,⟨⟨(R Z942 u20 20),(R Z6841 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R Z1842 u44 44) u52 52),Z3373,(R (R Z4811 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5486 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1202,Z7056,Z1202,Z1202⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3661⟩,⟨⟨(R u65 Z415 65),(R Z5748 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,(R Z7293 u80 80),Z1392,Z1392⟩,(R (R Z2744 u54 54) u61 61),Z3876⟩,⟨⟨(R u71 Z742 71),(R Z6743 u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z7698,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3018,(R Z4416 u124 124)⟩,⟨⟨(R u84 Z1010 84),Z6889,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1914,Z3446,(R Z4893 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5284 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1075,(R Z6922 u28 28),Z1075,Z1075⟩,Z1977,Z3528⟩,⟨⟨(R Z294 u78 78),(R Z5575 u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1248 57),Z7106,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2541 121),Z3741⟩,⟨⟨Z499,(R Z5866 u124 124),Z499,Z499⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z7406 u80 80) u104 104),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2855,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z6782 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u42 42),Z7802,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z3211,(R (R Z4616 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5386 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1125 u118 118),(R Z6966 u104 104),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2049,Z3579⟩,⟨⟨(R u71 Z328 71),Z5642,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7173 u80 80),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2613,Z3805⟩,⟨⟨Z599,(R Z6305 u80 80),Z599,Z599⟩,⟨Z1578,(R (R Z7463 u80 80) u104 104),Z1578,Z1578⟩,Z2878,Z4224⟩,⟨⟨(R u84 Z892 84),Z6811,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1788,Z3331,(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5438,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),Z7037,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u106 Z2171 106),Z3620⟩,⟨⟨(R u71 Z361 71),(R (R Z5696 u100 100) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,Z7227,Z1372,Z1372⟩,Z2657,Z3858⟩,⟨⟨(R u14 Z663 14),Z6724,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1604,(R Z7596 u28 28),Z1604,Z1604⟩,(R u57 Z2947 57),Z4338⟩,⟨⟨(R u84 Z948 84),Z6849,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1876,Z3385,(R (R Z4824 u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5502,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1212,Z7061,Z1212,Z1212⟩,(R u111 Z2334 111),Z3671⟩,⟨⟨(R u65 Z424 65),(R (R Z5805 u107 107) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1425 84),(R (R Z7297 u28 28) u80 80),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2764,Z3880⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z6750,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u1 Z1674 1),Z7717,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z3022 57),Z4456⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z6893,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z1922,Z3456,(R (R Z4899 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5308 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,Z6931,Z1082,Z1082⟩,(R u7 Z1990 7),Z3545⟩,⟨⟨(R Z298 u78 78),(R Z5582 u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1271 121),(R Z7128 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2550 121),Z3776⟩,⟨⟨Z515,(R Z5872 u124 124),Z515,Z515⟩,⟨(R u94 (R Z1547 u78 78) 94),(R Z7423 u80 80),(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,Z2862,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z6787 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u106 Z1755 106),(R u111 Z3254 111),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5406 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),Z6976,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2055 u48 48),Z3594⟩,⟨⟨(R u71 Z332 71),(R Z5650 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1326 94),(R Z7191 u80 80),(R u94 Z1326 94),(R u94 Z1326 94)⟩,Z2632,Z3825⟩,⟨⟨Z615,Z6497,Z615,Z615⟩,⟨Z1584,(R Z7491 u28 28),Z1584,Z1584⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4248 u124 124)⟩,⟨⟨(R u84 Z904 84),Z6822,(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z1815 u100 100) u107 107),Z3341,(R Z4732 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5452 u100 100) u124 124),Z88,Z88⟩,⟨(R u71 Z1175 71),(R Z7043 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2209,Z3645⟩,⟨⟨Z387,(R (R Z5707 u100 100) u124 124),Z387,Z387⟩,⟨Z1379,(R Z7248 u28 28),Z1379,Z1379⟩,(R u116 (R u84 Z2699 84) 116),Z3862⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z6734,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7633 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2957 121),Z4372⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z6863,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z1897,Z3422,(R (R Z4841 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5512 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1221 84),(R Z7071 u80 80),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u112 (R u111 Z2430 111) 112),Z3690⟩,⟨⟨(R u65 Z431 65),(R Z5811 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,Z7309,Z1461,Z1461⟩,(R (R Z2770 u118 118) u125 125),Z3884⟩,⟨⟨(R u14 Z772 14),(R Z6754 u28 28),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u65 Z1694 65),(R Z7740 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3032 57),(R Z4464 u124 124)⟩,⟨⟨Z1032,Z6900,Z1032,Z1032⟩,Z1928,Z3472,(R Z5220 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5252 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1056,(R Z6907 u28 28),Z1056,Z1056⟩,(R (R Z1949 u46 46) u54 54),Z3500⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5526 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1227 84),(R (R Z7077 u80 80) u104 104),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u57 Z2509 57),Z3719⟩,⟨⟨(R u14 Z457 14),(R Z5833 u124 124),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u94 Z1476 94),(R Z7333 u28 28),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2830,(R Z3939 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z6759 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R Z7753 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z3059 121),(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5340 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6938 u80 80),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u71 Z2019 71),Z3564⟩,⟨⟨(R u71 Z320 71),(R (R Z5596 u100 100) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),Z7138,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2582 u52 52) u54 54),Z3784⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z6057,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1557,(R (R Z7439 u80 80) u104 104),Z1557,Z1557⟩,Z2869,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z881,(R Z6796 u28 28),Z881,Z881⟩,Z1767,Z3317,(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5420,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R Z6995 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 (R u106 Z2115 106) 121),Z3611⟩,⟨⟨(R u7 Z337 7),(R (R Z5674 u100 100) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1352,(R (R Z7197 u80 80) u104 104),Z1352,Z1352⟩,(R u116 Z2644 116),Z3830⟩,⟨⟨(R Z647 u78 78),Z6714,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1592,(R Z7578 u28 28),Z1592,Z1592⟩,(R u57 Z2936 57),(R Z4306 u124 124)⟩,⟨⟨Z928,(R Z6834 u104 104),Z928,Z928⟩,Z1825,Z3357,(R Z4798 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5478 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1196,Z7052,Z1196,Z1196⟩,Z2295,Z3653⟩,⟨⟨(R u1 Z398 1),(R Z5741 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z7265,Z1389,Z1389⟩,(R (R Z2740 u54 54) u61 61),Z3873⟩,⟨⟨(R u7 Z716 7),Z6740,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,(R Z7690 u28 28),Z1637,Z1637⟩,(R u62 (R u57 Z2966 57) 62),Z4408⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z6886 u80 80),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z1905,Z3434,(R (R (R Z4874 u76 76) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5266 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1072,Z6919,Z1072,Z1072⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3506⟩,⟨⟨(R u14 Z267 14),(R (R Z5557 u107 107) u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u57 Z1242 57),(R Z7097 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2518 57),Z3737⟩,⟨⟨Z493,(R Z5860 u124 124),Z493,Z493⟩,⟨(R Z1499 u125 125),Z7370,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2852,(R Z3996 u76 76)⟩,⟨⟨(R u65 Z843 65),Z6772,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1715,(R Z7777 u104 104),Z1715,Z1715⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5357 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1110 94),Z6960,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2036,Z3570⟩,⟨⟨(R u71 Z325 71),(R Z5624 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z7153 u104 104),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u116 Z2590 116),Z3791⟩,⟨⟨Z551,(R Z6149 u104 104),Z551,Z551⟩,⟨Z1566,(R (R Z7452 u28 28) u80 80),Z1566,Z1566⟩,Z2875,Z4204⟩,⟨⟨(R Z887 u20 20),(R Z6808 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1779,Z3325,Z4707⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5429 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),(R Z7017 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2128 121),Z3616⟩,⟨⟨(R u7 Z342 7),(R (R Z5679 u100 100) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1361,(R Z7210 u104 104),Z1361,Z1361⟩,Z2651,Z3840⟩,⟨⟨(R u14 Z653 14),Z6718,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1601,(R Z7590 u28 28),Z1601,Z1601⟩,(R u57 Z2941 57),Z4316⟩,⟨⟨Z943,(R (R Z6843 u28 28) u104 104),Z943,Z943⟩,(R (R Z1844 u44 44) u52 52),Z3375,(R Z4812 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5497 u124 124),Z141,Z141⟩,⟨(R Z1203 u20 20),Z7057,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3663⟩,⟨⟨(R u65 Z418 65),(R Z5750 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R Z7294 u80 80),Z1393,Z1393⟩,Z2757,Z3877⟩,⟨⟨(R u71 Z745 71),Z6747,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z7705,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3019 57),(R Z4423 u100 100)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z6890,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z1919,Z3447,(R Z4894 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5290 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z6923,Z1076,Z1076⟩,(R u7 Z1981 7),Z3530⟩,⟨⟨(R Z295 u78 78),Z5576,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1265 121),Z7107,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2542 121),Z3756⟩,⟨⟨Z500,(R Z5868 u124 124),Z500,Z500⟩,⟨(R u126 (R u94 Z1539 94) 126),(R (R Z7413 u28 28) u80 80),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,Z2856,(R Z4018 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R Z6783 u28 28) u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1735,(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5387 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,Z6970,Z1129,Z1129⟩,(R Z2052 u48 48),Z3589⟩,⟨⟨(R u71 Z329 71),(R Z5645 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1315 94),Z7176,(R u94 Z1315 94),(R u94 Z1315 94)⟩,Z2625,Z3806⟩,⟨⟨(R u14 Z603 14),(R Z6321 u80 80),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1579,(R (R Z7469 u80 80) u104 104),Z1579,Z1579⟩,Z2888,(R Z4245 u124 124)⟩,⟨⟨(R u84 Z894 84),(R Z6813 u104 104),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1791,Z3333,(R Z4721 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5441 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),Z7040,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 (R u106 Z2177 106) 108),Z3633⟩,⟨⟨(R u71 Z363 71),(R (R Z5700 u100 100) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R Z7228 u28 28),Z1373,Z1373⟩,Z2665,Z3859⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z6731,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1605,(R Z7607 u104 104),Z1605,Z1605⟩,(R (R u57 Z2948 57) u61 61),(R Z4362 u124 124)⟩,⟨⟨(R u84 Z952 84),(R Z6851 u104 104),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1879,Z3386,(R Z4825 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5504 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1213 84),(R Z7063 u104 104),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u111 Z2336 111),Z3675⟩,⟨⟨(R u65 Z427 65),(R Z5808 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1431 84),(R Z7298 u80 80),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2766 u118 118) u125 125),Z3881⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z6751,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u1 Z1675 1),(R Z7733 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z3029 57),(R Z4461 u124 124)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z6894,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,Z1923,Z3458,(R (R Z4901 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5310 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R Z6934 u80 80),Z1088,Z1088⟩,(R u7 Z1993 7),Z3546⟩,⟨⟨(R u7 Z314 7),(R Z5584 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),(R Z7130 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2551 121),Z3778⟩,⟨⟨Z519,Z5957,Z519,Z519⟩,⟨Z1553,(R (R Z7424 u28 28) u80 80),Z1553,Z1553⟩,Z2864,(R Z4036 u76 76)⟩,⟨⟨Z859,(R (R Z6788 u80 80) u104 104),Z859,Z859⟩,(R u106 Z1756 106),Z3255,(R Z4686 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5410 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),Z6985,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2083,Z3595⟩,⟨⟨(R u71 Z333 71),(R Z5652 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1328,(R (R Z7192 u28 28) u80 80),Z1328,Z1328⟩,Z2633,Z3826⟩,⟨⟨Z625,(R Z6513 u104 104),Z625,Z625⟩,⟨Z1585,(R Z7502 u28 28),Z1585,Z1585⟩,(R u116 Z2911 116),Z4260⟩,⟨⟨(R u84 Z905 84),(R Z6829 u28 28),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z1816 u100 100) u107 107),Z3351,(R (R Z4782 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5462 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,Z7045,Z1182,Z1182⟩,(R (R Z2210 u44 44) u47 47),Z3647⟩,⟨⟨(R u1 Z389 1),(R Z5722 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z7250 u28 28),Z1384,Z1384⟩,(R u116 (R u84 Z2705 84) 116),Z3863⟩,⟨⟨Z705,Z6735,Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7651 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2961 121),(R Z4386 u107 107)⟩,⟨⟨(R u84 Z1001 84),(R Z6864 u104 104),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1898,Z3424,(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5515,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,(R (R Z7072 u28 28) u80 80),Z1222,Z1222⟩,(R u112 (R u111 Z2435 111) 112),Z3691⟩,⟨⟨Z436,(R (R Z5812 u107 107) u124 124),Z436,Z436⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7310 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2771 u125 125),Z3885⟩,⟨⟨(R Z783 u48 48),Z6755,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u65 Z1695 65),(R Z7741 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3033 57),Z4466⟩,⟨⟨Z1044,Z6901,Z1044,Z1044⟩,Z1931,Z3473,Z5221⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22155 ok22155)
