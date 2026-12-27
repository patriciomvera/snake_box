import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s25998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864791193341919286) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 8265006136212335362102) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 7231817312605183361044) (lf 125908377247941) (lf 125908377247941)) (lf 860209)) (node (node (lf 95117487743109) (lf 119852807929867) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702699) (lf 1144019866924793920) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 1044936278686892054) (lf 5436465227) (lf 5436465227)) (lf 3285391)) (node (node (lf 3557007381) (lf 139646433034268) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091735) (lf 1035953273654001760) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 999900283755282474) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408183)) (node (node (lf 4228112411) (lf 1008926174841929818) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 111063023042568) (lf 106115691372719) (lf 106115691372719)) (lf 1859747) (lf 3219847))) (node (node (node (lf 1204359) (lf 102260353220619) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 8486457137089800208438) (lf 15637733541) (lf 15637733541)) (node (lf 98531217785703672605851654) (lf 7674593213570546450452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 135255098540210)) (node (node (lf 1187979) (lf 125359359058016) (lf 1187979) (lf 1187979)) (node (lf 12953460909) (lf 1035944469373550664) (lf 12953460909) (lf 12953460909)) (node (lf 16040714443) (lf 828750302701420570) (lf 16040714443) (lf 16040714443)) (lf 3326221)) (node (node (lf 5838725143) (lf 1035951066443415580) (lf 5838725143) (lf 5838725143)) (node (lf 106115288719541) (lf 855765297221763080) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832804045) (lf 1071964475802632260) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 1318945) (lf 7084387492795500675124) (lf 1318945) (lf 1318945)) (node (lf 9371810785588483047582) (lf 999907975236206600) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 128108608643271) (lf 100059182235659))) (node (node (node (lf 4630814725) (lf 1008911876090232843) (lf 4630814725) (lf 4630814725)) (node (lf 1342097980609806346) (lf 918839889582620730) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 44535120437257) (lf 7305793440084505690132) (lf 44535120437257) (lf 44535120437257)) (lf 2105529)) (node (node (lf 1140957193) (lf 139649520484380) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 125358554316884) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 828759099197227040) (lf 6107603027) (lf 6107603027)) (lf 3195163)) (node (node (lf 153933775536136) (lf 112162401255478) (lf 153933775536136) (lf 153933775536136)) (node (lf 105016045559979) (lf 909809593067159560) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202699612367) (lf 8560172060188781084734) (lf 140202699612367) (lf 140202699612367)) (lf 3424597)) (node (node (lf 123158188531856) (lf 125358017249332) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115557171377) (lf 7010429357724455305228) (lf 106115557171377) (lf 106115557171377)) (lf 9076870068535266164902) (lf 126450682527755))) (node (node (node (lf 4899020805) (lf 13691314262) (lf 4899020805) (lf 4899020805)) (node (lf 846773498580123812) (lf 8486511182484352008250) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698504387) (lf 6051252714582900473878) (lf 14698504387) (lf 14698504387)) (lf 1153061708850118878)) (node (node (lf 936845490254913676) (lf 1144014369366392860) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 846777897163571364) (lf 1008926169741606998) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14832804037) (lf 7674737335355692335136) (lf 14832804037) (lf 14832804037)) (lf 3227943)) (node (node (lf 18143888236565) (lf 125357211877440) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 909815090625380360) (lf 12953559213) (lf 12953559213)) (node (lf 17248821471) (lf 8560289157077627813956) (lf 17248821471) (lf 17248821471)) (lf 3408225)) (node (node (lf 8338730055520019054755) (lf 1026943872423166004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97322144410151951708749891) (lf 828759097855049740) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 130857051963562) (lf 123156845821963)))) (node (node (node (node (lf 548871) (lf 954863182198259723) (lf 548871) (lf 548871)) (node (lf 10847144912192639614982) (lf 981884780365283382) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026937276964839618) (lf 828750302298767380) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 974931)) (node (node (lf 918813498284261508) (lf 15301525515) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452199) (lf 9371927879724791709760) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 8560145016600784257046) (lf 5302214727) (lf 5302214727)) (lf 3547567)) (node (node (lf 46732801187861) (lf 116554004594716) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 675616911396012040) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350171) (lf 7674728336952530599984) (lf 122610379350171) (lf 122610379350171)) (lf 3391803)) (node (node (lf 6375858207) (lf 125359359361120) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117023) (lf 130854232637448) (lf 140200686117023) (lf 140200686117023)) (lf 127558718603460) (lf 3408255))) (node (node (node (lf 1335443) (lf 125356808290315) (lf 1335443) (lf 1335443)) (node (lf 12416589989) (lf 125356540084278) (lf 12416589989) (lf 12416589989)) (node (lf 113263053914246) (lf 7674638249566820237332) (lf 113263053914246) (lf 113263053914246)) (lf 7986798679)) (node (node (lf 1695889) (lf 126459139154022) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 139646433149000) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 8560009910810986151962) (lf 1712209) (lf 1712209)) (lf 3260687)) (node (node (lf 819742003734659206) (lf 1144040757645852700) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515703) (lf 936830091722391560) (lf 1515703) (lf 1515703)) (node (lf 69825498701915) (lf 1044943977549987910) (lf 69825498701915) (lf 69825498701915)) (lf 3227975)) (node (node (lf 53328528777233) (lf 864790089333997620) (lf 53328528777233) (lf 53328528777233)) (node (lf 175926223028272) (lf 1044946171204288520) (lf 175926223028272) (lf 175926223028272)) (lf 128108608413863) (lf 116557292929052))) (node (node (node (lf 11074183301) (lf 1144019866924613643) (lf 11074183301) (lf 11074183301)) (node (lf 11745452195) (lf 1008908577555415098) (lf 11745452195) (lf 11745452195)) (node (lf 12101532530700077006856) (lf 8191246162823429537812) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 2105533)) (node (node (lf 2214731785) (lf 954862082686615580) (lf 2214731785) (lf 2214731785)) (node (lf 6863008549520194945170) (lf 125359359623264) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 909828290536620064) (lf 14295916691) (lf 14295916691)) (lf 3326235)) (node (node (lf 85231410240267290920763402) (lf 125356540788790) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 720660604922314760) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621479582) (lf 8560199081786545356862) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3408215)) (node (node (lf 2886000675) (lf 8043735278220454035508) (lf 2886000675) (lf 2886000675)) (node (lf 141300197695665) (lf 7674512144379207122956) (lf 141300197695665) (lf 141300197695665)) (lf 15638257893) (lf 100067101990966))) (node (node (node (lf 106507) (lf 15302492295) (lf 106507) (lf 106507)) (node (lf 846773498580074636) (lf 954868679756546112) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082829) (lf 7010483406417541988374) (lf 114912724082829) (lf 114912724082829)) (lf 1148553160883421374)) (node (node (lf 10134659219) (lf 105557948629020) (lf 10134659219) (lf 10134659219)) (node (lf 846777897163456660) (lf 125359358738518) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 52232641470535) (lf 8191291205416773091360) (lf 52232641470535) (lf 52232641470535)) (lf 3162411)) (node (node (lf 10477894764999764770828) (lf 15302230088) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35738356244535) (lf 891802890870751240) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304993) (lf 8560289158177139441734) (lf 15101304993) (lf 15101304993)) (lf 3539297)) (node (node (lf 11611185315) (lf 9371981916323250487348) (lf 11611185315) (lf 11611185315)) (node (lf 15235326147) (lf 5903633724897170210836) (lf 15235326147) (lf 15235326147)) (lf 13503584176538181550126) (lf 864790088797028363)))) (node (node (node (node (lf 286739) (lf 1008906378532012043) (lf 286739) (lf 286739)) (node (lf 12282290339) (lf 112162400550966) (lf 12282290339) (lf 12282290339)) (node (lf 1026937276964839556) (lf 7674566191972782178324) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 679987)) (node (node (lf 139275) (lf 139646433148939) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 1144039662563606592) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 8560172038198548529174) (lf 7449731143) (lf 7449731143)) (lf 3227913)) (node (node (lf 116558232961156) (lf 1144030862041055260) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802505322647) (lf 101164465094664) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253801626) (lf 999903583229689918) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244351)) (node (node (lf 14966595743) (lf 7084369478396991160372) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866543) (lf 999903577189629960) (lf 140200551866543) (lf 140200551866543)) (lf 127558718357668) (lf 3539327))) (node (node (node (lf 1089541) (lf 105562176553024) (lf 1089541) (lf 1089541)) (node (lf 101166882275492) (lf 8486484158687564480566) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035941177349128326) (lf 909828289731313684) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023655)) (node (node (lf 1302663) (lf 105564659515420) (lf 1302663) (lf 1302663)) (node (lf 3557187619) (lf 1144034160575987784) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556881) (lf 999900282681540634) (lf 123709085556881) (lf 123709085556881)) (lf 3227927)) (node (node (lf 819742003734659206) (lf 981883686356729908) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581241) (lf 693636807732150280) (lf 1581241) (lf 1581241)) (node (lf 69825364418591) (lf 1044949475108126800) (lf 69825364418591) (lf 69825364418591)) (lf 3539273)) (node (node (lf 87046201075363972919820304) (lf 112162266218548) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421881) (lf 5534689831825006821388) (lf 106115691421881) (lf 106115691421881)) (lf 135805726941383) (lf 119852807454731))) (node (node (node (lf 1105927) (lf 119855827861576) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 1144026468021420090) (lf 103915728511147) (lf 103915728511147)) (node (lf 1486237360290619402) (lf 8191291198819703324692) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 69826438225983)) (node (node (lf 5436088337) (lf 125356405587996) (lf 5436088337) (lf 5436088337)) (node (lf 169328347856916) (lf 981901273039814740) (lf 169328347856916) (lf 169328347856916)) (node (lf 1744981) (lf 1071957877122252832) (lf 1744981) (lf 1744981)) (lf 3490077)) (node (node (lf 120407194820755) (lf 1008908582655885370) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221082) (lf 936833390257324040) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 8781695118660283990078) (lf 1843297) (lf 1843297)) (lf 3391835)) (node (node (lf 11476967587) (lf 981883680853770292) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545776) (lf 5903633720499123699724) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16040878283) (lf 13691617415))) (node (node (node (lf 1155211) (lf 139651667968011) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 1035933474257174592) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 8191075027137100775446) (lf 114912724033677) (lf 114912724033677)) (lf 2105569)) (node (node (lf 10403111059) (lf 1035933474257109020) (lf 10403111059) (lf 10403111059)) (node (lf 11437260579116744491030) (lf 139653278580822) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12618104422856248672278) (lf 7674728330355460833316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178801)) (node (node (lf 1279038238836817932) (lf 123158993928288) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216705591) (lf 936839987327189000) (lf 69823216705591) (lf 69823216705591)) (lf 9445746397716005126304) (lf 3309935)) (node (node (lf 12148121765) (lf 8043618185729653817398) (lf 12148121765) (lf 12148121765)) (node (lf 14161633475) (lf 828744804740546580) (lf 14161633475) (lf 14161633475)) (lf 17114718415) (lf 954862086109429812)))) (node (node (node (node (lf 1138821) (lf 102263641669690) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 1144026467752984630) (lf 15503646887) (lf 15503646887)) (node (lf 56630151028807) (lf 7010501419716539875348) (lf 56630151028807) (lf 56630151028807)) (lf 2023603)) (node (node (lf 385035) (lf 125358956437594) (lf 385035) (lf 385035)) (node (lf 4362477585) (lf 126457528238152) (lf 4362477585) (lf 4362477585)) (node (lf 14966989007) (lf 8191291199919214952470) (lf 14966989007) (lf 14966989007)) (lf 3195149)) (node (node (lf 1237015) (lf 125358956036124) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 738671705165299720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 909834889216999492) (lf 14832853205) (lf 14832853205)) (lf 3408193)) (node (node (lf 12819095703) (lf 8043600170231632674868) (lf 12819095703) (lf 12819095703)) (node (lf 7084410014100092207262) (lf 936856480001851400) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 57731273252903) (lf 11543863324))) (node (node (node (lf 4630585349) (lf 105562176667712) (lf 4630585349) (lf 4630585349)) (node (lf 127555698294950) (lf 1035953270835429430) (lf 127555698294950) (lf 127555698294950)) (node (lf 57729796874311) (lf 1071957876316946452) (lf 57729796874311) (lf 57729796874311)) (lf 16577781943)) (node (node (lf 1695903) (lf 11543429148) (lf 1695903) (lf 1695903)) (node (lf 12550840499) (lf 126459138850888) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322190992) (lf 8560226083593100328986) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3408153)) (node (node (lf 2214764553) (lf 1144013272942362676) (lf 2214764553) (lf 2214764553)) (node (lf 1414164371814629402) (lf 792716001010696200) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202833862875) (lf 1071984267011932264) (lf 140202833862875) (lf 140202833862875)) (lf 3342667)) (node (node (lf 123156108132496) (lf 1035926877187407924) (lf 123156108132496) (lf 123156108132496)) (node (lf 106115691389089) (lf 6124985642184786214924) (lf 106115691389089) (lf 106115691389089)) (lf 9076870068535266394310) (lf 123154631229468))) (node (node (node (lf 581639) (lf 126452897726536) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 1144016568389910586) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980291) (lf 8781695095570539806740) (lf 13758980291) (lf 13758980291)) (lf 141304358887615)) (node (node (lf 14026940557) (lf 864791188308672540) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 9371927890719907987540) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832804051) (lf 7674728328156437577760) (lf 14832804051) (lf 14832804051)) (lf 3195173)) (node (node (lf 981871590588432522) (lf 954868685662224448) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559227) (lf 101165807435784) (lf 12953559227) (lf 12953559227)) (node (lf 193520556818464) (lf 7674755369545411149892) (lf 193520556818464) (lf 193520556818464)) (lf 3277151)) (node (node (lf 12013854883) (lf 8265123228703135580212) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 7305604284502109274124) (lf 1597507) (lf 1597507)) (lf 15973761226) (lf 11543830614))) (node (node (node (lf 1155085) (lf 125358553784404) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 1144026468424073280) (lf 7449468971) (lf 7449468971)) (node (lf 990906280989769868) (lf 882806692101259286) (lf 990906280989769868) (lf 990906280989769868)) (lf 3195139)) (node (node (lf 14161240211) (lf 119852807815196) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 9371954915616207143002) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1835220) (lf 999900283486847014) (lf 1835220) (lf 1835220)) (lf 3424565)) (node (node (lf 2214846487) (lf 119858310889558) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405495) (lf 891809487940616200) (lf 106115691405495) (lf 106115691405495)) (lf 15369789635) (lf 3539315)) (node (node (lf 15369412773) (lf 864791188845625398) (lf 15369412773) (lf 15369412773)) (node (lf 46734143692867) (lf 7674521155976508391444) (lf 46734143692867) (lf 46734143692867)) (lf 909361) (lf 1035926877187244043))))) (node (node (node (node (node (lf 155653) (lf 100064618414134) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 1026926280371077174) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111747289221) (lf 7305604288900155785236) (lf 117111747289221) (lf 117111747289221)) (lf 663601)) (node (node (lf 112711552868493) (lf 123154362794070) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 8265123235300205346880) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 1071957876451164182) (lf 5436465223) (lf 5436465223)) (lf 3318163)) (node (node (lf 5704491029) (lf 123158993305628) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 1144039664711090272) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 891813893100847152) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424567)) (node (node (lf 6375596059) (lf 125358956707930) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372703) (lf 114361557975048) (lf 106115691372703) (lf 106115691372703)) (lf 128108474425541) (lf 3416479))) (node (node (node (lf 1597575) (lf 981886979388424203) (lf 1597575) (lf 1597575)) (node (lf 12416589991) (lf 9371900852629469298742) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848774) (lf 828755799856988180) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523800679)) (node (node (lf 1187975) (lf 1035951066443415563) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 119852807929928) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 7010483408616565243930) (lf 14966972615) (lf 14966972615)) (lf 3162383)) (node (node (lf 5838921751) (lf 1144037459110920220) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 882786895388639240) (lf 12416639157) (lf 12416639157)) (node (lf 1008927827197329612) (lf 909835988728627270) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3359043)) (node (node (lf 4362346527) (lf 837768491569725492) (lf 4362346527) (lf 4362346527)) (node (lf 9371806279240076607646) (lf 1044943972181000200) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 131407277777095) (lf 102258473926667))) (node (node (node (lf 10000375941) (lf 125357211574336) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 864793388808405050) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729259970569) (lf 7674728321559367811092) (lf 57729259970569) (lf 57729259970569)) (lf 1908921)) (node (node (lf 2214731789) (lf 819754091852234780) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 1035944476218802260) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 855785095008075808) (lf 6107619411) (lf 6107619411)) (lf 3244315)) (node (node (lf 1269787) (lf 100067101556790) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 936831191234035720) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612319) (lf 7674737351848366751806) (lf 140202699612319) (lf 140202699612319)) (lf 3490133)) (node (node (lf 2617548835) (lf 1035940076561678388) (lf 2617548835) (lf 2617548835)) (node (lf 106115557171361) (lf 7231790286609372577804) (lf 106115557171361) (lf 106115557171361)) (lf 9076870067985174806694) (lf 139646432673803))) (node (node (node (lf 4899086345) (lf 13690912779) (lf 4899086345) (lf 4899086345)) (node (lf 792728653582860428) (lf 9371954898024021098554) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043708269824413548682) (lf 6125039690877872898070) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1153061708850118846)) (node (node (lf 1204243) (lf 864793387331960860) (lf 1204243) (lf 1204243)) (node (lf 846777897163571348) (lf 125358956036182) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14832803989) (lf 8191246169420499304480) (lf 14832803989) (lf 14832803989)) (lf 3260711)) (node (node (lf 18143888236557) (lf 1144019870012129344) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 936836688792256520) (lf 12685058221) (lf 12685058221)) (node (lf 15101321377) (lf 8191291226307494019142) (lf 15101321377) (lf 15101321377)) (lf 3440993)) (node (node (lf 1351717) (lf 9371954894725486215220) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 936849886958714892) (lf 13356277955) (lf 13356277955)) (lf 1957999) (lf 15302230027)))) (node (node (node (node (lf 155659) (lf 100061329932299) (lf 155659) (lf 155659)) (node (lf 10847144912193109417990) (lf 125356539969590) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 954875284410613892) (lf 7010483405318030360596) (lf 954875284410613892) (lf 954875284410613892)) (lf 974899)) (node (node (lf 7527046280383705464964) (lf 15301959766) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 1026943873228472384) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 7305793441184017317910) (lf 6375989323) (lf 6375989323)) (lf 3383707)) (node (node (lf 117110136283283) (lf 981901273039798300) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 693631310173929480) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 882809992917844030) (lf 122610245001371) (lf 122610245001371)) (lf 3440955)) (node (node (lf 10805829787) (lf 1144037462198173792) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309487) (lf 882809985133166600) (lf 105015911309487) (lf 105015911309487)) (lf 127558718603428) (lf 3441023))) (node (node (node (lf 1597587) (lf 1035930175722176523) (lf 1597587) (lf 1597587)) (node (lf 15637815461) (lf 1144014369366655030) (lf 15637815461) (lf 15637815461)) (node (lf 1035941177349128326) (lf 855785094202769428) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7986798647)) (node (node (lf 1302667) (lf 139653278687358) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 1008926169741606984) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 882806692369694746) (lf 6510223433) (lf 6510223433)) (lf 3293455)) (node (node (lf 86871553228934) (lf 98967589814324) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953526453) (lf 999880487445102600) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 1071965575314260038) (lf 69825498701911) (lf 69825498701911)) (lf 3260743)) (node (node (lf 53330676293661) (lf 8043645206227906461748) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028256) (lf 999913472794427400) (lf 175926223028256) (lf 175926223028256)) (lf 131407143526599) (lf 116553869918219))) (node (node (node (lf 13221666949) (lf 1144019867797536832) (lf 13221666949) (lf 13221666949)) (node (lf 12550758563) (lf 125356808405050) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 8560181044298291658772) (lf 1663051) (lf 1663051)) (lf 1810621)) (node (node (lf 3288473609) (lf 98961818288156) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 1144037464345657440) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 936849888300892192) (lf 14698569923) (lf 14698569923)) (lf 3375389)) (node (node (lf 85232590831888008332066826) (lf 1144014372453990454) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 101165404733448) (lf 105015911211163) (lf 105015911211163)) (node (lf 9371954918371161129118) (lf 8191291221909447508030) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424599)) (node (node (lf 3422871587) (lf 1026937275353301044) (lf 3422871587) (lf 3422871587)) (node (lf 141300197695649) (lf 8191020978444014092300) (lf 141300197695649) (lf 141300197695649)) (lf 15638257893) (lf 102266124582923))) (node (node (node (lf 221195) (lf 15302492171) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 981890277923422272) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 7231844335302459260950) (lf 112713566560397) (lf 112713566560397)) (lf 2105599)) (node (node (lf 10403094675) (lf 954868679756480540) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1035951066443415638) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 8560226086891635212320) (lf 65427317907527) (lf 65427317907527)) (lf 3195179)) (node (node (lf 10477894764999764770828) (lf 126455380754504) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823350956091) (lf 101166210138120) (lf 69823350956091) (lf 69823350956091)) (node (lf 17248821457) (lf 8781695123058330501190) (lf 17248821457) (lf 17248821457)) (lf 3457383)) (node (node (lf 12148056227) (lf 837769591081353270) (lf 12148056227) (lf 12148056227)) (node (lf 13624729795) (lf 6051207677487115059220) (lf 13624729795) (lf 13624729795)) (lf 17114718439) (lf 98965106786356)))) (node (node (node (node (lf 548899) (lf 1035927978913873974) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 981896881167351862) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 8191075026037589147668) (lf 1630279) (lf 1630279)) (lf 1666396739890462770)) (node (node (lf 253969) (lf 1008926169741606923) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 13690912840) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 7674737329858134196246) (lf 7449862223) (lf 7449862223)) (lf 3260681)) (node (node (lf 116560313360530) (lf 119852807929884) (lf 116560313360530) (lf 116560313360530)) (node (lf 135801968320663) (lf 675621309442588680) (lf 135801968320663) (lf 135801968320663)) (node (lf 990912328639266970) (lf 1044939579503476798) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309887)) (node (node (lf 10671579287) (lf 819754093060210740) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866527) (lf 1044939574134423560) (lf 140200551866527) (lf 140200551866527)) (lf 1892455) (lf 105562176487435))) (node (node (node (lf 872488965) (lf 105562444988480) (lf 872488965) (lf 872488965)) (node (lf 1044936280432230564) (lf 9371927874227233570870) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535120453701) (lf 936849887495585812) (lf 44535120453701) (lf 44535120453701)) (lf 2023607)) (node (node (lf 1433735) (lf 11543314460) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 125359358738504) (lf 3959873587) (lf 3959873587)) (node (lf 123159329751244) (lf 8560145018799807512602) (lf 123159329751244) (lf 123159329751244)) (lf 3277079)) (node (node (lf 2214780949) (lf 1008905284121002036) (lf 2214780949) (lf 2214780949)) (node (lf 1531963) (lf 720658405899026440) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 1071971072872398928) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162443)) (node (node (lf 123708011454623) (lf 954862082686779444) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421873) (lf 5682263784414951669772) (lf 106115691421873) (lf 106115691421873)) (lf 135805726941351) (lf 119856096296988))) (node (node (node (lf 73735) (lf 123154362794056) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 8043735281518988918842) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175256455500754599946) (lf 8560226080294565445652) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1720444884563640414)) (node (node (lf 5436219409) (lf 1035926877187244060) (lf 5436219409) (lf 5436219409)) (node (lf 169328347742228) (lf 125358553350228) (lf 169328347742228) (lf 169328347742228)) (node (lf 186922681647124) (lf 8191210140623480274976) (lf 186922681647124) (lf 186922681647124)) (lf 3522845)) (node (node (lf 120409073901723) (lf 125356809224250) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 1044919782924828680) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332689952801) (lf 7674737355146901635140) (lf 53332689952801) (lf 53332689952801)) (lf 3440987)) (node (node (lf 12013838499) (lf 1008905279020646452) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545760) (lf 6272586616372495335436) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040878251) (lf 13691617419))) (node (node (node (lf 1269899) (lf 116554004594699) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 1144019866924679232) (lf 7449485359) (lf 7449485359)) (node (lf 121509793800333) (lf 8560009908611962896406) (lf 121509793800333) (lf 121509793800333)) (lf 2105537)) (node (node (lf 12013723795) (lf 1144019866924613660) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 1144040757645852758) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104419007622332438) (lf 855785095410728998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211569)) (node (node (lf 1279039888305586188) (lf 15302492332) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 96111964126363120197550110) (lf 792726996127137800) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1859683) (lf 3482023)) (node (node (lf 11611185285) (lf 8264979114614571089974) (lf 11611185285) (lf 11611185285)) (node (lf 15235375299) (lf 7231799298206673846292) (lf 15235375299) (lf 15235375299)) (lf 17114718383) (lf 954862082686615563)))) (node (node (node (node (lf 1204357) (lf 102259413696523) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 954863182332723254) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 7674584206371291693076) (lf 56630687899719) (lf 56630687899719)) (lf 1859795)) (node (node (lf 647199) (lf 1035947767908483083) (lf 647199) (lf 647199)) (node (lf 1369129474381430800) (lf 139651667968072) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16040730831) (lf 8560226081394077073430) (lf 16040730831) (lf 16040730831)) (lf 3244301)) (node (node (lf 3691175955) (lf 1035947767908483100) (lf 3691175955) (lf 3691175955)) (node (lf 9076626847213796245654) (lf 747678904554258440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 936856486981271620) (lf 14832853197) (lf 14832853197)) (lf 3440961)) (node (node (lf 14966579351) (lf 8264961099116549947444) (lf 14966579351) (lf 14966579351)) (node (lf 9371810785588751548590) (lf 999906875724562440) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 56631493189671) (lf 98965106622492))) (node (node (node (lf 1409392645) (lf 105558888153099) (lf 1409392645) (lf 1409392645)) (node (lf 127555698294948) (lf 1144039661892517942) (lf 127555698294948) (lf 127555698294948)) (node (lf 44535120453641) (lf 7305766418486741418004) (lf 44535120453641) (lf 44535120453641)) (lf 2023657)) (node (node (lf 1695919) (lf 119858310889500) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 139653278580808) (lf 12148170915) (lf 12148170915)) (node (lf 123159329751184) (lf 828753601639006240) (lf 123159329751184) (lf 123159329751184)) (lf 3424537)) (node (node (lf 153933775552532) (lf 837769597792239670) (lf 153933775552532) (lf 153933775552532)) (node (lf 1414164371814563866) (lf 101165136265224) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195679) (lf 7305793463174249873470) (lf 123710025195679) (lf 123710025195679)) (lf 3178833)) (node (node (lf 123158188531870) (lf 1144013269854912564) (lf 123158188531870) (lf 123158188531870)) (node (lf 141300197744825) (lf 6272559594774731063308) (lf 141300197744825) (lf 141300197744825)) (lf 9076870068535266394278) (lf 15301050379))) (node (node (node (lf 1237127) (lf 139647037456456) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1026940574290886714) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698520779) (lf 5903651740395191353366) (lf 14698520779) (lf 14698520779)) (lf 140204310388959)) (node (node (lf 11879587985) (lf 954863182198259740) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447589) (lf 1026943874570649684) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916741) (lf 8191237162221244547104) (lf 14295916741) (lf 14295916741)) (lf 3227941)) (node (node (lf 981886983952621706) (lf 105564659695680) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685107381) (lf 855771894291628040) (lf 12685107381) (lf 12685107381)) (node (lf 193520556703776) (lf 8560199085085080240196) (lf 193520556703776) (lf 193520556703776)) (lf 3318163)) (node (node (lf 15235080355) (lf 1026940573888233524) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 828750301761896460) (lf 4765294659) (lf 4765294659)) (lf 15973761194) (lf 11543429131))) (node (node (node (lf 9887580933094851559428) (lf 1035944471588290644) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243495) (lf 1026937276158607424) (lf 4228243495) (lf 4228243495)) (node (lf 990904631520952460) (lf 891813891356016662) (lf 990904631520952460) (lf 990904631520952460)) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 123151745351708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 1035953273251348570) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 1044936279760633894) (lf 1794139) (lf 1794139)) (lf 3506485)) (node (node (lf 4228128799) (lf 15302230102) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405487) (lf 104465953177608) (lf 106115691405487) (lf 106115691405487)) (lf 15369789603) (lf 3252619)) (node (node (lf 15369281669) (lf 918839889314185270) (lf 15369281669) (lf 15369281669)) (node (lf 117111747289283) (lf 8191029990041315360788) (lf 117111747289283) (lf 117111747289283)) (lf 7449944145) (lf 1144013269854748683))))) (node (node (node (node (node (lf 286725) (lf 100060390408203) (lf 286725) (lf 286725)) (node (lf 10846928735012479320070) (lf 8486367065097252634678) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311429) (lf 8559982885914686996500) (lf 125907840311429) (lf 125907840311429)) (lf 7047094321)) (node (node (lf 112711552835717) (lf 123151745466379) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 1026940574693539904) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 7674701301061115166742) (lf 6376005711) (lf 6376005711)) (lf 3449251)) (node (node (lf 3556941829) (lf 15302492188) (lf 3556941829) (lf 3556941829)) (node (lf 135802102669463) (lf 9371981940512506298464) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558295504352788506) (lf 936849889374634032) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522871)) (node (node (lf 4228112407) (lf 1035947772606201946) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117047) (lf 122058139484168) (lf 140200686117047) (lf 140200686117047)) (lf 125909316706469) (lf 3359103))) (node (node (node (lf 1204363) (lf 981886982677020730) (lf 1204363) (lf 1204363)) (node (lf 15637815463) (lf 981884780365398070) (lf 15637815463) (lf 15637815463)) (node (lf 98531217821735768159698950) (lf 7010528441314304147476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523800663)) (node (node (lf 1302673) (lf 1144037459110920203) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 123151745466440) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 7231844337501482516506) (lf 16040714439) (lf 16040714439)) (lf 3211535)) (node (node (lf 84023517546408279781031942) (lf 126459138850844) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 891794094777597960) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 936857586492899398) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 4362346525) (lf 8043618184630142189620) (lf 4362346525) (lf 4362346525)) (node (lf 1581121) (lf 1071965570347876360) (lf 1581121) (lf 1581121)) (lf 131407277777063) (lf 105557411463179))) (node (node (node (lf 11074117765) (lf 1035933476472012864) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 8265006138411358617658) (lf 11611234467) (lf 11611234467)) (node (lf 57729796874249) (lf 8560172037099036901396) (lf 57729796874249) (lf 57729796874249)) (lf 140753999036600)) (node (node (lf 3288473613) (lf 864790088797028380) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 119860458373206) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 882806692772347936) (lf 14698586323) (lf 14698586323)) (lf 3277083)) (node (node (lf 50031738724379) (lf 981884785868357686) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399583387) (lf 999881586956746760) (lf 103916399583387) (lf 103916399583387)) (node (lf 1144037465621479630) (lf 8191246185913173721150) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3539285)) (node (node (lf 2885984291) (lf 1144026467618766900) (lf 2885984291) (lf 2885984291)) (node (lf 106115557105825) (lf 7305577262904345001996) (lf 106115557105825) (lf 106115557105825)) (lf 1908841) (lf 98967589650443))) (node (node (node (lf 9740205138888510980100) (lf 119860458373131) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846773498580123788) (lf 1144039662160953402) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724082885) (lf 6493974572352735019030) (lf 114912724082885) (lf 114912724082885)) (lf 1153061708849987774)) (node (node (lf 1812111379) (lf 981886979388424220) (lf 1812111379) (lf 1812111379)) (node (lf 828761849185206420) (lf 1035947767908483158) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295802005) (lf 8560181050895361425440) (lf 14295802005) (lf 14295802005)) (lf 3309863)) (node (node (lf 15944730714125) (lf 116559775957064) (lf 15944730714125) (lf 15944730714125)) (node (lf 864795044787683500) (lf 999887084514967560) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 123710025113761) (lf 8560226107782356140102) (lf 123710025113761) (lf 123710025113761)) (lf 3490145)) (node (node (lf 1315079680977813508) (lf 1035953270701211700) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13624713411) (lf 999900281742016524) (lf 13624713411) (lf 13624713411)) (lf 8523735143) (lf 126455380754443)))) (node (node (node (node (lf 286731) (lf 981884780365135883) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1035927976699035702) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878448541828) (lf 7231844334202947633172) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 811091)) (node (node (lf 918828891648401546) (lf 126452897726550) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040452267) (lf 8486511185782886891584) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 7674728322658879438870) (lf 7449731147) (lf 7449731147)) (lf 3178761)) (node (node (lf 117110136283269) (lf 125358553333788) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642742935) (lf 720652908340805640) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867210) (lf 891817192172601406) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506491)) (node (node (lf 10805829783) (lf 139653278957694) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 891817184522125320) (lf 105015911309471) (lf 105015911309471)) (lf 1044961022799544484) (lf 3473791))) (node (node (node (lf 1597603) (lf 1144016568389681163) (lf 1597603) (lf 1597603)) (node (lf 15637880997) (lf 8265123229802647207990) (lf 15637880997) (lf 15637880997)) (node (lf 126457193447558) (lf 882806691967041556) (lf 126457193447558) (lf 126457193447558)) (lf 7986667575)) (node (node (lf 1433739) (lf 1144040757645852683) (lf 1433739) (lf 1433739)) (node (lf 3691421747) (lf 125358956036168) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502259728) (lf 891813891624452122) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3326223)) (node (node (lf 100065692762246) (lf 112162267037748) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953526453) (lf 1044916484389896200) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 936859785516154954) (lf 69825364451415) (lf 69825364451415)) (lf 3293511)) (node (node (lf 4362346513) (lf 8486367063997741006900) (lf 4362346513) (lf 4362346513)) (node (lf 1441187619047604256) (lf 1044949469739221000) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 131407143526567) (lf 9060401180))) (node (node (node (lf 13221798021) (lf 116557292929096) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 1035930175722291258) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500754599946) (lf 7674755343157132083220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17181671612)) (node (node (lf 5435957257) (lf 981883680853491740) (lf 5435957257) (lf 5435957257)) (node (lf 29140480991253) (lf 126459139686502) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569875) (lf 999900283084193824) (lf 14698569875) (lf 14698569875)) (lf 3391773)) (node (node (lf 85232590957989897410068490) (lf 864793394579767354) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 882790193923571720) (lf 102816351084699) (lf 102816351084699)) (node (lf 1144037465621381278) (lf 8560226103384309628990) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3490135)) (node (node (lf 6644097059) (lf 8486457135990288580660) (lf 6644097059) (lf 6644097059)) (node (lf 141300197630113) (lf 8559955859918876213260) (lf 141300197630113) (lf 141300197630113)) (lf 1908967) (lf 102266125246522))) (node (node (node (lf 352267) (lf 126457528238091) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 1008911876090298432) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849485) (lf 7305631311597431685142) (lf 121509793849485) (lf 121509793849485)) (lf 17249067233)) (node (node (lf 12013707411) (lf 105558888153116) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 1144037459110920278) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 8560289137286418513952) (lf 52232641372183) (lf 52232641372183)) (lf 3260715)) (node (node (lf 1279039888305635348) (lf 139649520484424) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823350956087) (lf 882796790993436680) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101206689) (lf 8560226109981379395658) (lf 15101206689) (lf 15101206689)) (lf 3260783)) (node (node (lf 15369281699) (lf 918836590779252790) (lf 15369281699) (lf 15369281699)) (node (lf 14161600707) (lf 6124994653782087483412) (lf 14161600707) (lf 14161600707)) (lf 16040911055) (lf 98960878764043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144014370239397942) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 125358017265718) (lf 12282355879) (lf 12282355879)) (node (lf 47833655337027) (lf 8560009907512451268628) (lf 47833655337027) (lf 47833655337027)) (lf 2023651)) (node (node (lf 385041) (lf 1008926172627337306) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 119860458373192) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 8191246163922941165590) (lf 14027448523) (lf 14027448523)) (lf 3326217)) (node (node (lf 954862087049461892) (lf 123151745466396) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 693635708220506120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999919527894007962) (lf 1071961177267748926) (lf 999919527894007962) (lf 999919527894007962)) (lf 3350935)) (node (node (lf 12819095707) (lf 7822239241346715402292) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833775) (lf 891820483057057800) (lf 140200551833775) (lf 140200551833775)) (lf 61029942616135) (lf 9060401163))) (node (node (node (lf 1409359877) (lf 112163071459339) (lf 1409359877) (lf 1409359877)) (node (lf 127555161342116) (lf 1026943872557383734) (lf 127555161342116) (lf 127555161342116)) (node (lf 57729259987013) (lf 999900282278887444) (lf 57729259987013) (lf 57729259987013)) (lf 17114783975)) (node (node (lf 1695879) (lf 13691617308) (lf 1695879) (lf 1695879)) (node (lf 3691405347) (lf 1035951066443415624) (lf 3691405347) (lf 3691405347)) (node (lf 1008921229322190992) (lf 7674728324857902694426) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293463)) (node (node (lf 1543675913) (lf 125356406571060) (lf 1543675913) (lf 1543675913)) (node (lf 34638576050203) (lf 738672804676943880) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424395685918) (lf 1044957171689521246) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195211)) (node (node (lf 123708011454609) (lf 981883680853655604) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421857) (lf 5903624713299868942348) (lf 106115691421857) (lf 106115691421857)) (lf 131407143297191) (lf 123154362794012))) (node (node (node (lf 188423) (lf 15301926984) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 1026937275755954234) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 8781587009179482718228) (lf 120410416455883) (lf 120410416455883)) (lf 1720444884563640382)) (node (node (lf 10805715085) (lf 1144013269854748700) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 1144030862041071700) (lf 103915996995749) (lf 103915996995749)) (node (lf 1531270608053633044) (lf 8560145022098342395936) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277089)) (node (node (lf 120409073868947) (lf 1144016571477246010) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 747685501624123400) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 193520556818512) (lf 8191246189211708604484) (lf 193520556818512) (lf 193520556818512)) (lf 3490139)) (node (node (lf 15235063971) (lf 125356405866548) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 828747003226963980) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16040681643) (lf 116559775957003))) (node (node (node (lf 1400971) (lf 116557561380948) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 125358017347648) (lf 3154468903) (lf 3154468903)) (node (lf 990906280989769924) (lf 8781370837496880168982) (lf 990906280989769924) (lf 990906280989769924)) (lf 17248821441)) (node (node (lf 14161207443) (lf 13690798108) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 1026943874973302874) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856248573974) (lf 891813892429758502) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3375413)) (node (node (lf 1302559) (lf 1008922876307046484) (lf 1302559) (lf 1302559)) (node (lf 96114251527134608588390430) (lf 101166478606344) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15504023779) (lf 3359091)) (node (node (lf 15369347237) (lf 1026922981836144694) (lf 15369347237) (lf 15369347237)) (node (lf 8338874188302428700867) (lf 7305586274501646270484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 140203773452495) (lf 98961818288139)))) (node (node (node (node (lf 1335429) (lf 112162668757003) (lf 1335429) (lf 1335429)) (node (lf 11879637157) (lf 8043735279319965663286) (lf 11879637157) (lf 11879637157)) (node (lf 56630687883331) (lf 828753600833699860) (lf 56630687883331) (lf 56630687883331)) (lf 1859763)) (node (node (lf 647215) (lf 1144034160575987723) (lf 647215) (lf 647215)) (node (lf 11879702701) (lf 981901273039798344) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 8560289131788860375062) (lf 13893198023) (lf 13893198023)) (lf 3260685)) (node (node (lf 5838659603) (lf 1144034160575987740) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 792714901499052040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 999906881764573252) (lf 15101305045) (lf 15101305045)) (lf 3506497)) (node (node (lf 14966841503) (lf 8486322028001467220020) (lf 14966841503) (lf 14966841503)) (node (lf 9371810785588751548574) (lf 1044942872669356040) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 61029808136231) (lf 98959536390155))) (node (node (node (lf 2483134469) (lf 981890277923356683) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 9371981917422762115126) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 7674701299961603538964) (lf 57729259986953) (lf 57729259986953)) (lf 2023609)) (node (node (lf 7600842271574581133446) (lf 123156845821980) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170899) (lf 1144040757645852744) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734800) (lf 7305658338692754096160) (lf 123159329734800) (lf 123159329734800)) (lf 3490073)) (node (node (lf 153933104447496) (lf 864791195556511798) (lf 153933104447496) (lf 153933104447496)) (node (lf 1414162721943142426) (lf 882787994900283400) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202833862863) (lf 7674728344649111994430) (lf 140202833862863) (lf 140202833862863)) (lf 3375445)) (node (node (lf 1008911880453079184) (lf 112162266333236) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691323553) (lf 6493920523659648335884) (lf 106115691323553) (lf 106115691323553)) (lf 8781695141208057757862) (lf 15301959708))) (node (node (node (lf 1368199) (lf 139647305891912) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 9371927876426256826426) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198019) (lf 828747003898052630) (lf 13893198019) (lf 13893198019)) (lf 140204310388927)) (node (node (lf 14027071633) (lf 100061329932316) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447573) (lf 1035953272848695380) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916693) (lf 8560172043696106668064) (lf 14295916693) (lf 14295916693)) (lf 3162407)) (node (node (lf 981886983751221386) (lf 981890283426496576) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107373) (lf 882793492458504200) (lf 12685107373) (lf 12685107373)) (node (lf 15101321437) (lf 8191291225207982391364) (lf 15101321437) (lf 15101321437)) (lf 3342687)) (node (node (lf 12013887651) (lf 8486484157588052852788) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 7231844329804901122060) (lf 5033746499) (lf 5033746499)) (lf 15973564586) (lf 11543863382))) (node (node (node (lf 9887580933094851559428) (lf 1035944469373550603) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449468967) (lf 981890277923536960) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989720716) (lf 936849887629803542) (lf 990906280989720716) (lf 990906280989720716)) (lf 3227907)) (node (node (lf 1220629) (lf 15301410844) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 1144039664308437082) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 7674728331454972461094) (lf 52232909840411) (lf 52232909840411)) (lf 3522869)) (node (node (lf 6375612447) (lf 126455380754518) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405471) (lf 107764488110088) (lf 106115691405471) (lf 106115691405471)) (lf 1892579) (lf 3449251)) (node (node (lf 125905692565637) (lf 864791189785149494) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 8559964871516177481748) (lf 125907840311491) (lf 125907840311491)) (lf 7449944113) (lf 837769590141796363))))) (node (node (node (node (node (lf 548869) (lf 112162400288779) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 9371810780636921724982) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182341) (lf 6493974571253223391252) (lf 125908377182341) (lf 125908377182341)) (lf 974947)) (node (node (lf 774698310208405636) (lf 15301926998) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468655) (lf 8486484164185122619456) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 8191210135125922136086) (lf 7449747535) (lf 7449747535)) (lf 3514795)) (node (node (lf 5704687637) (lf 126457528238108) (lf 5704687637) (lf 5704687637)) (node (lf 105015642841255) (lf 666609712007053320) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287405265141786) (lf 999900284157935664) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3359035)) (node (node (lf 6375596055) (lf 1144034163663290458) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117039) (lf 127555697704968) (lf 140200686117039) (lf 140200686117039)) (lf 128108474179749) (lf 3383707))) (node (node (node (lf 1597579) (lf 1008908580441292858) (lf 1597579) (lf 1597579)) (node (lf 15637880999) (lf 1008906378532274230) (lf 15637880999) (lf 15637880999)) (node (lf 127007486173379) (lf 828759098391920660) (lf 127007486173379) (lf 127007486173379)) (lf 8523800631)) (node (node (lf 1433745) (lf 1144037459983581280) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 15301525576) (lf 12953460881) (lf 12953460881)) (node (lf 16040845519) (lf 7305631313796454940698) (lf 16040845519) (lf 16040845519)) (lf 3244303)) (node (node (lf 100615985488019) (lf 139653278580764) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 909808493555515400) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 999907981276201030) (lf 53332690034775) (lf 53332690034775)) (lf 3211591)) (node (node (lf 6509830173) (lf 9371783757939645825076) (lf 6509830173) (lf 6509830173)) (node (lf 35738356162593) (lf 936859778536783880) (lf 35738356162593) (lf 35738356162593)) (lf 135805324288199) (lf 13690437643))) (node (node (node (lf 13221601413) (lf 1035933474257109003) (lf 13221601413) (lf 13221601413)) (node (lf 12550774955) (lf 1026926280639512634) (lf 12550774955) (lf 12550774955)) (node (lf 12101532530700077023240) (lf 7674737328758622568468) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 2105565)) (node (node (lf 5435957261) (lf 98960878764060) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 1035947774753685594) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 891813892027105312) (lf 14295916739) (lf 14295916739)) (lf 3293467)) (node (node (lf 50031738740763) (lf 1008906383632629814) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 1044917583901540360) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708908190) (lf 8560181067388035842110) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359063)) (node (node (lf 6644080675) (lf 954862082821095476) (lf 6644080675) (lf 6644080675)) (node (lf 106115288670369) (lf 7453151215494289850380) (lf 106115288670369) (lf 106115288670369)) (lf 7047274569) (lf 100067101294603))) (node (node (node (lf 1138699) (lf 123158993305611) (lf 1138699) (lf 1138699)) (node (lf 846771849111306380) (lf 112163071524928) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301387) (lf 828750302432985110) (lf 121510062301387) (lf 121510062301387)) (lf 1153061708313116862)) (node (node (lf 1812127763) (lf 1144016568389681180) (lf 1812127763) (lf 1812127763)) (node (lf 846776247694688404) (lf 1144034160575987798) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990909030104334484) (lf 8560199065293870940192) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326247)) (node (node (lf 18143888187405) (lf 11543429192) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1044923081459761160) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 8781587036667273412678) (lf 15101305041) (lf 15101305041)) (lf 3514795)) (node (node (lf 160531180961796) (lf 1144039661758300212) (lf 160531180961796) (lf 160531180961796)) (node (lf 14161584323) (lf 5682272796012252938260) (lf 14161584323) (lf 14161584323)) (lf 8523735087) (lf 837768490630152203)))) (node (node (node (node (lf 548875) (lf 1008906381149601846) (lf 548875) (lf 548875)) (node (lf 11745419427) (lf 1144014369366540342) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276495052932) (lf 7305631310497920057364) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 811059)) (node (node (lf 918828891447050372) (lf 126450683002891) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819226791) (lf 9371954901322555981888) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 8191237156723686408214) (lf 6375989319) (lf 6375989319)) (lf 3211529)) (node (node (lf 98966046916740) (lf 1035944469373550620) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802505322663) (lf 765688905285599240) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253867162) (lf 936853188446388286) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522875)) (node (node (lf 12819112095) (lf 6863008549512073887796) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866551) (lf 936853181466918920) (lf 140200551866551) (lf 140200551866551)) (lf 125909249589412) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 1144016569262653498) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881009) (lf 1026940574022451254) (lf 15637881009) (lf 15637881009)) (node (lf 126457663250566) (lf 891813891221798932) (lf 126457663250566) (lf 126457663250566)) (lf 2089207)) (node (node (lf 1695883) (lf 98967589650460) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 1035947767908483144) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 936849887898239002) (lf 123709085573325) (lf 123709085573325)) (lf 3211543)) (node (node (lf 100066162565254) (lf 954862088592457780) (lf 100066162565254) (lf 100066162565254)) (node (lf 1515701) (lf 1071938082556772360) (lf 1515701) (lf 1515701)) (node (lf 69825364418639) (lf 999913478834339920) (lf 69825364418639) (lf 69825364418639)) (lf 3342663)) (node (node (lf 6510092321) (lf 9371810779537410097204) (lf 6510092321) (lf 6510092321)) (node (lf 175926222913568) (lf 1044957166320730120) (lf 175926222913568) (lf 175926222913568)) (lf 127008828350631) (lf 5771591691))) (node (node (node (lf 882795696851353733) (lf 9060401224) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 97318390292645) (lf 1144016568389795898) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486230763019452426) (lf 8560199058696801173524) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2089087)) (node (node (lf 3288604689) (lf 1008905279020367900) (lf 3288604689) (lf 3288604689)) (node (lf 169328347856932) (lf 139653279219838) (lf 169328347856932) (lf 169328347856932)) (node (lf 981901281160872082) (lf 1044936279357980704) (lf 981901281160872082) (lf 981901281160872082)) (lf 3440925)) (node (node (lf 102815008776339) (lf 981886984891613242) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221098) (lf 909811792090447880) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1144036915530023070) (lf 8560289153779092930622) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3359067)) (node (node (lf 11208532131) (lf 9371900851529957670964) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 8781316788803793485836) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1908965) (lf 105564659515403))) (node (node (node (lf 614411) (lf 126457528541286) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 125357211058240) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301381) (lf 7674566193072293806102) (lf 121510062301381) (lf 121510062301381)) (lf 17249067201)) (node (node (lf 14161191059) (lf 125357210992668) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 126459138850902) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672326) (lf 999900283352629284) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3309867)) (node (node (lf 1279039888305635340) (lf 13691617366) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823350956079) (lf 891803990382395400) (lf 69823350956079) (lf 69823350956079)) (node (lf 17248821409) (lf 8560289163674697580624) (lf 17248821409) (lf 17248821409)) (lf 3285391)) (node (node (lf 125905692565667) (lf 837769592020877366) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 6493929535256949604372) (lf 15235342531) (lf 15235342531)) (lf 16040911023) (lf 112162266054667)))) (node (node (node (node (lf 1106053) (lf 864793387331960843) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 1035940076695896118) (lf 15503581351) (lf 15503581351)) (node (lf 56629748359235) (lf 828752501322055700) (lf 56629748359235) (lf 56629748359235)) (lf 2023635)) (node (node (lf 647185) (lf 125358956036107) (lf 647185) (lf 647185)) (node (lf 4362477615) (lf 15302492232) (lf 4362477615) (lf 4362477615)) (node (lf 14027448519) (lf 8560181045397803286550) (lf 14027448519) (lf 14027448519)) (lf 3178765)) (node (node (lf 116560313360516) (lf 1008926169741606940) (lf 116560313360516) (lf 116560313360516)) (node (lf 9076653869361651925158) (lf 720657306387382280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 891820490707484740) (lf 15101305051) (lf 15101305051)) (lf 3375425)) (node (node (lf 14966579355) (lf 819754093999734836) (lf 14966579355) (lf 14966579355)) (node (lf 140200551833759) (lf 909834881834975240) (lf 140200551833759) (lf 140200551833759)) (lf 61029942616103) (lf 11542953995))) (node (node (node (lf 2483101701) (lf 954868679756480523) (lf 2483101701) (lf 2483101701)) (node (lf 127555698213028) (lf 9371954895824997842998) (lf 127555698213028) (lf 127555698213028)) (node (lf 40136939708425) (lf 1044936278552674324) (lf 40136939708425) (lf 40136939708425)) (lf 17114783927)) (node (node (lf 1433759) (lf 116559775957020) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 1144037459110920264) (lf 12282405043) (lf 12282405043)) (node (lf 114912791199888) (lf 8560172040397571784730) (lf 114912791199888) (lf 114912791199888)) (lf 3326231)) (node (node (lf 2214780937) (lf 1035926881885274164) (lf 2214780937) (lf 2214780937)) (node (lf 1414164371814629418) (lf 747680004065902600) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658223678075989245982) (lf 1071978769453793374) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3260747)) (node (node (lf 105563922088080) (lf 125356405751860) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115691389105) (lf 6051198665889813790732) (lf 106115691389105) (lf 106115691389105)) (lf 135805189808295) (lf 123151744991243))) (node (node (node (lf 319495) (lf 15301959752) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1008908577555529786) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 8560289130689348747284) (lf 13893214411) (lf 13893214411)) (lf 1720444884563509310)) (node (node (lf 11879456909) (lf 837769590141796380) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995733) (lf 1026940576035717204) (lf 103915996995733) (lf 103915996995733)) (node (lf 186922681532436) (lf 7305793446681575456800) (lf 186922681532436) (lf 186922681532436)) (lf 3178789)) (node (node (lf 837756402512576650) (lf 105564659580992) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855786745484361882) (lf 792721498568917000) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457250336) (lf 8560181070686570725444) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3539291)) (node (node (lf 11476983971) (lf 1144013269855027252) (lf 11476983971) (lf 11476983971)) (node (lf 9445602263833815416992) (lf 7231817308207136849932) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15235375275) (lf 116559776407636))) (node (node (node (lf 1663115) (lf 981901273039798283) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 1035940077366984768) (lf 4228243499) (lf 4228243499)) (node (lf 936861435992506508) (lf 855785094336987158) (lf 936861435992506508) (lf 936861435992506508)) (lf 3187075)) (node (node (lf 12013756563) (lf 116553870278684) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 8486511200076538052698) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843413) (lf 936849888703545382) (lf 1843413) (lf 1843413)) (lf 3391797)) (node (node (lf 2214846491) (lf 125358554054740) (lf 2214846491) (lf 2214846491)) (node (lf 96114251522628260181950494) (lf 101166881308680) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1876195) (lf 3424627)) (node (node (lf 12148056197) (lf 9371783759039157452854) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 7453160227091591118868) (lf 1613893) (lf 1613893)) (lf 1144045712428351662) (lf 981883680853491723)))) (node (node (node (node (lf 1597573) (lf 954865381221548043) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 1026937275487518774) (lf 12416508069) (lf 12416508069)) (node (lf 98530627489893313900199942) (lf 7010510426915794632724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1728691)) (node (node (lf 81605370723245044590002182) (lf 1144034161448697946) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 125358553333832) (lf 12953460911) (lf 12953460911)) (node (lf 14966972619) (lf 8781695096670051434518) (lf 14966972619) (lf 14966972619)) (lf 3293453)) (node (node (lf 3691241495) (lf 125359358738460) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 101165002031112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1044942878038360132) (lf 15101305037) (lf 15101305037)) (lf 3522881)) (node (node (lf 8191210140627843104918) (lf 9371765743541136310324) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371810785588751483038) (lf 936857579513495560) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 108203214782563847118798886) (lf 98965375057948))) (node (node (node (lf 4630618117) (lf 981890281211904064) (lf 4630618117) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 864793387868880954) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729796874309) (lf 8560145015501272629268) (lf 57729796874309) (lf 57729796874309)) (lf 2105577)) (node (node (lf 1187857) (lf 15302230044) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 981901280690258004) (lf 12550856883) (lf 12550856883)) (node (lf 5839167571) (lf 828755800662294560) (lf 5839167571) (lf 5839167571)) (lf 3522841)) (node (node (lf 153933775552520) (lf 100067101442102) (lf 153933775552520) (lf 153933775552520)) (node (lf 105016045559987) (lf 891795194289242120) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202833862815) (lf 8191237178713918963774) (lf 140202833862815) (lf 140202833862815)) (lf 3391829)) (node (node (lf 1008911880453079184) (lf 981896881033134132) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197744801) (lf 828743704692031500) (lf 141300197744801) (lf 141300197744801)) (lf 9076843046387410583718) (lf 126452897726492))) (node (node (node (lf 1630343) (lf 116561923440651) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 1026943872825819194) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698537163) (lf 7010456384819777716246) (lf 14698537163) (lf 14698537163)) (lf 140203773386943)) (node (node (lf 14027202705) (lf 981884780365135900) (lf 14027202705) (lf 14027202705)) (node (lf 103915996881045) (lf 1144039663905783892) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 7453376406470775062560) (lf 117112149942421) (lf 117112149942421)) (lf 3211559)) (node (node (lf 8043618172539877081226) (lf 1008911881190768704) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559221) (lf 891800691847462920) (lf 12953559221) (lf 12953559221)) (node (lf 15101321425) (lf 8560226106682844512324) (lf 15101321425) (lf 15101321425)) (lf 3375457)) (node (node (lf 15235113123) (lf 9371927873127721943092) (lf 15235113123) (lf 15235113123)) (node (lf 6644359235) (lf 7305631306099873546252) (lf 6644359235) (lf 6644359235)) (lf 15168258218) (lf 119858311290970))) (node (node (node (lf 1206973497100812292) (lf 1144030862041055243) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449600047) (lf 125357211172928) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 999900282413105174) (lf 1695823) (lf 1695823)) (lf 3252619)) (node (node (lf 3556941843) (lf 126450682888220) (lf 3556941843) (lf 3556941843)) (node (lf 105015777091751) (lf 9371981937213971415130) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 936849888971980842) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359031)) (node (node (lf 2080595991) (lf 139649520484438) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117051) (lf 108863999754248) (lf 140200686117051) (lf 140200686117051)) (lf 1859779) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 8043645207327418089526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 828747003763834900) (lf 125908377182403) (lf 125908377182403)) (lf 7449747505) (lf 864791193073483830))))))
set_option maxRecDepth 524288 in
private def p25998 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1082227c06f089d107e02c841e884b0164212442380b2108a104c0570411083602b820c8417015c105412580aa0492228c06f08a101f6034807c88a701bc229474b8efa1dda399c77d0e951c0e3be87028d771df435d46cd8f061b3200ac77b00291b963bf86e48e431dfc399471f8e421c7a387c7210e1d1bf639086fc8da71c8436946bf8e421afa3aec7670ec91d563b387548e871d9c3a146d18ece1b423adc7730ed519f63c3867c87c31e1c1f047158e2a1d723acc75b0ee11c8e3b787588dab1dbc36a46798f0219e236cc7810db1184e3bc86128cfb1dd430943e18e460f8200ac67d002919e633c80149cc70cd40c0827706e5390602b8e409b5f01d46d74da78092369a6c0c05f1b01159606e856488c701dc231408f80e2023a045c071011535ee02e8d7a8437017410d424d80ea09326bfc0751afd04c602d8130811301c4044408780e2021a046c071011904ae02d812a9aef01cc6bb415980e605620abc07302ad0576039815c885b017c216442f80be10ba6cbc3eb1b2d35ce02e8d729cc319b432646e98dd2090272fc18d025f016c097412980b604a272ec57f005d1bce074812d80b604b2375c6f30dd510ae010802b0855396e1ea83769cb306442b181b89caf15b40dd443180be10c272ac1c303c9378606e84ba8e731ac43884713832236742a646ed8ac606ea362c6ed0d890f563ad8712879f0f5432483ce8db71c5439c407b84de031403d8de083cf1dec36d81e69ca701cc0cb8e4e9c13063405e42439c12090a354c0c50de1081e02b8206813f1aa404f4e5181be125c05e4e4f81be393624c80bc8d071a0c03f48d791ae0db44714e4b80be04aa724c06d1bdd391e33d868c9c8b1a043934e4387ba114a6f5cdeb013d390613a8de09c7f1c9c39ac7810e6938ee03a828101791a8e029809f0d461dfc3468065000a1a7a394c0db03711a9e04f86a30d4e1dfc3bd868d0e5238ec20f4e3d80ba0a0c05e4e39830201ac71c4e3b800e019271cc0e71c6f0bbc6f74e35819612247144e318902014c1ee8e309c67014c718c43b084138be05c80a51c4d1ab6356809e9c5b19441bb4e2b813e1a8c3bf868d00c938a621e867f80a619fa372c6a3013d1a7e6f1820680f701ec34f86e49c4f15b425d4deb9bd6082a226c015013e113433c46ef8eb61bba712c199062d388e05d84ba9c43016c0cd812a8e5f1c5439746838d06027a352c6a5013d08fe19a823e9c3f130c29385009c3b0a141cf4e1b80da08fa70cc36b0751385e3c487098f061c22376c76f0dd937e6377869f8eb61a7a12dc07101ae096c6fc4da58f121d463c187508d571aac04f474d8e9a1d9c3c7473f8f061cfa383c2af05a11ba63748da505351a2e34587069c2b087418b4e138c4a14ac32b4e11855e0b3a707c1950745383624d80bc9c17129c2a54705814a02ac3824e09813e11343754e078efe1ba2702c1c90b3a0832370c77b0dc11a463bd86909bdf015404f8def0249380e3c387069c0302e41d146998f021a626fcc045010d37b63c086ea9bd737b437046dd80ae37e2341c6a30efe1a5a33bc6dd0dca19dc341868d0e5a37aa6ffc6a7013d19fe04f86a30d4e19dc33f868d0e5237ae6f580649bfb1dec3944dfb8dca1d6c3964df98392081a6fbc3dd09da10926fac0dd0ada06fa379c7810de537ce03b8df1892a02f2358c77b0d6137be3588ded8ef61a9a6f5c0070841379e03887048e6f1dbc36247259bce1b72360c77f0db91a063c086c08cf71dfc392444d8f021a92004c14b0d821b1433d86810d4a1cdc04f8009089937a61de839e8dc71b143b7873682b701cc0ad412981d204a2359c6b30ede1b8a6f3c77f0d19379634186e49bc71b9404f86830d5537860e482048de30a6c04f86f10efe1a8a382c043010d0e7605383a282bf01cc0af439b873a02dc1cd46898d121c120ecc1d903b618826efc4ab0aa937760d385589bb70ce430885009bb305140b646f78f061bda6ebc4bf09a53756314841b09dd374e15b82e29ba306741cf80bb0a99373e30882d09b9b06ac2ac468b8d161c5a6e5c74109a51a1e3b286870e3a0eaa6e4c6270cad371e0d783aa8dff1c5c37cc7870dfd1a1637c83ab0d0a1c6a3c2c7850f0e1bd26e2c2ad05a1370e09182f48eef1ddc3094dc18d9e1d063be87408e9f1d3c3c386ca9b7f18bc33146bd8d0e1af26dec7870e9d36ee342870305e936e639e87478f0e1d1a6dbc6cf1b6b1df437c4db38c5a36c609184f09b5f0a2c12644bd8a36116c23a44b3896602a425e4dad8cd61912179c62706da0bca6d5c01b0056102a6d4c37f06a1369e16c80ed021d36161f58d849b4b1dfc3784da386ba0d526d0c66f1b3f0d843264d9d815202e40dc442980be10a26cdc72b0b4f1dbc35945a1885616842d386209b330d6c15c82e083ab02bc05a802e83a7074c0ea86209b2f017c24e84289b2b129c05e4d9381de133a6c8c51f08f1363e0c885469b1b03a40884d8b8a3e11f20e0c0a3016206f20ddc1c1014a06ea2b2c5651b13126425d4d87850e17da6c2c077093a118a6c1c07707ca360a2a4c05f07c610aa2a2c549017215126c1c465092a118a6c0c497085135fe0eb824c9afb147c3264d7b8b6a35ca6bcc7870f0935de07c81589aeb131c264802e866f0acc1b483369ae7075c144821a9ae3149c27fc4c309fd) (q (ReplayFast.packedGroup 6 0x30245ff8163177d3e1628b8f849f171bdc3834f89881e11ea7b8c3611ee13e1e156810105a13e1603b80730a7214427c1c4c109a53dbe03b80730a323dba7c0cbe71762058c5f44f7f8c5a370a7bec6fb0e86375a7bdc62d0246040c2788db909a53de626081071eef134c7bac2d11ee71bf43a24f7180e201d41324f6f898a144a425c07100ea099a40ac66f0cc92006425881506d62002425c36906e2212a76fc4891dbd36ee6dd878a9edb12ec23c4f6b804a02ac0984f698e961e2a43ec36110f9209632583d68c1b14a441246078c0e183427741dd83ba077c3104f678ea21d842ac4e3f89120f742128e3f08a53d962b1854c9ec712341ee859d08493d8613d81891bfd3d7e06280cf16193d760ca834b02ad3d6e31186549eb3036c7abc18f01793d5606d819101793d4e619844118593d46252842e9e9f0a041278f4d83a209327a5c0e702fe01543528dff1bde19e4370841d04193d260268e949e8f3cfc05e807306a93d166d2850085f3037406a8bc885e30bc430582f89e8713f422946c583921b126fcc07d1bf2386a7a0c6710c993cfe03a828b01793cf607b815e9e7719e43474f398cda1982375c2a506c2020c132429b84da0a6c3758e1a9e6f09b40e282409e6b12442ca84209e67064c07881309e63128c2174411893a1042797c19506960a2c1cc4f2d9b6a1c6a795cd790ca53ca62958f279c2622b62ac888f8eba1e3a43ec2a107ad1f960f882e0822f03ac0ab4113822e006c08947c18fca21f43e0806b00d2223c08188a3897e05c46e084d28fcb1f043f288ad00d601a427b88a3111e14ac0d38ddd02de3c9636687609e470a2c1d0441187d610c2204c409003e1042790c3e508153c7e15c83548a0f14b42834f1d898a139a78dc36b06753c66156836d05e93c5e30d858b0b1201341f3840a9e2b0d7c3264f13856e0b92788c35f05c53c3e200858e9e1b1c2c6da87069e17091c6d14f098aee1762783c51b08b61432782c7610aa93bee2bd802e9def14a42814dcb80d601bc77684c11b961d4a19ec6110679226e145839e90db06bc2ad47e58cd61f92415c4c50a191fe630b850c8fcb21b441587570e1e1fe4451851f0fca1934035806d06ba0d8c77b484786ba1932415c7f9114620ac423889b1df621b2780c10902e13bee3fc88a30a721f9422d864d0a2214341ae8ed10c2e0654332484780d601bc28284c3111d20ae035806f0a2e147477d47f980d601bc3fc882b0e1a1d54780482b8f821fe4035806f1056211c77886cb1b7a3c06436851b0a423bee44d8eed10f920ae3fc862f00d601bc77d86650a4a20ac3658dbd0a06226c28d886c905701ac03481a702dd1fe6780882b0f8201ac036864d0fca0d8c6d087f9108e0abc778833d1e07380c3654f018c9a0d743f24eff848e176a77ec5770b153bee035806d06ce0cec1bf882a9df3091c1a74ef790561fe477ac2af06793bce15083d09de301ac0348eef835605ba776c4c10a09383e145834b1c1d3bae02b872d1bfa37946ff800d040d3ba603880d50179002627e80089dcf146c2894ee587c610a2771c04701113b8634c87269dbf0f7421e8e478842391c0324e4d832203747264d9b80aa13b43b58d9b02493b7622180649db715f42ec437384e20e9c35583d506e53b660c980f102ad3b5e0758ed58316055a6fbc275039237da769c0c7007e01fa768c15702b603e42864ecf8ad2399a766c18f037d0c1609683051b013b2e0cc812a9ceb126473a4e5d8b0239722d8c4990a9916ae2d585b10c413b2606d81b69d8f1b7419a8ec59d821b7a182c2fd060a3b0e1f783ed0c41090e0368277066a090a760cded1c353afe3928206879b1e1c20543c5879a0f143264ebd8e4a081275dc6150c893ae615b82e09d6f0f8c6c04eb581ae379a759c05b033202f21e0c3c10c993ac614382a89d5f0edc1cc4ead8aee1622704c05b1c113aae05b81b69d5306741cc4ea78a421932752c33503020522751c3a1057e0d521bec37d01793a86142819d1c9d36560ce8d949d3f044408b80ed05c13a762fb8e9b8afa177a74cc3db083d3a5e01584289d2b1e1c2074e85894e3a12749c31106121882748c4a3086136561498d949d1f15dc2ef4e8d8afa16fa745c0e902553a261f18e87894610a2742c65f1cf13a0e16786f70e320ea2740c25f0c990eee1dd864c9cff0f8c2054e7d805a103273dc4ed024939e614985f69cef00a40ff4e758abe12ea739c6430469399673283989ce30ccc1cc4e6f860239b60cc812e8d8b05243628e1a9cd7074c0ff4e69894a1522733c56f0c99399614986609ca3125c2184e4381760e6271cc199025138d625280bc9c67197c14983a09c0b00a407982e303fd022e06c8471011500f601e81c51bef01f46fc82408dd301b40e286e89bd71c7c1d5478787d20f9c3104783852619641d04781831e06da3bfc6f90de91df63ae85548ef71a9434c807c863b03640434315862a186418e47799bf61082004c06f00111ba613686e880f701a403d468380d21a0a34fc0570d3d1dde02b8dea8b43017c2d0477580de38d233bc0590ced08fe036823e8ee701bc721477184f638e23b7c0591c091dae2458df68ecf017c7284765890638ca032c05300c905260358148840b015c102407f80d201fa120c06d0481052e035814a829b01ac0a6442180b2) (ReplayFast.packedGroup 6 0x2fee02d8c5117f615b46094b2b816a028c25b47ff96560bb458f855f1652190c3ff4ffb80ba2c6c137822f1639072e0e681cb0cf93fe625d8b289fef15441764b99886a2e627fac5750b153fce13780510d56379408d82049fe302c405181b919b13fbe39a86de8b8312ec62945bd8b8218542de4fed845a306a7f4c22f18513f8e63c813719893f7e6928fbf886e346a5efc00f08492f665ec8ca702ca2f7a5ecc16702c22f627d8c13719ad391e02f805b18da04d46074b0d88b61762434c3b9037d19de0e18fa68aaf155c58b8b0702c62c522abc557161a05945a4455782ce058458542ed8162028c17688690cee190c7238fb1037e155c21d843316fa139445045578c86155a7d8c05f0046005c7df8b7f1f623f827dfc023002e10ec2198fe29f573f845bf4e478cee173c42a4c758d0a1c1a3ffc05f165a10e459246778ffe19dc63a81231006327619488439fca210a63ac7ff109d19de64e87ff016221a405181bf05da3eec06680b50162017c02e805b18e231cc6368c630a9a120c2cc86771b5a31d41034dad802600147234c7584fa09ec63a865f18d132763ff80b110d2028c0df805b193a3eec5994c9d8ffe3f640588869014606fc05a805f00ba3eac5b28b6716aa2d7c64e854d0b3236b41948fbf10253eae3ff88691f751ffe0588869014606fc17680b51fbe32742a68dad1fd23f9c7d58feb02460ca43ff4feb80be016c5a38439167d3fa602f805b088a10ec64b813719c93f9e02f8b6708722d7a7f2c62f1b593f8e7d88b7c9fab017c7ea843b088231027eac05f164a10cc59148a180b63f52434c8690b9e228417685cf0956215208dc11f023611327f0c43b0882345a434c8691fb718cc19387cc90d319cc7ed833110d13f7e02f8fdf1ad211145d0486985da191464e88691fbf10ec21c8bae9fbb10ec6934fdb90063f6402d8ebf0662327463f4fd98246213a741c2ad1d05327605a80b10c5e1532176c0b501620bb42a68c9c9fab3f3c7ea8b1f00b63f5e0998b3a9fab016c7e78b589fa7008400b81109f9f3f3c09b813917e13f3e604813518cd3f2e10686b302493f0e5a1813316513ebe09a8c7c993b02c40518faf1f8e3f0c7d78fcf0c82190c64e8fcb1fa3138c3264fcf8c86008400b8fc9193a3f2c16ec2dd021d32767e7833119393f3e02f813719da338c21e884f02460ca44014fcd826e33327e4c0b1014606e27e1cfaf0042005c3218fc91f8604447e54fc38662008400b8c9d1f86304a64ec05f00b6327464a8c71087a3eea609c135026e304a7e5c05b1f8b2d147e28b649f9302c40518fc7866206fa7e2c13316553f0e19781149e573cac3af48838c623a32434c05f1a4d211632b877d8efa1e3a421c0b30162017402d83150c660c6c3e682bf073d166e38f879085db3f0c43482ed065218bc3218ebf0ffe166c0d780b50146016c441812309762d0a2cdc62f05da190c75f83291f861ffc4348843108a017c02d88391062048c2cd484385da18bc3218ebf1f6a210a3ffc80f035e1ffa7e1c8690162028c31782ed0c863afc0df80b509762d8a7e0c6f705a13efe2f585c09f7b2fd42cc8bfc9f77214c0d788309f7304dc09c8bf89f6f36d43b14869814618bc17686431d7e0ca405a84bb10d13eae44181af107121a605880a3037e016c7d5886910a620c4401884f035e048c6374fab80b6326c09b8cea90d302c405181bf00be016c21e8c930e9704dc670459b88362cfa176c2ed016a02c4051805f00b612ec63e8d2517063edc09a8c3309ca346c0df84371f56213c09188028aaf017c02d8c7b16fe04dc66342ed8c5e36b405a80b10146008c00b85cd0b9e12ec2078fb7034206fc7d580b5014612ec02f805d00b631f46928cf71706346c4348437109a214c401885910a2155c31582ed0b3613043a587629f6f016c63e8b83026e332a7dac05f00ba3ece2ba85be9f63173c20748698b9e12f44344faf9a5e3eb605a80a309753eae02e805b070a0c527d4c1071bad3e9e137869e9f4b19dc10346ff8dfe0eaa7d1c35d06a13e860e18f9f84fa081a0eac1d508613e7625284309bf302e405481be8ddf17b42be85b88d8f11ac34ec3e508c508fe31b866280070cd411f8149000600446fc423f8d8e1cdc377869d047e001403e4f9b89fa0532716c18904fe38b26fcc26d1bf1039e0bf80e702493e6606a808687e70fcc3104f9784ea08327cac4070092163a468c7410e351fc60da84b10ae11ea63d48101020e24323d4c8d10206272a3cdc7f10f36041c3d447f1820604043f84f8180b604ac01280bc9eef14043a7c74f02dd3c861ac864c9b3f18d4330460b8cea367a304c6090c163dda40ac637070a205275fc3310f993a6e22d847a9a57162c2c4804d1e4134861b683aa97ef011c0474be780ee01d474d47dd9a422e2421b8d2a8faf18c43e6c6730c891f260f882e88f733afc03247998f9a3dac3e487b90fba1e6403b8071004a006403984f702221f5c25f810302463dec5f38bf71f02149427e85690a221f7a7c9c1031bad3e461af82e08f731ee43ee4c5d8ce619323dcc0af01563e442a387c906623dac0398f93024631747ca87b90a4e1eca7cac1450fbd3e4e0918c7e9f233e443e98f6d815e028403b80711ed93e4628d87d29f1301dc03a8e8f00e2009c00c8f889f1f01dc03a8e8e9f1b))) (q (q (ReplayFast.packedGroup 6 0xfc08d87ad00822d7c4078b2480831eb40208b23101e2d72020c43505ba15b45b38041045e2d5a020c05b05ba15b459984ed162e10d45b3856b091e1eb4137864d045a1d2c7af804085bb10cc3d687d9101e2d8a08dc03f040601fc02f8b7f16fa2d64219856d170500fe3ca8551040601fc2b0805f02fa046c58f8b7f16fa123c21983db1706159c16e803f16221d2c58a403f8d4201440108069018600fc356827b04ea2dec5ba807d02c63d745a542dd80be2dfc02d8b3b09da123c05a80b30e5e1c5421285350b26167432785f71711046e3ca820300fe158402f87ad02362e545928b1317460b743c98b15045a11f411782690fa11e4e02f805b167e0684292874b162a15c45cf8675090a0344116822f16d22de40e18793171a3ffc1918c48962b15ac326474b9ffa1d2a589c05f087e2e7c2b58ff6823701fc10187ad02350b6e13782da8f5b008400b85670a3a04443ec411b8ac201fc1018795023619342b5886109da1eb2430c05b167a10cc5a1483988722e623d6c07f040615843ca811b0c9a19d43d647d99faa2ca23d6c839034a1eb216dc27516e5046e02d811b05b60b74589411b886a046a16dc7d905b608b46248b2c8fb313b429281a10c9619242b8848f0aa2028c00b87d910c208bc044846905ba2c6458e8b27019e01bc59747d9965a3ff43ec486190c208bc16e8b1c90c3033c137804102370b7459140418162014401083db0fb20d741b18c4902ae2c645838b1503860104034811b1e951e56101807f00be0174010801716de2dac58d8b6d08662dc42b3856b1fe1080e101805f00b61e5443085670ada15ac5958be9026e31ea5f4c56b0ace017c02d8ff7026e2fd2595c05f0042005c6078ff1198d21867d687958f2a110c220820300be34943218d64901f0b747334795840601fc02f8d1718821e54407886119ae0b74767486180be016c09b8c8a901f017c02d8c8b1f9204dc66c4795816a028c25d805f00fe080c02d8c8b0ada3ec220bc5750b11080e03f805f00b610dc21d886104063f7c4078c788407018c21e843b086e1584247807f00ba016c20b8c8d19fa357c0c384ed0f2a08b41178202882f218421b807f00b615b420b8bf3026e303220bc8610ad6105c28f8ff690c310ec21b807f00b6304a20bc07f086e10ec05a80a300b6105c25b8c8c8e4f0bac3bb441780c61c9c20b843b086e1584247807f00ba061c2768795045a08bc5958cfd040733c468481c30405203e09b856d1989105e21d807f016a028c02f84b71fbd080e10184171f4d1c9e21e843b086e01fc05a80a3096e357a03fc023002e01fc20584e50ac2203c05a80a300b6218421d84b70e4e2fe2430c017004601fc20584e5101e158402d8b130e4f13b443043c980b605f40c38b3280ff336c2b0880f1fa6402c1e4807f17d21c9c21e8c530ada04dc60a4727891e01740288b2916362cb42328599164e1dac1ee87270e6a113a5f4c6431fa5170609b8bb480ff016c5898bf9087a11c42b68bfd17622fa40be807f045e2fba03fc05b16260304019843d17fa01745f6805100fe08b45f543c9a016203c2b0805b079213b47d68bf88793402c2b0880f091e3f4c02e805b1ff210f42e08fad17f230840c383c9179211ac62683dd045e30a4037820384de032c0288dff00c237f47f984250022080c6f743c99f5a3fb47f443c187920f027f6c0c100660174610805100fe3fb22e0c0b5014617027fcc0b501463fe2597c05d1636070c7fd805b1626061c02886ad0e2a14d434f864f016a02cc2c985e50bee2cba805c80f08763f4c21c86431659203e7e9805f101e336c8058c46a01b1384326500b80be2c942228643189540266be9007878606da802c5e506da3d6a407cfad19b6017c2b6805b164a203c5fa50018e8a1bf41694fd3a002401c7e95001a00202d40519004a00f400405a80a309ca40168028e271811401602d8bf1026e2c7a800c05f20021394801cb1f185e10ec6195001a002336c6195001a00610ec800500380be336c61750019fa62c7a7ffc0b3016219d433683a09ffb008400b8363021d3e860e4869e9bc7165c7d046dd84ea1b723c9c26f02f2014417783a7040a1e4c6f14c938a3e102a3ffc35d02ad01fe13781c300fd1d2e0518017010d01fe341807f08321a6c37082068ac30bb43ff874b0ac2157c2b3856b1fee2e122b0c74b0ffe324c2b08bab0866336c5cd45618ffe0bb43a58c930aba15847fe84331fee336c5be42dd8042005c16e4ffd85da15842ae87ff0e96008400b8ff11705324e3a587ff00be2e7c649843f19b62e52649c74b00be2dfc3218ba29893008400b810e8e970bb402f805b1892110421b8ffd1ac6324c2b1874a9ffb017c02d855f0ada325664a813719c531263ff8c4905d93fde01080171fe30b743264d55999610ec6634cd999ae10ec66c4cdb89ca3f4a624c021002e31242728110991f33a421d8ce29893017c02d8c490876355464585631f6131266248d5d191a158c09b8cd89893157c2b68c8f026e336a609cfad191a04dc7f84bfb8aee163a3ffcbfb0ffe017c592805b17ea04dc7e48c0e97f71ffc02f8b251892016c5fa8563101f04dc60747ff8ffe3fdc5fd8fad087602c4051805d00b62fe46198c21026e30440df83b9064a30f4177880e97f71ffc21d805b17f6157c2b18fb91821) (ReplayFast.packedGroup 6 0x3ac0874d578cd62dba6a9c0231061345e0ca839e9a131d447824cfd8056007c08a4cf18c4e0db432a4cdb8cde19822e1c6350b85336618c8c93832603c40ac4c8f8dee1cfc5aa4c8d9ee6134a645c6851b8931e62e48575188131c60d58172882f172420b4c6b8c862d62624c6230bca194a620c6310b712bae2968aea9873323c5b24c138a560dac0d58f2697eb0a841344bf38b96162a2c7c40503fa163a5f6cc2b1872194461a4beb8bca3d6a5f4c18b01792f466da8dc48fd7008c3f54b9983ea162a5bcd00109ad2dce011884c96e306ac2ad8f2502d92dbe3178664837b062c0de4b699c2e19525aacdcf09a5000e1388002848706041214b4581d2381203dc05700f52d0e02b8f609683061c6cd43c989520f2241cc43d10712cf60c18f9a966f146c74d4b35806e3952598c2851eb12c6625f8f7a8ee706447b245078986141a3b7c4890ee509e613c876e8ed701643b541b1832e06c2587c197161d01fe06b807e962f147c7c44b0b831a04aa584c0cb1ebd22361b68dc8910f0674719487b86b236a211fc66f047d21863358dbe8fb30a246bf47d1808a07fa3dfc3e509cd1ed62ce846e8f3701ac0368ef48f27129c3bdc28d01791d2e6db82d08dc718641a7458d8b9219142dd85b909463b9410f858c8d53173c35446d5857e0c5a354c3311fc908fe1c2823e8d3336b4104456b8c3a16fa25ac0cb08df36b47d2444f83923e5a1e5c66d0cc90f2621d8b14878326dc54f810911f9080e0e1827b04090796262850e839b065c08b41c187460e841ac83548363127c285854a823715fc22c85d88187073c10d40b5848e098203fc2530083011c043403f8b3a3e7a011c05b0236010403f80c3036200fc0118b33162e0732011c05b016a028c01180170876079425a87bf18de102c0e0900c83cb02d405184bb086e10ec0f2805b079631ba0f2c0b10146016c0f281b918dd079602d8b1708de31aa01fc03f0272046c02d80c300823eb40e6cb431fd608bc3018b388363030c08d807f016a028c0d883f7086e12ec43041b181863f2402d811b00fe00fc05a80a303622ccc59e81cd168612d458c846516122d0401d848907ba1e4c34b8721089d073608d805b007e12ac0e68b090fb22cc40b087b4839b1f4401f41b19f92016c07e843b1f5a1aa2061c11b008201fc01f856b01861eb42af856d036204e402d80b1004231c40c1818918b61d2c63441b1887a10dc01a855f0ada016c02e8051027231ac6318c7318e22c64117848f17a2319403480c104de1a9434c86d9045a31840e1807d02020792061c56b0abe15b402d811b00fe00fc5998b4507921eb40d88b0b01862c220d8c48f00b6028c00b8b1901121f6459e846916620f6c5a080e502c213f422986e30295030e02d811b0ad601fc02087ad0ada157c5a283c9091e2ccc2b38551007e00ec06181670ef62d1c0d8836309ee1e6a0d8c11b00b6017459b807f0b32123c02080b3014606c459a867716720f0415441b18236016c02e8b3700fe1664247804100a208a459c820304de3e9c27584e9013e1ddc15a81cd0c261b5434481b1074e0bd23bdc05b00ba2cdc028822f167209bc3bd456b80b6046c2b58b430082190c7f5456b80fe046c3df805b008200fc07e843b0ad61aa67dc8c6e8ad71aa42b547bf80b6218421b843b191915be29084e6823700fc09a856f007e010403f81330c86046c2548b1716de10d45ae456f8082190c2b7804100fe00fc5b48135110e008c00b840f0f7e18f47da47bf80ba2dbc3df859916e22c5c5aa47bf90f6040c3df48878c7a13dc17684ed111a221a5b7cbad162e2d9a446c0b5014601742008fb5096a22345d6859916e12db63b0855a96d304cc01f456f807e04cc03f843b008215bc5b443cb8c9a07061e581c08adf01fc02084f70c8610ec011801708162da405880a31fce15bc8044b698c863f247f34b4f8db6113a597c55f165713ec2a34b0f8a160562585c06b00d201b4058802116562c2c587834502ad2cae035806f0146005c3ec808908d22d3a593c2eb1e5d203e2678620878b0ebc2ad875d0e39010601f80fd114201fc02d8041167610ec58b8fae808300fc09a8041007e03f4450807f16fa10cc58b8b82808300fc07e88a10162028c0db8b27074a00fc09a80fd11422c5c5c1807f090601745b586a90ac62e14407818716220f140208b76964f00fc07e8fc911411a861ee844e80ff00fc02d805f0d4231ec09a807e963714941764b198146005c2388088901f02c40518017036e06e4043860b8ad2182a350c80f0162028c0dc86a1101d2c5e05a80a31c4d2c5658a84410886359258acd53088a355a407c03f101e03f4723807e962719ac326480f807e04e403f47ff8a3611e23e8c4ab0fa11f6605880a30042005c3ff80868fa3059c3da47ad8ace2c523cac133167d1e4e0b380c300f91d2e1a181568d53008c00b851d192501fe02f807f007e016c59f8b7f02662d7c350c5690ad715bc05880a3200e19322b0c58905bb186c273407f80be00fc5bf805f00b62cfc05880a302663f1c5af403f816a028c01f84bb00fd080e2cc826f019e3bac212800f00263e9a03fc20300fe017c16e8b7f16fa10cc5c142dd80fe080c321805f02362e545cf843f1745046e41c8b9d08662eb2020c06900a209bc354403f840601fc2b0805f0f2a)) (q (ReplayFast.packedGroup 6 0x11a606c849508d2022400f84628cf304e409b8bee89d715dc5cc441d8aee176a1efd0b90e31079628c81e480a342c402890af0fd6048c33590ad05da1494332836710a6149c3168023055a0bd438087030e121cfc38d8fa9109a214428c84c50a1e050c85988191fd6371c41842cd9efa1c1a0e5c367201d0266065806480a32c6c01190af00a22054401405180463eec6a982ed014602c40df805f0042005c02884ed16be04d40878c0e8123190c639405185da028c05881bf00be016c63684e909d62ccc63388530fd6318c0118051197a371c38d87170d76072c09d810501fe0244032868d0d8208141048099083a3cea048c05b03962ccc02f8c6d00a2025404880cb040a319436f82290cf231841ef82cd0cf932f680990ae98c7017c02e805b18c613b465e50bf8afa3bfa857c853215e0bb285ec6251b76384a85dc2bf06353f3663f8fcd17091de624881c30ef142e638490b2a16f116c7734e1f828a387a85ac1091b8942ce1578338a163008c42744ef897e13ba6afc4371abd42be01190aaa15b214c01182ed0c5e42ae427852b10b542a609983aaa14f04d40998b66a14b187430a831aa14714643264f3b9e760192850c05f00ba016c31c85bf0c3a0c7a77cc35d1df141262ba805f00ba412284fceff048e3e927f9c66f1fe502d61ae80b496df19ac5b7506186b64182585c0e916150dce0bd83728b1b18c42c64dfb8b3a3d8c6fd820a8ef316743bc803ea10b19b428b90849eeb3ea41578f74a13b012c6d58110a13706942604b6f8c5e19841498b6ea133040438347e586c61f9284bc1090e0d42561b1864ca127012c20550918a7e15c2847c0dd1c1942366db87069b8306d484344c18982040c2698dc11bb1422e1e89089850e3d52843c389070e02f2842c5390ae13fce1ac8ff29e5b3cb482e50838a523722840c07100ee11ea83fc319043e0c7a83ec6170c3203ea83dc4010b1141e631c82191fbd41de2bc83ff0b1141d682f8512800703140014b39827204cc59c50738c3a185418c45b38b661882838c19d073d16fe31c85be9faf012c08a4fcf9f9e2d647eb8b1ea0df3c242328d2aa0bf01dc82f506d833a0d4249dc36d06d624ea4cfc369133d41ae30b8fdea0d30a0414385daa0cf0a04126501b814a406a832c1930255418e0268588a0c30ae4171505f87ca00ba004c18100113b2e05d824c8d0b0c6c7658316859f1a141675031814a40c2805d00b0a253c663138f18a0bb0dac1d54d559aaa2d623bfc3f30efe3c6282dc639209e18824f5c36b13d5416618d905781ea188282ac0a7014a0e7a829c439088a2dfa828c2bb057a00ba827c2c1209d022e023808a930f262c4c3852712fd413e161802e96d30dac5b4833aa09b0dac1b689eea09718cc82340ed81da03bc31050498b9218c42df504785860c5a822c18f073d410e15782ad13e5090e0e48242a0830dac5f549a193220dc44d0437d8cba18821bdc37b06f904f621b813ca07f0a04118503d814e02941d0503b87c610b26d8c52d1b613c5633a8f14a0730a141d050378e420b8281ac36d075136c62618db0a0670cb41e94501898614027a2c6250a5a130c7a28652a06302a42a74faf896212bc05e474d87f6139a278c74d09e11c860f581f7005d1a5e39086968a0318b40918faf0a0140be31284c30a5a3d1432b502d8cd62dbc8118546a0570ab408382d0915b22b432b502986623f227b3cf671ae13cae79585589ce739cc118502786620f4a796cf2d05a1409637b86b8a04719ac43084a716dd3ebe7d784f09c6b017c71a44cf805a133a7bac1071ee9408602181149ef30ab47bc501f815215322c6c5750b19407607a812ca03702e425c50199f5e35c280bc52b18914056292901386ce355a6d9c4c30a4e36ca791c3551e460d42808c5cf1d7d3c9e0838f26a01f149433243af835e0eba806c49908aa11d2805c49f0a9940267fb834ea00f04ac18a49b1895626c2684ce1f0a4e34227ffc49f09423a8a7fecffd13be149c4eb4ffd8a5614a44e84ffb80e601d41a94ff98152151a7fbc2c5058e00ba43dc87b1fd53fce1bf83d29fe311ec06c84ba9fdb174c3104feb8cde0dfc3324fe9843e19127f3c5271a1235c27efc5bf0b763f5625284289fa717343224fc98b9a1f5a7e3c2bf071e0d427dac2bf071e0d3a7d8c5cf1fc937762958ddc9f5f1ccc3a94ea38cd63a8a1abc30d06ad3eb60d3816c9b5b14a46d643ad820206941d64fa78a5a2ba27d2c61d069d1d2e15681010e9605c27cfc04b08193e6e2bd81ed0b153e5e20d812318f53e2628c84c51ef7013402484e69ee70afc31986209d070db47414e4782b2391c1a94f659eea135a7b0c52b0ca53d7e3198327062d3bee2c8858b080a3bea7adc21506293d6615f8f4b8c720c6a646c4bf191a3712793cf751f513c1609186bf8e8a1afc09d4eef86521912751c62f0cc10fce15682ce87e30fc41f94e9b86b23172645c04501110eb61b68c8a80f31b4c38f81ab06ba368c1a7814306ce3bbc1d68079052a099243dc61910f5399e1c786370cc937ae6f587909cab07d41304e4782b23a8a371c6e30cc938ce6d1834f032a0562429c02310a5385e7808e059e061e6a451c10911452fd61b08bf48f7f01dc017810f0f7d373e0d388ee9b7f02e41d04dad8a562b8a6d4c3250629366e1b08c5c9aff) (ReplayFast.packedGroup 6 0x14c0cc8bc104fe064c5d9806b0d561d640cd8bcb0ca217a42c9859d085e2f12896c175017202948ba8bb904fa165c8968bb1026e2ed40c5818f17662f0403582ef0eee03348c5512d84fa05d40c68bb5019246448965175a2ea2efa8c9c491091a44cc5e25191887a110c2228bc517863adc5e4518f89da108a8c6c0b9014a08bc5de85ff2317389c5e45189a2d22ed28c3c5fd179946168c08bbca30729945e6518184462efa8bac22322e945fe0c7819922fb2ed48bdc137176145e67728bc2a2ef017c88380bd050a45d62fe8bbca2e703345995171833204c234cc43d0b321a627e5c22f177d0836221801188620f8c5e1400b830a0154177800b1bfe37bc37080110419002e005800d1f95039e10686b301cd45be5d8830d1781415e07990568e4b1c94032516d960e45ae06d85c0a2d304dc5835167978e10445e25165876e221a8b1c137229145862769148a2bf19ec17f8d7b1ae62f142c985a5084610f45e6515d833a197c2ea91150a9d3abe7578bbea2b72efc10f8bb6a2b3164c2fb51578876157c5e4515582f609c4372515380da09dc6ff5151812e026c2418481090a121c5e28bc717962f3c03b8411211244c45de4303977e0c0c5d8514f8bfe2f3a8a6c2f9160e45048a5c037228545260988bb0a28f39645e551458c0a2ef28a1c0cd00c9450621d8b06a27f0c0c5df42ff85fe2efa89ec0570d5a1a7c36d801308a5093e054828b049e0aa27d0c06d1f4144ee89b8b06a273004c01f513781a609f421d87b4a25b165c3dc912ca26b365c5e247b9800200343dc51318b26017c2da85a317722f3413791070bde39345e48b07088a44c4899cd97178d44c603784810d4544be32f877290333a145e08181030a2ecc40c8bb09f1b087c5df4a91977a2a442fd8bcc952309cc069843b0f6a2ee4532c227177d291e0ba812e947700fc5e249638b3a0f6c248842492ab3c34859416782ce3e324a6ca3b15220da4532493d927a280c1b88a46927b0db41b589f4927724ec49e894d06e2258a49dc93b12960da44aa40c3818608ea522ca0106e22912487c35d121d22de1b2864c915f44bc45b8107115d44be0808103125d3f8e7f18b7ca25b09f43514da3832a03ea487cda3032a0d3a469c90f020e234a46ac10702062352895c621068e177a894c36b06da27ca540c0f702ad27ae1b689ea94b32964515836915012e7621d84331739449e6958408a24b086411c4c179866305c6138c2301a607125eecbdd1119448e7b7802500320442890c4450886310a88fc6190c3a16e288eccc3026e31da88dc13518553cb61578f2c962b171421e8b14a23302bc0558f6f09ee151a601c07500e60afc6d14bd997b2300a883cf8f220d445e05680ab0f320e622b5c6190ad544562a685170a25444e5f380ad015e17dc03b80750bb9444636486db08a5443e03b80750bbd4436272840ea21701d4039835906a53c7e03a807306b63c7a722c76b1c8a2cf2874c6350afa43a2883cbe7220d44262be8620a20f22a42e388569e1f00b401582c885bb148420082dd1e1d02460488c6684a70d74129828506aa065405e51058aee00ac12382c71dfe3a3c6d184a102aa118a881c24706ba02d4133910181ae022287fc4a11cf143f62858d8e8413070c10450fb894e176287cc4711dc543de10d8230a1eb148462e4cfb99f632041778d12a1170dfc8118d5710c20d64337908a9de70cc4779508ba1163fca879c57d0bd6176a878c397025543be18b831b0332416409550ed8cde0d841c28ef2a1d73b9c0e6850ca1d317ac2dc4e7d803a39f22c6c66b0b1a3a8a844c4a72111439e2f58ea29ddf18cc777506d832e41b2872c6350bd616ea59fc053167d438e15882d0967f015402c8b3ea1c33a8c750886089e318942788656a1bf12fc3128e130a5613c286ec51702b143661238353069e187407b8bd5961e177a0b3c16721b22f52077c0eb01de143a75cc3231d71059e0b38bd499e734342cc8cf28f6b12443da50db892e10ba652c2f50c2213ca5eec59b1a412f5e5eb816502c22f725ebcbd702ce3292601cc0317893a3674685f69807303c0b18c0297ab2f6c0b08bd4a1b3059465050d78052043a86ac0270819434e0ee824ca1a306541a58ed0a19f314c21d8c4aa19b0f747a150cb806601f2864c4fb02b1161e2c38ebaa18f07746d74bfd826e2ff262fc17b18bd431613d86e4a187029405c84b697a7055c59cc01b21850ce61598338963b066c09746798cf22ce458e429b80da01ac5e941c5838a0a6a861c02b081943060ef85dca15f04cc5df50ad88ca12da490c921035e23c2832c0f120c9404e7758421201f003c7e0c0130d3d3eee29588ed835e069c4764f7d9efa2a3c0d388f29efb06bc0d289228bd3124c2f44f698a2e14e42874f3b820e3f0275dc04d03fd39ee19781f91cf60b843248ebb0b1539ee30e858a9c573da432b4df18976115c23d478d87060f3a3adc75b0f1936ee1af8dba97e715dc5f94de988c21432119d0290662173c7ed8d73046536ee1908eb88de3034c24286f0997b013482f4c6d8a4a404c1d5477f8c4e1dfa25ac26f0969318e3138dbb1b9131860c5807301ba37c25f7c18f1bd12cce0298e2a963716a42a4484d80ea0a2405e483189120f7420f41df849a077c2ec481981e22c3a1dfc3bf076a193233ec1871cf5)))) (q (q (ReplayFast.packedGroup 6 0x16ac5da8177091916ae05f82f9062345043da8b0684870c4406585f701a203c407980f5012e2f041218bc70b2616ac2f48bc4848717442ea82430c4117a6012802101a2032c05e80bf012e2f0433f8bb901e22ecc0038489091a05dc5da82f9228211bc583448d80d61ddc1758e6c8623009401080d1019602f405f8097178219fc5dc805701e22ecc03580f501e6001c015865d0cbe18845e581830ba22f1c24584fd0d5a1b6c2be848c8487197418881c08197090c04b8bc101a203345e48b07019603245de8bb5077a37d2121c0971782090c5df8301148d090e23f867f1772015c0788bb300d6001c3558dff0d5a37946fe86db03522f3c121849d092a2f145e4859d22721d94583424381e22ecc33f8bb9178e11fc035800700ae1ab436d824309fa2f2c25186a11789090e23f8450835311fc25284a709422f145e590cd178d025e33f8bb900ae03c45d9806b000e060404b814b035211fc25284a709421ab45e28bcb178e1b6c86641a9812e052c0788bb3030219fc5dc806b01ea03cc00380d10352164c2d58bc50bd22eec12185d517962f1c24784fd227917a600381c91d8d090e2e985d50bd6188488a87268353025c0a580f1176619fc5dc80f501e600ac0d482430bd22f1a121c02b012e1a4c7ce8bc5029603c45d9806b000e060433f8bb900ae03cc07a81a90d5a1b6c1ee805701a2114c27d87270c42174c12147278cb6153a349c097029603c45d9806b000e060433f8bb900ae00ac07980f503521ab436d8bcb0d262f1c27e848d88a60f742464693976617a602b85d50487090c5dd41a983522f2c247848d9f3a2f120d4cf9d178a06a42448bc6835317dc2e8865b0c41052e010802501a202fc06680bd09362f2204bc0f11766060433f8bb9000e038c010802501a22f3c24680bf019a02f45e4849709322f145e5859d0ca2025c3b685e8812f03345e48499179612545e384fd012e1cdc391814b0a6615440d48d9d176912365e7869309191a8e7e08424891b03c45d9806b000e060433f8bb900ae1234355875900561a8c5e587270b3a10b45e247278ca2001c2f446a3891a00ac7488bc5163a19fc5dc859d01e22ecc035800703021c9a246c491091a459a349c0d10d2618e4097469381ea03cc884467fa27e0a922dbc491160e2a4421d82250cfe16545e645af8b5e16dc31045a5979a10861108bb6854b03440974007805209ac15286a3179e383410d8007176203cc07a85ac800f0094135802101a21a8c5e78029054a383410d85ed017a16945e685eb0b262cf45e2809d01c6001c04a8b07087a048c09b8423177e2ed4397821f0d2a45345db409581a219f45e5854d0ac64622003c02504d6008406886a3179e00a41528e0d043617b405e85a5179a164c59e8bc5013a025435b85a70e5e1a4c88884390842001c0328b06a2230be48c44e0d854a46045de827123192cf61528b3d0d462f3a59ec02b16791a8e35182a4967b16d47ce46a384e646122d9cb3d178d16b62d685b2854b2ee413a8bbb04f62f04152834b1c1a09f45e780d10d462f2c7f6c65f22ba13342a746a3977209d45dd827d179e17545e3827b17820a941a58bb30666027407184fd167a1b2436d8450854b2ee41378bbd01a200941358e0d160e09ec5e0802116622ed405e8275177609f45e780291b5e0a941cc889b05861a8c07a917a9c1b2ee413a8bbb04de2ef413d8bc104fa2f3c13580d11c1a3fb41d18bef073e0b0c5da83b70ba6416418890af17613fb613e8bcf09422f1c2528bc507ba129c5e58275177609ec5e0809d01c60ccc1a58bb309fa444459e4e0d84fa17c45e746a38cba3fb2256c6610c2a1762240d16d0179039e13e84ed0b3a039a182c2871c19064e6f2844e81a32c1c0c98305179203445e280b9088245e20c9c3051792064c2408bc701a244d20c9cb0722662ed4256806b1766064c8bd44ada3162ee4896830517920334256918b177205d43515133860a2f2406684ad23162ee40ba818b031e2c1c5d98bc100d609ec35140cd819a2c1a256cb070b2603445e28175017244cc218841107c62f1c5e1806f095944ce8c5912d17711cee036806f23362eea256c039166503461828bc922662ec40c68bb501a2120c0c98bb300d605d48c58bb900ae06645e0827b0dca1cec0cd8bcb0aa62c1c21d84ac9d3310cc74c5133a3120c145e4848323162ee40c58191031e2c1c5d98bcb178203342768770860b2c1c1829013979a190c5df4e2f826e389c5da4305860a03247178bb4860b44cc8c58bb902ea0c145e28599087a404c896c27b22fe2f02182d18b177244cc0ba8d97178e01bc8968bcf22fe2f048be8bb11faa00ac1828bbea2fb09ec17787770b263d42899d17d1796123c8998bc4a2fb066c0c8917ca267122c899519b8baa2f1a8c5c175233a2ed40c58191031e2c1c5d98bcb178244b40358bcf177e089c111821f179a2ef45db80cb04e200dc8cd8445231546765838175026e44b40648bb1179e2efc0cc81930336089c10f822317822ecc5e58bcd176e2ef4138806b006e18148cdcbc923362f1421e848f1665466e2da90daa33312ec5e4519788ca406a8cac0cb160d46467728bc4a31b0bfc5e0518b890a2cca896d193225a2f348c58bb5231a2efa8c5d193225a2f345df918b044e2ee28c5c0b9232604dc5d880c902ea) (q (ReplayFast.packedGroup 6 0x84068919506e602f404b8bb102fe01ac02a800701c61a9434083a705d60e8c199814d09f640c21d3c06b049e2ee404b8bb102fe0dd45de91950382164c003877683530dd45de824f1772025c5d882ef03510dd60738bcf012e2ec4010802501a20a1c0a5848106e7039c5e78097176205fc0358243178a0154003847f0942129c24d86ad178e2f2c5e4872f06e507060738bcf012e2ec40bf806b04862f1402a8007177a46541ba86ad0e5e070425084a709362f1c5e58bc906e70f742769141083d07065de9195012e2ec40bf800700d601541ba86ad0e2a1a946f6824f17720dcc5df82ef17820bac07880e7179e050c015801b0042009406883a717960f545dd81c1049e2ee40e48243178a025c5d884ed01ce2f3c0bf80070056034432786590a6e14d427d84fd178e118c70d833307320ee41d88bb50c9a154c2338bc887ab090c5e28097176203440a180e7179e2ef4078837305d6093c5dc82ef17822efc1d38bcb09da46540bf800700d601541ba86ad0e2a1a9434080e307aa193c29b84fd23350f5606883a30baa0ccc2d943a7804a0084015801b0cbe221c1d183b11fee3fb41aa4375812e2ec41278bb906e60bbc5e082eb177a03c40738bcf0286090c5e2802b0036008401280d1091e12245e58bc70cbe17540e0c3a31fee07021b9cbbd01e2090c5e280971762008401280d10b562ef40d48bc1232a039c5e78097176205fc0358243178a001c0718def09da09e67428bca835303c48ca80e7179e093c5dc8097176205fc0358243178a01540038021004a034413c86a50d561dc41b9873507aa13b45dd8bcb035202f42ea8bc707ba114c27d90310a8e193c2b18375074e2ed213cc243178a025c5d88021004a03442d540f1a32a039c5e7824f1772025c5d8817f04862f1400380e301a20a4c1468bc117760bbc19a80f106e60534247848309f62f2c5e485f30abe382a073c24f1772025c5d8817f04862f14003859d092216e40738bbd232a1acc17786a11781039e2dc80bb04862f141278bb9012e2ec40bf80e301a20a041428bbb1782072419a82ef01ce09e43598bcb0dbe03343408bc9165e05322dcc243178a093c5dc859d012e2ec40718021004a03442dc86db017e03348ca85a5017a2f245de82ef093212545e08bbf17962f1c1db8e711c891b6e1218bc50922093c5dc859d012e2ec40bf806b00aa001c35586ad1bca1cbc359803f0026048c21246b384862f142488097176205fc003806b049e2ee42ce87768b73090c5e28491049e2ee42ce8097176205fc035800705d61ddc2d2c243178a025c5d880e30042009406880bf019a02f45e48499092a2f2c5a08bc6849f090c5e280971762038c01080250052034412785a5017e03348ca8bc9177a0a0c71e83051c9e086c24a8bcf17960bac1128bc7179a16545a045a58b4a025c5d8817f00d6090c5e280070b722f3c5df8227179a2c1c2ca8e288d2712642af85468b7301ac04b8bb102fe001c02a8143049e169404f85a70d560f5483e8243178a038c01480d10522086c17582c30cfa03ec5e584cd094e02542a3864f0cbe158c5e08319176a0dd411183a7177916961218bc5012e2ec4010802501a212442418bcf17920a448479188849f093c8c1437384862f1404b8bb100d605fc07180071bde13b45e580550d560f5419a8e6306e60e943768bb4849f050c1218bc5012e2ec4010802501a2171412782910b4a16ae23f8483222202f22d2c0970486050c2e2824f0522052c2c98097176205fc0358243178a001c7148b06849f41f488f85b90c3603ea121c5ab04862ee42da85a9179e45d45e64243812e2ec40158243030e3a1c5e542438056009404b8bb10b4a0bbc5e080070b56164c34986a105d603445df8243177a0edc3b38bc9019a3e845dd8f2f176601ac34f81c3176e093c21442438486129474b4243979e00ac2ff82428d430a141458bbd177646547d0469388fe3a5a33fcbc11e7e2eea32ec0971762008401280d11d42037c5e08e3d05de2ee22f4c0071ae62eec0368b328b5700ac21645a5805610b474b84a31796025c5d8847f030e125c5e480cd000e12745e3806f00aa1aac6f284a5179e164c2fd8bcd0b52082c5dc45a196362f32243c48700c9123604c8487800a0812215c7b90eed0a96359844e838b46045dc40f18d861b840e480cb85de081204bc09701962f3c1488bb901e20a345dd8e4105d60a92078c09701962f3c1488bb901e22ecc1498bc1051a2eec19a81c9000e3b12065c09701962ef4140828317762ee40e286df0856164c36e442b838a1b7c04b80cb177a0a0c5dc82811776072451d8097017610aa0e2c0f11766025c0658bbd050a2f041408bbb066a0a0c5dc81c9000e3b02065c0cb177203c45d98097051e2f041448bbb066a029c06881c5074a0e9c0db8bb4838b46540e285fd0b49004601c8010819700ac065848709222f246c08bc48197465406580f1176601ac0038097017600ac0688429178a16743bb82eb025d032e04b80bb014e03c45d980f501e6001c0158021004a024c0c1817703022f2c5da8bc11b2a2cc41478bcf160e2ef45dc80cb178a1ed489b91572331032e06891770b422f3204bc02b0196025c2148bc4848736045e4409784862f3c012802101a2032c05e80bf012e2f0433f8bb901e22ecc003859d0922) (ReplayFast.packedGroup 6 0x3cdc3da8bbb109a2ee20c9c5d500de2f1a0a5c12b176103c658380f1176a049604a917a81e3037424d8e2681cf3f2c5e6409781262c1a04ac00701a204aa049c0c9176a46545de80cd179203445df8055878e37d2007c15f1765002e06f8304800f090c5e280e7176603dc07c80070922123c2448483179e2f2c5e38bc90ba2188432d855f0361001e04b8bb100420094068800f1796002c0498bcf094e02f48888097176246240058093179e1cec0078bcb029606f404a8bb904862f1404b8bb100aa001c0108025211245045838bbd0d4e03c4396872f1bca1a5408f848c81e3090c5e2809517724504012802101262f3c0078bcb21122ef458384b50b26025c5d8800700aa06f4005814b0e761a9c4188819178d024e005800f179600840738bb301262ef47298bc904862f1404a8bb90296001c188409384862f1404a8bb90b3a003c5e5800b029606f404b8bb1000e008401280f102f22ed47268b07226e2f22005c1bd012a2ee41218bc5012e2ec400381a9012607045e7859d00162f04142828b177a2eec2ff86dd17921b9c3978f6312c62f1c6c18bc2812702ec0de80951772003c5e58243178a025c5d880e3012603348ca8bc9177a19741438281024a2f3c5dd86b50b3a064a0e0c1bd012a2ee404b8bb1000e038c149828d17822eec0c282ef1c9106a60de80951772003c5e580e71766025c5d8800701c6142c5e3806f035207045e782931782061471b41c181ce2ecc0078bcb0a162f1c27d81bd012a2ee41218bc50b3a38fa0d4c0bb037a003c5e580971762038c04980cd232a2f245de865d024a1abc39a81a8837b02545dc800f1796090c5e280d1037a03348ca814b17922ef405d855f0cba0a1c1408547179e2eec2ce844f1fde06a20dec243178a025c5d880951772003c5e580e71766008401281c102f206145da8bc10ac60a245838bcf037a39345e49137177a3d541de8df8837b158c05380bb0ee60e1c0de41c1812e2ec409183731782003c5e581c104162f3c39d84a70cbe4564152437384862f1404b8bb1012a2ee402a800705de082c5e7873b1bfe1a4437082a508360c3e2438b06854b001c04a87771771082e0e080951772090c5e280070b3a1ddc1218bc5012a2ee42ce85e3001e2f2c0738bb300420094068806d00de1f045dd8bc7093e142c05e90310bae170a0e0c0951772003c5e580e71766090c5e280d101760704036806f17762f1c146850b179e153c2eb859d0b861f020e0c0951772025c5d88055000e37fc37081c1179e0a347208bba8383090c5e280070b3a082a04ac097176202548c441a981ce2ecc1218bc509f6142c3b78bc6812b0254053800f228d02560078bcb01ce2ecc07c80f7012e2ec400380e30042009401480d1029602540d48bcf0b5a1cec253821b017a0bac6f78179030a2ed45e0865f206215340aa81b5073d06a60d48b0704862f148c08a90812b06a40078bcb0296039c5d98243178a025c5d88007024202545e78b07026e2ed42b181c1178e01bc2db4095812e2ec40908123035212a40078bcb0296039c5d980f901ee090c5e28055000e038c0108025005203442d6873b094e086c372809f017a1a342d380950cbe18dc83f8319176e088c8a680e08513129c89741c1893e43f20d4c00f1796025c5d88021004a2f2472691888297008401280d1017e033405e84991791003e0d48bb9001e46548c2400f81ce2ecc2928289001e0bac01481a917720a3c10d80f901ee16b40a58bbb00da2f3c2c980971762061c1218bc500aa001c01086ad0b6e1cbc5e4918f0ed607045e390af18c22ed20a5cf2f1c1e19bc6cf400f83522ee4144828f012e2ec40c38243178a13b40738bb301f203dc00380e3005219f435b872f029637bc036806f001e2eec5e384250b26086c2eb830f0c41052e1218bc5232a052c2d28bbd06e62f3a144c1a91772090c5e28021004a03441528289017e03348ca8bc9177a0c141418bcf0b4a0dce2ca822517990a265e0837304862f14071809717620a9433e86b70e5e1ac40d48bb9030e13b40738bb301ee015400380291bde454c0078bbb084a0a242c9873b04362f3c18c86370ca222421b9c2a504862f140718097176219f435b872f03522ee40c384ed000e088c0e08bbd083e46540078dee854b06a45dc80971762061c1218bc509da001c1759181177a2efc8ca821f03822c1c5db803700ca1a542f48b330e5e164c5ef41c1844e2f3421e8b06835306a41b98bb4835307045de8243178a0dd45e7859d054a025c5d880d1074e06a42d282eb05de3abc5e042a584862f1404b8bb101c60a041428bbb17820bbc152867c874f0dd45e781c1177a090c5e280971762038c19983a7050a2f041778e2d0e7219f21d3c1c1177a036c1218bc506ea2f3c2ce8097176203440d485a505de2f045df83b7036d0dd60e08bbd012e2ec40c38243178a13b400380e301a20a1c0a5873b1bde0dcc1778bb517820ef47644373812e45a45d8424f8b3a03c20e0d1950353025c5d8818704862f14276800701e2166480940f19dd6403c21240e784862f1404b8bb100aa001c035817f049e2ee41ba8bbd038246542c980e7179613b424786ad0e5e1a8a073c02506ea2ef4078802101a246541b980bd012e090c5e28bb101ce120c88840e781ce2f3c0d48bc10cbe00941ba8bbd01e2))) (q (q (ReplayFast.packedGroup 6 0x28458380070436164c017905f07c62f1c1108bc50eea2f32002c001012a2ec45e08185160e014c00780bf00221b9434680131786001c0689163176a2efc17c821f000a2eda008c001178202545d8800f0146001c036806f001a2eec5e38011176e074465e8bc300261a3436080cb1f1a2ee2009c00f160e001c06880e705f2004a008c06f178e02545d88bc1001e02645da801117720bbc10186c10d1a453489a4099824a2c1a000c001012f025c5dc4005960e003c05f80a900ca45340024097812a2ec40078b070022024e8b58bbc802302545d8800f160e024c008403f812a2ec4888800e80230be42e04005978a11142d0400185d602545d88bc1030a003c05f80a9160e04dc5da82f901b62ef40088bc31dca2f1421d80050002003475e8098802300e4073844116661a3400686c10409003e04b8bc5002200fc0668bb1030a2f040bf8bb300e6017c0c38bcb1b2a2f3c00785ff179100fe0078bc90136025c5e2805f002200fc5dc826f160e465400380d101e22eec0a38bc3007211040738b330d1a01bc00686c1178e081424e82eb1e7e082c5e04147812e2f141f18097178a10a40078bc9012e2f1400884a5229d03c60078bc90136025c5e28011007e2ee41378b07232a014c0368fa11bfe164c34880e717860f8c7ce914e81cf00e42209142801f025c5e2817b01ce2f1c04b8bc5092e034402f814b01e23cfc5dd803f1772072404d801104de001c36e86df1bda1cd470d833308a213ec0a3800e8297039c5e3806f012e2f1424b809b00be004401f8bb904de465406881831f42052c33f4183812e2f140bdc59321b5052e04d8011007e2ee41379195000e0344121877681e32f040c4817b179615945da40e7812e44d204dc0cd176211fc583809b179612147178bc88137464c5e780cd1762026c04b8bc5002246548c491311ea1033604b8bc5000e03447254097800e034404b809b01cd025e00380d101e20bac8a4819301e2025c5e08b07002200fc5dc826f019a2f240c1919508de03440c3817917962ed45df915710d1047e175800701a2047c8a440f1832603345e48b070022465401f8bb904de060c0788bcf08de10dc5e1814b1bf62f1c0d4c4952159052e00380d10242052a0c9c00701a2039e09580e6830716740c140e7819a2f24073818381e22f3a073c011007e2ee45d880cd179209bc8ca8491049e13b473a8bca819b104c008803f177209bc583919501a244dc0d8843b09062f3c2378593019a2eec03a828d017a016c5d880e7032600160298dff16661a9c370800502460812073c18503522f02066c03f17722c1c008826f0906465421d846f0b2644dc5e784130362001c0668bc10526039c0d48bb11d6601cc5d98183037906a60c3827881cf00fc5dc81c900da120c583843b002209bc8ca8053000e03446ff86a70dc20814091814a819b00fc5dc81c900da120c583801104de4654029800701a203346ff86e104860812066c00701a206140a54097830a2ec41758a46807f00fc1488bcf002229948c3403f80ba034404b8bc91be62f1c066803f1789033604b8bc900ba034424b80bd004e441c5e685a91ca100fe04b8bc900ba034401f8bcb093202f488380f1179e2f3424c8011160e12ec8ab81a9084100fe04b8bc90022001c06880f1179e00fc1ee848904e646540378b0700a62d3c356403f807e061c8a440978022024e14a8a65228a2f32008c0111779015621d9142802300440734013a2c62ed2008c1c50022441c06885970b322f3c5e282871c690046583801100b6017402f8bb101262ee45e2843d00aa025c40982ef17822efc1148bb7038600dc032868d0cf61b040098207179e02748b2918f1795025e0088b0700be2f1421e805d1772024c1758097176e08a45df4055960e004402f8bc5087a01745dc805b012617142b5805505d618e418d8229176e025e10480370e4901565df801100aa017c02e85c50ad616f45838bc5087a016c5d880b3000e03448b283b717960e641d0848f231e45840c3864f0e560aa4391822906ba14d4173855100a10156583805d1772017c5e280930b8a001c0688bc1214209ec140848322c62efc5e48055176900460668bcf220e171458380d1002208345dc85bd04fa0a9471d80bd1776025c142806d0dba2f04370828b012a2ec40c282ef232610aa145cb0708862f0c744919316862f2a106c0cd179e441c58380d11c7a0a2c5e2821d176e024c106428b8506441c068828a802300440e2420d960e10f401b847f000e034476f8065178e1a3424f867b1796108c8c7830322c100460668bcf160e034413e82a51c762eec04b86dd0d821a340088bc509220a02008cb07041a2c1c0088064854b09f48838b0701a202ec23f809705022f14145c7670bf62f22140c43d08dd03368838b0701a2002c1438bc9017a033423f84a50942129c5e28bc7179638c4037872d1bfa379476f8037176e08745dc85f1160e001c0688b430d322f04175916307420ef45da424385d6082e1779148838318145e641bd9c422f2a0d8cbc5177209bc02c80cd08fe001c068913b179e12842538bc7179601bc1ee914103621aac3728dff1bca1a346fe841f22c20bac18741b1830e02545d8403f830e06248b740138d8219ec01f80131e6906a601b8273232a1ed40328bb90d1a017470380d104e6) (ReplayFast.packedGroup 6 0xc8658d0f0d36093c3708e4119ed03960e4835f06c61924830811f1866096c07982e5008a2f8c7368ed9195e05940728d0f0302052439b83d919fe000c19a82771a0a08743628cf687b33b64657806b1e9e1f647a6828d1a0a33dc1358d33018a015c04f8493163a34ba0a4ced9195e343c0c08ea5029233fc3768f4d051a2c74333425b825a047a0e4cc3320c2047c76c8caf00b6374c17482e31ed60af43bd8d0504b63d3c10e8be319fe33dc01d81650392015c3c283d90e411e16072806b002a1b0c75287848ef7374c17182bd023e1dec3c2d1711a1d1dee17182bd05d2374c6199061023e3b6465787c9008a2f8c0b2800319fe3d3405b81308eef198c8448664808b011404380d5199630cc3bac13917051dce06f84ba8ee3091c20e476f9bd62faa3b6c6190c3a16ea3b5c479008211d23b3c6370a720f2a3b2c45b1db51d6e04182628983069c260475993d6293a3a6c5251b991cee00c90d48ab3112c11e8e8e83971d8438c81af1b8e072c2ac43df87be0eaa120c2750392090239cc18f04d91cd603882628e5f23544888101139d1cb6012810e8953051408484a88e5717bc76d41f38dda235a0f4c1e903e600ba376c6ed11e60dc446c472786da0dac4c74725933e269a391c1010dc90ce61b483388ddb0dac1b488e08dcf30548538c728dcb069479646df8b9e34aa254d08d09511b762bb86db8b9e2e62363cbd10d9d1ade6158cc3026631da35ac16120b91ace49e894c8d630dac85946af8606144a13dc3711b91032e13d80ca8d5b18947b046a788722e72352c35d21b11a8e1b08ef28cb3186c32c40038302000a350c4452295121e06f84868d33120c74c424f861a093a34ac0df1d611a46290874c8d030c94876467f8afa439233ec28517dd17a628f85e8862319b4188467b8a3220aa14dc0690535197e2e78e7a8cbb036487c465b8586416232cc4cb20d518d63128db08c0b006c5a245fb8a3640322f4c6750fe1170e1f183ed09cd17065518ab10a562aaa2decd971d6e11e2189c5d90bbe12943bd40c3818608e2185c02b025a0c2c1898ec28b733eac69245b78c2a187410343c583560f122d9c521108d16b62958844861f19bc18745ab824616822d4c6311fea087c7d945a79b121264052854c8b4b33ac3218cca8b430dc415990bc8b3f06ac5ee459d85663dfa2cdc62506d638642cd86568b33147c73045978c6e3f1c15f838f19b1165610c8da88acb18c42ba85c917e63fa47ef45378a3e211a29ac36105423952285c5c91fb512d630f82bf0582055c83a44a9821205b224fc409081e011c6c8448da23a2dea244ccd1190604dc5c44487893612ea242c2bf01ee3b52240c5eb1db511fe31b831721e20c6a237c45b21d61334088804b00862cda233c5df0bb20a342fb42ff89ca0bfa229c04b221911467878ec2889f17945f5875b0b3d10ae0d3842582460822211c04b09ca36ac08a43b7876e108c2c58968884715dc4b444219c42355a20fc5cf1fb5104e118828f851e086a1eac145034a0da46ec8f0306710f1e0dd8fce861f0c3c33243b986fe0c3c7f543b78b9e25a21d3c0550c3642da1c3c0370b750dd621f8a9686e7040408388ea864319cc1af9032862318d429e85f50cc10c3e33783d307a2422433143058e121d446ed430382ae05740cb850c85ff012c67e840e85f33b0c21442ef803a00a408842a5851e3aa214ac0a71d550a2e0258e9485131734777428191a6040c08089cc84f3011c74a42738cea3c82136ce650cc9093e0cc828f0731092e1b4837114e5090e2458f42845b0d7412391051c65083619787e48417010c0444209820204ec8128dc4840f3b0c2164205a09a27f2101c5291e5507462ef826709421b1a0e2c02d049a0a3408d41c1848e0d7413341bda1ba39820d8c3f30f0a33c20c9c4030add06261b181f11d71060e13182690c96175423c417b86be0adc6dd83211c2a0f420a5c02b003e043a0a3c147121604044e441478206041c46641258a4e3d9a08fcc7d186604d45c140f195ca14ac57b40e78c960f4a068c19702bd033630b861f0631027683286330631026e3398fdb1ebe08941e840998a36425204bc19d0a99025612385de812700bc2c0824b00ab116c2ef403f8c8e11d418e847a806f187430a8316802707d45f9401185263d5a007c1131f9d00362fb84a10bbd001e2768c50800b115c76d4001812a2ec458385c10002003c06d8bbd04e22f041368bbb04e62f3c1378bb9013a02545d88b07000a2f14003868d22be13b41448bca800f003c06d8bbd000a2f14000826f177245348ad4005800209c45e0826d177609cc5e7826f17720bfc6bd4001812a2ec40078b0722d6000401f84a9001e028c8a880e08003025c04a8bb1000e2edc0e1800d0d1a1b041028bbf0002003c05f8b0700a604dc08f8bb50dca0ee4002400d800e2edc5838037012a2ec400780a9026e2ed417c80e700aa46445e14007801e02545d88b07026e2ed417c80db177a2efc11681c0800b01b4035800d17762ecc5938204800302545d8800f160e024c00780bf160e014c04a8bb1178206140088dff0dc21b9434680010152004c5e1800517720bbc3bb848d007e164c03080550a922f12002c001012a2ec45e08185160e014c00780bf00221b943468013178600140188037176e073c00780a70146)) (q (ReplayFast.packedGroup 6 0x118a1ddc0ed022107ee24e8ee51f6507b60fd81ed005d0ec61d883ba976f10f421c8b28976b06944904bb389b61882132cc8b04c923ae1fe85888b2316441fe88ea976314ac6e64bad8c6e0e5c29f8664973b2d143b54b998a2e1932072c0e515e92dce0598bd303c92d3e26285190d5e03ac289430186020c6a5a2c0a5203d2d0e2628620829304040a44b41872a02f259ec38b071a02f2180c2b7060204ac07482e295ef043457b4b318a9a065c2894b2f98fa04dc5c1427988ea09e423c4b27809a08d255dc4c515752c6e075815c960f2054253823e95ef042c0174639836a0c9415383ce870f18e41428287070d2b960a190b893b315f44ec4abb9f1239aa554c0e906352a961ae909e807f116401f439d831e0e740dc4aa38b8214a42968aa49523048c85e49f9824614b463149eb8a3e42523acc07915751bbe2f685ef0179092e3ac89f90eb2092c51f449d8bda1bbc24e8eda8eb31d641b489eb141d1d3e0d282088a87150c6ab819503c916ce3a7850480f316cc03c8a9712d214846d045b3952201e43358a970b6625a2548ca6f11fa01e427b8ab3149618bc3358a970a4225a484a89b7039604047c54a4f8bd6293a532c29d054602f2527c11b085243a2523c4f7037528ee05480b9036d27f612786628eeb0e1488b89a68dff0da40d786ff0b3916d62da8234859b3c3c17c4079859a01e41bf910b066227f2173c2ef05cd045629c8114884b06942124017802e1dd2127c017049d034e00b80d28e57005c39546f1802e1bc21dcc01707711dde00b877683d3005c0f44313802e0c4a4fec017211512d600b84b4861f005c18749e3802e37ca005c0170015004600b801084a7005c12949d9802e416a4e9c01721c1273600b9008934f005c843499f802e37024cdc01720bd0dee00b837a931f005c8284963802e3eba4a6c017209d1c8600b8720927b005c7fb48eb802e3bea3dfc0170f7d239e00b8f3e91c3005c7a348d7802e2cc246ac0171dd1228600b8e4c817b005c05e402f802e00ba04cc0171ae901e654f8a6f00f20f044508ab30c5e19ac1668969152e072c423873f0a363e0c5564079914219ac1668ab311fa2a5c15c810312d2026455682471f0601e43a248d3a0023ea2450c66b059a25a4423851f152d1fe63fc82ec859b0b3454f44a9834a040463a42cd92d212a454b866b149602644db83c1059a2a9a443c45b0a210ce67688510866f0ce419b8143047a0e9a441c5390a36116c3f58f070a22015430b90d1079521ee06b847889532a7c2548968898340a452644a989522a5c1b085991496130455644a9953e2a5c5258aad10f629bc4db88fd034a12a243dc969155a0d8c2cc84c191fa130455944cf8052133a434c5f11d45216e2be85eb0bc121666b08d5b09fa32da0cec35d0339024e1fd8403012521561238fa50129214e2038f9509cd21460478bf70086139a427c49f09790d2e426834b216d213622d80550bba15f474248459e0e186c418c51b08b6015486885109007005c3788de9005d1fae28b85390c36185428685d105d91de631784c51d46355c0f2867b0ba208743104093802e103485b815501251a1e310862b802e397217bc5eb217d0bb629c8f3884b7005c81b41bd8ac63a8a08ac35910f605540a981bc816317ac6cf40a38d0e156a028c4ed04b5008e00b83d9048e02542ee861d121e002a010d0570255005e02883312162014400b80b1014613dc42982ed004206e40118ff32155008600b84f710a60bb429382ed0a4a02c40108157004607944284017802e008c32f885480bf0f6c3bc405b8a3e3c5200bcb730046213c051805f00b6008400b81150fd622840838e59106102ce28c8f1c80bb13ec231405181660cbc011805d10b202cc3f580230042005c3218c9d00a2200c5b98115055a40ac08386f50df23f64315805f00b63ef417b405d80be01742e6888290870ab4793483197e230bc2768c34816702cc4188842816702cc418c5cf00462152028c4f700a102ce05980b11fca0e846a980231fca017c02e880310b621541b69049106233cc42c483180ba016c67d4783961a186c783419d848e3c2c1a9861d057e067432687831dfd20ae2628d7687730d641bf8ffb0771181e39986069033051468443c987922eb46af8d648d4f17642ef828d21a50f261e486a717450ace15982af133516362f5858c90272c747368d568ac3100429085608fe3365c784457ba02a13d20e7c57b039e162a3e4cccf190204dc5c34149922e2454296892281a701cc5f440c79ffa05244ec40c5818a2f8c0698be0818b03140638d048f730e6466d83a28f2733345f2816319611e160558f1f073d1dee1ae834e8eeb35d427346ed8dda151a395c6210de31334265802e8ddb153c33686628dc3036c1de82a88d8b15dc239c72b08cd06162e78eee82ff11cc7714179812a128477f417782ee05fc0bc8185194505de3628177030231a2362cc5f18b51a6e2af84b2830f061c3784699a2362dea1ecc35d048e099213bc3630f91096e34c8ee11da5093e03a8792843b06541a48a8083e7029405c84ba839307cc37688e68293278c29689d281cb3e9c58140458a52149c55440039866418408f81c906c60d7c07282eb1e2601145f18ed9195e059400187751995000e76c8caf031a0a540db8b831e9a02fc06d8cff1a0a) (ReplayFast.packedGroup 6 0x25ca0f8c78502ba2004767827703e23a7c00f8bd3000605743388c610de610b4306869c9007147c7a0480182ba19c46be87998cbe25ca34ec39b0d391e1627b815c8c1b1eb42dc454b886e331a173c54f0ae1057600181bb02ba3c7c3c282e722463dac05780ab0376152c2468fcd1002209c306882e85cf3dac7e742e1814e086a10bc0bb1771057627c82e10fca0af415c861f057609dc08682e70d3205740f8800309c6425431f812d0a8a08dc5e2823b05760a74151821704350b8617084f88d3b092c24643d188623e7420880bb218100fe1fd803f1d4d0b8617081eb03ee0b9c2bf809900060f4415c8621005615fc04c869d0a32118453c880321f6153234ec02b0f3202dc3e686310c76030a1e8c1f900060f4434e46998056146423086ae87a300ac09681bb07a21a623e6c0b7014a0aa23ccc1591e451cee7998e3906a11a76263897285c30b8427c42e9855243da170c2e105d21a7458a8bfa8dcf1f64118469d85c20ba46cc82bb15ee0f4400181bb0de61a662a280e51f9917862178ecb0739085e37785cd042e1db20c3c187046d151e25985b887a311845a743a388b2177a1c4c57f0bc10d7e805850e81cb03946d68bbc81e303c457f852715e50cb60788b048657093468243038d3231da171c4591d1d0b6e7b6862a853713f45d4428399d610ec672425b8dce04e45fe405b84b6016c21b84411a85096e69e8b8b087634ea047c08f168d058e5ec8557086e2f5c000825b02c63002137c69d08cd096e6068437181d08ae015840e830f0a0c11d40038656000a0bdd0a7168d023e64d84411921016e5c68433171d000e001805b06be19cc171864c80070e2402d835f00061394174400386be0e245e6865f00b643d459c873b04b639f44cd9029207619cc1d281f1044208ac0bd808f065a0f445e88b3f031e2ce427b84e509c218ec25985c11b3a418486983030d5e0e8c14d854700f2000c3cc826f08762e145bb8b3b05b6061a137cd031a4e31ec13781868713016c1af838919460ba21cecd971a110e2602d835f21ea197c814867303e207dc0f5822b02f60e7404c832d07a20b9c2bf84f70c7612cc6ce8621085e0ae41c442e386be0b8c3e6479999ea2daa22ec13518f50e7678f879887130e742dc80788643365c1e442e38c32138c17142e7931e327202dc05b06560d7c1908dbb05ce1172190c32b03f207dc0f581f1051a0e244b4428d8812103c1f2811b005615fc2ef828d06410e268148c7d03d6016c195835f0ce605ec41c83d10c760e2465e842d05723b0a1c4c32b0b710c86126811120c1016e195835f054e0a8414f805b1b760b9c7c88d990c321874833902909f20e241908d048f7345cc59980c117c50e2663a87750be20e2429e87b880b740a40fb835f065608ac3e6861905c60444015842d03f213e402d8409054231f41e4896898fb0d7c67b4a9395362a542968a9298eb419c63a8e790bb51176339902918f9085e37782171db6117405e48398ce63f6c81488389a133d442f04cf78f5a13e267accf5087633da682c00d0bb533fe146824c99e7176c2ee80770c550cb61af832d0ce60f5a1ddc04b0775336e025840e99b303040648bda997b322c63a842e954700ac00f81108b83029c05b81b8808b2a8c2e08045156d329601a8033000120e611c828f07a10f2641c83c898fb104c1e84c69843e3f7a5becc6918fa111421f8b7c98fb2e1c2208d1e977f2efc65245b98b7231f47df8b82996f10042594ca5970e34c421d8d289947138c62e43218ce60cb41af83211aae0f4406d8e5887eb18741fa4c9d95ee0b8a645cf311ea23a8a641ce6d163a0f2a63ecfe108662df263ac0bb1c0131ce7ee8d2e98d70b8417180491b19114e025845300560442180cd9d1bc105ee7ed8633056e36ec339832d06be05ec1c18221060131a66988b830886346a5e9cbd305d13186318832f1fa5317e6358b6698b718dc1764bef80f226ea35ac6b10d6a1c1a5f5c2910cc52fa670889f097c333c42fc903492bf069c4af4bdf825a3f3a5d6c617079504f609e84f289ab040c08388c685070a0c10d413d827a1352467c1a5119d09861308d7304612e7e20d8d2891df23bc0d28dcf15150e1e14183868eeb0dfc3ba48eb8c322e7a42ac35d10a91b8614286e08d4719cc35146918cda2eb22bcc57911d5131e263869097bb138c08941d183a2176a04dc327013512d616184b488df146c237425380e2094a2d4c5c90b51273606791548f6b09f43da491f9ff627322e5c5cb172923be47781af123d233e0d788ce97a7012c74f4bd18de604b415e8f10973f187c5cf8f6889bf18843c384df21252f3e30f84c9098e1c841724785815a1e125e6c1f700960ba25e5c61f0d220aec57b8193131d23860918ca487230e4c1c888e08e731ce41e5425b86560d7c30f84c9098e096a5e4c1231e310f4e0978e6d031a0f4a5e3c1a70ab501466668ccb17b63314663805118cd2f161cd81bb033d2f0e6d680e49783066c0cc866495d72dec6618139185529e60a9851281e303c42948aea94a329e41b48a5085cf0aec173426584ca09825cfc539043a0f2a5cac57520f52c561ff82bb15ed20e658a8839172a10fc5cf4bbfa0a62e0c21e8d24977b2bf42938af097771bc40a88ee69767066c33245858b0a2eca5dcc0a90551107620e8e8f0be2))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc14685b88493075c1ce866b04920d8c75389eb09f109261ce866b03ae092416bc5991d4e13e2124c1d70f0a0e7432f862f0006092430f861d05ae1a9c03b845b179625841d089528493192c0eb865f049200648408f6d09ee103a124c64b073a18bc0eb824909f20b7c085810d09ba0b6c31042df865e0e7400181bb08610926325839d0c5e19ac0eb832f0cbe13dc441846f05be0a2c1778d9304920a3c310847b1b1608c42e889d288df0e74335862f00060cbc4f6843190263f3a206c9631b210eee0938da320fd0b86098917117650b6620d8c7a84933ad4021823105c2021a0f0c3c900f1075e0eb82b9065e18346cc400d801a0adc124831b05be31aa0ebc32f03c200340c48973065e0784006818903ad0af631982b718d60c6c11086450ce213e215dc211042a0caa13bc4ab1205096e2558988849b186c2bf840d09cd07e631b83191c4219920f0c1f908de09dc0fc846f049a0b5c0f08523162507860fc82b7065e093416c82bd08de044402182bb04b60a8c14e82d704ce2a8c334861d0c320eec001866d124e02e421881e100f10aee126846f15461c12126c46f03f2093413bc8eb09f10936197827703f20aec30c824d12e6200420ec41d07ca3a3a237c1f90cd611bc16b8fd088df0cbc32f827712e507e619787e508de25cc0fc8801213a0b92237c62b1486042c086862f08dd18ae3158a4315460cbc3f287058cd225ca315ca43065e1f94085810d0c561f4c382462b94860434085832f0fca18bc26e84f70c4218ac05591172059290e19782e50c1b07e43064a41963a09b24fecfb91f850a3e10d828f17d527b62b189ec93f72f6421e855693db09b40c78664924f0e644fe826c8cd3424c400424d849a36bc05b80bb0be61bb43344679963a199226fc15b032a065c3324323a206010c0e0426f8cf2301c5ab813518c9078625b85b883af0adc0fc83231e2620042bb84df0c6e3e3c001909d03c20ffc57b81d704dd203e2f986668f0f1e1c4074249856e0c6c712892683c33c4c085810d0c563ae432582b71b32000c262869915ee08440f0824912ee401c18a819b1db207924cdc21512ed071631581c5005d25de68b90710a1d24ee086810b0e09249e15b83170006366470e8230917b18dc1ca8215062d213653c823a8e7706bc39d47058c6e1786315862121de084404c446f9ede17821eac2b708de116c17281eb0e0a186c30a90b71e0e3b641ea90728f33129c23347838de229621ead0c710990e861d088bf12920f544c1403f86b63c7c086803f15ed05b60d2816c8e77069445e46b78e7644a4522469da19e2cb22f0c62b168516060d780a288a714942f18782874325dc08188be869f0d3c1d08355869e06541aa43d1826e32221cec32f00190ba62088e690bb10b9e6b982d58b6e0e7214ac4e508a5096e1b1826883e3365c76d417b84b605ec59641df9f36061a0aecb450671016e0ef865f06c60d6c00184f70812016c17281f705d1016e1b1835b0c96192430f86190c3a0aec14a400d82ba00341b1865f12d10036001815d06b60e6c006836303d62bcc1e881f903ee0b5417382e903e20b7c49d805b063a249c49d83d107363ccc09785e1016e02e42fb879885d33a54549840885cf13dc0f8420f93363642006c15d06b6000c1b18af30cbe07c410782e50c3e13dc324864b001a186430e82bb08120a56353832b08ca115c22d8294841f07c4006815d03bf197c1b1835b09ee27b4204400d95e6000c0ae835b07360d8c00682e50c3a0aec15e893b0656029c05b812b036e1ada006c1f115e6000c0ae835b06c6192c16b893b07360ba4006820f0bba1f6481f81de841f290c24d858108cd00361cd893b05d2003424a820f0b021a742b681290919083e2ed820f0fb212dc06f8230841f176c3ec82e6801b174452185d5001a083c0f049ed8f0a336a493c56d091917862b6816285cf298c2f04295816e0a5417346e78dce0dc41b68a408dcf27b41b589fa8bc329e411841f18bc2057437382d503ee07e40f582df06c60d6c0018adf03e2249c74a8a93881e18540e2492792d224ec1e8839b00b607cc18e8a93166e0cb406e815b02c61e6668a89250bca249a0f8c15d06b60d8c37381eb0bc2192c7b681f703f20b7c00184c703e21c8449d8a590a8a0e6c3cc8d1094b3116c7838bbb131b16c45ce4799978626322f0c15d0dce07e452c43d187a215fc2f046e78f320b9415d861d02ba0d8c1ad800315e6290c19585db20d21b9a3ccc4f915e605743cc800306c60434085864b1eda18ac58a823109ca41a453c4b159ae6192c16d8cf305223412579c15d15bf19246304a938c9637c423e4a799d6a0aa406f847c8f3305741b1879885d3016c217842d017602a401682e894c741a41184a5986c625ca0ebc0bb0152341415481d70461152e5ac854b1989290e1968eb105d20a44118498f817636fa41ccadd0bca2b7a1fac61f07e920be2e68c40900307e45fd47858afe07160e283a28e77298c5478369146d0cb605380a90bed081652c820506e2413452140f181e20cb2382c5df19fe176234ec0b7014a0ba20f8c61b221e0262092c8ef17862bc457e8125160505760f882b9000641846cc81f702ba13dc08880eb1e460d440c787e50e0a41b43388c61154610b40fc8cdb0e761eb45cc8d8b1f9a16e4549460d8fca) (q (ReplayFast.packedGroup 6 0x19cc1928d9d07ae192c43e84f92052026c31983a50daa07ac2598851018a045c25985450e4216e402286e8812f00dc7ed8225044208041c183810ce60c9404b8bf511aa21f204bc383070202f405f8097205217dc1b384f91fb6171419286330582026c1d28daf0dd2027412682ee813b176c2b980f1089e261a01bc09b064a1a8c8148633013a1b1437182bd006e02dc0ee8d04813b085481483251fb608941e78d9d0bee3784389822101361a8c3ec84f9074a1bac2ed861d20e602747048b0b017e0cd437480c7020220c2374cd071a021ba467743359856308c5ff8335182d213e2e48644908b3ffc05e427784ee23ea41cc51b1b35113e311844e906322ec45c852d1181206631986710c8920063388184853f0a7c4b947e58aee34123eec51b08b61aba3e9c3f71d591e666dc8f828f1b112c27f47858aee2c323c1c52b0ee51de62db903b0b111dce2aa888f1891196e31985c9082e3fd42ba82191f66196c1f181ec8ecb069448a435b898a14642bb8b4306b6214c4a647358c36066c839899b21491a963ac85291559197e1fe8405129905ce6db81728c1701e453945f3810603822e1c361056d153e6f884b28a47178c3b242bd857a1b8a22cc14b0b850cae305887c853f18cc1608fdb20520e7419586750a3e0a7c326432b8cea147c3269029073a026c36a864b08b218cc16084f7001a1e1435285230a9e0cac2f4801b017a07fc2f941eb8152115c0f590c086f3341415d8f4d0461093622d851b1e0e144430b861b0c3e4194418831882af196c017409b857e0de41ac809a822f1464146865f022e055c00d824c8e432ce4211870582563f3a1afc51906be0a32263c14b098d1bae0cd831520e60aea371d04b200d0d7e30d90a520ca0d7a352c0a908ae12bc3b5432b8256153c2f486e301790a7e1ac829f0766089401b832a8a471a9429146e387023d6a36ac61b05761b16319861b0c3e43ba0cdd0650336197a353c4f9098a003425e90b705fe41941e344bd8ef212f459b80d91b111a962af8f06812713143348f07216e18745a290651b120c640498dd08b7f18cc2e682890c8e08642be85bb21de187c2df84a51dca003427c90790296139a2dec2bf1df111ee6cb85bd08f5165631b85948d330cb4758465f8a32197a073c64701cd1a1e15f838f1df119a67838b0d00aa42dc5a28197049d197e262835e8c73064c197446f9e0e116c237462ba0ca42da1cec385160e1a4431c839d0179183610c8f4a8be7085411845ef809207fa2f0c085002d0566348863702b116b623e847b08ae1dca22cc1b30f190fee00c8027081e42021fac099005e1a1c1fd811b08b23d441fa4595871e1b522bfc0750e690b0601482c104221a12291c45b109d11be3cc85d887471164017439186ba091c12983d506a20e4219bc337161a1c3c2f183a287230b1c0f4435586ba091c0e0808501060d44038893d123e0d541c8803f08ae1772129c35d048e02d40e0835100e2021449e891f131e094a233c6f71f0d114e678845311190d3e123834e8127131404984bc86ff0dfc16f431f88b6025442a861b063d0dee1238ef902f21bac1bd43d5848e42fc2f7834e8777012473b810e87471e4467843a189f636121cec5f3047d0e5e19282190b2a411c7104395820e234a1b1c66d21210d6e2628698824b0b0c09243518afe0e8a1a5c62d11c10cbe0068e6a86470e945da431f8696211218bc0bb0d890c3e31285ac84a7035c12942ef83ca045c5b942df848e1a94371405b848e440c10683230036007c05982df0c3a016c78542df812a05e423142db86ce178c552410d821a093a16bcc9306a10a362628519051a2d0a15ec18d06290ae68238e210629066e0cd81e4856f0e1431b830e851b2a041af41dd83ba431c83383ce84d30404496425b88b62c3428d809508ce129c05c833883a30d7412381d08493192c134420da206011c0e041f788b62c34233832d03d7126c3b541258c6e04920ebc4cf03b106261cb8b4082b3157c4b18395079504961cb8127063d04360528ff88217020c235803f0bb9016e4878158807f17cc2f880bc801b00341978c610c621924335839d056e08647a58dd301d21a12006c03f00b600341978d9906b60af201fc32f001a36640f582b9041a418401f81d680b700341ce866b06b60b5c0eb400d80b6003427c405b83ae148400682490c660adc1978f6d00b6042c08685e080b709240eb8521001a3db40c48785085a000c12d8633056e0cbc32f8dd31e262f3c32481eb03ee1c8432287830776088418b905511360e7c05d82930976177422589690a8a06ec47781251871003612d81d7049206243c280030c660adc197865f0a3e19c4326842d00b613dc1ea828d001a08544b48961117e0b6c74580b90bee1f7416f883885b70c64822839f017217dc16d82df92a6426c4c142db90721222146c25b0492062419781d70cbe19c428f864d00b6420431986450f0a10b400182b71e2607dc110872106360c5c76c812720aa06dc043896902c622fa12dc28d09f20a341978249056e075c2908f6d127609240eb828d0a423db4197865f00f23f9415b81890c663c4c5e7822106363b6485b825b130625ec45f895310322622146c1d7065e092415b88bd09ee2c5c34889630cbe01e4645863303120a34789828b0b710a36197865f03d6) (ReplayFast.packedGroup 6 0x133c0e9408d831e06446ab408790c20a94751406599ae10f45ae405f8ce227aa028c01b0455012e1f88462808b0a14430403f98222d8c09a8c6e807b11642164035985e2c7c21b8c2c8063006c1618e94801300c4004866b051100260188079001200d431b80451916012402582310b7200ee24389d2806b00c400481170376322c36284f90c6e01e401d84e7006a150c01e8b390e0900f62638193129a18ac18d403b8a4213842a340358cd6002436284f90c6e0b042ca811709ce00d4023803b2202214474082308077011c263802f1d4e04941b28259021500d627c80090d8a139c08b81bb006a2ce423f8fcf0612108201ac5950c6e19ac26f81670d8a139c1608117098e064c4a6802f117a0494753836500a208c406682551b06177401f80bf007a017c01a8b1116ea00ec6fb4035806a04e45ed4035806a37dc09c8cbe80bf2dac09c8cba807b0bac60e8c23184e000401e8b1e80a309441518a65007e3ffc2ee40458296043c4a68aa8806316fc08b80090d8a019431984f90376014401882ff0296021c02281e91b4e2aa2022c4f909c6151411b82310c7e023425985b9008a017c7e68d8701723a2a046cea704ba16b2043c633058217bc11887cd0dc63a2c85d8e1c80a318cc0cd8519062a429418d821d1ee63744287403180a2045c0dd80090d8a019431982c109f215140a484c7032600bc4a6904b063641940cc8f0b20aa0e7c05d8293097600c2028c11700121b14032863309f201440cd8abb214a08c47b987cd051901962db842f1ee602ec05c839f0dc501462a28117037618cc16080090d8a13e40a484c7032618e4017823120960a1434c82a901be00c604b804501e1005e7988f510cc1002610c8117001200c403c8c8b01c608640188fe50442089427c8c8b00f218cc08b84c7002e0a5426e85b903e612f48168693060e3a8c310803f0ba61d6a00bc4f91fca08843438211002e1a9c335863309be014200bc521002d014620184db005e253404c80fa80630864018809309f212cc08b8051052a01940cd81bb0f9223bc043406583760392028c1bb029e12cc063808d029100c608b8093044208942e284b3043218cc10a82110376056c089814b085a3e7c032819b00a22d14105826301de02d40878031168a082c0a58f9f022614640cd84c5096616e40dd86af039a25dc2ea8177091a122413f88ef198e2d645ed85a5090601a43dc40ef8a3203ac076819d0e6901460898519098a06ec33d80ef0a1e3f343df804304c601442ea8f5d1efa1224328848c80cb12cc2dc8545008a016c5c28ccd1a3a34bc6938fcd1a0e2c6c02980c900720194241830d19621a34688806b1399056e27c81bb02b610b41858fce82b706ec0a4814f83363f3a0a4c1bb0966151404b814e812713e408b81bb012603962a2815a818f06ec06340938c66024a063c54501ca01145c281391869005e2f08016812f15140dd8d5520063df404b80c71f76052204bcc731709021e662837519950026043800912e5021e7f2808709f10026004809682b723bc072c0e51999025e04b84f88013002427c40978a4208541088117012e17bc14a884c812f18cc3228649098e045c0dd85210422056c3e88ebb08fa07cc04b8fce82b718cc10c842d042a08ec15480df168a2efc049814f808a2e1461a812782723332043c219022e002403c8c8b010e038e25985b916720bfc1e3830d0841038624d8ea2819b11e4070884481330c34093902c810f148433580870c3e13240fc838f116d021e3358ea706ca0e3c7b9886120e6174c0434009801225cc10880990432089410a814f080613142a286330c3e081c30d863f1a0a3a9c1a080cd004202e40f985f701c5053e10c861b044a08541bc400982b600244b94087857e41941ab4009843218cc15f82070442089410a8211022e021c00440e38b7201146838d2f0bfe34da043c295076e06ec477854a801318cc0498545037614847b982bf040e064c2b783f50c7e038c75380870ba60d042eb834515d6002418e88ef1aaa011466640098376059c4778cc1198e32846668cc919a22c2413884910011021e0a7808708d60cb42ee414f829e11e42ee819f893617da0a7c4571b06038405e8b3d024e053c0cf415b92e6045c1b2863f1d4d045e20f8036802f013c00b405f99f233bc69b8d2700be3472078cb85199a33e469b8d2701921ed2062c647104902765c38c81026a30da01bc325006e18dc1ce823f070a2054583807905720e5c217809d044a121c5df409d864a00dc31b83b90d020e1440a82b90fb208541cb8b07085e0adc32582c100f20e741d283cf1b1e064445085b9177e161c04e80cd0632121425a804b066a22bc0c9826911690276832812b074e2ce204bc6050255023681d8b7c80f730cc6168433185d00de1928037053e19cc195403d806601ea01bc097006e0c941c184f90c66026c1af8545070240a4339803d054221f46cd8d9d1bc22354270842f0bee03142dc804519f22e1469387b51a6d00f604d8383064a13e4319835f02b615141c082c1205236bc16a809d01e20a9c1d983bd21ea1c84259808d0b72011467c8b851a022f94677879304ea030401e40f1864a08c204ec633058207fc00d8d050c3a1a1204bc633205200dc18382071fb60894110809b07060e0419282c10ce6025c6ce887d1b5e))) (q (q (ReplayFast.packedGroup 6 0x4047d641b3829e055e01b80ef057e20042e786331dfa3ab42c284f881df173c7cd83290c6615dc7c786dd1dfa3ab4185865b057603bc1f28156829f00dc2e784eb127d00de0d98a0b029e29bc0018857006d06ce0d9814f14de25a454b836121e906ce0a78a6f000626dc13d81b3149623f41e0895512d22a5c0a28839155909ee3ac8371149606ce0a78a6f06b209ec4b48a97036620e43528ab284f7053c5378003136e1d6431388fd062e2a7c85a86f512d235e413d8dc90ca60b6c5254317829e29bc18b8a4b06b243d454b4317829e29bc00189b711fa1d6413d84670f11053e0a78ab3062e282c47e87590b3e14ac0c8414f829e25a41ae81b390062a5a0a7c3171496282c3ac8a9711fa053c55c857d066e2ab40a281b303210c5e0068316829f1d648208791001a053c4db4317936e1d644b48a9706360c5c525431b8eb20afc18f85bd1e162ab41b38143205e064218bc36b095223f2177c67105110b9619385c2853f0d741a7422192661b744f042118c8618c40f7c49d05790786194865a83670dc4817405583de0152047c08f026a063e6298441188904563218c328163297c52488270b9e02c4194865b0ef2298408a8b9f14ad02c652f80b100262542058ca5f0b9e02c208aca610b8e292206ac5e302b502c64f98a4914ae298420d85c702460844694903b21b62df2027c1d103ba3fd2008c66d0a7202c40084007988e001c5fc40118a72355c00885170c5e421408a866d0366078402780c706860ca4136404f8a2e19b432680110a2e14e408a908501aa13dc7c2818f0fd6355c0d98b6f12c602f40f0829f1fca102406c862f004219b41a1826d058223ac18d872b0442013a14fc62f1aae19b47a08343100209b20f0c539002242140c785170a2203547c28b6f1aae06cc05e80d91ed2258c3f5862f0042322c27b81e10527190c7e741e1862e449c03c816302f606d62e389248367065444390c2831f14e428b849509361fe206ac0d5098a0a0a06ac7eb11d618bc3104011802213dc1414011802218dc149856d0ece316c29c866d1cce1a4408a8f850a2e13dc64587eb0be2220c46b88d511d60ce431085d5099a3d0406a91271a56078206ac6430d0a0884172826306c9031e28b8f408023004429c8d56802306cc0088115031e0354063888307b225ca008c11501b61e04008418f831e04540db401181b614e433685170796199c30b82870a1a128400841b3822a14e4336851703661444286818b0c2e19941368343173106ce441857709ee1b7a069c373118900467c2853901a600445d68f68822b3e1429c866d064a04540d9899f036a203c05e41158d5214e428b81150656029400185e9102a0a7c17781131aae0ec47e742ef8a720bba195c883064a12dc84243258a72045428b80b9064a421424a8338864b19b405c8539022a145c19c84a1077e199a191cce519ba10dc5b3431da03236ca08dc82f023610a218bc4c51e2d0bf617e812c861b1e545af421d88360872185d0630b15090e0a28242861339b433c43058de640742b742ed8b82030a171c6ef217d0b7e006899685ab10fc59142cd98963d4462c4291820604044ca41db9ae60a4410d802903b62f520fec1f500a907be2bb809503de07f48828461005d010e0218d7e857b15d42c48ee50b5107fe016801f03fd0ae6318841717e6213c2d4804d1cfd0ade5c983d119a90a964ba86dd15b50a7e7998b1d203a143a149c53905da0a4c1e5429596621512088c4fb1b050126089811100923662146c00d022e04ba142c0e904490a0e006811284ff048c46c427584ea3bf20e7c5c9039d09d622d80ee84d315e40f68590839f18cc20b8575080a197c310872b039e196212ac4d511ee04044d9424f91ce093c376424d89563f9a121d0970dea36f47018eed0ab23bd211fd06904c908ee26287dc846714a40a2830482e704047c381a702e508ae3818f7e844f119425984f708110306295877d0d5901f601980c104861a5c03e422589ca3f5a10ec2eb0246190c108c211207610b486d802b025a023a108c20d1cbe1bcc6728c4b02722e8a106c643192d08060068201136e171c4f2420b89b6103a100c21f044e3bf200ec01d21ad05260a48201087a10e45b1420199c211145af410f89f61512038c00d00e2045a03ac6750c960ed42b840718402003404d8019004a3e3c08780711ee2026c1008381070a01d2038c07100e60e14192867d02ce1ef203ac0af00ee01d474e90c084030c94006811700ea009403b80ab025641cc2ef41f9801a045a0fbc5770b1e0d7418f82471dfe0254171891f127a43fc785837b121e0f546bb89d883a318c442740558aee091c5fd81d100aa08320f8c371152107ae0f18efc83bb15d42e4863118d1074e1ae82de839b041c64781ca8333066403c419d8a6a0a840fa823283230644553419b8d0e038a0ccc66b0309064636e896682ef07c4417415b8fe231e20a7c71f0dfa1c3c35a414985062d9a092c9210646069c54640bf8c5e19ac58e80bf1aad042e5c08b8509fa2d2a032c065086a110c5af40fb86ba19bc1bf40f18a36096c0fb40ef9d1e0c5c7a640e59b2e436c81d847481c70d7418f85770ee2091c2c78351123e24f41498f0b121e0d3c6bb837c819b0b3421440c7814e02941cc40bf8332290204cc5a31ea1025e1a48f3c8127) (ReplayFast.packedGroup 6 0x72a036c16900da096c11d84f7114908ee0068011044208ec18ec011001a0404110425b80da01ac034825b001a00441108e170549096e0b4806b00d221fc12d870d0da23c04172425b82d21e6c172406d82d205dc035806d1de21b2c701879b06760d9c12d82e5801a1fea12dcef10da61da40e7c74d1aad05de27d811700d60c943d2800d06561fa20b4c11702d205dc3d281cf063e205c03f883a839f05dc08b883482ef01ac036816902ee3bc43658e031e3635e4327806705ca0c7c22988290ffa15dc0e7825a85cb207402a886a82ef05dc18f80550f7505de0b487a305661c2438c836b1b8d05a608b806b00d205a43d288410ce2145c4239095102e1fa43cd870d0da23c0427b883682d305a41ae831f018e219a0b4c06b00d205dc3d180b10ce2145c84a88210fce069408081690d9e1d047c984f7103d05de172806b00da3c6c387879120821f042be87230f5e18945b485e302ed0b96035806d1e361c3c3c890410f82056c3388517212a1fd43128b690a461fba159c11700d601b43d18f1b0f49017e08b8817106a21043cd805f0fd105be0d2816e855f0db4035806f1dee36948414275820e0a92126c06b00da380c126883d113a3c6c411424d9c0636f4035806f00da3bdc282833d105905461948008822f054408b422b80d601a43cb88a30fb507c628f8d9a82a3000c27b806b00d205443f987ab020208ec40f809b0e9620220a8c00302a21e740018151020e08ec0f887450dfa40ac3d1809b0f4107c60838dd70f5d05460a886cf1b6a1d040f8810916a907c67c987f482a301ac034810302e1045e0a88117001a07c4126806f00d609d428185251ae23bdc0348891102a08ac3d7427580d61d4c3ab87330da61c3c13d879b20521f043d7806f0986149c18e8dd5100a026c40d424d80de1fd412687ec83e307c4440423b9e1a1e6a0f8c7f700d607c4411879b0e1a1b4413d87b083e31fdc04d880d08561ec20a8c11711262214261806b00de003428282210eae1c3c3cd80b101360544408862f1fd614942804151914a026c4088151110905ae0838dca82a301ac2968500822f0b9408b800d013601ac03481511d36146c0f887a7034e040c0b586cf1b6a1d04269861105a21fba115c173101507c60358069044220443a587b682a3045c1ac867302a2428c1524151822e003404d83590ce6428c03487f3101205cc3d54117801a045c3e588391039045e0358069022e0544110879d0fda040c13f8f2502e1054603580690f361c343688f010665045e08b81510442229440882b30f360dc4385822b1109054608b8327055e09d40a8887110c607c440341518a32366c262845b04763c1c85b8151131909d642f883904ea1f8a08bc067022d0c9e3fd87f500fe1e72172c327001a0b943e288390fdd0cd6034817285cb0b94199c79710721e9a172c06b05ca14646cd8e9b0f960cae702827a85cb01ac034832b02e20b94367432b82121f5441c885e85cb1d046da80671b8a0b4430884d310120b943ea4327801a019c035806904421edc3f082e50e962042192c83d10920044420431780321cb20aec15d044100fe4fe803e861f01dc1d142dd93722a844218a0c8523407415d8620850f029c711427f89562f1a02bc0572189098614888db020e230a12cc459085108ce46b877682c30f2411785b8821b18dc1ae8fc7071e3ed47338197021a198a0aec7070161056e0068220808b0a1c022411b91da069c13f40f1811a37d2024c0eb00923b5a06ac73b12be22c2068c09701a2355a03fc07f01e20354002857d02b600dc25580c10bc6046a078c23302c2056c3a88e1f15f501fe06a815b0666193c2a8851b08b60574078861b0c3a185478390b706362d146c48ed9032e17ec253876b0ffe09e42ee8d9b04ae01fc12c889b21461904839826082bb116c28d857d000a18c4334861f098a09e425d81f302b908ce3b08ddc82c3056c18b803682b703540b0836b06e214ac3278551046612ac18b80c10aaa178c3b086f70e121d4470f82dd000615dc3c285db1e12056c2a2823d1462277477a83270e0e0594697846917c90b762f1878502b62a1a119c0d502c20dac1b8852b0c4a08cc3c490170ca6178c16e815b14e10b762f180030aee1e142ed8f09047a365c16e81451c3e1d5c3878ef518f226e216eca090a162aba119c0d502c20dac37b87511c3e08cc84b87071c2203f40f182dd14d22a7441c896484671d4470f80d502c20dac29586251bba1d7c6bc86530bc608cc0018785136908ce3c28a6a82c314ac312864f1c261e243c786f70e1208cc3ae8dcd061e22b42558161064a00344d443258666000c4da883904e9058685981610e0d03561928c1301a90c961958c1314e90356192832b14ce12ac06a80c0865740a4192c335064a2a6480b878f0eba3772192c335064a0ccc29584ab062e0c3c437855506e20dac3b08a1714ee1bdc3198003159a270c1ad909715850c9619a832b06490cd6483831711e90cae29581451c3e3d143a885e50ec2377c54c4325958e0c5c54a423f8aee176c3f2832d047d09d62bb82750b9203c20cdc329001a002207dc1f701f6066a191c6a900f10c6e22d82951e0d0c5e255878285fb15dc83d406580ca0c8a16dc005149d01567c7805484170f9c10542bb81e60bf204bc195012d00162f6800484f7)) (q (ReplayFast.packedGroup 6 0x6ac4b6803715362fcc07d81e304960b3a0a7c14f063a08744b48bf303c6094c0d885f91d050c7601b81b30dba25aa179c0790b1a064400681b31372283455a842b11fd0a2e7c988c6836708740d9405fa2260d7402f421d8dba00da0d9c969051608744b685e512da00342e7892b036607ac0d8428b92ae000c495821d12ae25b401b81b32022173c30a858b0322078c1f988430dea25946bc84f720f6405c4b8421d80f219ac0c2821d0646255c49f82530322048c3a788b284a70034495421d8dba01e20a2cab509ee2a8209ac9b10441033e80280ce81a31a745db8252806300c417980d0806318bc018813504763afc81485c5043904d60188a1f001a272c56981230e9e2432018c66b051200c2068ca1f00f22434152800d04fe272a018cadd0cd618bc03c85c7043a005c18e8ac100f22b4c20d832918f621e40088ad702b200c409a82bf01a229546568145121904d603c862f16fe16e409a828b185d00c603c862f006216e218ecadd00f2171c10e8ad3083619ac3178017065200343488e8b0f5230ba10eca1f00f22b74335862f15a6005c641841b0246087463d42f390f2066a13fcf871f6e09fa172c51f07f5015607d80548567185430c80b5048e243c0bc8a6483af075c147417382e60f22157c53d0ae109ee33284a70cc5096e64a8ba084a7311c59284451895093e1128bde849b02ac057854c847f2bbc36e897c83ef0ca427b8008819f33c4446849306da0ab438f86fd0d120ea41d583f305e6033c0be81f6847729ec36e8958829300fc0bd8149088a10e43ca8b24845b004c496405b93760dc44d1405780b6015a115c05b089907de02d8676813f016c04f41cf80b61aaa00ac05b0029073602d869e83530cb40cf849b035211ca0cbc53d049d06560d381a5150505de0ca81971aad05ce32185b882e31d1c37c862d024615ec1a5400b8016274a0b7c1a5122505ae084806f0c5e19ac0b5889915c60cc4814839d15f6322c51783091f2d05ae354806e82d3210c7ba89f0827b0fcc5f44109821201ba08bc7d303d62de2086cac51426210c55f4109821219ac00689b500f22a740c28a0910860642084c19100f200344da866b11f2061427b8a0908562aaa037cab1001a277c573806f15b212fc0838109151240a457f810d0dee3cec38382ad14ba026c519410d8c52106c3a484f3024601c45194109801a277c56c8107097e2bf4084880114660ab4316812320563cec37d86b90e921d0c09e410995b22be40d784ab00da2db2037c00d13be227c27b806f021206140cd4109865213dc573889f0c7e066c83b81e115fe10b42e38b9e80df13dc57c8ae7146610ac48e406d820e323a01cc0391db901ae30884f080d30d54129405580aa08b202fc24701f608fa02dc11700be016c3e7405f80b6017c00687c480bf017c02d811700d20b2c03687e1035606ec08081730f8e0ca4035806917b632840218c0880db016c27b822b0fa9019e3458e1880bf1e5c02dc06f00da017c006866b02d2042403387b10f6e1e743d78d710ea61d5c6da870f0f361e8c1ae810d1d4e1e841f981e300b5019e02f810902d219ac006806d022e05ac0338893107a3bc43658e030f36208c1ae8ea710c9019e08b816900d601a403388411076149c26181a71eed019e02f816900d601bc034816f00ce22120b7c06b00de3bc40d586cb0da236f438e8c6d0a0505ae035806f00d21fdc3f482210fea06ac26185b282d313dc084c06b00de05a436786cb1b6a36f470181091dda141426188728213017c006806d0f621fdc43b879b0212208c6e2835d101a0ca42cb4169801a01b4035806902d605a43d887f71e0221da0b5c11700d601a43d287e91e0220da0b4c06b00d205bc006879d02d61eaa02fc05f0f86045c424806d113a01ac03780691122019e261817080bf019c036806b00de017c44981690d9636f4283888482d3019c02f8169022e2104035806902dd017e36e806d112e05a4033805e82e306942d9405f822e01ac0378171106a200c1ae805f10761c343aa850682e301ac03481710eae1b4c0b7417180d601bc283888882d3019c3db806d0f6205c43aa816882e301ac03785070f5d05a638682b306ba200c3d3406780da045c035806f00ce1e943e187b11dee0abc3ab87a10e3e1c3c15982bf1df20d9c6e34067822e01b4035806f00d2019c44e8849035616cc261889080cf01b4006806b00de045c0b48ef10d9636f477b824d00da019c43281f7112d05a6036811700d601bc3f4883d1dee1d5c369827a80db05a403682e500da045c00680110f3a1fa40e7822080db01b408b806b00d205dc0e6823b0cd605c440b835d214620dc78081090d8d05c60bb81710476073e77881ab0da61b443b4871d07560d9c0e74171847607340bb806b00d2096c37d86d1063a05c212dc31d1b8908ee0e6817702d20cd411d88a4839b01b40b481cd105a0c7c438423b80da05a4416835d018d073603680110cd60734058881106ba08ec42341cd8cd618bc0bb806d022e073428c8847102e3bc436681ca839b19ac317806d022e096c40b81cd103d096e335835d108e146c11d880682ef01b40b487c30f4619ac1ae90a302ed08ee7e385091ccd05de08b87a502d21f0c00887b70cd618bc0e687aa80db05a40bb806d0f8600343ce879b0e1200443db866b0c5e) (ReplayFast.packedGroup 6 0x439c08680e30c86038401a410d836a00da084c4f7081203660b980368107094473040218c5e020c131802101b221a42bf80830c5e098c01080d909ee0f2c00886710312439c0eb8e7281b3004429f8196804313dc054808304c619c408680a70042102425885f3030606f2053c62f1916021c17c85cd05120d1c11a8d7b10c10086041824909ee00dc131862f02e6157c2b683cb001a3a8c05280a70c5e174c0e08d9b00420e64194800e810700dc041855d1d46159c28f851d021a10240b98c8b0b4616d2041c08309ee043420480370ce2036408481730622322a086c0110c5e19c42e788010026075c11a4109806e10240b98847010d0236046912105aa2ca2046c18f1659021e317800d19160a2406640838afe19c442380831b42021c04681b6810f13dc008862f0ce2021c32185cd0462075c348821502b20abc05e408789ee00443178671046a3bbc0eb85eb010d038e00684f7022605ea070c4f70f5103662af80d901c212da063ca7f0dba256a04fc9550161023e6438cd3026e2e4203cce8b025613242734071892e0962037c51b002901867bd832e80ab005432480c70c8e3e3c2bb830b1f361bc47f28ead006e018423782e900a901867c7857706163e6c3788fe50c62127401b8ead06363b9402ac4b3177d014e0838116803716e401b40178b8e00da00ac0370036005402984f7002e069448580550036210c46f88011231005e00d801500a613dc02a80170476210c4ff88011509014e00b816f14f9005602a801b09ee01e40068113002e01bc321801515a201b435c813b028204641948a25055a3d941fb8443182a395c0474015802e003400d84f70226015403c806f0aa2038c029806100c60ca403886b90e321d2409d8123023a04844ff8a1d11be3dd47d48f270c1212fc39e87450c1e0ac4369816d029a1b0c3648737002a1c5420a83f907c213bc2458533013e0dbc1d540e3802e003400d84f70226015403c806f0c8619c40a086b91dde01c603c86f71b8a1cfc7d48a1c80df302451d8e57163e3d4c772900280ab003400d80551002276a02ac00d13a2005c4d588cd034a006c4cc812309ee27240a386bf1f25006e00b801b150a1b744ae401b80aa0034038801b134a038c0378109095619ac4ed810d06d206144cc410d801a23340d580a281c701c400688cd0036269402a89db03560dac3b789dd002624c2038c055003601c447280e300360154038810d0c9e03bc48c410d80de006c02a807111ca19ac48c818501c7237c37f891280e306ac038806f021212ac2ad87610dee19ac07185cf030a07ac09e40e3a132296a038c723129e1b7452d405595ea1b744c0401b802e003402a801b00e22a0c11080e30cd606547c386f70e3226041d5836703a5038e038801b001a088402a801715060eb4037407180e200344ed81fd126101c602a801b00e209fc08440718036015400b80710b9e038c0fe895c81c70ab40d5836d03d60b3a038c01b00aa005c1d68a848037006c4a281fd145d015648c86dd1175006e00d88bb0f660afc02a89188037005c15f801b107e257402a8a848037006c57a801b1302225415f80548037043403782bf003601c40d587df01c60d9c3b781e11309038e31982bf01c60ca432482d70631006e4c18c0306ba06ac03782bf002e16f4785824706ce0e2c1c68e470ede35dc00d802b13b22bea086c66b0d0e038e0c2898280e3300c02a401780e2005a03cc101020e242a00bc079002e25e40f88ac480f3005c27b816b01c604344858a1d055a3e1c37a86f900f22afc529851f04e5043600b84f701c619cc086851f1e4205a2071c00d137e07c44984017828a038c037881300de18bc00b9011145d005e037862f006e19cc09190290662404457d801705b1051601b800d13a22894570827f1225038e32785450ce600340a2852b01c6266409185a1029e2692071c1450a56193c2a2867301c6040446f85ab024623940a7c35906620f4c63f40e38a56189401b814f11be048c6e286f50e8e13d420d80e2829f14ac31281a708563774456876106ce1b3437b8fad05a21c1c0a182ab13e23e8c4a241458ce600341108917145a0ab47c381230dea082437c81a100f23dfc058836706b2409a071d0291235026e21d803680ff10f401b405f888600da02dc437006f003402d805f00fe064427b85510366095438386fb0e8600dc0a28f9311fd00de814803680f318941b88dc280bf01fc01b819109ee06cc02f809b20520b7202fc0370366130201bc05f02ae00da02fc079036629c402f836706da0dac5068a4d0b7a25aa02fc1b314e223fc0d9807900b6193c2548a4d00be00da03cc05b01c6053c814819102ae01e43058a0f02461d3c48041578c6201fc33885cd03de19120a7c07f0366283455e8011155e13dc7bc8aa081c701fc33881b310020a2403c8abc80b701fc33881b31372016c4dd8bef0622172415e81d080b7064403f805b09ee26ca02dc1b3137201fc33884d100b6147c15c89b680b7016c4d480e31326231c0d28f9311a2348202dc0e31326193c74d805b13461674380873f0515038e0d989b905de01fa02fc1b300be25aa03fc07f0332055c03fc31d205200dc0a78a6d11d20bcc53980e3147e01fc0c840e3829e20cc4ab80e314cd053e006814f05e626ec55b831d1202283c156885d074a)))) (q (q (q (ReplayFast.packedGroup 6 0x313c62b84fd1809065e80e8014822b13dc8148331001a065c08a85cf0226066461b411589ee40a4198800d032e044c0cc8c37033630b40d8811521b606ce617805b163d06c60ac8b1e833713dc00681130662065c8148199186e40ec617819b022a067604d8b1e833713dc0288409066200342b682e503f2093a0ccc199185a40ec617807f163d06660aa81531866436c6174197801a13dc457800d09ee06743d441958246318a035c06b18c506465d7829b16a5063e0c78ce119d601fc5b1418f831e026c0af8b66831f2d7c0ab8ce48313055c0af830c830734bc27e8cae82ff441c26d85750c620ffc20385c5205206ec0fd8213005e188407680f31fea07747e7410d89ee32dc06ec4e109b6037424c84f703e6089c595817f0289037675b85c5021a13dc0c180dd0a4206ec3eb83c318b9037606e901b0371060e0c1810d0c62171475f84f711dd060e0bf804d0222060c0c4807f19be13f46534189969213f45b0417f821a18c427b81f3105605fc86480f72211060e5b2807f19c505fe2e2810d09ee07cc41584b3044e05dc16d85b082ef02cc0334173a07a263c25d410d821a13dc8838017096610040cd8a38821b13dc00b84b308022c0400689e5047e10ac086416f813634c20b6c67102d718c4322416989322caa08ec5f1023a03ec2564037888e00da0b1c449006d058620c803682bf10e401b4159888200da031c063006d055e222803682ab10fc01b4153886a00da0a7c4ab006d053620d8036829313ec0af40158a1e00520a3c511002905162898014827b145400a413788aa0052090c45b0029047622f80148233054c00a411788c20052084c53b002903ee2a0801481c7055400a40d18996005205ec4cd002902ce28c8014814f145c00a409f97ce0b8a04bcf8f01f5024e3218cc680cb019401b408d83b20a3a045c09f0441020e6598d4f09fa352203dc4c5002901d6059801480cf143400a404d83ca0052022c2eb0dce2942018c1c7045500b60818f051f25008e03386b08023347468c84fd1955002e01b802d006205cc01880111d0e0fbc0118589001600440228f310a7a3a1c00686711b2e07fc053885a808b0044018802d006e05cc79880451fca088c33f40458046190c018802d006e13dc005800d02260132018c01109ee00c4744802d001610240228036809f336c112857701d900c627b802d001600c43218023001a044c01b88af200500c600684f7006200b4008855d006e013c1908474809f044c74487a901a100c6008802d006e13dc00580311d1201162e7800d022601d2018c011005a00dc20b8f3102e5004601885cf00223a8c016803709ee002c00681731faa33f4457808c802300c42e78045102600b401b84f7001a19c4008851f0ad20ae42118c8b0291004601885cf1fca18bc8088045079600b427b800b002219c42b886e10e72013c03d821f17e6075a03dcb27079a0cfc326404f806e00341fe8113009e1de403ac8af01a1012e593823504160cba018c00b09ee19c401840459d46011430e862f0796012c016803709ee19c40c281730812147c2e88278808b18bc1e58671005a13dc0058011001a01141948185058210240288ebb0a3e1e1c2b883070dc208c2022c00d0c5e13dc0168ea3008a0ca401680370c5e0f2c751804b0016003427b804d915e01ea025c62f01323f547f282fb1d85011601b8cfd01da3f547eb8172805b13dc00681130c5e002c016855f07963a8c0228fe51cde15b40bd860104dd00c6006897b006224d44218f751292399c4a940458936037c3ba8694805b157c751800d001613dc3218099005a00d601b88af006900b6317855f079613dc00580111b0600b40088d830016022c317855f1d46126c5b783cb09ee00342e78409081e12c400c8599081a269c1c98364805b18bc01680270056007c1f383e90b9e102489581c4804717346454021969a13f45cb400b801607d427b800d001600842b685670ce23a0408980110abe18bc0228093006e01340118643009601d4733843080eb137c0b18904809700842af800b09ee15b42b386711d0218bc0088093009a011442382e5009501362b3800d081201447a4884705ca0564164402380460034070402389ee003408980210abe011401b8023165a311421b8c4a8047441c31780210abe0f2c3388011001613dc2b68567008a3a0401188470097056426f811680473a047f2821f001a044c0268ea3093618bc861804b220e18bc0118d9b1dde09b2026c037012e15ac0b1810c808b439c64540218ce20084645831105ee021a010c00b09ee00dc33880211d02095c28f8045081205ca022c037002210740b940218016004431784f7012600dc010817308120134028820e804307d4005c02105460084005855d1d4613dc28f85690ace18bc1e58045094a01d42e7810880eb18bc1e5800d022600dc7f28e6f02910116751800d0c96212c01b80450c5e02f40c48393019a01d413385d30db610240b04075806e05fc0b9400b8016020c12e8e60801718bc33880af017214f413d800b1e8215c403a8a3a810700dc27b80830032009c21480e3081612dc0b940e38dba0b92041c0450c5e19c405e82330d220d8c0bb84b708f61b7400684f70226204c04180370232038c4fd90f30219046600684f702260a4a08bc00d09ee044c409803702c6) (ReplayFast.packedGroup 6 0x6c7108d9720ca3a2c0c180b9009a33f42144097800606ea048c0b9015202ec24c8186808f01942e286430126317c02d8cc4807b3a240e94033801a00be11089230066015458188a713162b2c04b802e8067000c4918a8f000606ec001803d1efa011c080803315da2c1445380eb0df61af409d8123012103ae4538f87012328dc0f081508067053c080855b0b020f145b887610ec609c40c086cd0dee1aec6388f8705a6438c383814100660ddc0f38710808f000c7be803d0b2603ac048804681d7365c21785b7015e02a405c8312812301640a6816102022bb40a7855b0b020f145b88761052e0a640c086f7039e3e1c3838e5a808f024c00b8ce4807b011c04881a501d6275c08e89e9002e053409384f7026e148401e41278006291a08ec04701d6271402380eb0b96279a075c0030122069400581bb01d604740938137896604d42d241278b9a0b6a08ec00b0b8a05fc16d89c081d7069408e801701d50476075809f026e26f2075c9370dba2792048c003008e031c4d7800b044206ec0d38091135a005c04fcc8b029a03aa048c00b0442069c335814f178e1d8c3af86bb0512000c063866b0c5e2644184812302e2024403f813e807b00f4075404789ee027c11081370a5603045d887610ebe1d446bc86ad0bc604740938f09008e2792060c0030a56053c02380c10aaa26b42f187611db61d44093413793aa10042e78eac824f112c27f8120823b178c110852b0c9e3b6c3c6800481d7024c672409f89ee027c0018221034e06ec25981350b4a005c4e1409f845a270202ac4f901d6015404f800b001a273c5118003084a08ea08ac003001a189408a823a813f000c00680550c4a08ec075809f022b26541b68123034a01ac690876f0a5e14c438d87170d761c0c6bc813f05ea0bc46788063056a09f40e6409f800603ac02a823b034a0eb408081150c860034089809f144205342f280170599027e1088a1e80cf3b946cb842907da027c03341158006003408986711812397c51d856317e230d42768c2f085e17340b540eb80060ca427c800d022619c414488010476272c06bc003034a04046048a3b0ada10bc0b24055800608ec06b8ad310ea286c2e7818510020ca40f08fe5054a08fc56a81ab0bca188c101805481af000c11d800d138e0eb47c38ad50dee18bc06b40e7829e160206bc66b0016072c15240a5a076436c6168159186502662b68300811304740c5407982ee049c5c2404381d6010c0a4813708ed000e001811509f1011e0a78772808309d411040038662000a00ec10d060205ea001c01d09c213dc7e4903b000619740448bf7008211ac0528e9b008e2d14768810901a1011e00e84db0006022402080471f32035c1e784e117ee100432e80790c7601847e48673070a039a044c01d09c2366a001c01d09c2366c00e800309c2139427b8301096607cc7b6828d1f9d01e600e87d7011240ec0ee4003803a000c27b8099033a100403c419d800613dc4c48935129222fc215897a8133107c0ce8099020222fa0cec01d205240ec2728165986603160ce8c2e81330074272800309ee08840a7811f03f241940b2879e80f32504496897112de10ac45a401d818a190c27b801d01320c0425981f30a4201e47e74099818a1734321801b1b2e02642db85d8836f0eec073c08d0461007606285cd0006052c216864309ee0074180801a803b000c18b81f9000619cc062864310fa173c1dd85cd029610b4271801d09ee039c1538eb50a9e006a0c3c9e301a1039e20983ce818b000c7ed833120523afc30b8615036e07ac07380c5030d039e0f583311fb6039c7368fcf01ce0ecc65140e783d606dc75f86150c2e40a41988fdb0006039c0c3c4e70b1200741dd818683d70cc481484f71b3a10bc0f5872903e6006a0f5c4f70b8240a41988fdb018506de81483311fb613dc33982a105da21f20c5cff10965027e6cb8429004200ac0c54021813e06f401081eb00be06dc5a841eb9ab213f465a402182ae055401041bd837a055c0aa8b9a837b2eac02f8d5c813f064442c81590379004604f801083cb02240eecb7f021702240858d2882ff05fc20b410b82ae349204fc10b00b6027a0b7c26d02de390c59541d98162088448a872315d9075e0a6852d04b506c603981b083a7365c06841c78c4a195c292852d0099008e2cd80230a4a14b40a1804c82ef30d47458fcc800b0014290807b02420a5409080d180f605da05ec7990c6900be058802f048601ba017c5770b1e425c12186f50242380c2ef823d048a3bd40a180d1028a02f4017416f965609ec08741178136117461741098306042c04d809f9a4e32b427e8d228113022403f815f170502260b78b86810b06cc6164081814e042400a405d8c3a18642dd84a50ad5007e123877b058a0b1c552885509420d741a991130102027c08c801f010a0c3a00fc089003e017204fc2470ef60b1c552885509420d741a9809f2192361c09082648103091c3bd82c706ba0d4c42a80a50102432408b893c838b342c02d8d0c82532dec0948159013602e468585491a1904a66618b7b091a04e40948c2a8317062c86441bd997235bc27e8d6c83732ca4629807f188d05965f18caf02ca30ca0dbcba709fa2eaa0dacd1b1706016c69241b180ee0512068c0d1022e05120c1c1831a59066e07590c88333)) (q (ReplayFast.packedGroup 6 0x86c2e7823880370014007812f017204b401584290de613dc00680510069003e002800f0c7640740968e5f025e00ac07980b903e610a400a801b0c42160c0f581cd035e2622007c005001e13e40979077017207cc21481e4801f07344c48973035e001427c8e5f025e0c145ac80b903e63b940854005800a173c00780930aea16240448cb709f1022600285cf012607442ba85890c8e18c406180891fca003c06f8e891b2e3b9421380af03da03dc0a3816f09f205fc69a40df800a173c0f24093800a030c0fa85cf001e037c0f282870125037e00280c303ea173c173842f022a08e2061c005013b173c5f981de811302240634093814a030a044c0050b9e02242ba8589001e06ac0bf84e50139022611f80050b9e3f9400780891456024c57640dd8ec2027e1d7860310d9024e00285cf1fca003c00b814f002a3e6c1438173043633ea044c089000a173c7f2800f0bca005c0a78015050e05cc0cf8d5106da03a2044c0050b9e3f940078a270bca005c1b68d1303de34e203cca21020e2672002c00f012e0034044864f000a3f3c17f8fe300f2005400d81591e6210bc7a88b8517120724328812880f3001486d800d1f9e0bfc044864f001e07cc1438173033e16c40e284890ca201e2044c1ab001e037c049809f002a12cc2908301050e19ac0028089108e02947e7866b0c5e003426e81b68113003c0d580df0126027c00a830103e619ac3178003011213947e7409f829e2ba2049c0df000a322c06e814d1fca1714049800f09f231ec09180f1013e06bc51a40f181e22dfc00a801b09ca045a06fc0dd012600140078033035e2bc40a68033029e005486d8301198d0376002800f01ba28f411f8033001a27a4215892881bb024c002823f000a003c5808a39035e048c0a78c6701e20052049c093018d0226007806f896601bc33581210111024e002800f01ba04dc06d80cb1fca053c645814d002a31ec180811b012503760068005001e048c06e8c8b18f605340c1813f0856060206ec00d00ce04ec2158176814b037c0a84005800a053c00785cd0c62191432380dd001a1ea405240dd802a0c0400680710372333c66380dd02a633120d5c00f09f10586089809702ca06ac3d481b91815001600785cd1fca00cc0ee800d04422b240b08a3515d20ab41b689f900090776007800d008202960068097022606e46044049946a3234574400f8092029400684f70226002c0078303032e0772052c00d09ee044c00581f1163e0294006800b09ee07c408980c5002a15b47e741f18e5e09841b680d3020605d20e2c1c516f507be0e48e7881f302e486440f781f203dc310402d805a1c9409d41bb829e09da022c045037628620f5c5c518be026c049416f8a4e14b40194003800605ba0b9c00302e5034e00180d2808b000c02241e780060e42092c00302490776001878081e3000c078411b8006046a06ac00301a9074e0019038817f000c05f41cf80060a7a034c00300d1073600189608397000c3e641c98006263a0e1c0030d6d06fe00182048377000c37341b9800623ba0dac003039106ae00186b2834b000c7be41a1800623b20cec00320a9065e001903c831b000c758418b80060d920c3c00311b1060e0018a8c8303000c4784177800623ca063c003018d05d6001823a82e3000c53a416d800623120b5c003073d0596001839a82c3000c545415180060aa20a4c0030731050600181be827f000c4d6413b800626ba09bc0031409047e0018990823b000c50140db80062802065c003140d019e0018a8e80c7000c471405795e214a45744039807230a400a8b290c86314c0dc805f18860f8c7ea85fd18a900e600a822f007213dc5948c53023a06e402f8d9718860f8c24f4039802a088c6108229183608bc62980390d1a1b046f18c5500c60ca4033812f163a39bc0ba8c51187a015c245863d052217446264067802a088c6108229183600e434686c103862fe40658c3d007e036c03340398006018c00a8b29045e314c19480390372310c77280b91bf204bc01f406380c62ca208ec0150c8606e459480150c86314c02f8c43042240ea08ac003042d015602a88da81d700541948003000e15440dd8003001a03b41418007022a2314461836d01d504560d38103182103ae00680070aa2233c051406780063b32003c00d000e0882016c0030e4e2682003c003005a005419482df01d6264408988c304c2190c08e81a51822158c51d8067000d03ae0018015065200b44c88113118609842b481a5182100b60018015065203ac08a836d018e00b4053852d023d00b6001801501d60db41948115018e00b4292811f96322312016c0030ce215c40d0802d118904763388b1d1cbe15c208ac00304760db44ca40f586523ccc58e819681d7000c00a81130652193c0758e6f207a1e0401f40eb802a044c0758329187a040c13088cb024632140358f33025e4074296808081db015446440eb802a0ca44e38115119103a64a186dd145101262e6816c802b00345c18015023e01246cb81b5044a0bfc085863b0b0603b2024c00d01d2332c00a811f17ba03ac27b85630092060c0a340eb800603a40dd8cca802b000c0748ccb031a41940958e5f01ea291c31982c30c4203a466584f91032158c2b480150306365c0da858300a103a60068b8302722cbc619828501d2) (ReplayFast.packedGroup 6 0x12cc290800503e605a4093800b006a011c2738227021a06e400d401d824e002c01a906503360074273401b99da339c27e8ca8800b00140688411000602cc09380350052006c01d804d80ca211c06a403b88ca12ca00dc00501a210440268127006a03642729065006500160938035000a128c04880fb094e063c02881a5024a05342f28d6b1ace055c5d240058166002c002814500122c740908062800b000c00d835d001602cc0d8803501c604641a18b0f0a9a002443081db0c5e0014031826900c208d401d887b0319018e7988127006a1a6c03380d8803702cc014864c801713dc04b803509b2137400684f709b6006c038800a804706e4032401b80f600d430b84f70046043c26c84c909b6187c06c8d9705f203e400d40238046185c30f8c8b001e0be2011c03509ba13dc26d80d90017019402381b88007008c0058029001a000c0c58ea70966025c00488130c5e018c066808301b1000e36e8002810700d4033c4e50039018e00480bb01720524811401d806604340bd40038046000c2e690e9004600a400780868007008c00480351026322c005800309ca007404b805b8372063a001c023191603640118009001618bc01481f30005011e2b084b28087043c032805102de35a46b0805b175d009603d80b31b2e00940684019808600646b181571741010e6b78baf013635a2011c009004500962518d970529008e01280230aa2025a012c043004a00d40118165008e1394270810d02f6000479981110332020c0c881bf0272149c6764047804a011c01181af034e031c03181770b56061a023c06f001a02640234043804a008c2a885a6804b01bc01280230aa2043c0338b1d006a0364272804280cf00342288e86808701ec05984e7007a00ca012c0350046059402184db09ba407403d8025037e149c022c1bd02f5010e01a81650086148427080450049010e01a80230086019c0c781a7036900ce0198027007d019e01a802302ca019c0c7404380de00d4006802302ca033405c812f0086022c272803f056e023c0ab855316b5022e01a8024808701bc0068d97019a02e409780d1006a008c0df85270116011404e84e70086008204ec03509ca05ec0ab8fc4811733a464c81af0235019e03385531a9e00646a240679a86353403f8b8e8067063c4fe818902f5008e01184f70385008e27b8023018e00340ec4023804613dc0588165001a00cc110803500de019c04580fd00ea043c0b78d3f1a9e054c6a28099892e0332045c9550e0e050c37a8d79038d019e27084db1d6e04346a380671a9e05bc27680011911019e24c85b1232e0a52011c4f700ce003438980230441019e27b815b09ee019c011d0430162059401a80330c4a0264011809d0166022a04ec625098605bc7158d4f1a96195c0af86070f15022e01982cb006a02c40b2804d0002050c04583df21661c3c3c88655026617f4644409981b627e47bf804d15ca1c02033c52520860264033819501b50266087807b0166149416581650066189432b87890f221bdc38f815d075603f409984e7006a2c747448c8903123212049c0b5154a3bfc12381d30c3a243a044c2ad0f121e2c3c886f70e061c7c16890a91e31000607a8000810b0844000407d8576000203bc201000101ce106800080df18f4000405f8446000202ec229000100d63218000805319040004027804e057c0ab8b24804f2cb404d8c4a804b0094013815502b22e4a013cb8f00be3532012cd3d1716055c6a0401982be01fc5d54011857215e42b2400f8bea128c751400986520002002c66b05c100060008fe50b9e000400a8009000a00340fb40098012000400580730032009c03b80a1015e12ec008820b081e4464214800e80233ec4000400980120094039802700ee02bc88c80d108520042004c001001619ac002800d030a0022012c001002b002c27c4001805200140128671030a2b3c002802509ee00a4006872f022619c40c282890a3e039402e8c2f185a2c7c06280150abe026432e8227186a3f3c0008c3120ca0f740b3807d17fd00a600280250ce2061400680e1004a19c40028289006a147c072805d09ee0614172800d022630b46178059163e031400a855f0132197401484af096230d46048ca50002123c0be86831f9e09ac759819f17d90176006800509ee044c33881850f5206ca01ac00d004a001427b81130ce206141448171120a035c4e04025804a001410c85cd224a08dc1c38035062a18347ac82c30eda15ac02e819d02d63d3c0c68e9d01560fac0f44035800a009410c806f006a02142be8e92806b001400680ab00690216371800480df1b140024051818e06843b2403583c20022014ccd9019211c40234025804a13e400285cf0c6603bc77e8ead057e1612012c005001a00944558008804b00a40028633001a0b0401a8051001200640128027014202ac05680af111607547c0814103ad014627c8005001a01340398008806b0014006824d001100a6002800d11520022001c00300dd006e0108146801f042409e4005800a006c007866b0c5e2f0479980bf026203cc785401b80360014006802909ee1bcc736812f025a02e40158051085202140f881c48053006c0028e5f025e04b405c81f30056005421481e5037207aa00dc00f03ea0272007c005001e19c4096812f005202dc0e5801b03a2))) (q (q (ReplayFast.packedGroup 5 0x6a48374017800608840a7886d0ec21cfc49787d309ad0056001800b000a04ec00a8221029e03ac25980c1018d0056001800b000a04ec0ba8009023e19c40638123017a029c000800f002204fa007c5930bca005c0a68c9f1ea201ca005c003001e05d4005800900a60472007c00b002a006c0078009144e3dd4058804903fa251a007c00f0036002c0048943072a078c77e8948801f19c4007800b003a008429b80091421008600489ef0dca237200ec01b001600243388f75003a147c36e884713e9007636e8a148037002c00480198006015200ac00b0006002400a871900da015200ac0030012015403680dc801f000c0058005001e0024511400f801e001400580150032002450c86711eea252c29b89f68033002c00280091455005603687610e320b2c04f802e801f002c00280090195002e001800b02ea0ab479380c68017371437b87190dea35e45f08003000a002c56a80031b8a1bd437c81231e321d3c488400b9b8a1bec3a186f70e321bd46bc8fa9000a2f8457886dd12fd001600a8003800a000c6cb84810032002c00780050172000c772856f006a18c427b901b05f201f403a800d04b2049c087801d0089000e00c84f703e6006c01480d909c2211c001401b806a049c27b801903e603540c740198042006c0028035172a006427b812700b50086005800f003615bc0028631006a2e5400180290a42211c0c9800d098e3b940578115127a16bc025401b801e0014318800b006a000c00d84e700423b941f180af004607ec203893d0b5d008e005800f0036139c0108ee501523b8c01e8019024e2ce409590c9007e003c01a84f7024e06ec0bd81570aad0086010808500090086005800f0036139c00c8035024e2ce4095803280370064270801b01b1007600284e1082e02cc27b816f00ad006e0028d971db600d400c84e101b2365c05984f71faa12940158b2b2192008200cc00f000a18c427b800d0016000c2598521098e064c7b6893d2211003e014803509ee049c00184e309ca0134007800d0296365c2148e8701a202e40cd400f806a001400684e3001e0964272841709ee049c011400f89ca0064001835d09c613dc0548de70a9e003a00cc0291fa1003e002800d006a052c27284f701b2365c0078e8700420092002c4f7006a000c002806f0032081c86d8d97207610b47a88f3100420d341c44019800a049c01a801b031e0074087801902de014200ec06f0052002418480350036036427281270065006e037800b006a000c01484b3050e148442380a500360024046823505fa018200dc4b30a4207cc0028127006a007400d84e50086019400b81248037) (ReplayFast.packedGroup 4 0x7c2000c00300020014003800903e100060018005000e1cbc001800b002e048c00a800700d614b40538001001e0a043d48003002622ba00bc003000e271c08188ca802b000c1108007000a005c0d78175027600540634017800e000c11080ed0206053c05180d2802b437c0998f288017000c003800904c1001e005800d000a002400a8165005a001c00182210226025c60581af034e05b2003c003001200340058005002a00b40b28113187e001c03b8b210c62127403f80cd1875001e0018007000a002400a8165001a002c01681130dba270400b8b21187e200c28f825f00fe11ec61d4017846a000c004800d0016001400a802d02ca001c02f805d002e044c60c8b21187e307c59a86d70db2381c34782410d42309401c82510f59005e00680070012005436e8003000a058200ac003000e0014889800d0012002c00a829d00be017415181cf00d2070404982b30c3e18741638179012a40845328e8d0742046404084b9026a00e200ac007000a002400a83d9048e0d748898009003e065c0e4826503ce39e200ac3d9048e0d7455285dd032e09942368029108d001e003800d001624d2003c00d0016001449c800b002a005c338800700063ab40088779004e01bc67e804e800f000c0058015002e19c42a880070006001475685770022)) (q (ReplayFast.packedGroup 2 0x4e40d181ad00320ab40448cf10c4e3c646e4877f019e179c24987030e621c6c1d485fd0bfe00dc0b1801100b213a41ed80310c2500460018908801f000c0038001020e05d4005800f0ede0eac38d8703002619c400840138006041c0ba8079179208fa008c0110f51003e00180e70081002e0018007000a) (ReplayFast.packedGroup 1 0x35001a00240018007000a1cbc001800b0002001c083817501fe0414080800f0266))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25998 : (runProg 6 (evenMask 217) (s25998,get4 s25998 0) p25998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h68 h76 h78 h84 h100 h107 h108 h117 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4320,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5436,Z917,Z917⟩,⟨Z1755,Z7060,Z1755,Z1755⟩,(R u56 (R u54 Z2891 54) 56)⟩,⟨⟨Z285,(R Z4591 u107 107),Z285,Z285⟩,⟨(R u71 Z1158 71),(R Z5624 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),(R Z7255 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3324⟩,⟨⟨(R u12 Z452 12),(R (R Z5001 u78 78) u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1373,(R Z5838 u50 50),Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7649 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3574⟩,⟨⟨(R u7 Z719 7),(R Z5285 u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1584,(R (R Z6842 u28 28) u68 68),Z1584,Z1584⟩,(R u121 (R u117 Z2551 117) 121),Z3868⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4387 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1000 84),Z5468,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1788,Z7102,Z1788,Z1788⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z4650 u50 50),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1219 84),(R Z5667 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2019 71),(R Z7297 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3380⟩,⟨⟨(R u12 Z500 12),(R Z5037 u78 78),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1421,(R Z6739 u68 68),Z1421,Z1421⟩,⟨(R u126 Z2391 126),(R Z7747 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3620⟩,⟨⟨Z758,Z5327,Z758,Z758⟩,⟨Z1604,(R Z6866 u68 68),Z1604,Z1604⟩,Z2642,(R Z4063 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4443,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5510 u38 38),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1831,Z7145,Z1831,Z1831⟩,(R u124 (R u108 Z3116 108) 124)⟩,⟨⟨(R u7 Z335 7),(R (R Z4936 u22 22) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R (R Z5711 u38 38) u50 50),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),(R Z7434 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R (R Z5211 u22 22) u38 38),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1475,(R Z6758 u68 68),Z1475,Z1475⟩,⟨Z2441,Z7774,Z2441,Z2441⟩,Z3710⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5367 u38 38) u50 50),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1643,Z6892,Z1643,Z1643⟩,Z2664,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4518 u38 38) u107 107),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1124 u118 118),Z5567,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 Z1914 117),Z7188,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z3258 u125 125)⟩,⟨⟨(R Z386 u68 68),(R Z4965 u78 78),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1336 u122 122),(R Z5789 u107 107),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 Z2173 108),Z7469,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3501⟩,⟨⟨Z653,(R (R Z5241 u22 22) u50 50),Z653,Z653⟩,⟨(R u126 Z1541 126),(R Z6787 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2486 108),Z7815,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3759⟩,⟨⟨Z859,(R Z5397 u50 50),Z859,Z859⟩,⟨Z1680,(R Z6982 u28 28),Z1680,Z1680⟩,(R (R u117 Z2771 117) u125 125),(R Z4227 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4331,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z941 u20 20),(R Z5446 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1759 u100 100),(R Z7072 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z295 u78 78),(R (R Z4599 u50 50) u107 107),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1167 71),Z5631,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z7263,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3339⟩,⟨⟨Z459,(R (R Z5012 u78 78) u107 107),Z459,Z459⟩,⟨Z1379,(R Z6714 u68 68),Z1379,Z1379⟩,⟨Z2325,Z7707,Z2325,Z2325⟩,Z3591⟩,⟨⟨(R u7 Z725 7),(R (R Z5292 u22 22) u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1589,(R (R Z6847 u28 28) u68 68),Z1589,Z1589⟩,(R (R Z2607 u118 118) u122 122),Z3882⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4399 u50 50),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1007 84),(R (R Z5475 u50 50) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7123,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z322 71),(R Z4676 u50 50),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1232 u120 120),(R (R Z5679 u100 100) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2030,Z7305,Z2030,Z2030⟩,Z3386⟩,⟨⟨(R Z540 u76 76),(R Z5050 u78 78),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u124 (R u84 Z1429 84) 124),(R Z6743 u68 68),(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,⟨Z2404,(R Z7752 u28 28),Z2404,Z2404⟩,Z3645⟩,⟨⟨Z773,(R Z5340 u100 100),Z773,Z773⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6872 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2649,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4467,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1062 117),(R Z5525 u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1844 u44 44),Z7155,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z339 7),(R Z4942 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1282,(R (R Z5732 u38 38) u50 50),Z1282,Z1282⟩,⟨(R u121 Z2119 121),(R Z7447 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3449⟩,⟨⟨Z620,(R (R Z5216 u22 22) u50 50),Z620,Z620⟩,⟨Z1485,(R Z6764 u68 68),Z1485,Z1485⟩,⟨(R Z2450 u107 107),Z7785,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3718⟩,⟨⟨(R u1 Z823 1),Z5374,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1650,Z6896,Z1650,Z1650⟩,(R u124 Z2694 124),(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4530 u38 38) u50 50),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u118 118),(R Z5588 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1954,Z7193,Z1954,Z1954⟩,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z415 65),(R (R Z4979 u78 78) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1340 u122 122),(R (R Z5796 u50 50) u107 107),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2200,Z7480,Z2200,Z2200⟩,Z3517⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5252 u22 22) u50 50) u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1554,(R Z6799 u68 68),Z1554,Z1554⟩,⟨(R u108 Z2493 108),Z7830,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3764⟩,⟨⟨(R u84 Z891 84),Z5411,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1695 65),Z7038,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2851 u53 53),Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4343,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z945 84),(R (R Z5455 u38 38) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1764 u100 100),Z7077,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z302 7),(R Z4619 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R Z5642 u50 50),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z7270,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5020 u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1386,(R (R Z6721 u28 28) u68 68),Z1386,Z1386⟩,⟨(R Z2345 u125 125),(R Z7738 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3609⟩,⟨⟨(R u71 Z740 71),Z5314,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1594,(R Z6853 u68 68),Z1594,Z1594⟩,(R (R Z2612 u118 118) u122 122),Z3886⟩⟩,⟨⟨⟨Z35,(R Z4422 u100 100),Z35,Z35⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5483,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R Z1817 u107 107),(R Z7131 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u124 (R u121 Z3046 121) 124)⟩,⟨⟨(R u71 Z327 71),(R (R Z4924 u22 22) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),(R Z5686 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2071,(R Z7359 u28 28),Z2071,Z2071⟩,Z3425⟩,⟨⟨(R Z545 u107 107),(R Z5200 u22 22),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u124 (R u84 Z1438 84) 124),(R Z6748 u68 68),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨Z2420,(R Z7761 u28 28),Z2420,Z2420⟩,Z3660⟩,⟨⟨Z782,(R (R Z5352 u38 38) u100 100),Z782,Z782⟩,⟨Z1633,Z6884,Z1633,Z1633⟩,Z2656,(R Z4091 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4482 u100 100),Z88,Z88⟩,⟨Z1104,(R Z5541 u38 38),Z1104,Z1104⟩,⟨(R (R Z1895 u38 38) u53 53),Z7164,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,Z3231⟩,⟨⟨(R u7 Z343 7),(R (R Z4946 u50 50) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5753 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2136,(R Z7452 u28 28),Z2136,Z2136⟩,Z3456⟩,⟨⟨Z638,(R Z5228 u22 22),Z638,Z638⟩,⟨(R Z1496 u125 125),(R Z6774 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2454,Z7796,Z2454,Z2454⟩,Z3735⟩,⟨⟨(R u65 Z843 65),(R Z5382 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1654,Z6902,Z1654,Z1654⟩,(R u117 Z2757 117),(R (R Z4210 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4551 u38 38),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5593 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,Z7199,Z1963,Z1963⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨(R u65 Z424 65),(R Z4986 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1362 u28 28),(R (R Z5806 u50 50) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2212 u44 44),Z7541,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3545⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5261 u22 22) u38 38),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1566,(R Z6813 u68 68),Z1566,Z1566⟩,Z2504,Z3824⟩,⟨⟨(R u84 Z901 84),Z5423,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1703 65),(R Z7043 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2865 117),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4374 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z952 84),(R Z5463 u38 38),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1771,Z7086,Z1771,Z1771⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z309 7),(R Z4628 u50 50),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 Z1202 56),(R (R Z5658 u38 38) u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2012 71),Z7284,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3373⟩,⟨⟨Z493,(R (R Z5030 u50 50) u78 78),Z493,Z493⟩,⟨Z1390,(R Z6734 u68 68),Z1390,Z1390⟩,⟨(R u126 Z2380 126),(R Z7742 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3615⟩,⟨⟨(R u71 Z748 71),Z5319,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1600,(R Z6858 u68 68),Z1600,Z1600⟩,Z2623,(R (R Z4056 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4434 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z5494 u50 50),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1824,(R Z7136 u28 28),Z1824,Z1824⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4928 u22 22) u78 78) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1268 121),(R (R Z5693 u50 50) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2080 u120 120),Z7390,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3433⟩,⟨⟨(R u12 Z557 12),(R Z5207 u22 22),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6753 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2430,(R Z7768 u28 28),Z2430,Z2430⟩,Z3670⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5358 u100 100),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1638,Z6888,Z1638,Z1638⟩,Z2660,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,(R Z5558 u107 107),Z1110,Z1110⟩,⟨(R u117 Z1903 117),Z7172,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3246⟩,⟨⟨(R u71 Z364 71),(R Z4953 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1322,Z5767,Z1322,Z1322⟩,⟨(R u108 Z2163 108),Z7463,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3489⟩,⟨⟨(R Z647 u78 78),(R Z5237 u22 22),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u126 Z1530 126),(R (R Z6783 u28 28) u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7803,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3754⟩,⟨⟨(R u65 Z851 65),Z5390,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z6925,Z1659,Z1659⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4218 u22 22) u107 107)⟩⟩,⟨⟨⟨Z247,(R Z4568 u50 50),Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5607 u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1974 u118 118),(R Z7249 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3319⟩,⟨⟨(R u65 Z431 65),(R (R Z4994 u78 78) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1366 u28 28),Z5822,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R Z7594 u28 28),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,Z3566⟩,⟨⟨(R u7 Z710 7),(R (R Z5277 u22 22) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1580,(R Z6832 u68 68),Z1580,Z1580⟩,(R u121 Z2541 121),Z3841⟩,⟨⟨(R u84 Z905 84),(R Z5431 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1714,Z7048,Z1714,Z1714⟩,(R u56 (R u54 Z2882 54) 56),Z4295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4322 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R Z5437 u50 50),Z932,Z932⟩,⟨Z1756,Z7061,Z1756,Z1756⟩,(R u56 (R u54 Z2894 54) 56)⟩,⟨⟨Z289,(R Z4594 u107 107),Z289,Z289⟩,⟨(R u71 Z1161 71),Z5625,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),(R Z7256 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3326⟩,⟨⟨(R u12 Z453 12),(R (R Z5005 u38 38) u78 78),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1375,(R Z5842 u50 50),Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7690 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3575⟩,⟨⟨(R u7 Z720 7),(R (R Z5286 u22 22) u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1585,(R (R Z6843 u28 28) u68 68),Z1585,Z1585⟩,Z2589,Z3875⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4391,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1001 84),Z5472,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1790,(R Z7108 u28 28),Z1790,Z1790⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z319 71),Z4655,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1220 84),(R (R Z5672 u100 100) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2021 71),Z7298,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3382⟩,⟨⟨(R u12 Z503 12),(R Z5041 u78 78),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u84 Z1422 84),(R Z6740 u68 68),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2396 u78 78),(R Z7748 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3621⟩,⟨⟨(R u12 Z764 12),(R Z5328 u100 100),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1605,(R Z6867 u68 68),Z1605,Z1605⟩,Z2645,(R Z4067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4446 u50 50),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1049 u53 53),(R Z5512 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1834,Z7147,Z1834,Z1834⟩,(R u124 (R u108 Z3117 108) 124)⟩,⟨⟨(R u7 Z336 7),(R Z4937 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5712 u38 38),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),(R Z7444 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3445⟩,⟨⟨Z599,(R (R Z5213 u22 22) u107 107),Z599,Z599⟩,⟨Z1476,(R Z6759 u68 68),Z1476,Z1476⟩,⟨Z2443,Z7777,Z2443,Z2443⟩,Z3713⟩,⟨⟨(R u1 Z814 1),(R Z5368 u38 38),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1644,Z6893,Z1644,Z1644⟩,Z2665,(R Z4119 u78 78)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4519 u38 38) u107 107),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1125 u118 118),Z5571,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1919,Z7189,Z1919,Z1919⟩,(R Z3259 u125 125)⟩,⟨⟨Z387,(R Z4966 u78 78),Z387,Z387⟩,⟨(R Z1337 u122 122),(R (R Z5790 u50 50) u107 107),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 Z2175 108),Z7471,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3503⟩,⟨⟨Z654,(R Z5246 u22 22),Z654,Z654⟩,⟨(R u126 Z1544 126),(R Z6788 u68 68),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2487 108),Z7824,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3760⟩,⟨⟨Z864,Z5402,Z864,Z864⟩,⟨(R u65 Z1689 65),(R Z6996 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2825,(R (R Z4231 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4335 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u20 20),(R (R Z5448 u50 50) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1760 u100 100),Z7073,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2941 57)⟩,⟨⟨Z296,(R (R Z4600 u50 50) u107 107),Z296,Z296⟩,⟨(R u71 Z1169 71),(R Z5632 u50 50),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z7265,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3341⟩,⟨⟨Z476,(R Z5013 u78 78),Z476,Z476⟩,⟨Z1381,(R Z6715 u68 68),Z1381,Z1381⟩,⟨Z2336,(R Z7733 u28 28),Z2336,Z2336⟩,Z3593⟩,⟨⟨(R u71 Z733 71),(R Z5297 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1590,(R Z6848 u68 68),Z1590,Z1590⟩,(R (R Z2608 u118 118) u122 122),Z3883⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4403,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1009 84),(R Z5480 u107 107),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1814 u100 100),(R Z7128 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z324 71),(R Z4692 u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z5680 u100 100),Z1235,Z1235⟩,⟨(R u56 Z2047 56),(R Z7354 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3388⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5196 u22 22) u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z1431 84),(R Z6745 u68 68),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2407,(R Z7753 u28 28),Z2407,Z2407⟩,Z3647⟩,⟨⟨Z774,Z5344,Z774,Z774⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6875 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2651,(R Z4083 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4468,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1067 117),(R (R Z5526 u50 50) u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z7156,Z1871,Z1871⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z4943 u78 78) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R Z5737 u38 38),Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z7448 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3451⟩,⟨⟨Z621,(R Z5221 u22 22),Z621,Z621⟩,⟨Z1487,(R (R Z6769 u28 28) u68 68),Z1487,Z1487⟩,⟨Z2451,Z7788,Z2451,Z2451⟩,Z3719⟩,⟨⟨(R u1 Z825 1),(R Z5376 u50 50),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1651,Z6898,Z1651,Z1651⟩,(R u84 Z2696 84),(R Z4199 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4531 u38 38) u50 50),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5590 u100 100),Z1129,Z1129⟩,⟨Z1957,Z7194,Z1957,Z1957⟩,(R u126 (R u124 Z3291 124) 126)⟩,⟨⟨(R u65 Z418 65),(R Z4981 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5797 u107 107),Z1341,Z1341⟩,⟨Z2206,Z7481,Z2206,Z2206⟩,Z3519⟩,⟨⟨(R Z674 u46 46),(R (R Z5253 u22 22) u100 100),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1557,(R (R Z6808 u28 28) u68 68),Z1557,Z1557⟩,⟨(R u108 Z2497 108),Z7832,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3789⟩,⟨⟨(R u84 Z892 84),(R Z5419 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1698 65),Z7039,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2862 117),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4350,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z947 84),(R Z5456 u38 38),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,Z7079,Z1765,Z1765⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z304 7),Z4623,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5654 u38 38) u100 100) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z7273,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3355⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R Z5021 u78 78) u107 107),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1387,(R Z6731 u68 68),Z1387,Z1387⟩,⟨(R Z2346 u125 125),(R Z7739 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3611⟩,⟨⟨(R u71 Z742 71),(R Z5315 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1595,(R Z6854 u68 68),Z1595,Z1595⟩,Z2613,Z3923⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4424 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1018 84),Z5487,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1819,(R Z7132 u28 28),Z1819,Z1819⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4925 u22 22) u78 78) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R (R Z5687 u50 50) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7368,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3427⟩,⟨⟨(R u12 Z547 12),(R Z5201 u22 22),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1447,(R Z6749 u68 68),Z1447,Z1447⟩,⟨Z2425,(R Z7762 u28 28),Z2425,Z2425⟩,Z3661⟩,⟨⟨Z794,(R Z5353 u100 100),Z794,Z794⟩,⟨Z1634,Z6885,Z1634,Z1634⟩,Z2657,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4486 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z5543,Z1105,Z1105⟩,⟨(R Z1897 u53 53),Z7165,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z4947 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5755 u50 50) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7458,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3458⟩,⟨⟨Z641,(R (R Z5229 u22 22) u50 50),Z641,Z641⟩,⟨(R Z1497 u125 125),(R Z6777 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2463,Z7798,Z2463,Z2463⟩,Z3737⟩,⟨⟨(R u65 Z845 65),(R Z5383 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1655,Z6920,Z1655,Z1655⟩,(R u117 Z2758 117),(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4555 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5597 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1968,Z7200,Z1968,Z1968⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨(R u65 Z427 65),(R Z4990 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R Z5810 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2213 u44 44),(R Z7588 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3546⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5262 u22 22) u38 38) u50 50),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1574,(R Z6818 u68 68),Z1574,Z1574⟩,Z2507,Z3830⟩,⟨⟨(R u84 Z902 84),Z5424,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1704 65),Z7045,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u117 Z2866 117),Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4375 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5464 u107 107),Z969,Z969⟩,⟨Z1773,Z7090,Z1773,Z1773⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z315 7),Z4631,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5662 u38 38) u100 100),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u71 Z2013 71),Z7285,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3375⟩,⟨⟨(R u12 Z496 12),(R Z5031 u78 78),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1391,(R Z6735 u68 68),Z1391,Z1391⟩,⟨(R u126 Z2382 126),(R Z7743 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3616⟩,⟨⟨(R u71 Z749 71),Z5320,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1601,(R Z6860 u68 68),Z1601,Z1601⟩,Z2629,(R Z4058 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4435 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z5498 u50 50),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1825,Z7138,Z1825,Z1825⟩,(R u124 (R u108 Z3105 108) 124)⟩,⟨⟨(R u71 Z332 71),(R (R Z4929 u22 22) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),(R (R Z5697 u50 50) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7413 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3434⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z5208 u22 22),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z6754 u28 28) u68 68),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2431,Z7769,Z2431,Z2431⟩,Z3689⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z5362 u100 100),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1639,Z6889,Z1639,Z1639⟩,Z2661,(R (R Z4099 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4510 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5560 u50 50),Z1114,Z1114⟩,⟨(R u117 Z1905 117),Z7173,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3254⟩,⟨⟨(R u71 Z368 71),(R Z4956 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1325,(R Z5768 u50 50),Z1325,Z1325⟩,⟨(R u108 Z2164 108),Z7465,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3491⟩,⟨⟨(R Z649 u78 78),(R (R Z5238 u22 22) u107 107),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u126 Z1533 126),(R Z6784 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7806,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3756⟩,⟨⟨(R u65 Z853 65),(R Z5391 u50 50),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),(R Z6936 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4219 u22 22) u107 107)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4570,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1146 7),(R Z5611 u50 50),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1975 u118 118),(R Z7250 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3320⟩,⟨⟨Z436,(R (R Z4995 u78 78) u100 100),Z436,Z436⟩,⟨Z1368,(R Z5823 u50 50),Z1368,Z1368⟩,⟨Z2295,(R Z7595 u28 28),Z2295,Z2295⟩,Z3569⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1581,(R (R Z6839 u28 28) u68 68),Z1581,Z1581⟩,(R u121 Z2542 121),Z3854⟩,⟨⟨(R u84 Z906 84),(R Z5432 u38 38),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1743,Z7050,Z1743,Z1743⟩,(R u56 Z2884 56),Z4311⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4323 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),Z5438,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1757,Z7066,Z1757,Z1757⟩,(R u56 Z2897 56)⟩,⟨⟨Z292,(R Z4595 u107 107),Z292,Z292⟩,⟨(R u71 Z1163 71),(R Z5626 u50 50),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),Z7260,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3333⟩,⟨⟨(R u12 Z454 12),(R (R (R Z5006 u38 38) u50 50) u78 78),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1377,Z5846,Z1377,Z1377⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7692 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3579⟩,⟨⟨(R u7 Z722 7),(R Z5287 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1586,(R (R Z6845 u28 28) u68 68),Z1586,Z1586⟩,Z2596,Z3880⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4392,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1003 84),(R Z5473 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1791,Z7109,Z1791,Z1791⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z320 71),Z4671,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R (R Z5673 u100 100) u107 107),Z1222,Z1222⟩,⟨(R u71 Z2022 71),Z7299,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3384⟩,⟨⟨Z519,(R (R Z5042 u50 50) u78 78),Z519,Z519⟩,⟨(R u84 Z1425 84),(R Z6741 u68 68),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2401,(R Z7749 u28 28),Z2401,Z2401⟩,Z3642⟩,⟨⟨(R u12 Z770 12),Z5332,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1606,(R Z6868 u68 68),Z1606,Z1606⟩,Z2646,(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4450,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1056 117),Z5514,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1837,Z7150,Z1837,Z1837⟩,(R u124 (R Z3119 u122 122) 124)⟩,⟨⟨(R u7 Z337 7),(R Z4939 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R (R Z5717 u38 38) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R Z7445 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3446⟩,⟨⟨Z609,(R Z5214 u22 22),Z609,Z609⟩,⟨Z1481,(R Z6761 u68 68),Z1481,Z1481⟩,⟨(R Z2448 u107 107),Z7779,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3715⟩,⟨⟨(R u1 Z817 1),(R Z5372 u38 38),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1646,Z6894,Z1646,Z1646⟩,Z2666,(R Z4191 u22 22)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4523 u38 38),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1126 u118 118),(R Z5576 u50 50),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1951,Z7191,Z1951,Z1951⟩,(R Z3260 u125 125)⟩,⟨⟨(R u1 Z392 1),(R Z4971 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1338 u122 122),(R Z5791 u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 Z2177 108),Z7472,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3505⟩,⟨⟨Z657,(R (R Z5248 u22 22) u100 100),Z657,Z657⟩,⟨(R Z1547 u78 78),(R Z6790 u68 68),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2489,Z7825,Z2489,Z2489⟩,Z3762⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5403 u50 50),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u65 Z1692 65),(R Z6998 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 Z2830 56),(R Z4235 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4339,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R Z5449 u100 100),Z943,Z943⟩,⟨(R Z1761 u100 100),Z7074,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z297 u78 78),(R Z4602 u107 107),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1171 71),Z5633,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),Z7267,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3351⟩,⟨⟨Z486,(R (R Z5015 u50 50) u78 78),Z486,Z486⟩,⟨Z1384,(R Z6716 u68 68),Z1384,Z1384⟩,⟨(R Z2342 u125 125),(R Z7734 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3595⟩,⟨⟨(R u71 Z736 71),(R (R Z5302 u22 22) u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,(R Z6849 u68 68),Z1591,Z1591⟩,(R Z2610 u122 122),Z3884⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4419,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1011 84),Z5481,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7129 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z325 71),Z4707,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R (R Z5681 u50 50) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2052 u38 38),(R Z7355 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3390⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5197 u22 22) u38 38),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u124 Z1433 124),(R Z6746 u68 68),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2413,(R Z7754 u28 28),Z2413,Z2413⟩,Z3649⟩,⟨⟨(R u12 Z775 12),Z5347,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6876 u68 68),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2652,(R (R Z4086 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4474 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R Z5527 u100 100),Z1070,Z1070⟩,⟨(R Z1893 u38 38),Z7158,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z341 7),(R Z4944 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1296,(R (R Z5738 u38 38) u50 50),Z1296,Z1296⟩,⟨(R u121 Z2128 121),(R Z7450 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3452⟩,⟨⟨Z625,(R Z5222 u22 22),Z625,Z625⟩,⟨Z1490,(R Z6771 u68 68),Z1490,Z1490⟩,⟨(R Z2452 u107 107),Z7789,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3722⟩,⟨⟨(R u1 Z827 1),Z5377,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1652,Z6899,Z1652,Z1652⟩,(R u124 (R u84 Z2701 84) 124),(R Z4200 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4535 u38 38),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5591 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1959,Z7195,Z1959,Z1959⟩,(R u126 Z3293 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z4982 u78 78) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,(R Z5801 u107 107),Z1355,Z1355⟩,⟨Z2207,Z7486,Z2207,Z2207⟩,Z3522⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5257 u22 22) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1560,(R Z6810 u68 68),Z1560,Z1560⟩,⟨(R u108 Z2498 108),Z7835,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3822⟩,⟨⟨(R u84 Z894 84),(R Z5420 u38 38),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1700 65),Z7040,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2863 117),(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4368,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),(R (R Z5458 u38 38) u50 50),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1767,Z7080,Z1767,Z1767⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z305 7),Z4624,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R (R Z5655 u38 38) u100 100),Z1182,Z1182⟩,⟨(R u71 Z2007 71),Z7275,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3359⟩,⟨⟨(R Z490 u76 76),(R (R Z5022 u78 78) u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1388,(R Z6732 u68 68),Z1388,Z1388⟩,⟨(R Z2347 u125 125),(R Z7740 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3613⟩,⟨⟨(R u71 Z745 71),Z5317,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1597,(R Z6856 u68 68),Z1597,Z1597⟩,Z2619,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4427 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R Z5488 u50 50),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1821,(R Z7134 u28 28),Z1821,Z1821⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4926 u22 22) u38 38) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1250 57),(R Z5688 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2078 u100 100),Z7372,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3428⟩,⟨⟨(R u12 Z548 12),(R (R Z5202 u22 22) u50 50),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1461,(R Z6750 u68 68),Z1461,Z1461⟩,⟨Z2426,(R Z7766 u28 28),Z2426,Z2426⟩,Z3663⟩,⟨⟨Z804,(R Z5355 u100 100),Z804,Z804⟩,⟨Z1635,Z6886,Z1635,Z1635⟩,Z2658,(R Z4094 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4490 u50 50) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,(R Z5545 u50 50),Z1107,Z1107⟩,⟨Z1899,Z7166,Z1899,Z1899⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z4951 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1319,(R Z5760 u107 107),Z1319,Z1319⟩,⟨(R (R Z2160 u44 44) u58 58),Z7459,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3472⟩,⟨⟨Z644,(R Z5234 u22 22),Z644,Z644⟩,⟨(R Z1498 u125 125),(R Z6780 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7800,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3739⟩,⟨⟨(R u65 Z847 65),(R (R Z5384 u50 50) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1657,(R Z6922 u28 28),Z1657,Z1657⟩,(R u117 Z2761 117),(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4556 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5602 u38 38) u50 50),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1971 u118 118),Z7201,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4991 u38 38) u78 78) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z5817 u50 50),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2214 u44 44),(R Z7590 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3563⟩,⟨⟨Z705,(R Z5270 u22 22),Z705,Z705⟩,⟨Z1578,(R (R Z6819 u28 28) u68 68),Z1578,Z1578⟩,(R u121 Z2535 121),Z3833⟩,⟨⟨(R u84 Z903 84),(R Z5425 u50 50),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1706,Z7046,Z1706,Z1706⟩,Z2868,(R Z4279 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4379 u38 38),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),Z5465,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1779,(R Z7097 u28 28),Z1779,Z1779⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z316 7),Z4647,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1209 84),(R Z5664 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2016 71),Z7290,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3376⟩,⟨⟨(R u12 Z497 12),(R Z5035 u78 78),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1392,(R Z6737 u68 68),Z1392,Z1392⟩,⟨(R u126 Z2386 126),(R Z7745 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3618⟩,⟨⟨(R u71 Z751 71),Z5322,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1602,(R Z6861 u68 68),Z1602,Z1602⟩,Z2632,(R Z4059 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4439,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z5502,Z1023,Z1023⟩,⟨Z1828,Z7140,Z1828,Z1828⟩,(R u124 (R u108 Z3107 108) 124)⟩,⟨⟨(R u71 Z333 71),(R (R Z4930 u22 22) u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1271 121),(R Z5701 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7416,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3437⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z5209 u22 22),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6756 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2435,Z7771,Z2435,Z2435⟩,Z3707⟩,⟨⟨(R Z808 u78 78),(R (R Z5364 u38 38) u107 107),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1640,Z6890,Z1640,Z1640⟩,Z2662,(R (R Z4100 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4512 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,Z5565,Z1116,Z1116⟩,⟨(R u117 Z1909 117),(R Z7178 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3255⟩,⟨⟨(R u71 Z369 71),(R (R Z4957 u78 78) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1326,(R Z5774 u50 50),Z1326,Z1326⟩,⟨(R u108 Z2166 108),Z7466,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3498⟩,⟨⟨(R Z650 u78 78),(R Z5239 u22 22),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u126 Z1535 126),(R Z6785 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2481 108),Z7809,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3757⟩,⟨⟨(R u65 Z854 65),Z5392,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),Z6938,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4220 u22 22) u107 107)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4571,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1148 7),(R Z5617 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1976 u118 118),(R Z7252 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3321⟩,⟨⟨Z440,(R (R (R Z4996 u50 50) u78 78) u100 100),Z440,Z440⟩,⟨Z1370,(R Z5827 u50 50),Z1370,Z1370⟩,⟨Z2310,Z7607,Z2310,Z2310⟩,Z3570⟩,⟨⟨(R u7 Z714 7),(R (R Z5280 u22 22) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1582,(R (R Z6840 u28 28) u68 68),Z1582,Z1582⟩,(R u121 (R u117 Z2544 117) 121),Z3861⟩,⟨⟨Z909,(R Z5434 u107 107),Z909,Z909⟩,⟨Z1744,Z7051,Z1744,Z1744⟩,(R u56 Z2885 56),Z4315⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4327 u38 38),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z940 u20 20),Z5442,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1758,Z7071,Z1758,Z1758⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z294 u78 78),(R (R Z4598 u50 50) u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1165 71),Z5627,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),Z7262,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3337⟩,⟨⟨(R u12 Z456 12),(R (R Z5007 u38 38) u78 78),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1378,(R Z6713 u68 68),Z1378,Z1378⟩,⟨(R Z2321 u61 61),(R Z7694 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3589⟩,⟨⟨(R u7 Z723 7),(R Z5291 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1588,(R (R Z6846 u28 28) u68 68),Z1588,Z1588⟩,Z2602,Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4396,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1005 84),(R Z5474 u107 107),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1803,(R Z7118 u28 28),Z1803,Z1803⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z321 71),Z4672,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z5674 u50 50) u100 100) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2023 71),Z7300,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3385⟩,⟨⟨Z531,(R (R Z5046 u50 50) u78 78),Z531,Z531⟩,⟨(R u124 Z1427 124),(R Z6742 u68 68),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2402,(R Z7751 u28 28),Z2402,Z2402⟩,Z3644⟩,⟨⟨(R u12 Z771 12),Z5339,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1614,(R Z6869 u68 68),Z1614,Z1614⟩,Z2647,(R (R Z4079 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4451,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1058 117),(R Z5515 u50 50),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1843 u44 44),Z7153,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z4940 u78 78) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),(R Z5727 u38 38),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),(R Z7446 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3447⟩,⟨⟨Z615,(R Z5215 u22 22),Z615,Z615⟩,⟨Z1484,(R Z6762 u68 68),Z1484,Z1484⟩,⟨(R Z2449 u107 107),Z7780,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3716⟩,⟨⟨(R u1 Z821 1),(R Z5373 u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1649,Z6895,Z1649,Z1649⟩,(R u56 Z2672 56),(R Z4195 u22 22)⟩⟩,⟨⟨⟨Z194,(R Z4527 u38 38),Z194,Z194⟩,⟨(R Z1127 u118 118),(R (R Z5587 u38 38) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1952,(R Z7192 u28 28),Z1952,Z1952⟩,(R Z3261 u125 125)⟩,⟨⟨(R u1 Z398 1),(R Z4978 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u122 122),(R Z5795 u107 107),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2187 u122 122),Z7477,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3506⟩,⟨⟨Z663,(R (R (R Z5249 u22 22) u100 100) u107 107),Z663,Z663⟩,⟨Z1553,(R Z6791 u68 68),Z1553,Z1553⟩,⟨(R u108 Z2491 108),Z7826,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3763⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5407 u50 50),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u65 Z1694 65),Z7037,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2834 56),Z4259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4342,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z944 84),(R Z5453 u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1762 u100 100),Z7075,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z298 u78 78),(R Z4603 u107 107),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1172 71),Z5637,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z7269,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3352⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z5016 u78 78),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1385,(R Z6719 u68 68),Z1385,Z1385⟩,⟨(R Z2344 u125 125),(R Z7736 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3596⟩,⟨⟨(R u71 Z739 71),Z5313,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1592,(R Z6851 u68 68),Z1592,Z1592⟩,(R (R Z2611 u118 118) u122 122),Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4420,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1014 84),(R Z5482 u50 50),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7130 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u124 (R u121 Z3045 121) 124)⟩,⟨⟨(R u71 Z326 71),(R (R Z4921 u22 22) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),(R Z5682 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,(R Z7357 u28 28),Z2058,Z2058⟩,Z3424⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5198 u22 22),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u124 (R u84 Z1435 84) 124),(R Z6747 u68 68),(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨Z2418,(R Z7760 u28 28),Z2418,Z2418⟩,Z3651⟩,⟨⟨(R u12 Z777 12),Z5351,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6881 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2655,(R (R Z4087 u78 78) u107 107)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4478 u100 100) u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1103,(R Z5531 u100 100),Z1103,Z1103⟩,⟨(R (R Z1894 u38 38) u53 53),Z7161,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z3211⟩,⟨⟨(R u7 Z342 7),(R Z4945 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5742 u38 38) u50 50),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2131 u107 107),(R Z7451 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3454⟩,⟨⟨Z637,(R Z5227 u22 22),Z637,Z637⟩,⟨(R Z1495 u125 125),(R Z6773 u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2453 u107 107),Z7794,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3733⟩,⟨⟨(R u65 Z840 65),Z5381,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1653,Z6900,Z1653,Z1653⟩,(R u124 (R u84 Z2707 84) 124),(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4536 u38 38),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5592 u50 50) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1961,Z7197,Z1961,Z1961⟩,(R u126 Z3294 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z4985 u50 50) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5802 u50 50) u107 107),Z1358,Z1358⟩,⟨(R Z2210 u44 44),(R Z7528 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3524⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5259 u22 22) u38 38) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1562,(R Z6811 u68 68),Z1562,Z1562⟩,⟨(R u108 Z2499 108),Z7846,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3823⟩,⟨⟨Z897,(R Z5422 u107 107),Z897,Z897⟩,⟨(R u65 Z1701 65),Z7042,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u117 Z2864 117),(R Z4271 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4371,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z950 84),(R Z5459 u38 38),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1768,(R Z7085 u28 28),Z1768,Z1768⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z306 7),(R Z4627 u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5657 u38 38) u50 50) u100 100),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2010 71),Z7276,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3372⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z5029 u78 78),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1389,(R Z6733 u68 68),Z1389,Z1389⟩,⟨(R u126 Z2377 126),(R Z7741 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3614⟩,⟨⟨(R u71 Z746 71),(R Z5318 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1598,(R Z6857 u68 68),Z1598,Z1598⟩,Z2620,(R (R Z4055 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4431,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z5493,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1822,(R Z7135 u28 28),Z1822,Z1822⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4927 u22 22) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),(R Z5692 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7375,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3430⟩,⟨⟨(R u12 Z551 12),(R Z5203 u22 22),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6751 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2427,(R Z7767 u28 28),Z2427,Z2427⟩,Z3666⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z5357 u50 50) u100 100),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1637,Z6887,Z1637,Z1637⟩,Z2659,(R Z4095 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4492 u50 50) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R Z5552 u107 107),Z1108,Z1108⟩,⟨(R u117 Z1900 117),Z7170,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4952 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1320,(R Z5762 u50 50),Z1320,Z1320⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7461,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3488⟩,⟨⟨(R Z646 u78 78),(R (R Z5235 u22 22) u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1499 u125 125),(R Z6782 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2476 u44 44) u46 46),Z7801,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3741⟩,⟨⟨(R u65 Z849 65),(R Z5389 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1658,Z6924,Z1658,Z1658⟩,(R u117 Z2764 117),(R Z4216 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4559,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5603 u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1973 u118 118),(R Z7248 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3318⟩,⟨⟨(R u65 Z430 65),(R (R Z4992 u78 78) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5818,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z7592 u28 28),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3564⟩,⟨⟨(R u7 Z707 7),(R (R Z5271 u22 22) u50 50),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1579,(R (R Z6829 u28 28) u68 68),Z1579,Z1579⟩,(R u121 (R u117 Z2538 117) 121),Z3837⟩,⟨⟨(R u84 Z904 84),Z5430,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1712,Z7047,Z1712,Z1712⟩,(R Z2876 u120 120),Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4383,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),(R Z5467 u50 50),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1787,Z7098,Z1787,Z1787⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z317 7),Z4648,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),(R (R Z5666 u50 50) u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2018 71),Z7292,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3378⟩,⟨⟨(R u12 Z499 12),(R (R Z5036 u50 50) u78 78),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1393,(R (R Z6738 u28 28) u68 68),Z1393,Z1393⟩,⟨(R u126 Z2388 126),(R Z7746 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3619⟩,⟨⟨Z754,Z5326,Z754,Z754⟩,⟨Z1603,(R Z6864 u68 68),Z1603,Z1603⟩,Z2635,(R Z4060 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4440,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u22 22),(R Z5509 u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1830,Z7143,Z1830,Z1830⟩,(R u124 (R u108 Z3114 108) 124)⟩,⟨⟨Z334,(R (R (R Z4931 u22 22) u50 50) u78 78),Z334,Z334⟩,⟨(R u121 Z1274 121),(R Z5709 u38 38),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2086 57),(R Z7424 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3439⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R (R Z5210 u22 22) u100 100),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1474,(R Z6757 u68 68),Z1474,Z1474⟩,⟨Z2437,Z7773,Z2437,Z2437⟩,Z3708⟩,⟨⟨(R Z809 u76 76),(R Z5365 u38 38),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1642,(R Z6891 u28 28),Z1642,Z1642⟩,Z2663,(R Z4102 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4515 u38 38),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,(R Z5566 u50 50),Z1119,Z1119⟩,⟨(R u117 Z1911 117),Z7179,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3257⟩,⟨⟨(R u71 Z370 71),(R Z4958 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1331,(R Z5778 u50 50),Z1331,Z1331⟩,⟨Z2171,Z7468,Z2171,Z2171⟩,Z3500⟩,⟨⟨Z651,(R Z5240 u22 22),Z651,Z651⟩,⟨(R u126 Z1539 126),(R Z6786 u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2485 108),Z7810,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3758⟩,⟨⟨(R u65 Z856 65),Z5396,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1675 1),Z6939,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4587,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1149 7),(R (R Z5619 u50 50) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,(R Z7254 u28 28),Z1977,Z1977⟩,Z3322⟩,⟨⟨(R u12 Z443 12),(R (R Z4997 u78 78) u100 100),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1372,Z5831,Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7647 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3572⟩,⟨⟨(R u7 Z716 7),(R (R Z5284 u22 22) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1583,(R (R Z6841 u28 28) u68 68),Z1583,Z1583⟩,(R u121 (R u117 Z2550 117) 121),Z3866⟩,⟨⟨Z915,Z5435,Z915,Z915⟩,⟨Z1746,(R Z7058 u28 28),Z1746,Z1746⟩,(R u56 Z2888 56),Z4318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25998 ok25998)
