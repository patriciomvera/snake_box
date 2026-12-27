import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s18702 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7231790284410349322248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 532533) (lf 7315742797) (lf 8486313016404165951532)) (node (node (lf 11879456909) (lf 7969759128750899150860) (lf 11879456909) (lf 11879456909)) (lf 7047012361) (lf 16712130743) (lf 8265006135112823734324)) (node (node (lf 14966841503) (lf 8781505954281794551846) (lf 14966841503) (lf 14966841503)) (lf 1761367) (lf 3441003) (lf 8265105215404137693238)) (node (lf 96768634470564) (lf 1843417) (lf 1080969472745799744) (lf 8486511192379956658252))) (node (node (node (lf 1409392645) (lf 7674584199774221926408) (lf 1409392645) (lf 1409392645)) (lf 4362592311) (lf 62129856913489) (lf 7896071249239915102252)) (node (node (lf 46732801187861) (lf 7674755343157132083220) (lf 46732801187861) (lf 46732801187861)) (lf 112163810721930) (lf 210014640652382) (lf 954862084163272756)) (node (node (lf 15235080355) (lf 8560289140584953397286) (lf 15235080355) (lf 15235080355)) (lf 1777753) (lf 3408249) (lf 1080963973644107830)) (node (lf 62126769446957) (lf 15168209060) (lf 1035951068658057312) (lf 1117009263874228308))) (node (node (node (lf 79174032212100) (lf 7231916385199915925512) (lf 79174032212100) (lf 79174032212100)) (lf 15235326147) (lf 1085498367650955440) (lf 8486457131592242069548)) (node (node (lf 7896026205551422750854) (lf 8781505945485701529622) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16040714439) (lf 3457353) (lf 8855446060660679245876)) (node (node (lf 819750800901554310) (lf 8560289146082511536176) (lf 819750800901554310) (lf 819750800901554310)) (lf 15101272277) (lf 3473791) (lf 9150539929242110165056)) (node (lf 12148170899) (lf 131407143297191) (lf 9150359765465805717532) (lf 8855446079352376918102))) (node (node (node (lf 1302673) (lf 7969885227341442498568) (lf 1302673) (lf 1302673)) (lf 6912925767) (lf 991349) (lf 1116987273641803820)) (node (node (lf 33537051025429) (lf 7969885242734605287460) (lf 33537051025429) (lf 33537051025429)) (lf 6107603027) (lf 3391835) (lf 9150449851752004452406)) (node (node (lf 1400875) (lf 8191291226307494019142) (lf 1400875) (lf 1400875)) (lf 123159531061404) (lf 98965107064884) (lf 8855473088855513284672)) (node (lf 4228309015) (lf 925801) (lf 7822284264148849655836) (lf 1080987063388291168)))) (node (node (node (node (lf 1335429) (lf 6493929528659879837704) (lf 1335429) (lf 1335429)) (lf 12819194011) (lf 7315497005) (lf 7084369473998944649260)) (node (node (lf 14026940553) (lf 7969786150348663422988) (lf 14026940553) (lf 14026940553)) (lf 7047159877) (lf 2039929) (lf 9150449850652492824628)) (node (node (lf 1843357) (lf 8560172046994641551398) (lf 1843357) (lf 1843357)) (lf 103367511432038939215151174) (lf 3408241) (lf 1008906378532306998)) (node (lf 11879702699) (lf 7181459523) (lf 1117004867103031372) (lf 1035940071595622476))) (node (node (node (lf 13221568645) (lf 6272640657369000624136) (lf 13221568645) (lf 13221568645)) (lf 106115691372703) (lf 13577312605488510992464) (lf 864785693569187884)) (node (node (lf 117110136283283) (lf 7010501420816051503126) (lf 117110136283283) (lf 117110136283283)) (lf 12249124496039062568972) (lf 3482023) (lf 8265105214304626065460)) (node (node (lf 99517413499043) (lf 8560226092389193351210) (lf 99517413499043) (lf 99517413499043)) (lf 6510288983) (lf 3506553) (lf 918839883140268096)) (node (lf 132504104607917) (lf 57731273252903) (lf 1117015860944044043) (lf 9150593983432754987092))) (node (node (node (lf 1269899) (lf 8560081958509419560968) (lf 1269899) (lf 1269899)) (lf 14161633475) (lf 974947) (lf 1008900880974168108)) (node (node (lf 1237129) (lf 8191120065332397817882) (lf 1237129) (lf 1237129)) (lf 7583965261) (lf 3490125) (lf 9150620987438333214772)) (node (node (lf 8486322024707295297670) (lf 8560262132181328658494) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 52232909840411) (lf 1035913685262712860) (lf 8855401031261475225664)) (node (lf 1466531) (lf 8781695141208057757862) (lf 8264952078723155656732) (lf 1035951066443415642))) (node (node (node (lf 1433739) (lf 8560199052099731406856) (lf 1433739) (lf 1433739)) (lf 1035941177349128326) (lf 991351) (lf 7822239241346715402292)) (node (node (lf 1286299) (lf 8560054953404329705510) (lf 1286299) (lf 1286299)) (lf 14295916691) (lf 3375457) (lf 8486421108292781178934)) (node (node (lf 1417261) (lf 8560289158177139441734) (lf 1417261) (lf 1417261)) (lf 6510338135) (lf 864791193073483830) (lf 9150666030031676768320)) (node (lf 855784546461073558) (lf 136905372803303) (lf 963856088204754972) (lf 1117019159479009382)))) (node (node (node (node (lf 1335431) (lf 7969669054559328321544) (lf 1335431) (lf 1335431)) (lf 11946770586) (lf 7584211047) (lf 819749696221659180)) (node (node (lf 1812111379) (lf 7674755338759085572108) (lf 1812111379) (lf 1812111379)) (lf 5973352457) (lf 16712122600) (lf 8486421107193269551156)) (node (node (lf 1843393) (lf 8560181054193896308774) (lf 1843393) (lf 1843393)) (lf 135804250415303) (lf 3506545) (lf 1116992771199811638)) (node (lf 11745452199) (lf 1859747) (lf 1117009264881107028) (lf 9150666036628746534988))) (node (node (node (lf 11074183301) (lf 7305658325498614562824) (lf 11074183301) (lf 11074183301)) (lf 4362592317) (lf 13577312604388730732592) (lf 918828888023990316)) (node (node (lf 14295408773) (lf 7969741119849947774998) (lf 14295408773) (lf 14295408773)) (lf 936861435992506508) (lf 3277083) (lf 9150548929844295155764)) (node (node (lf 12148121765) (lf 7969876242132420296752) (lf 12148121765) (lf 12148121765)) (lf 66526963769429) (lf 3416479) (lf 8855355995265201438784)) (node (lf 1080961229026328720) (lf 108203214755541699262988326) (lf 1117019160754192486) (lf 1117009263874359380))) (node (node (node (lf 80999653353768227677749252) (lf 7969849198544423469064) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 5704884293) (lf 13651122103079349665842) (lf 1116987273641672748)) (node (node (lf 1777813) (lf 7010510435711887654948) (lf 1777813) (lf 1777813)) (lf 132505178579089) (lf 3473749) (lf 7527136373262611120182)) (node (node (lf 319497) (lf 8191246189211708604484) (lf 319497) (lf 319497)) (lf 1558297154224209946) (lf 1116987274916986924) (lf 105560230543424)) (node (lf 3557072917) (lf 1908841) (lf 7822239228152575868956) (lf 126450951569498))) (node (node (node (lf 1695879) (lf 8781587002582412951560) (lf 1695879) (lf 1695879)) (lf 5973270597) (lf 974951) (lf 8486322028001467220020)) (node (node (lf 6375596059) (lf 7674638259462424887334) (lf 6375596059) (lf 6375596059)) (lf 1744981) (lf 3514795) (lf 7896161326730020814902)) (node (node (lf 33538124898317) (lf 8560262142076933308496) (lf 33538124898317) (lf 33538124898317)) (lf 123160269340830) (lf 1008906381149601846) (lf 9150539935839179931724)) (node (lf 1107989974220062870) (lf 61030076604459) (lf 1035913683316555804) (lf 936825696159399948)))) (node (node (node (node (lf 1335443) (lf 6125012661583527231496) (lf 1335443) (lf 1335443)) (lf 4094074925) (lf 131957436039342) (lf 8855256905078282829868)) (node (node (lf 10403111059) (lf 8560036929110215540756) (lf 10403111059) (lf 10403111059)) (lf 12101532535097922191368) (lf 892989) (lf 7896161325630509187124)) (node (node (lf 12013838499) (lf 8191291208715307974694) (lf 12013838499) (lf 12013838499)) (lf 9076798002144061571222) (lf 3473779) (lf 9150593966940080570422)) (node (lf 16040583343) (lf 15637979301) (lf 1035945571099918422) (lf 9150548947436481200212))) (node (node (node (lf 1237127) (lf 8191102041038283653128) (lf 1237127) (lf 1237127)) (lf 12953567408) (lf 132506789224625) (lf 8855355984270085161004)) (node (node (lf 12282159251) (lf 8560081966206000955414) (lf 12282159251) (lf 12282159251)) (lf 13893198023) (lf 3522869) (lf 1080962874132348980)) (node (node (lf 1368103) (lf 8781587024572645507120) (lf 1368103) (lf 1368103)) (lf 14564384981) (lf 3359103) (lf 8265096213702441074752)) (node (lf 3691421747) (lf 131407277777095) (lf 1117024658312331376) (lf 1080981565830021206))) (node (node (node (lf 7527046286980976582794) (lf 7969876220142187741192) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 13758931077) (lf 1859795) (lf 9150593961442522431532)) (node (node (lf 10404098780955983101962) (lf 8560036937906308562980) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1080987069898670224) (lf 3424599) (lf 8265006136212335362102)) (node (node (lf 860197) (lf 8191291225207982391364) (lf 860197) (lf 860197)) (lf 1843357) (lf 963869285364187188) (lf 1008911876761583680)) (node (lf 12148162708) (lf 8121032807) (lf 819740901202378780) (lf 136347495776346))) (node (node (node (lf 7600842271574581133446) (lf 8781695088973470040072) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 7047094343) (lf 7986798647) (lf 7527136372163099492404)) (node (node (lf 1826975) (lf 8781442903887011250214) (lf 1826975) (lf 1826975)) (lf 12544308436063486509076) (lf 3457383) (lf 954863183674900534)) (node (node (lf 97318390292645) (lf 8781695128555888640080) (lf 97318390292645) (lf 97318390292645)) (lf 1585320401457315920) (lf 1116992772475125814) (lf 1035940071327088716)) (node (lf 8120623157) (lf 13355938164705535279146) (lf 7527082324569524437036) (lf 6124949611188743929864))))) (node (node (node (node (node (lf 1106053) (lf 7305577260705321746440) (lf 1106053) (lf 1106053)) (lf 8120705077) (lf 7315742765) (lf 810742498040643628)) (node (node (lf 14026940557) (lf 8191120057635816423436) (lf 14026940557) (lf 14026940557)) (lf 5973352517) (lf 16577781975) (lf 8486367063997741006900)) (node (node (lf 1581215) (lf 7305793449980110340134) (lf 1581215) (lf 1581215)) (lf 48934106488855) (lf 3457387) (lf 8486466144289054965814)) (node (lf 96768634470540) (lf 1843409) (lf 1116998269764829248) (lf 1008918473831350348))) (node (node (node (lf 9463472261) (lf 7969732104954111623176) (lf 9463472261) (lf 9463472261)) (lf 12953575607) (lf 62129856913457) (lf 864785692495446060)) (node (node (lf 10182836931262867980292) (lf 8191264177221939052564) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 113263322349706) (lf 210014640652350) (lf 8855392017465150701620)) (node (node (lf 8338730055520019054755) (lf 8781695105466144456742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 53332287348821) (lf 3424633) (lf 1116992771199942710)) (node (lf 7583834161) (lf 15570862244) (lf 1080987064931844192) (lf 8486511196778003169364))) (node (node (node (lf 106507) (lf 7305703361494888349704) (lf 106507) (lf 106507)) (lf 13624729795) (lf 132506722107568) (lf 954857686116761644)) (node (node (lf 1237141) (lf 8191246163922941165590) (lf 1237141) (lf 1237141)) (lf 16040845519) (lf 3391821) (lf 9150593965840568942644)) (node (node (lf 1035923583015338118) (lf 7305793463174249873470) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16711885013) (lf 3506559) (lf 963875879414054976)) (node (lf 1499315) (lf 135805189808295) (lf 6715425576528734748700) (lf 9150593984532266614870))) (node (node (node (lf 1433745) (lf 8191246156226359771144) (lf 1433745) (lf 1433745)) (lf 127008023044291) (lf 958549) (lf 9150666019036560490540)) (node (node (lf 33537050976269) (lf 7969930278730879074340) (lf 33537050976269) (lf 33537050976269)) (lf 6107619411) (lf 3440987) (lf 7822338321638029361206)) (node (node (lf 11611234467) (lf 8560226107782356140102) (lf 11611234467) (lf 11611234467)) (lf 1826911) (lf 98965375500340) (lf 9150620994035402981440)) (node (lf 3691307031) (lf 991337) (lf 864776897476165660) (lf 1117015860944126048)))) (node (node (node (node (lf 1597573) (lf 7010438362724686807048) (lf 1597573) (lf 1597573)) (lf 12752142506) (lf 1957999) (lf 7527091331768779194412)) (node (node (lf 1450129) (lf 8560081960708442816524) (lf 1450129) (lf 1450129)) (lf 5973254153) (lf 13872496543863466164312) (lf 7822338320538517733428)) (node (node (lf 15101075613) (lf 7674737338654227218470) (lf 15101075613) (lf 15101075613)) (lf 103367511432038939215151126) (lf 3441009) (lf 1035927976699183158)) (node (lf 11879702695) (lf 7181459491) (lf 963886877550231636) (lf 8855473095452583051340))) (node (node (node (lf 10000375941) (lf 6494001586253917896712) (lf 10000375941) (lf 10000375941)) (lf 12819292319) (lf 13577312605488510992432) (lf 8855301941074556616748)) (node (node (lf 12147990677) (lf 8560027923010472411158) (lf 12147990677) (lf 12147990677)) (lf 12249124497688531337228) (lf 3514795) (lf 8486466143189543338036)) (node (node (lf 11611185315) (lf 8560262121186212380714) (lf 11611185315) (lf 11611185315)) (lf 66526963769431) (lf 3539321) (lf 8265060184905422045248)) (node (lf 132504104607889) (lf 61029808136231) (lf 1117015862219309152) (lf 1035944469642133588))) (node (node (node (lf 1400971) (lf 8781442887394336833544) (lf 1400971) (lf 1400971)) (lf 15235375299) (lf 974931) (lf 1035922479141044268)) (node (node (lf 1777815) (lf 7969849208440028119066) (lf 1777815) (lf 1777815)) (lf 62128917192781) (lf 3375445) (lf 1080962874132480052)) (node (node (lf 319525) (lf 8781695118660283990078) (lf 319525) (lf 319525)) (lf 50033349713947) (lf 1116978478555529244) (lf 9150548936441364922432)) (node (lf 1466515) (lf 9076843046387410583718) (lf 810733701947621404) (lf 123152416637018))) (node (node (node (lf 1695883) (lf 7969930263337716285448) (lf 1695883) (lf 1695883)) (lf 1035945575395639430) (lf 8121147495) (lf 7896026217641687826484)) (node (node (lf 10537361557) (lf 7010555472807673069606) (lf 10537361557) (lf 10537361557)) (lf 14430134467) (lf 3408225) (lf 918834386655871030)) (node (node (lf 26941055131685) (lf 7969930299621600002122) (lf 26941055131685) (lf 26941055131685)) (lf 6376087639) (lf 954863185621057590) (lf 8265096220299510841420)) (node (lf 1107989974220161190) (lf 16712081641) (lf 8486466129995403804700) (lf 9150666050922397696102)))) (node (node (node (node (lf 1204363) (lf 8191029983444245594120) (lf 1204363) (lf 1204363)) (lf 4362575925) (lf 7449960551) (lf 8264961094718503436332)) (node (node (lf 10403094675) (lf 8191264172823892541452) (lf 10403094675) (lf 10403094675)) (lf 7047094281) (lf 16712122584) (lf 918833287144243252)) (node (node (lf 1008911880251736208) (lf 8781541983078813581350) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 135804250415255) (lf 3359091) (lf 8486511180285328752694)) (node (lf 12819226795) (lf 15504007363) (lf 1117009265149542484) (lf 8265105231896812109908))) (node (node (node (lf 13221666949) (lf 7453232278088559411208) (lf 13221666949) (lf 13221666949)) (lf 4362592305) (lf 132507192074449) (lf 8265060173910305767468)) (node (node (lf 14295670933) (lf 8191102048734865047574) (lf 14295670933) (lf 14295670933)) (lf 14027448519) (lf 3440925) (lf 1008905279020679220)) (node (node (lf 11611185285) (lf 7674737344151785357360) (lf 11611185285) (lf 11611185285)) (lf 8120901717) (lf 3441021) (lf 9150503900445091135552)) (node (lf 1080969475564880016) (lf 108203214782563847118569510) (lf 131950724382826) (lf 9150666041026793046100))) (node (node (node (lf 6346382602072256233604) (lf 8560145008904202862600) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 13758931139) (lf 2023651) (lf 8486511174787770613804)) (node (node (lf 14563844233) (lf 7305658340891777351716) (lf 14563844233) (lf 14563844233)) (lf 1080987069898670284) (lf 3490133) (lf 7822284278442500816950)) (node (node (lf 860199) (lf 8560181070686570725444) (lf 860199) (lf 860199)) (lf 1558295504352788506) (lf 819754097288069172) (lf 1080969471202115648)) (node (lf 93091568025196665124454420) (lf 66528037642343) (lf 7896026204447548293148) (lf 1080990361923141722))) (node (node (node (lf 1433759) (lf 8191327221019652587528) (lf 1433759) (lf 1433759)) (lf 7047012421) (lf 974935) (lf 819754095341912116)) (node (node (lf 1302683) (lf 7969786164642314584102) (lf 1302683) (lf 1302683)) (lf 12544308436063486623812) (lf 3359079) (lf 954863182601158710)) (node (node (lf 26941055082509) (lf 8781623070961850581072) (lf 26941055082509) (lf 26941055082509)) (lf 123160269275294) (lf 1035927978913873974) (lf 8265105227498765598796)) (node (lf 9076653868811560468630) (lf 58830516477995) (lf 8855473069064303984668) (lf 999876090942701580)))) (node (node (node (node (lf 1597587) (lf 6125057697579801018376) (lf 1597587) (lf 1597587)) (lf 4094074909) (lf 1080995317645164718) (lf 9150404810258172526636)) (node (node (lf 12013723795) (lf 8191120062033862934548) (lf 12013723795) (lf 12013723795)) (lf 1663051) (lf 208914994790460) (lf 954862083089530932)) (node (node (lf 15235063971) (lf 8560226090190170095654) (lf 15235063971) (lf 15235063971)) (lf 9076770979996205891734) (lf 3506547) (lf 1035927976967716918)) (node (lf 1450033) (lf 15571108036) (lf 1117010364392734806) (lf 1008922871206723668))) (node (node (node (lf 1368199) (lf 8560036922513145774088) (lf 1368199) (lf 1368199)) (lf 13356277955) (lf 132507124957392) (lf 9150503889449974857772)) (node (node (lf 12282224791) (lf 7305766419586253045782) (lf 12282224791) (lf 12282224791)) (lf 14966972619) (lf 3522881) (lf 1116991671688183860)) (node (node (lf 6912663591) (lf 8191327243009885143088) (lf 6912663591) (lf 6912663591)) (lf 136904298930391) (lf 3383707) (lf 8486457142587358347328)) (node (lf 12282405043) (lf 135805324288199) (lf 6641602571436743295004) (lf 1117010363385856086))) (node (node (node (lf 7527046286980775231620) (lf 8191237149027105013768) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 14295801989) (lf 1859763) (lf 1035922479409578028)) (node (node (lf 711654513434574986) (lf 7969759141945038684196) (lf 711654513434574986) (lf 711654513434574986)) (lf 1080987069898653840) (lf 3473751) (lf 8486367065097252634678)) (node (node (lf 401417) (lf 8560226106682844512324) (lf 401417) (lf 401417)) (lf 1745101) (lf 98965106933812) (lf 8855446067257749012544)) (node (lf 99517749035156) (lf 8121032807) (lf 8855256896282189807644) (lf 1035951066711900256))) (node (node (node (lf 1140957193) (lf 7453151215494289850380) (lf 1140957193) (lf 1140957193)) (lf 5436399625) (lf 7986667575) (lf 7822284277342989189172)) (node (node (lf 10671579287) (lf 7305766428382346068006) (lf 10671579287) (lf 10671579287)) (lf 14564368581) (lf 3506535) (lf 8855392018564662329398)) (node (node (lf 95119232770189) (lf 8560289168072744091736) (lf 95119232770189) (lf 95119232770189)) (lf 193520556818520) (lf 963875882433953856) (lf 112157300310092)) (node (lf 532535) (lf 13355929156955920744490) (lf 7822230229749414133804) (lf 7969624018563054534664))))) (node (node (node (node (node (lf 1138821) (lf 6051207670890045292552) (lf 1138821) (lf 1138821)) (lf 991285) (lf 7584194637) (lf 8855247897879028072492)) (node (node (lf 1187977) (lf 7305703363693911605260) (lf 1187977) (lf 1187977)) (lf 7047094341) (lf 16577781943) (lf 864790091615698996)) (node (node (lf 1843359) (lf 7674728331454972461094) (lf 1843359) (lf 1843359)) (lf 47834326425623) (lf 3285391) (lf 8855401025763917086774)) (node (lf 95119165653132) (lf 1859683) (lf 1116998270033264704) (lf 8855446073854818779212))) (node (node (node (lf 10000343173) (lf 8191093033839028895752) (lf 10000343173) (lf 10000343173)) (lf 12953575599) (lf 62129856716849) (lf 8265006130714777223212)) (node (node (lf 12147925139) (lf 8191327227616722354196) (lf 12147925139) (lf 12147925139)) (lf 1679437) (lf 210014640521278) (lf 9150539922645040398388)) (node (node (lf 1351717) (lf 7969786166841337839658) (lf 1351717) (lf 1351717)) (lf 5973401685) (lf 3449251) (lf 9150666024534118629430)) (node (lf 132504104607919) (lf 61029942616135) (lf 1117015860944044039) (lf 1008922871877861460))) (node (node (node (lf 221195) (lf 7674638242969750470664) (lf 221195) (lf 221195)) (lf 14161600707) (lf 974965) (lf 9150539918246993887276)) (node (node (lf 10134659209) (lf 8191327228716233981974) (lf 10134659209) (lf 10134659209)) (lf 1712209) (lf 3440973) (lf 1035926877456089140)) (node (node (lf 1035927981061849222) (lf 7969876249829001691198) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16711950553) (lf 810733703893778460) (lf 8265105220901695832128)) (node (lf 12282388643) (lf 9076870068535266394310) (lf 7084360458003596869660) (lf 8855473100950141190230))) (node (node (node (lf 1695889) (lf 8560181037701221892104) (lf 1695889) (lf 1695889)) (lf 127008023109831) (lf 958517) (lf 7084369478396991160372)) (node (node (lf 1279055281468375052) (lf 8191327236412815376420) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 14430150867) (lf 3473755) (lf 7896125297933001785398)) (node (node (lf 11745452195) (lf 8191327255104513048646) (lf 11745452195) (lf 11745452195)) (lf 53332690034775) (lf 1116991672695062580) (lf 1080969471202246720)) (node (lf 34638307581975) (lf 16175145191) (lf 9150449837458353291292) (lf 9150666047623862812768)))) (node (node (node (node (lf 1138823) (lf 7305586267904576503816) (lf 1138823) (lf 1138823)) (lf 12752142490) (lf 62129856929895) (lf 7822239236948668891180)) (node (node (lf 1712273) (lf 7969849200743446724620) (lf 1712273) (lf 1712273)) (lf 7046995977) (lf 136905775456473) (lf 918833286070501428)) (node (node (lf 1581201) (lf 7969885243834116915238) (lf 1581201) (lf 1581201)) (lf 103367511432038939215052822) (lf 3457393) (lf 100062672404534)) (node (lf 12819243183) (lf 1892579) (lf 1008922873824018516) (lf 1080976068272013388))) (node (node (node (lf 11074117765) (lf 7010510420318724866056) (lf 11074117765) (lf 11074117765)) (lf 864796144030826654) (lf 13577312605488510795824) (lf 9150449846254446313516)) (node (node (lf 14295474325) (lf 6494001593950499291158) (lf 14295474325) (lf 14295474325)) (lf 14027432139) (lf 3244301) (lf 963869283418030132)) (node (node (lf 12148056227) (lf 8560145030894435418160) (lf 12148056227) (lf 12148056227)) (lf 8120901719) (lf 3375485) (lf 8486421113790339317824)) (node (lf 864788446912544912) (lf 108203214782563847118798918) (lf 126453166194790) (lf 8855473099850629562452))) (node (node (node (lf 1663115) (lf 7231979435594699227144) (lf 1663115) (lf 1663115)) (lf 8338874188302428700867) (lf 811091) (lf 94565114265644)) (node (node (lf 14563860617) (lf 7674755346455666966554) (lf 14563860617) (lf 14563860617)) (lf 7584096337) (lf 3391829) (lf 1116991671688314932)) (node (node (lf 401447) (lf 7674737355146901635140) (lf 401447) (lf 401447)) (lf 1558297154224275530) (lf 1116978478823964700) (lf 1008911876090445888)) (node (lf 1482805) (lf 9076870068535266164902) (lf 9150395794262824747036) (lf 1080987063388209242))) (node (node (node (lf 1302663) (lf 8191291192222633558024) (lf 1302663) (lf 1302663)) (lf 1035945575865442438) (lf 8121147479) (lf 819754094268170292)) (node (node (lf 10537312397) (lf 7231916401692590342182) (lf 10537312397) (lf 10537312397)) (lf 14430134419) (lf 3440993) (lf 8855355989767643299894)) (node (node (lf 26941055131661) (lf 8560262138778398425162) (lf 26941055131661) (lf 26941055131661)) (lf 123160269340878) (lf 963870384875814966) (lf 8486457149184428113996)) (node (lf 1107989974220161174) (lf 136355549880550) (lf 1035913683048022044) (lf 1117024657037197418)))) (node (node (node (node (lf 1335435) (lf 8559964864919107715080) (lf 1335435) (lf 1335435)) (lf 4362575917) (lf 131957436235982) (lf 8486322023603420708908)) (node (node (lf 12013707411) (lf 7969930265536739541004) (lf 12013707411) (lf 12013707411)) (lf 7047159817) (lf 136905708339416) (lf 8855355988668131672116)) (node (node (lf 11208532131) (lf 8560199068592405823526) (lf 11208532131) (lf 11208532131)) (lf 9076798002144061571270) (lf 3391859) (lf 1008906379203444790)) (node (lf 12819226791) (lf 15504007331) (lf 117656804606038) (lf 8486466160781729382484))) (node (node (node (lf 13221798021) (lf 7674593206973476683784) (lf 13221798021) (lf 13221798021)) (lf 1441187619047702576) (lf 132507192074417) (lf 8486421102795223040044)) (node (node (lf 7822230220957683957892) (lf 8560036930209727168534) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 14966989007) (lf 3391789) (lf 1035926877187555380)) (node (node (lf 12148056197) (lf 7969930285327948841008) (lf 12148056197) (lf 12148056197)) (lf 8120967257) (lf 3473789) (lf 7896161332227578953792)) (node (lf 1080969475564863632) (lf 128108608643239) (lf 136348770959466) (lf 1035945568885227606))) (node (node (node (lf 7526974222789667537028) (lf 7305793433487435923464) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 14295802051) (lf 2023635) (lf 1008900881645305900)) (node (node (lf 118757323341960) (lf 7674593222366639472676) (lf 118757323341960) (lf 118757323341960)) (lf 1008921229322190992) (lf 3539285) (lf 7896071254737473241142)) (node (node (lf 401445) (lf 7674755369545411149892) (lf 401445) (lf 401445)) (lf 1843413) (lf 864790093561856052) (lf 1116998268757950528)) (node (lf 99517816152213) (lf 7584161895) (lf 8264961085922410414108) (lf 1117019159478976602))) (node (node (node (lf 1695903) (lf 8560262102494514708488) (lf 1695903) (lf 1695903)) (lf 4765294601) (lf 974903) (lf 8855256909476329340980)) (node (node (lf 1302679) (lf 8191147093527231856678) (lf 1302679) (lf 1302679)) (lf 12544308436063486623764) (lf 3408231) (lf 8265096208204882935862)) (node (node (lf 90673421238059478307651620) (lf 8560289163674697580624) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1008928926440472734) (lf 1080963975187660854) (lf 8486466156383682871372)) (node (lf 4362526773) (lf 13355938164705535475786) (lf 6715425585324827770924) (lf 936845487368699952)))) (node (node (node (node (lf 1597603) (lf 6493992579054663139336) (lf 1597603) (lf 1597603)) (lf 4094009373) (lf 131407076245678) (lf 7527136367765052981292)) (node (node (lf 1220629) (lf 7969849205141493235732) (lf 1220629) (lf 1220629)) (lf 58829979623499) (lf 7986864223) (lf 8265096207105371308084)) (node (node (lf 11476983971) (lf 8781587019075087368230) (lf 11476983971) (lf 11476983971)) (lf 9076798002144061472918) (lf 3252619) (lf 8855473083357955145782)) (node (lf 4362477613) (lf 15571108004) (lf 136348502523994) (lf 116555346821204))) (node (node (node (lf 1630343) (lf 8781397851398063046664) (lf 1630343) (lf 1630343)) (lf 13624713411) (lf 132507124957360) (lf 954857685043019820)) (node (node (lf 14429905047) (lf 8191210135125922136086) (lf 14429905047) (lf 14429905047)) (lf 16040714443) (lf 3547567) (lf 8486511179185817124916)) (node (node (lf 100617059360931) (lf 8560262124484747264048) (lf 100617059360931) (lf 100617059360931)) (lf 15101272279) (lf 3408255) (lf 954868681233039424)) (node (lf 1482931) (lf 128108608413863) (lf 6715389547731715719196) (lf 8486511197877514797142))) (node (node (node (lf 1187979) (lf 8560172030501967134728) (lf 1187979) (lf 1187979)) (lf 954875284410613892) (lf 1728691) (lf 8855473077860397006892)) (node (node (lf 1286173) (lf 7969786163542802956324) (lf 1286173) (lf 1286173)) (lf 1728595) (lf 3490135) (lf 864791191127326774)) (node (node (lf 860209) (lf 8560262135479863541828) (lf 860209) (lf 860209)) (lf 1745053) (lf 1008905281637974068) (lf 9150593972437638709312)) (node (lf 12148048020) (lf 860263) (lf 9150404801462079504412) (lf 8855473106447699329120))) (node (node (node (lf 9731940489) (lf 7969732107153134878732) (lf 9731940489) (lf 9731940489)) (lf 7047159879) (lf 16712130791) (lf 7896071253637961613364)) (node (node (lf 12819095707) (lf 8191210143922015158310) (lf 12819095707) (lf 12819095707)) (lf 14295802005) (lf 3359083) (lf 9150539923744552026166)) (node (node (lf 97318390243469) (lf 8781695132953935151192) (lf 97318390243469) (lf 97318390243469)) (lf 193520556818512) (lf 105562176700480) (lf 1080976068271882316)) (node (lf 8120705079) (lf 13355938164155175485482) (lf 810742496966901804) (lf 8559919828922833928200))))) (node (node (node (node (node (lf 1204357) (lf 6124994647185017716744) (lf 1204357) (lf 1204357)) (lf 991297) (lf 7584194605) (lf 9150395803058917769260)) (node (node (lf 11879456905) (lf 7674638245168773726220) (lf 11879456905) (lf 11879456905)) (lf 5436383241) (lf 16577650871) (lf 8855301945472603127860)) (node (node (lf 1581213) (lf 7969876236634862157862) (lf 1581213) (lf 1581213)) (lf 52232641372183) (lf 3375473) (lf 9150548930943806783542)) (node (lf 96768634421388) (lf 7181492323) (lf 1117004866834595916) (lf 9150593979034708475980))) (node (node (node (lf 11074084997) (lf 8560027915313891016712) (lf 11074084997) (lf 11074084997)) (lf 12953575583) (lf 62129454063665) (lf 8486367059599694495788)) (node (node (lf 14295408787) (lf 6125057705276382412822) (lf 14295408787) (lf 14295408787)) (lf 12249124497688531386436) (lf 3260675) (lf 963869282344288308)) (node (node (lf 3557138469) (lf 8191264189316566958122) (lf 3557138469) (lf 3557138469)) (lf 66526426882133) (lf 3473785) (lf 7822338327135587500096)) (node (lf 106114751766673) (lf 61029942616103) (lf 1117015861950873696) (lf 8855446078252865290324))) (node (node (node (lf 1155211) (lf 7969786148149640167432) (lf 1155211) (lf 1155211)) (lf 15235342531) (lf 958547) (lf 963864884297777196)) (node (node (lf 14563860629) (lf 8560036932408750424090) (lf 14563860629) (lf 14563860629)) (lf 6510223437) (lf 3457357) (lf 8855473082258443518004)) (node (node (lf 1035927981531652230) (lf 7969885257028256448574) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1117015867454570708) (lf 864776899422322716) (lf 8486466149786613104704)) (node (lf 12282388627) (lf 9076870068535266394278) (lf 7822230220953321111580) (lf 9150666042126304673878))) (node (node (node (lf 1302667) (lf 8781541966586139164680) (lf 1302667) (lf 1302667)) (lf 963883583311200390) (lf 2023543) (lf 7527091336166825705524)) (node (node (lf 10537361557) (lf 8560289139485441769508) (lf 10537361557) (lf 10537361557)) (lf 14295916739) (lf 3490139) (lf 8265060179407863906358)) (node (node (lf 783720904639398026) (lf 8560262136579375169606) (lf 783720904639398026) (lf 783720904639398026)) (lf 6510338139) (lf 1116991672963498036) (lf 1116998268758081600)) (node (lf 105015642841239) (lf 16712016103) (lf 8486421093999130017820) (lf 1080990361923174502)))) (node (node (node (node (lf 1204359) (lf 7674521149379438624776) (lf 1204359) (lf 1204359)) (lf 12752076954) (lf 7584211051) (lf 7896026213243641315372)) (node (node (lf 14027202705) (lf 7969885229540465754124) (lf 14027202705) (lf 14027202705)) (lf 7047159889) (lf 136905708339416) (lf 8265060178308352278580)) (node (node (lf 1843345) (lf 8191246172719034187814) (lf 1843345) (lf 1843345)) (lf 119311441748167) (lf 3482023) (lf 1080963973643976758)) (node (lf 16040468655) (lf 1859779) (lf 1035944471588290644) (lf 1117004865827848268))) (node (node (node (lf 13221601413) (lf 7231871349203642138632) (lf 13221601413) (lf 13221601413)) (lf 1581121) (lf 13577312605488242360368) (lf 7822338316140471222316)) (node (node (lf 12147925125) (lf 7305658333195195957270) (lf 12147925125) (lf 12147925125)) (lf 14027432133) (lf 3227925) (lf 8855401024664405458996)) (node (node (lf 99517413499013) (lf 7674728336952530599984) (lf 99517413499013) (lf 99517413499013)) (lf 6510288981) (lf 3391869) (lf 918839884214009920)) (node (lf 1080969475564880044) (lf 108203214782563847118798886) (lf 1117019160485757030) (lf 1080980466318524500))) (node (node (node (lf 42334217805837) (lf 7305766411889671651336) (lf 42334217805837) (lf 42334217805837)) (lf 1613893) (lf 811059) (lf 1080958476085837868)) (node (node (lf 1220745) (lf 6494001601647080685604) (lf 1220745) (lf 1220745)) (lf 132505178595533) (lf 3424597) (lf 9150666023434607001652)) (node (node (lf 3288653833) (lf 7969885260326791331908) (lf 3288653833) (lf 3288653833)) (lf 1558297154224275482) (lf 864785695515344940) (lf 1035933474257322048)) (node (lf 4094074901) (lf 9076870067985174806694) (lf 7084369465202851627036) (lf 1117015860944044122))) (node (node (node (lf 1433735) (lf 8560226073697495678984) (lf 1433735) (lf 1433735)) (lf 5436399685) (lf 8121147447) (lf 8264961099116549947444)) (node (node (lf 1286285) (lf 7305703377987562766374) (lf 1286285) (lf 1286285)) (lf 963886882651390098) (lf 3490145) (lf 9150503894947532996662)) (node (node (lf 24741897609229) (lf 8191327260602071187536) (lf 24741897609229) (lf 24741897609229)) (lf 1008928926440472734) (lf 100064618561590) (lf 954875278302806092)) (node (lf 1107986125593821334) (lf 61030076801099) (lf 8486511165991677591580) (lf 792710508083281932)))) (node (node (node (node (lf 1597579) (lf 8781325793804024987656) (lf 1597579) (lf 1597579)) (lf 4362575901) (lf 131957436235950) (lf 819749697295401004)) (node (node (lf 14161191059) (lf 8560226075896518934540) (lf 14161191059) (lf 14161191059)) (lf 12101532535098593296452) (lf 16712007896) (lf 9150503893848021368884)) (node (node (lf 11476967587) (lf 7969930279830390702118) (lf 11476967587) (lf 11476967587)) (lf 8191327264458147414166) (lf 3424627) (lf 8855446061760190873654)) (node (lf 16040452263) (lf 15638225061) (lf 1008923973335646294) (lf 963886875604074580))) (node (node (node (lf 1122439) (lf 7969741112153366380552) (lf 1122439) (lf 1122439)) (lf 12953575601) (lf 132507191877809) (lf 918828889097732140)) (node (node (lf 1237015) (lf 8781397859094644441110) (lf 1237015) (lf 1237015)) (lf 16040730831) (lf 3457325) (lf 98963160776756)) (node (node (lf 810742502000967812) (lf 8560226095687728234544) (lf 810742502000967812) (lf 810742502000967812)) (lf 136903762043093) (lf 3506557) (lf 954868680159297600)) (node (lf 1466419) (lf 135805726957799) (lf 1117024658043895920) (lf 117654858448982))) (node (node (node (lf 7527046280383705464964) (lf 7674728314962298044424) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 14295867589) (lf 2023603) (lf 8855446056262632734764)) (node (node (lf 1269787) (lf 8191102056431446442020) (lf 1269787) (lf 1269787)) (lf 1080978823360118928) (lf 3359063) (lf 864791190053584950)) (node (node (lf 303113) (lf 7969930296323065118788) (lf 303113) (lf 303113)) (lf 1843405) (lf 864790093830291508) (lf 8486511185782886891584)) (node (lf 12148162724) (lf 7584161895) (lf 8486322014807327686684) (lf 131948912394330))) (node (node (node (lf 1695919) (lf 8560289124092278980616) (lf 1695919) (lf 1695919)) (lf 5973352519) (lf 7986798679) (lf 9150404814656219037748)) (node (node (lf 1564831) (lf 8560081975002093977638) (lf 1564831) (lf 1564831)) (lf 12544308434414017740820) (lf 3424615) (lf 8486457137089800208438)) (node (node (lf 90673421238059478307602444) (lf 8781650092559614853200) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1843297) (lf 1116992772206690358) (lf 1008918473160212556)) (node (lf 450613) (lf 13355938164705535475754) (lf 7084360466799689891884) (lf 972891876573773904)))) (node (node (node (node (lf 7158066364012550996100) (lf 7305649318299359805448) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1564735) (lf 1974385) (lf 7822284272944942678060)) (node (node (lf 46732801122323) (lf 7305793440084505690132) (lf 46732801122323) (lf 46732801122323)) (lf 113813212455107) (lf 7449862207) (lf 8486457135990288580660)) (node (node (lf 12013854883) (lf 8191327237512327004198) (lf 12013854883) (lf 12013854883)) (lf 9076798001593970114710) (lf 3375481) (lf 9150620988537844842550)) (node (lf 7583703085) (lf 127558517031076) (lf 136348770959450) (lf 1080980466318393428))) (node (node (node (lf 1122313) (lf 8560054936911655288840) (lf 1122313) (lf 1122313)) (lf 14161584323) (lf 132507124760752) (lf 8265096202707324796972)) (node (node (lf 118209782145171) (lf 8560145016600784257046) (lf 118209782145171) (lf 118209782145171)) (lf 14966972615) (lf 3408201) (lf 1008905279691817012)) (node (node (lf 127005875298467) (lf 8781623053369664536624) (lf 127005875298467) (lf 127005875298467)) (lf 16711885015) (lf 3441023) (lf 8855392024062220468288)) (node (lf 12148170915) (lf 135805726941383) (lf 7084324429206577840156) (lf 1008923971389489238))) (node (node (node (lf 1187975) (lf 7674737322161552801800) (lf 1187975) (lf 1187975)) (lf 1630279) (lf 135255098540210) (lf 1080958476085968940)) (node (node (lf 15944730714125) (lf 7674737337554715590692) (lf 15944730714125) (lf 15944730714125)) (lf 5839167571) (lf 3359067) (lf 8855301946572114755638)) (node (node (lf 860169) (lf 7969930297422576746566) (lf 860169) (lf 860169)) (lf 1679517) (lf 1035926879402246196) (lf 1035933474525855808)) (node (lf 4228309031) (lf 8121098345) (lf 7527136358968959959068) (lf 9150621011627589025888))) (node (node (node (lf 1187981) (lf 8560036924712169029644) (lf 1187981) (lf 1187981)) (lf 5973270537) (lf 16712130775) (lf 864790090541957172)) (node (node (lf 12819095703) (lf 8560145025396877279270) (lf 12819095703) (lf 12819095703)) (lf 972894631594852500) (lf 3391851) (lf 963870381855916086)) (node (lf 792728653582860428) (lf 193520556769360) (lf 1035933476472012864) (lf 1117004865827717196)) (node (lf 991287) (lf 7584194667) (lf 8264952087519248678956) (lf 6124985639985762959368))))))
set_option maxRecDepth 524288 in
private def p18702 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100c20984c30a7a2aca55ac11502852ace23884a2956303dc03c4aaf81162ab607c807895570b041364aa98312059a553caa71092054447b4aa782ba05340ad883a8a7314e428f4aa58952149a551c4ef09352a86025819300f12a7e1c98a9d890a117a54dc06500c6106215cc0fb01320302121c2b9048513961fb821f02c2082a0dac4e70a861394281840f07ea112425041af836a018c0d74a998446070c1054a978a7a0e1c28a4a9585d21282549c2cd13892a461a28496951f0b2c4e248b183c222c2546c2df06460bd2541c2df150527b616f832306d227b417a4a8b86462a261b48993150f0dec542c4ef0a852a0e191899305ea2a06267853e94ff115c0ec4a7d8902291253dc13103ad29e604980da94ef0e6c12782f294eb064c1164243848609a2539c519095210c2538c3eb092d29be22d83a094db134c24d4a6b88fe124a534c36706f5299e0de821094cb0b7c26682f287f30ffc1fc4a6382620772530c0bd14bf121c18f4a5d890e07b252dc2e505fd08fe22c839d073600d411f825c94b3095c1d04a57890e02f40f643f9881e0fe252ac4cd06d2294e275837894a3121c05e83390631293e1c8801e949b0d9c1a84a4b899e0bd2524c1311365091e1c88246948f13f42964a4587d61242510ca210915290e26384e4948306f41054a3f835210fa51ec11702cd28ee127839a86a70b841a94a39800e04da253c3af09f2129a51bc02f00a928d604389b780520c7208dc45f0236091e1c7801e80af0d7c02b4245848e091422f49b5856609a229dc18d035914de22984908a6b0b0413445318376075a297c005063912be21c82d8895b08b40e18210844f089c03c40a3806a0972021c043014612bc2564525847609721b8c2c106e10906120823f08bd147650b84a08a37126c28bc4ef06f1143e264849a83e30b8412882f283d307a422b81f081b30f444db4051852226d2022c04501b1010e021805083a711940e942f988c60be217bc46305ed0bd623182f485e7118c17944f78a4a145a278c52509ed136629284d8898714c428d44bd8a62130a25ac531096912be28e84ae897712f425d44b9897a12e2277c4f109dd139e27884e689bb13c426e44d389e2134a264c4f10991140e287850289f3143c27c44c78a1e131a260c50f098113f629d84fc89e714ec279449b8a6e126a28dc52f0935146629a849a88a3146c22844a78a321142000c4a70001288e01d8a2293fb11fc4fe49c78096271a4cdc03d1335016e023805a80af011c02b414180760502150c04d0541052601d8148828b00ec0a241438076050a0a3c03b028d059e025816684d300f413440c18072030202ac04700a9014e023805280b3011c02c40db8092036a135c03d04d509b601e826c84cf00f4133448f88fa123a4d6c243135928ce1b486468083009c020434b8696144a03ec07d00460c72151c04d054528c601d818b00f128be03281b28a2b14c428a8450945b10e40d8417b805a05ec08b81369457045409b4a2980c206b2513c2e306ca0d3a505c03b141528961f38490942b011c040817d1429288e0c581409443126c29085310a5d0c5618f80cb062912ae25584d29417062c5054a1f85b60dea270c53109c1148e2928522943b13742788542899b14c42664a1b815607624c9c47306d21292282c07f0a0914b6296849a8a7314ec29c89f68a27114424d89930a2528662528a178936264c29c45338a66126a50ac02d00a5267e013899e9427009c18e4a0f84a60e6a282c04701da283a258c5050961284629e84ff8a6213fa507c02b00a5283601d8195141704540a04a098076065408a81428a1b10ac254c4a90a19281e23484a3130f261c2454a0586ce0de2501c00b003a04da500c029133d27fe19a82cd07be270a4fec3370925048608f812108bd12ae255852893f702f40f749f988d60f6424549f788d212924fac0ab13e127ce23b8261061127c60dd81d893bb126c1be89dd0a5d27be240849293db277c1bd49eb8236007a4f4c47f067e124a4f3c4750949279605589e3837a07624f0c37913bf13344eec53109d5276e0de89d98166076228bc51708a112ce25984cf8a4a133a4ebc3e913ab11f424849d38996137e29d84de891f0fa424749d1811606b24e7c45109c6149428b49cd8612132c26bc53b09ad272e106820f0392059a4e4c1ab034a01e24e3c19102cd271625084290a7214ec28349c3891627061bc82db8a46149427642d385a6019416d49bf88c60c9416f82f2937b001c00d825c9377083410889b98096045c0c98166936f26dc435827910c126de4da886f04fa217a4dac28f04ee21924d9c1bd03ad26c607c8372935f01ac038801e8237046408d845e935b00f415c8266935711fc1b649a988a6116418c49a788fa12524d2c36706f9268e02f806d022526860398112808300dc0438040863b00dc0204317863a115418b4371807a08ec134436d86e201d41b6499f806e0224020499d856a0dca4cdc2b304cd266617582ed08ba075c4cbc135025a007a4cac29d08020d3424d84df132714ec296499188020a741fc498f881226360ba84b7893612dc28785349317117422a80fb01fa07b24c4c29d06a5261e28f82e98a7614e2173c2e705d2007a4c2c407034210c24c1c36505c60d324c0c32d066a1d12245c461091525fe16482cd0f0d) (ReplayFast.packedGroup 6 0x7a5dac4750442128a5d5cbab0d012dae1c3847116d52e5634d8b950d412ece1ef848a87a710441e98a06976307b407dc0fb0132036a5d7c2210ce5273e1c389ce975b023416c4bab83fa19ba5d4c4ef06fd2e9e10d82130bc92e962e682170d112e8e15e8418839f133c0e782f49743087c06b820c973f0f9c1c68764966b0f9c59a4b9d864229aa5cdc2cd08511ede4f487b697330f9c4ea4b9788e210442504b958d4606d434e476588fa0f123afc76508221d7a5c9c20103ee1b7a5c8c40f08261f725c7c40f08261eb25c6c40f08261b1a4bbc367059a25da5c5c2e115d52e26179830904de0de25c3c32f064a1aa25c2c01f03960366176845e80a3036402849d385c2274c1a94b8383fe19ba5c0caeb13a7274c1794b7f86d61ef25bec45704192dee26f84e896f303cc06d4b77840607d42bb4b6b96d60ff21d6c26107590ff61c3841307f92dd608b83a096e7134c2948ad496e307d438a4b6f84b22db609983a096d713dc2804b6988c2118c3524b6788222aca523c035030d178e1d4898687f30fe41ff8a468bc3086c10985e28b8f171c10d82130bc1171e2e382170cf52d962e582170d09151e2a38555042e15122a3c21b0426151a5b1c3290f2d2d860d4823896bf024c05a4b5d8aaa15940fe8552966707fc3394b2d88e22cca595cb2b165906d620781b4945b023c51648bd86aa22f2259c3ff09652d1e11089e6876b0ed45a34b5b838607aa5acc18b028d2d5e08a814496ab07a42bb4b5388b60f2a5a8c45d03dd2d3e0de820c8107020c02c4101858604041b94b4d806202d2465c21b043a181a446c88d11952c1e242838d0789036658380d89697021c0d94b29842205e44dd4051960e21bc0288874960f2ca45834b49872a007a4c3c469130e12824cdc23b1335271e1dc8534882f04744e34415882a01dc20b4b4788a61164090818b02852d165a2858d0656162a5a2c331064e165a5a1c2130372144a02bc05f0006015c0294b4184de21b259fc2e105e52cf626684eb06fd2a8e551837e96771564130855e85df0bbc22f48bd807200f445e831683e7121c0f94b39954a10a259bc16d107d2cd61c6839a966710441d64b3188ba115c18f4b2f84fa0a2442a4b2d965a253c14a8952965b0a2c1468966965709d4140827f12b92ca613f827b050225c2432c86504e22172593c27110852c1e58382910526259a583c95f052a258a461c38d0739227e22c845306350f361f6838d07410f261e684530791205623484a0901b01b4007835f01b5200e01e8039006e205413c880c895f12bc4018491160e2c9a412c2df13e5200e4618803067e0544257807100da00f401d827b06de243a401c8c3067e200c038806d007600dc1ba883910b60e640a58824900712bc038806d007a00dc137837510c5200601e880104f60a1c44f4801807a00dc401826f10012c9e01e8037164a25a41498862964b09ec13c8876963f11fc24848c3963e12bc01e8037118621cc13d896496470b7c1794b2189022c3a58fc4af11862c7c01e803702a209dc4314b1f807a00ec01b8277052220c258ec32f064a165a58dc569034615d2583c07100da11fc1ba49198ae204ec2d04549807a00e401b887310260c0c43144af8a9200f401d8039006e230c18b84af10e6204c41c886303c60c0c4f7856c895f1524461849700e2017c01d815102b6246425788f4918701c40368a6b06e922f6038806d06e515262a4807100da017c01d8037067e0dd41f582d910da054448c4599952a13a22a4c33f06860c8458a89d50a922c1c2b9454993aa2c540368071067e0dd4190806f007600e44618549045a22f458d847904c2166258dc2210afd15260368071067e0dd446183430642124422b846708fa166413085a10b1e0de427584cd020e0344546854903b202842af459980da01c41ba803b0b2e16641bc84e905d212841d583a51241230e01e803b0072230c0f1890e9633129458bc5170a852c562408490962705e40d64b11826229bc0eb4b0f807600e40dd81ee961b09d441d4b0b807a00ec1ee8b0984c22442583c5710ada2c042b54b05871a0f2a581c03b1606056c0ab88ce960700ec01b882b02aa206a425c15110952c0616f89f306f22bfe26b84e895fb26bc1344afb82420502125c24b08bd2be601d8143002a01e2072c04f043a039257bc46b09152bd620482a695e70b94578c48708bd2a8607b8aa0836b0ffc1b381b5089a112c1fa8a11094106d61b383ff036a2baa577c21d15db10240278519098e0aaa054c1c10152076a575c367069912ce206838707e9039607284b305ed2ba6017805a95cf08e4572c19b08552b8e023804b02620612570c343092523460f088d0918323040ef88b6894f11e409d84a691fb0b2421448bd917a078c47e4adf802a050256ecaa306f52b6e19d8a6a95b30ba4251445188a2134c1794ad78986148456ac46909152b4e22d81d695a30a741a64acf85c20bd2566c3eb09292b2e28c84a90851143628685189593011c0c1805d0365285e50b84a2913b011c02581a90305223644e80df11192b1e1b3834e895712ac17a4ac589ee14fa561c06b00ba0b62560c4a90a31292e525853294db29b41794abf832204740a14abd81162aec08a8a23090a062c0d68137046e06ec0ec80c303d92aee0c58ab4957311242268308956f)) (q (ReplayFast.packedGroup 6 0x1dc623287d50f6231ac3b847d588ca2f8c0fc8c6b0df11ea63d484090802190a3d4c76f080618ba287cbf10f5107ce1ae81f318fe070c1af83510a1e2da43ea87df020e31c23efcb690faa1f7c2718ac701ae2f3c6368c73053a2e2a3efcb690faa133c59f810704a231ca3eac77f0386126c26184e70a421f7c3ea86ba8fbf1dfc5638c0d01ae093c6428c3a8fab1a3412889f914da325c35a477f97aa31a4301450f8d1e1acc35f8c91053a094460689d31866306a1a8c35d0d161a6c350869d053a0d9c1638b9517a6327c1a841f386be08140f942dd858e0cbc1bc42098f0e32043e789890fc507ce083835d193a314423281c31842143c16e841703e605960c98009003a059412e850083e7126c27384d30386035c1048ac70efe09444df87bb017a07ca16ecc5108ca126c27381c30422082c06b821f158e1dfc3ea8251065e2a7416e8a6c8a1f3144232852d09fa126c273835d0f0e32043e787e3053a09444c487df0a1e327e06b83e51925327662884650f421ea43d886450ee208646354c9b85c2262264cc009003a097264bc2dd153932562258a6c992732144dd839c953b0e3454e4c47988e10042018630958f0b845634c9199221004201863299231e0c2048654991f094c1d04c8d98421a2410a8606991707fc10386649913103c5dc47d9865e1c623eac4650fb219443ea87af84322ada3d5c7ab0f5d321e0fc833118f9321622d83910325320e19a873899031f3c17087a885ef0bdc3d44c7f98fe1b0c19786a498ff0cd4199869c98fb0ccc37a4c5d83ee31725bdcb7b0d711f0e024800d18cd1e663e1832f066a1e62631cc6304151f0e63e83330f8531f63c9832d0f5131ee13383c898f300e401b80d48f870c943e1479986521e6263bc3670d6d31d610a8c6a98e717e410a867898e317f410a867e87ef0e1c20683f696f717f435b867f0d6a0684166840d12710d461bc8b7b06a131be1b483670d4d2f065e0868898db180c10a868498d70a741fd4c6988121a4a633c20d041e012c6314c658092012c107436f80ca0dba287c50f0f9d318e0e481cb003d31861c8812298bf0b344c24c5d84021b82615c2131855314e38486e70a5a137c4c44af5881e11d4629450f88ca1f943c38659053a0864164850f15e9316e14e81b498b30d0c24b4c5787a2275262ac19f14e530e661c840108060ffc31c4c53962e128228bc3290a2d2ce659c8ad495670e1c20984e5156530f661e840307fe198a628cc510802100c31d4c518cc210243c74c4f87ce269a626c3e70929312e1b4832b162e2052624c4111389311e32684090ef51cbe31484090e5d31161b4874296b707d4384442d859210b24c8c22316b51126207829d132211241fa8161043e113410780d71311305e3958bb50dcd2fbe1cd8bef07452dd615b82d8949b2f2c0fc82030db119761e583c70582099a28cc367036a18e45ba865c87f714b426f85190a060d9c5268aeb01ae113422583fb1432058460b434d85c60d32224c40f07ea11242514c43866a0f7c56b49778ea21d7c4bb4c41834210b261fc3d1073d30f63f684070cc11eae3ce8c370f5530ee4dd83a0987330e43c684090cbd2a56238841106d22a5261cc405080e18da61bc367172d30d618484d909c530ce06b8bce8b8b17143a84c3186420bfa4b0c95912c209d44364c2f842608643144c2d8432189a615c2190c4930a61108992984f08642e04c2586ce303a611c367168d308610982190c592f2e5e5875c80a700ac0408052983f0dac1b387c2983b1a0c10a8600983717fc10a868083270844106819302cd3066163837895e7070c5794a2188c2288260bc21f041d09f6147828904fa253260ac38d07ca0e6a609c48308bd1f7e5eb87de97432e844fb4c058386120422f45018a02059a5e9c69b0bf61a7434f840317a5300637b86f30dea2f4e1b38a1096eb100450849c193822b52508cbd71422303a2e2c1f50e1916ee5e985bb042a17122dfc213043608642df450187222dd21fec2e108c60e1c209847117ae0ff4280853d09ee30142514bfd89be13f45fe43fd870e0b8423184e109fe14541a98c0107f930462a18c0f882611c42504c0d85c229b2605c1f90c2530260fc8610980f08043aa4c05843e06dc1054c0182c23002601c47f08bd300606b8bff836e08425fecbd70d6a2e2c35e4bfb83862a641118481082e07aa5fcc00914452fde1b484a097eb04ec13088ee97e70e1c20983ac949f0e8c1ce8259149d2fc60fc86f4971313bc26e84d308e60b7c1b48b8897df116c4dd4bed838612140f74beb88fe12525f4c3eb163d29b62318a6c97cf104c35e4be5881610ea5eec62f0c8210045ee405b805a016a5f1c1f90dc518360fc860c97c30c842474bdf88ae1242125c2df05e90926124824a97bb14642818bd697b70fac21d444187ca2f1c1e48441160e282a5ecc1f90c152f5e1c3841307e92f5620184010bf12f4e10e82170bed2f4610982190c3d2f3e0e1822304192f3612e83a0979707d438c4bc9840a1d7259ecb3d05f12f1e1c683e507392f1611182388ecb0fa43b24a9f83862a7a5e1c36915b92f060fd867696ef11f41e7434d86d60d325b2c07504590b6e1bd82db091517862f08b6496bb2d745bb858303f215a25dfc2010ecd2ef62708a52977708043b44bb9859a0f842144bb785d6) (ReplayFast.packedGroup 6 0x139c261853d07f60d9c563829d181e1db20fac1f100022754000835f044207c4051835d14fa07d42328c470f52027c200840306ce0b840dc84750c3a18d454b8b4683eb1194261849b0a5a113429e84e709fa035c23284f308ca17140fa8bdf098d1716308870b17be0722279c3fb158e0d9c14e8727168e1b8a110c1f1014600041a4822087df11941b3849506422b721a4c9d500010886110846509e60d7c61c84c30a7a0d241f781f50ea10fbe1b383ee89e708841ae846506be30e430680d70986126c284853d09ce1eac56387d70fa21d4432683f987aa317a110c35d06be29f4110872f03ea027a110c44d01ae119424d84e7098614f41108ac70b8908863ce873d18461be20f8c0a300020f441f583e703e2126410c8213185e18ac313840f059a11c44e283670c4507c600083eb06be07c41e880a30442119461c84c30a122e4c1a9c40f173508861ae835f03e200041f383eb07a2028c23281c30442035c1fc42219872126c27384c30a1208841a984f2844308845ee862f053a18f2289c21114ea0832287c4e7182113ce5638c890c9d10b62068bb886a714b427e849b09ce130c28481c9158e1f4c263840f0b51088629684fd098614240e48b8f0f5a16a439d41f180020fac1af82d318720f9c1e880a308ca0d74261853d0f5607c406b83f90a7a0d4c20a83ef06920d8c1b3822112ee1f5a1fcc35d038605921f7c3ef08ea2d1c3af84a087df1c845cb871a86a714f41a9864d0c52308c30b43538a7a14241a4847513ce128c1b3875f18be1f5a1a4c70d0e4230dc38d41f18986126c28484e7158e1f5c3e881cf88222ee2051c001014607c4226835f19222fec1ae83ef09e60d2410c86330c7e184c0dc864908ca0a740e789d50ca50d2600080a303e20d7c22683ef09e632445fd84650986126c296853d09ce13f4216840f0692112423284c30a7a1c2423a84a30922087c5be434986ba000405181f106be11341f784f3085a103c2328c91098614f45fd876b0dce11d428784a3043e083c3bb816106a60d241fc442d88ca00041af8c910a5a13f4051844d07de13cc4ea842c89e7324423286550fc20864261853d0922115c23e820d0fb6087c5b343ef8002028c0f8844d06be32445fd83d107ce0fbc10c86330caa195c3298613172204ec1648471070e10a41d7849d89e6141a1f7c00107ce0f44051844d06be324423284c30a5a142427e83ef172210b421584290592067c319442d992212721f7cc910caa1e0c3f0819f085907c61af8c911856028c232800107de11342d284c30a66126c296853d099e139c27e8c91089a0d742fd81f1081e183460b84490a25183664281c3073f26ec0c98c99073d07c6648844d0f9a1e1424e847d03e117ee3b587a708921e6a2d2cc9100020f441f384c3093614b4284853d09ce13f42d245a9833a10aa2d2cb91093a10ac0cf86330892192224ec7cd0f0a1f7414e8bd6889b0fac5ef8c9287df0d7c6488c2b0146119432a87830eb214cc26783ef0fc2068421686550eb21f840d0878318563214232844d02c2263c092839c889b1d6410881c316e110b61e883f5859229ca1f7c35d0f4a1e0c00083eb0f962fbc2d2824f137e1efa051c10701450d4e232849b09ce0b844c4834f06d627a43b940a381ae1194000835d18560d7c64884c3093614b4284853d09ce13f42d480a306a629f41f786490e9a1f343bb81a1081e10b21f7c4810386119417089890c660724512878086a730ac1a98b5b0e990d4e232849b09ce130c29e82e106a626241a78c530e56305c24e83ee81471e6c3b58989053a112422682e317ae1e9c1fa87930f46102c1c68765182a2f1c13180a28b5330ac2328c910936139c3d287cb0eb20b841a78b710eb219542328c2b192214cc26787cb0f060dac3df85a50fc206842618509038610b43f087cb06d61efc20584110fb60f9c54e8b9f061e269a2d2c47f07d607c624a832103e1144e3a68bb50e110fbe1f78b428a1f103c23a84a082cb059410844e584a226fa264c68b0bf631d433d44c78c4607243a743fd8c6207243bc41f3871a0e7a0e7c2e107fa05845b541c9956e104c1c384e480030d7c000877f06ba31fc0f9834b03921a5c35286bb0d9a0b840e741c980020d7c1ae81f3069631fc0e484c703fe19b2263c77f06a212c61708251058e011459f829d099a31dc529435183fe199a0e4c00106be0d7463f835d0d361a2c350829d172a0d445e98bc7039230541c5c035026d0e261b38bbd15d50d2e33781ff0d8500060f9835f00010bde197804584a20b1c02241cf84a20b1c14e804585e60a9c26384d080030d742878001008a08640e786510cc218ec104c2e1053a0cbc1288b80839f0864604820905c20cc41b381cf055313b460c420984322f62022c04518a208240fb87108413119429682e90936139c5638209065e0944606420988ca1e3c37783fb08ea0d9c0dc834b01e30fbc2504045808a07e404fc09f0812100430b409f8dd6100c3054045866211941f18ad680030d7428780dd1922000410c8c0b0cb10006232849b0992134c273860d0e321e1c2d485a519021f3c3f182090372094423a89950a260a7415482f701e20e2c1c48021013e011425880008c1b321c232849b09a607e437381f10e11143e287860d0de607e43d0460d8f521dc410c860d0c89))) (q (q (ReplayFast.packedGroup 6 0x8043a5472b95aa1484266872705e60b7c394c207040a19f2393c205040e19ea386c40314d91ae64b48b2512e91a6e24380d88d1b2b4c1ce41bf837e070400f465f838a197a345c659065e191224fc97d1292127c4bd4661856e0b5232fc1c7003d196e42183071011195e163837e8c630da43dd40a98152076c0df801e8c5f18c43174655865e0ca434c465385c60dac4f9464f98fe080c32540f181e21d72324c6490e8119363ec86fc8c97192c3a0832f0eb9192e1998c828c8f11c438f40f18c8e03c2324c2010d49191e3aa83670eb9190e553815f02ba054c4154641812a025c22f463d87ce11f41e5463987b6168231bc1ff0ad118d604581b28c6703bc0c140f18e661d5407887408c6308045e4462f8d86081c340460d858e1832314c6810cfe19e40dc867a8c3b1fd45394617831e06ca2fdc5a50bf51836128832f12ad17ee62e8bc08b8b1a240d186ce8b4b08146454227880a2a3a112c225044d166620789c48a5b0cb439a451989060f1a287c3590001143603180610459140e5df86cc89fb115c24944f7847609aa279c18d0459139e24283c6875b10341d644e3868a124a264c48308be0e4e1c98b48898f0cb435444b1943a0c2a1a7c2e10a42147c27082e917420d3a253c0b703d1123e24389fa88a32f2c361417582c205d2226c4d70a3d097e12f83c4854f290c153444995b2141a223c33709290d3614e834c885b30ac60d43fd950e12921fdc38b043231ba1fcc44b069d0fbe2cc837a873f0d9c1b487b887170d9c519438588e611d4335434986ce311217bc38708f2103415ec13b075d092615e824905450b7614e82a6854b0c8417a422186320c6c15f837283e3065c57d41c987160e6a0b2c07505a903ae175899681470d241bc409f833e10aa022c2eb08bd00061af8045000206f41ae816501d60762022c04506ba027c1e883e707d607245fd835f18720b4c0f8822101461a3c35f86b30d820a745f382c917fa141c21442218d161a6c350829d1729028e05181f598ee1a4c07886b6814730e420a80a30d1a17f435c86b50cda0b1c5c6819f027624e45ac891c81472e341b380a30d221a542388a9283e306f40eb81d901d626ea0e4c35f039106860d0850c8393279404f83eb07ce0f44022835d03921afc34e8c1b08c616920e4c2d3187206bc20a8b7b03921a5433c868b18e61a4c23181f0839f0cbc52a89be83930a943bf81c90d420a7426482c7172a2f4c2238be107110726152877f0145027e022835d06be27943bf809f0d1e1a74359825103920c845f58b8683931afc14e8b3f13a6134426580d70a060ba426f844d08921b0204fcb15013e199c346868b0d260d9c19781c90d2a0b3457a41c986ce1a4c345844d13aa035c348850f158d027e3bf809f01461a8414e89d517a5028e19784b0813f1a6c12882c7065e2c7c3538c6f13c226fa022c09f06ba073405181cf04320114326864303730d9c078c251058e0cbc4f08b3e808b073c04f835d039a00040e480a304321264022863d06ce0a7450889d50c81011624c8045053a0b8417b40458432126458a84650c2211d40dc8045163e191a022c32f04a20b7c5c4836908a201142a180f0839f027c1ae81cd0002072405181cf06be088423281f50f521e7429684c306ce0b1c26f84eb144e0de43cb832117d507d60fa8ac704a20cbc27184cf167d07d62328c47065e126c5c487b6839f0d740e6800106be07240fa835d039a000404f840103922c5405180d713aa073c16e829d03ee300216ec1f70de5073e2328401098613ac29684df19360b7423284010a5a13f417483690922115c23f8ab30f69027e1ae81cd00020724051835f162a027c3b786eb0ef618dc23a8219070a30e422680d7039d0e161b38465143214b410f84df158e035c5be83ee86a70da45cb409f93aa0d7c04f822181ae07d65ef839e813f2c54232809f03ea0864317860b044218c204fc465188e1ea404f840304432b1c17084750372273c31a41f588ca14b427e81f517be0ff20fac46509cd073e232877b0ede1bac56382e1065e06e423a84e309ee133c1c28a76839300040e480a307d60d7c1f383d117f60d740e78219044207d21a4c4ef0a21088661c83d104420d2462d81f70c210d26327829d0a310886163864d0cbe185c32d836708ea31220fac4650c5e18dc30586390c6218d417081b9070e103425341cf86ba0d7c1f583e707a230e45fd84650986142429e81cf03ea0d241658220869311941a9832f06910d4e635879e86930b1c23284c309d60de41a48251181a07dc387434986ce1e7a0fac465098614f43d582c7065e2a8a0e7c1cf06a607d2110c40f085107d63be8c250f15073e3c481cf0f1907c6261850903e20b2c0d18a7283e3317c21686348393028c000835d0392126410c821317a230bc311836706be187414e8b8b036a2844271862b0c4e133c2478c150642093c59f41c983e20d240fa822103e2028c1af81c8873f32141cf41c988ca072461c84c30a7a14241fd84c705a60fe2263c7d30e161d3c2078bb487f3105420983f90ea61ca416583d512f10fe65da861107f21c3a1fdc3fb06ce0a74607872d168e1ba20e4c35d0386183406b8c390a5a13f42618509082a0b4c27983fd098e0b1c0e487d30c96103c62041c9882607244bc83d50c9d13ce61c84e78936) (ReplayFast.packedGroup 6 0xea6034801507a205041d3c04b0092247410843a580d201ac20e801502920e9c1d483a4923b115c5a9483d8402159a297c05d0a5d05ce0e181728b5b12442d843a580d201ac20e8069002a05240268833009620a441e83a50b5920a641483f11079219e025804914cd0e9e43383a71061246612d8b6c922706140408054921f0e440958a5891f70b3435748df819607b2396c2050e59236e1028b8285870b0c21d42bd88f20af20cbc19716b210f2459c195141a050408f81d685430a741508954914f208413f88de911304c44614881859210c23e5c28712611ee63dc801e85870b0c3e543ad87aa0eb243ec2e5090e02f418d481586ce2052409c46d06ca270a258c2df08e6264c1b4832309610d661ac80da8feb0b9452847e196460b7c4e647df85c62b423eec41108e22712250c2b304d90fe61b382e909be0fe425047db88c6130a3c7c01b018119e656f80788c73066420c45e384fe23ca2d1c1df114d165e0f187dc832307ec0fb8680823b04740c88140876b06ec01881d883fb0ed455d83a0832f065c0a341f983f21b44101866683f307f40fc86788b2b04fc09b455d837e007c05281d88a9306ec3c7876a894b2b142524545843e142457344bf89f215021e9c21f07a50c0e01c8c670132007a089c4cd097d003e1818113001e01c40368375060a0c1c10283690a920c842a284ab0ab9152601d80390bc515161b4803d0076264c29c853f07a2148c1e589f90abd0c0e08982050ab1044e08985a70b35044e007832100e201b41ba8307007600e408987db06f613a41748993043e165c5aa41138fbe0c1a007c039006e0354038806d06ea0c1c089800f06d2152425787d70076054448f400f801e000c08980b5060e0c142ac85450606168a2a2c4af0b360c0e10181070af5044e1828595095e044c2ac859b0076080c0fc857b132215b2089c595095e01c40368375060a0c1c02f803b0a8a02b408986390fc20c0c48f81e3132215da3f0c039065223122a2c20508e612bc183803b0aca156c19582e3123e1f842a987f5015a15123fac06d001e037406d8bcf1345168e24987da8b430c1c2c184af08fe0da42bd4571807600e40f44305860a08142d14305860e15c42ac807100da0dd41b485a1060e15c42ac836900e201b41ba85a3065600ec01c8037060a20e414085390bc7087c2cb81e90aa50c162338039006e178c2af84850aa61f8418288130502154c2cb85388bc70eac2f147e18b2e27dc0f184b08b4715c418385a30aca15643efc369095d1f760f088fa8b2b165418345a38ae2168a3edc3690b3518e61b485a1807a00ec01b85a08b470c1c038806d06ea168c2d3c307095e16561b483670b29168e01e803b006e166c1b481f70aee12142d782610b43218c0a8890e8b2f00ec01c81e103be22ca2c6c335143e27e22b8c48708fe15c42b281f70aed15c624382050abb07fc2a944ab807600e422d845303dd0c1e25585a7007a00ec2d1857103ee15744f48597060e115c23e89d90b4224642c6826116162c74246890c860f12ac2d38a45060d168e25585a714fa0c1a255c0110b46168431c846b040a07fc2ae8571037627640ec876b0b1a02742cb8b4505be12ac2454771835210f22d1c20503fe1dc42ae4307860e15742d182050c7a169a3b8c571076f121458743078b460c1c31e85a70ee20edc0ff8b0f0ae11dc62d1863d0b4e0e3401e803b0ee207fc2b8463d871a00f401d863c8b470c1c038806f08350f4e0cd8238860f168c01d8039060e169c10281ff0aba15c40dd89d903d2123c5878b45043e12141e985a0860f00f45cf84af007a00ec01c85a108221f6c45b8913060e27a42cb47db895e0d8c01e803b007200dc48c8151090207bc40b886708ba0c1c52f85968faf0c045a285910646169a2dfcba717490cee23f833a8b7716fc2dd47d58902138a3e9c02713d50cee19d84948fa3133427247cf818207040ec47cb831e2aba3e1c333066a1e9229cc53915a918a61b389e686332cac42c862910e902fe05f831b057e0c623ddc97b12ca0a0443947b98cbe1a6a256c0490096019c03484ad0f851ede1c7825507351ec65268baa8f5b0e8c1ce838f04b91dc624283ca8c9b1dc432640f18a1e29241ae80f08f570e44095839c81e30d7c083835901e118c660f86310f9d1dee1c8877a8f53017c03882d48f4f0bac12647a38386123a022c48700891e8620482c70f3f0da428d4513969e03dc289479d84021a5a3cdc2050cf11e5e60386ba8f2704dc3c7c115091d1e36102867e8a5b0ccc296423d84a219e206cc48301b105ce024804b042105be026823c82d705ac492888902de23720b5c78d02d605cc440478d90fa05b446d42b5856a0dd23c3c38f141d06b602f806f03591e161e4851913591e0e28c8c7a839301dc0e4416580c205923c0c0731451072603281ac8233116c08c81c88efb006451c423d847a007a3bdc009003a2f323bcc1a9030d1dde167843e8ee7032c0f74771866a31f2075c7590d3603aa323c4a513ce191a3b7c2010d911db62328b688ed702f42478a5d0ecb06540a142bf857e09a23afc321062e1e623acc1bb15e11d46422892f04ea24ca314c27310c103c631787510c5208140784751840e192428182010d2e082435d46618886198421e473d890a197c22f473b847606fa397c6b10e5b)) (q (ReplayFast.packedGroup 6 0x1b2c49386bf13d21b3423489fe805b038436683eb005a2c7c356402d81c619cc23a802d0816249c35f858d06d22a1c5fb40e394fa1b34070c6b7124e1afc1b38335005a102c1f18986805b00b416280e1087d00b601683d107d61b3449386bf066a31dc4e040e1805a0f4407182ab0d8a11c41f586cd124e1afc19a848b0a421334070846115ae06a43bf8119049e095c48e86a0823306a40d280e30a022a62016c0e305561b1423889270d7e03842b085630ee210f421d8b15034a1b341ed82fd07921df408c839b005a116412387cd144200c461886a082331dc421e843b0c06038c58a86cd08c20aac0d282fd0792046436283db07d20b1449386bf020e172c07085610ac6093c5768693059e095c4e486a10f8608a40e7849f03d207ac18986ac87930e8c50087de85fb050c55d839107390aae60a8bc707ca0e3424280350ee228ac1e340e381c630545e383e5071a10f421d8a0b079214644cd40e38ce61b1409d8b330d9a0fac5ed819707ba124423f86ad09422c22070c9270fd62d8407086ad0b1a249c35f821f1511038649989270d7e0384350835b0d261fac35b82c716c2249c35f821f044619cc23a8367163103860708be90d99038649980e10a4223ea070c4891266038c070869281c7133425e8499124e1afc163825105560be407182fc81c31384266893306b61a8449386bf01e2172c35b8ac701c22b3a499c9270d7e0cd44f486cc87d30d8c23483e88b1b249c19486be87d3249c1f4851786020db21a9c9270d7e0b3428b854306a62e643624517924e145c35f43e9924e1afc35683e9163e1b3419a83e912661ab44f486cd0b1a0f8c5f289868b1b27a436689270d7e0b141f189c087d324cc1f4858d07d61b322c6c6c5124e163435f43e987a2249c35f83e90d9a0cd449cca1f15a924ce35689e90d9a1b2c49389ff0d7d048e09f81229263118c525492782221a140fd86730faa140a15bc21d080e14ca0ccc2b7033124961a28a70923b2cfc35b48fb87c62b5217ec0f10b9509261ee813b1221046e17e895e805b180c20386cb182a1b143bf85610ac60e8c1cd81190efa1164229811b06b61a841998af70a5213bc1d1802d0736114c35b83570d7e09241628a0484930ac4124843a8fd7180c10e80010b951fa61f38b148a07140c10282070d0912de25b87eb08261fb225bc40f08221fa221bc2b7086d0ebe1c38413075d05de10e804f096e05da161c2c3088523663be8b4c919b0e3460948c988222d9c25f83ae85ef0f5c17b48a387d60e72090c1ed03de065409044fd89fa075a1bdcaff06f522861b4837a81d706ec07548278446070c52b4793817a280c3d7865f0f251f7e41387de91370ca41b2851a912711dc55c83b08e7700f439d4891848a099a02cc07f00b10a8e15182b0910702145504097812e2eda43dc24702620e8202ac09316f100ae03f802b00a91ec6122826a815304c40548a6f03b511463d8845087df0d9c1f7483d91f61aa2413c15303051f7e0c181510296209a3e6c331144102661118bcf013207b23e4c1a908851a6e0df81da876b0ed4298416f837603ac34d816f07411ed62258a4a8f5f00c401380d48cf306ec247461783760e340758bc68b7306ec29889f1047207ac0188abc8577013415d8aac8b6b1ed41b487c88b630e7c3e643b384c20eca17ec311050e2182153c401053a0a9c3ef40a984aa096c17e80a887ef0ffc1fb45ad857208320ccc1991561164e0c481b285830624160458983122c4a2a8c4350c2d048609081428a9b08ec4e3452f85ae0d5c16c44ad831a08dc4e844a5831205e45164437886e0b6220ec07500c20b62160c179036103fe07f80c080f306644e382c1002e01e21f9cbf906390c46188885904f6255a188c26f04ea21aa187c311061e117a1d3c7410bca0284344433b8cbe297216ac03301690a8655f8abb0309060e0c188d902be206a0c1c15702b220ea07ec21101fa082a0b9ca81167d05c6142895e80930d1419f836c801b0f8c006401385ca304a006c3a7001a0d742a680130b12167c19d85ab030601ac02e804d008e005c024826705aa0b1c19c85b5053a23344b588910512037c15082fd1141004e1ad800d874e0cec1e885b50b56164c231806b00d2019c0268047002e0014025859f06e60d9c170800d0832004c2c48995053a249c44981710aa2227425640138b260b841b3835f083a15342c98463009a004c002804b0092219c0b9820f0422159c05a8579043e06dc0508475094a0fcc451441d8a9a011c009800500960124464888301be226c43380b4801b164c23185ab0b3e0d9c170841d0b6201ac0348067001a0174025804902e6084422b845b0cf20f1a20ec04b009211c41c38c0f0a7a2ffc28a43a78306005c0098005002a315c57e433b830601ac00b83d1074e0cec13343a786ae16241d385510b6a14bc085854d009e167c14e886706aa159c2a6804d008e004c0028593016a028443d43a7874e227420e8584878b115c22d83c48a5f01a4033804b009205cc116820e8307057c0b98182883b2b8c41e43a980922f3a1d3c3e10b710e962b382010b09060e1e88183074a005451183a6874b14bc025804907a20e941084183809601241e88c65043e0ea443381830422115c24885b50ace15442d884650f5d060e023804b03050e961d284570b59) (q (ReplayFast.packedGroup 6 0x23c40a88844835b053c08883db03ea0c043eb834708da0c04183803b006e003c0ff8c79013a06b454684d30a52122c0af8153106d06b62b58571076e087c0d641f587b6053c01d81f5068e0d040ff83d90ada056c0a88571046e23ca0fac3db060e07fc0fa83e30c9a24e41b3856e83eb081401e803b007215c433c81f514c2087c63f836307c614e21edc3db046a12ac00781ff016627c42b644ab867222f21edc355060e0cac23683e30efd06b61b48a830a720f6c2c7406d80e201b41b981ac87b300dc01d8837007220440a7814d03c6211c2b682370ae10c1601e803916610a963e1815116050a0601d803702b61f6a11ac111029d06b601e803b007207d452f414f895e0a0425781ad046a2c3c0a78207076e16bc01c803b03ea12ac3ac859b04c2278c04e84670642276c1528590829f08d40d684af060a278c04e8039007607a410f83b703ea12ac3ac803d006e27d44ed82070a96166c2d78591042e098416f832510c224340a782f486830ccc196858a860b12bc140c207035a12bc0fd8576846b06b401e803b00722d740fa8281068208d40078305063508d601b8039035a1594257803b03d2087c01e854f021215642a3832d17da157c59d89f910c214ac25d815b04690d0610084ae829f135425d814f04690a0601c803b035a2d740f4821f095e0c845f681c303de119c243830507b2080c2d7859b068209842c88281054b0a9426584d706121672152c2df05490f6619085650abe15641ec853906d6156a140c0a10212152a0d6c03b007206b40fa84ab180906b60d681fb095d06b603781ad095e01c402f803b006e0fac31e81b3050215cc20d84111636212c47c428183f615d20d6c06f00da08b401e803b007206b42a985a10aaa0a042cb88ba8aab00ec01c8037105a078c4054553807a00ec01c80370f3607840ef8807050222ba0d6c4af007600dc10087df0c86154c09881ac8a9f00ec3d144af895e155410281f70b0615a43ea89e9001d12be2be858100e201bc02f803d007600e401b81b30f3a153c2f187d30ad207fc2c1833f068a15ec18382d9095e0b3432d87db829a20d23e9cb21076e0fb22f1c79d00de15f402f81b3007a00ec0a8815b11de2c0c13a839911d9153e037857d00be06cc01e803b0a9e05440ad85e311dd153e3ce806f0afa017c0d98581007a00dc3e183990262153c0cf8841164e211a3e1c0371606052c3dcc14d10391ec60f088c08f3b15f4037805f007600dc0d986428f3700ec01c863783c2077c45a45a1807600e41e3c3c711fd15f62d086370afa00ec01c857f838607ba2bec5a10afa15fc24286368afb16842be857b090e18da2bec5a107b200ec01c832d0f3607a410f853906d615f23cdc6370b4301bc036803d007600e42c185a115b615ec3cd847d090208b42bf856904c2165c45d81df115d1e6e52285828b43160c2d08a4488530ffc2068428864f0c9c59142fb85f60e6a3bfc36905b50f2e0598a62878b23a40a8883e83e3116c22b845d079607c41e2474b840217fa366c40511f91b2e1c881150739109e31886c504060d22210c421084e24fa362cc6f0b521aca139c029010a0c720b8c27302e11afe4ae896704de25c235bc98b14f10116243831b113e117402246ad833a068c3314045808a1ee2350c6a103f607fc3a546a18e0e081c36a4693840e1b4a021c0a705fd008601080428d0b16342e646738f3a1cca323c1ff0dbd180e5a682d5074117862408ae0831306240bc8a3c8b971c4c13087008b530dac354450183c62342211c50113510f1e0f188be82db24a444b816d126d02464b984231269010e04880df0085023e04782d8852f115c22d83c682270c944df8113052d163610085e48ac707dc36944bd897a14822b0c2cb086114660428a12816b006c00580b48a030afc44f44e1937a0b5225ec4cd159d127e3ed84eb058e0cbc1bf444d88c6119433d444797761b3a21bc2070f3503fe19a866e8137026c07f430985c60dac18443f388da0b8c1b2848b089a0c22058c71103ee1aea053c0a70162007a1f4cc651395066620385a8811b02340cc43af88e20eba0e3c325171102660e38098879311cc5fb4353811e10da076c0371105021e04383f281cf0ce443e402b81da00aa02ac0e700a90cde01b87d2862727dc323431188c22b5a17ec07f146d0aae01889ea83eb11545a8411b82360c4413f827704e2215a08dc11b03ea0a2c141885e83eb253414888548237046c4a7419588a6116c3d84119832a051a070cc950f9900b6070802d0a05038601680e10bc2249c35f835f0d260d7435b81b90d41038e1b48b1881c3038435089270d7e04640fa40e181c6249c08c82d305561ab435f86930d960b2c20280e106861fdc44d86b68557046407180e1066e249c35f86930d960b2c20282d30fee2a8a071c0e313fa1ab2071c0e306862b32071c0e1124e1afc01680e30d0907ae23f8446823304644f486ac823307ac36589270d7e038408c83e70d8a095e166837f152a13a208cc02d0d0a249c35f8b15023212420f5c3eb162a2c7c356849107d600b434289270d7e0466229839b175e095c54586a081c712043398369150e30a2070c58d173a1ab2016c02d0d96038c36689270d7e0384356836908e627fa071c0e10d5a249c35f8369005a0d4c36540e18d6e249c35f8367005a) (ReplayFast.packedGroup 6 0x1421e2c7850789084610883cf0ad3033c0ee43cf8a3208464d9803d07320fb40888347042204d40968399079e10042aec1d901aa070408180c088030754052811b07770eec122c245135e22421e7c9f1090a029408d806f837601bc12289ae8423044409a812d026210742008141975a01ac03b82b3060e050451e83cf0036036c108440193e206ec54e86b7179d0fce0988a2d00ee044404743c5878a0fcc0a9840088a3057c0a8891104f6246a1e2c15f02a20f1449183f11229108e0a88922807b108c01e444582b6055c0a888ce885720d4417826f1061108e211808b046e0b04520442582a200ee01d828704f6240a01dc03b1215108e11c81311372040c4f181d514f20842200c829106500ce019803503b90fce434883f07e221e21e5c2cd01450ede5958864873f12dc20a83ed07c225f2048c09112fa24f4212897084670e7c11943ad858e1e42119c7c106d616c204dc09b03b1028e05184308427084c19783250f7d084e5b187a482270b24128811283f311ac236874681c31114510400183fe000410386dc815b08cc21540018912000407880ad03fe0f8c070835703b6108c34983330621038652485a4815b0d5400040a987fe15a2000c0a903fe12241ad864d040e02a42d281bf03fe00041f1860908060c42054c1ff0152081c36c40a9815202b410381ff07c61b4436982510da21b4c20080e0815b07fc2d28001800229240ed40018ada0002054c3e30152276c244845103f2100419a8310815307fc2448213015a000405485fa8427076c1e582130cca086c2e741db87e615720dfcae30262076c05780a5075a094c0df41db8262076c1db845b191d0ede0988ae303b60edc22d8b6e857b0e1c20982bc8aef0ccc19686988aeb01f451a81868ae7103c3664571842203f453c456f8f0e06b40b74057881e015a2b6c0ab14c505d64d98a41024a05d20dfc1bf03ad15ae1e683a28427085c10985c288530b34214456988021bb2211c4030802182a1f9c217042a16f2198c0010b750cae1c68422861311cc18442a586560fca0f3c32b102505be3c382a480bf0e5402f409b83ce026a026c04d02dd038619880e0888b11143da456588c2310a181cc650605157e2af868a81532b8c05443ad95c60eb21a0cc65068100e623b80388abf0ccc19a863e80270e34009455d8b9e087430443cf88b6115c22e824d17460f3a210c1ff0ab90246210809089a7134c6168c1c84bf102c12f455d840a19d22adc2070c8d15662078c4a8aab05e4520446f88d611ba21ec5b506ce2dfa046c43d04720234221446f88da11bc38145538aa6085410986048aa718ac10c868683e7093c0f9454f880613222a5c2390a8f040c0fa452b957e14aa29cc38d160a08ec32e412188b60482176c5390fce10043c540bf85da02fa280c2550a0114e61ff84050f1114ae0a1818b030114061c6825b06fd08ae54d8b74817702ec11581e889fb190406a40bf890e02fa0f6c45b08a607b2273c51901a907be3b887c9011a2d820f6c1ef09ce07b2211c38f0845139e365876489a7084c60e44c98436028449844bb84061aaa1b7c06106dd0dfe06f837e895f299429e44ab842e2b72220c1c304462ec45e74177881205da21ac2eb07550f7e03189a0810306cc0bf40458302061404081b28007000c02240438006010a155c0030555029e00180a687b7000c3c9408d80060232161c003058502a600180a887b3000c30b43b780061a6a1d6c00310f50aee00182ba812f000c04b439380060e4a1d5c003099105be001816e80f3000c03c433b80060cea1bfc0030e79091e001824686c7000c5c243418006318a183c0030ab903ae00180ea844b000c11241bf800606fa182c0030cbd0b9e0018c66854b000c527428180062a8211ac003155d07d600189c8835b000c4cb414f8006266200fc003003d037e00182e680e313fc27a406f83762242036c08b0b25017e09f84e680af2ecc1ef8aa50d9900f627e80d103b900ee13a89048007000c11a89e90b4e000a01cc387075900de2188aa50915004628085a31151003e098868c8007053c01e803b006e06b411a83070006190c1528239001e07d416682c70b6e161c21f835b06be04042c883990a96046c1a380d1060a20040ec80a10ac9003e0d68235060e0b143d4835b06be16742c8854b065e0dfc27584cd159e027405089e30ac9000e11a803b006e003c00187a908720abc40687df0736116c5944003807a00ec02f800302ae05440af828704f6240c46983991221000e11a8307035a017c163858706b61644197835f0a9620340a7800f0352015c01d8037000620dc40c87f901be03443ff4003846a0c1c0d6805f058e161c1ad8591065e00e401b814b0006208c402834703c601b42bb4003835a08d4183805f058e161c1ad814f001e06a401e803b006e000c008813700e20144401834703c601ba038c235035a00f401d803707320f9408d85af068e04ec037c6790aed017e00781ad007a00ec01b805f106a217c0a9886f086a110443883ab0b5d017e01e803b02ae05440af806e801f08d418381ad00e2017c01e803b05b216dc16683e1001e055c0a8806f91aa246c485827507322412007c1ad0b6e08d418382cd00de017c0d8807105b200ec01c8037101e20d40a581e3104215dc098806d001d07d6140803b006e))))) (q (q (q (ReplayFast.packedGroup 6 0x35409ec0f50181011655f813d008909060c681b28477072421f41c18a62070211ac32d16e60c9a114c20703fe1b4a08dc3190866046a040c2510fc1011e025804700ba01a404042258672296a10bc767080618b20d2c6ad0ed21ab40d241f5814a02bc00f41f1933e014a0e0c013000106b60fd871e83570b3462a41a5833e18b20d0c61908121bb2038c4b300e20bda0c9c2610491062e0c5863b080a198a0b6c40702d905c60b883a083171024203879082e309041774167819607a203cc4090a6500f601e80790c5903f60c980fd14f101e601e807881fb01cc0b380fc82db08540d0414f841603f4116414980ee0522080c28f0ff5034655584a1087500ce08080d1006504064a1884d04fe2512068c28b04e2213a04bc07716c902361758c0280ff12fc5b3406580c6019420d4079842e1702029c07904fa014c4ad827712a501e635f817112ae09e44a74053850609c44b1404d9226060201ec21d042a1792019c85104ea251a009c211020e044401e89e9006614c4098803d006614c42a48033007a121c14a801306b616e410f822907b230541f2806b001a0abc21d83730cf202f420583c10ebe1ae4026859f06ce16aa026c00d140d004e01981bb076a27c42988295007a004c1c6812d009a10d4025804700ba01a4035800d07e614bc20c82b101a20e64029855f02da0a444248b370ff9014e006804b01220a242d94033852a025c019886702020acc029824300fe08e407b808d00f210fc167822480ff0b4403f82b080a70a5404b803302020acc60a4033812e040414a8867029e090c02981dd03b2285401981ab0561014e0a7809703520a540808053031606940d5c4390f0e26d20d2c24305620e64134418b8202219c0eb845b00660e820a7c9e3012e06a44338101007a120c14a8053029e00f413182650906219c0eb845d08b600cc0c582a308720d4c3c1409782020a544338097050a06940ec845b00660fb41cd41a5834a00c41218867035608ec096830683570ac40988504834b0fb443381d708b600cc1cd409790ce040401e8263063e040401e809703ae00cc2b54101852a00f40d681a5020208e20d2c29510ce06b401e81a50356070450a81f103b2117422b81f5059e0c5415d82c307320ac20fac1a5046a07d20f8c1ad052a219c0f88453007a0704018812d060e094c3d3829f0a8d07c6433803d0382053e0ea814f014a0aaa0e0c03d03ba075c22e8457063504064f1831702021ddc4d841ad90ce06b41f6829503e207040ec41f190ce06b41f68295014a15ba0e0c1c10add06b601e89b3035a076404bc031025a025a0d6c295136600f422d81c103e20e640d687a7053e00f408183730629025e0ea8097014a0eaa1b8c37102ae054446a43719042052c41a431b81a2030c18d431f83ba07640e081ac862b0c5c0ec845d08ae0c5218bc0c301a20c5a14ac9db06c100ce019873a846b03d411a831e84270efc1094115822a05341df428f8802225208ac115051e0a2c148892e851f21141418840822b0454423428992da0f14495418b83162bea134c23b06e209a421d807700ca06c2122c0510a4a10ac122829505120a3c42b431986322cac59783b6886b04b41c680d981b210d400f416582ca2672215c24508560a2c141886e88572174148895a85670abc221854d087d0a3619583a0807b041c01e428585662eb2122c245051a0a141438874851b21ac1468970884b0fac078403d93b600f2200c29104f6223a1f9c05d00d206c21e7c03b029a1094421875104de21021e1c83104e220ba1dfc3bf106a0a2c48243bf85220a0c41743bb90ee0544490429390b62d04431424592ba255c14988588457208c471827b11c104563e58934807b084408a868d022a00f40ec845709220eea01ec115014a044401e8c650ade0d8201ec03d022a0434088823704562824321422b846e305422182af0cc107be44e81ee822b084408a4213848a20da08ac9b3042608ac08883470f3200f411c809b022a0f943b2422b842608ac1ddc9f102220d1c2ae42ab88be0e3c155422b807a10e41cc822b135a2854158839f82220d82122c907050e245a115c03d073210e4068811a84270fac01e4141828220d413b8830828309fc148890a8137026c0a68151108d026e41b815b11e5023e115883680df20dc486827b122d00f601e85690a3200f201dc03b085500f608889b307e2023c01e81030136075401880a5025a0504028806f032b065427b839a80df0e34028824507860efc1cd823b135e1e0a01ec08f00de084c01e83f113e202941dd8141073e0f8c1e784f700a10e7e1cf87ec877727c405281bb076a023c1f88485025a05041228050811f0fc401e8a4907da15b4081808f01371f3c06a408f807a0fb409683f1026a0eec047839904720fcc08d408f87e2292401e83ed0ada0e6409a812d011e100404d80d48adb27c40dd8a9d0d6e26ea228c45110750fc606889e28777075405283ba879f257443a8319050e12844b843c587e225f2115c90704ea2432108c5190ad105061698ac30add023e0888103028101be03782110d1901be0888519007a0d1c09a812d0422023c321806f156a01dc5d683ce80df08e41a388b313e21214052806f160e08ac028408f821a0d1c09a812d001e2af40d882c100d201dc0c78307011e0e3c1e283cf84da) (ReplayFast.packedGroup 6 0xb9408180f1024e181c35d85cd06ce017c3b68c7f03161a2425584030a05017e07c86bb0d620ca4239827107de1b242058c1507ca017c280412782060b9407882010442049c17c818b180e16343a082e1042e132217cc32107b602f45e3832b053f02fc1d08603048d049e10082e501e218c41b683470f32062c13c83a7024e229446c88e4844303e417280f105fa11940c582790e5a0a7c1ad805683170b94078822282070b940d586cf1776209c0d582e50d9e2eec08187b30cc6086423287c7038e30f424d410382061b3c331821908ca08843e3832906b6062a17ac409093d0a7e19487a083170a8c0c5879e81cf0ce41ed80e684e30c6432941ab85ca0f840d5820505ea18bc35982710d3a31fc56a81c3104e0a7a138c5ff080e040c1108271020e09d217ac1ab066a0b3410283e105ea101c0cf84310a16148c56a42f58bfa0d9c4e041ab87c20b9417a876d03561b0c32c8219080e130c284809f081e1f8a0d5c2e505ea107c61e82cd0eda0f8420f81ab034a323453941ab859a1db41f082f9033e06ac21882190a22209c35881c70d490be630386450abe194417084c9020e170217ac3e105ea0b9436184650cb2067c10c8659080e107c539835b05450bd61f0841f05ca0b3417c81af034a323413c840705ea187213cc2790c0d0be6081822105ca0f84166841f0c620db417c8485020e110217cc3ed12ea0bd61ad82d285e711b423587bc85df0b3418b42e5859e0bbc1728a7d05e50b9616782ef0bc229f43f4832713d20bd4172820105f20acc3634327859e0bbc2f08a7d0fd21d8439f831b13d21d2218dc32f05670da41bd82b285df0b3c18d87e90bc20bbc231842d064e1d2c20384c307c2080405686bc864f1d5c31283e10822101c560809e863727a42f082cd059e1fa417a831b080e0cc410083270c010bd6197832905e90c6e18d82cd07c208040d186c501450c6e226831a8663187c310862706d22c02193c38b063f0de45428b9686370b3418f83d509a60c6a18fc31f09a60fec3ee431f857e0c6e21e851a8633136427688a0862f0f5415f42cf93de1204167416782ce27ba18ac25304b20c12186c14d128109e6100862c8447088c13c848508810bf64658c2684630c8c11842f98e92080435742f58d32080439a42f38eb6080436042ef8d3a080439c42e58d46080439f4231978608c454542db95fe0c2a168c2d1088a1ee440d42d182aa052c0ab882a80ff01fc1d740ad8a1214f4056419988920662167c1c30446237a023c2cd008d0b0e25783c8857f104456542bb865e11c413083690fc102b620880ac85670cbc16f836913e502b60568b66854725fc1d687e484eb09d4188429f8d8a0d3a13ec13f091d09965c6802c82730c3409c84a6848f09cc06a423d840e099207cc7f501f20882112c3690bd1080e00d80da83f312f456a41ed840a0d42091c2050d7902fe00d80be81e70e5409140e3884e18ba03cc38d03d9015e21b8672808f11cc071402f88221b32015c02f03f22f1c02b8047005601e4015802f03f2015c0e0843709120e341d0824f07c61c9c199872b15aa02f429085290aea133427782f9013a035419e86570c5d01e61c683a104aa246415180f280af00ac01781f900ae07042448bc7086e0e341f1846115e61ca41968ad50a4e148c2548503044a15cc13e820300f108962dd81090661015e01781f9038212242818437178e089411e83e3048e11a451080570aa508f60fc8bc7005e07041f185bb18721c9c199872708c22884299844b099e08f2123c109048d07e624480f103f10116022852a80f31cc403c862a84cb081434141f9838200bc132802b01ce0a7c0fc83e305561224317842705b50aae4c0820304e10a8610382050aad0a7e1aa826481cf0ce4073404385ca0ce40214269840a1a1a132c1c1005e1c9c134872905be09941f18ad50a42133411ec207047909a601581c30ef61daa0fcc46d08d612ec0fc423d85e60bd411e80a104a2177a123c4890c9d069e10285f68243116409040e78fea039c05e82bf065609541d0402f820e00ba079c1230a010266435815711c500be14f802b005e0e3413481a7074228dc04c818500960e341d0891904aa0a8a04cc02f071a0e8401589bd01e60d82017c29f0056122401782690352069c2b583ed146e096c1ce818508a6012c04c824684d300ac1118a99179e105c134402f853e00ac24482ab035200bc1f682a1073a114c4c842ab853e00ac54c877b15510a8e0b1837e82470714091422185ca0ce424380bd044100be1f6856b005e1eb214fcbc500550a560f6839c851f02f419e832a85130814138427995322f3c55f826981f607a2112c20504d103ce5e780f306b100ae24480f10055068611281a0815302a413c8720850b104c40a427d8a6609a613e860508121a52015c02b073e09a213cc3ff080a1baa112c407080a182a10ec21b043216f2015c27904d207041f1821d01fe236c1428bc70ef20bf4015822508de0b6c1028c6e850b070413c821d09120b4c2b5825b009a04740ff82050cea199c164857506e1087613c81c1043a03fe10281ff01fd087610281c1043a07fc2fa421d83820f8c14281ff0b860874188428588120d4213ec405080e17e213cc11104d109d62e4821d043617fa138c335098d09a60e085a484cb14b410185768487)) (q (ReplayFast.packedGroup 6 0x33c04d401f8006007c014812d006a06ec07e4051894209b4555823a806b04c429840298a62000a00fc9f10007007c084802900a600d400f800301220f9400f8029067a00d402887d500a6000c05e809106aa050c03c83d100ae016c05d80650b7e0f3419981f9013a139a048c0bd067a0e341aa8143073501961648405003e1f5402883d106aa1db4565840f0a05000e05e833d071a12143ea835b16de000c09580988053007c3ea805100520d5c1aa805700f21394265850309be0d3402d4053803e014c19e80bd051e0d5405f8603048e04fa029c01f0faa014402983dd003e1f54028802900ca01e4192801f0faa014402984770a062fcc27d84dd0ca6016a015c3d5064a00aa032c355003d0146088801e808b08dc321402b8822098423b8b2309a2130427c829902a20eca00fc02b003e041c1ae807906be015c31781b900b500ae3f4801f01e22c5400f80f10902124c01a802b008a04843b2848103861dca015c035003e29f4015839901de06140368186808b007c0788035003e01142408493019607a455f81fd0c65011653e802b006a0e6402281668057041c00fc035003e00ac0288bc7182a0f9409980f900ca08fc080406580a200ac00f8035178e04ac06f8c1480a3088c00f8a7d0c5e00ac07c8079065e014c23880bd00a2002400e833b00b6087c1b383fc8057088c00f8a7d005218bc048802b00f201942428c1507ca0e34127836908e60b0c12f87e080cb007c53e802b04460244014805300f20acc317402b803e00d40158bc7182a0e34095813300c900ae111801f14fa18bc014836900a602441ad8057183213a41748c0f0a0500a6394872e803f007c0e280350f56088c014802b04fa0fb2015c1c50f5604ac1f3804502c63182014c035003e04ac014816301e500a601a801f0f560fb409080290bc23262014c035003e1eac0e2812b0722006448783ed090205c200fc01f090a088c01a8029017a00ac626862f016a0b4c07c80570172050e2708246816b121462680bd071a000c1ad8b6f0133139c05a83628057088c014833f0132015c31780bb059a0ce4190801f071a121401a802b0ad604cc1b182eb153d00ae202802b118608fc0998101953e0972015c399005616fc0804099803e0e3401a822300520cfc05d862f01be02641758263049a0a6c02d81b50a05037e1c6803516de121412983628173183403cc7270c91016e02d87968053037c00f84850286313411180910c5e0e3405c805705a600a4005807907a2230c28c824480f302ec20282cd031601e412885c68173088c00f84850286313406f838d006a069c46187870a3205bc05c84fc834f18bc05d82cd0eda0f4428183ff081e2b2c2df85590e51062e395872f039e19220a1c0df003e1fa41a340e388322e7a06fc01f071a00d406f8919153e0dfa048c62f05560ca4397407981760b342b2872f06d21e7c1e584650b89019612a837e80a708f43b78762803f007c028c1c30ed5007e01a8223003e01e41f68799068e0654029814301760fb40ca805300a22d2c03281f10ad501964db8a0100ca024205dc18b088d014602880bb056a038c3dd405380c601dc16c8053136e014209fc4e7074101e64f78481044601e2053c13f12c101e61ef80cb028615fa00fc5e107da069c3db801f014e02e403c82fb039102661c68b6f060a0362014c0290c82180a014c2d3006a085c099856b005600a41518098842f007c12e80b909ce15aa0f9c367044905be3d5801f026605ba0e4c4e70529069e099825b0ad504fe149827b050e2542090c39102560e8206fc4591232037a087c21f07f904161b389e1159d039e0738a6882031db455140e793be2b3a072c3690205020e23888c880bf0b3418f403580be00d42448083067a02f41ed828f0056000c1ad80bf074203c40804083806a12240788217006a039c2dd81a7086e102439483e3065a0c4202dc2070f1900d601a810900bd00d610b85bb00be1f5413c868501ca00d419e83db178e06bc0d2844700b6000e5e380bd0ad6230c12c8315091e04fc1de8002806b039401a80e5042e017c3ea868504f216ec0d781a5088e039c02dc057009e101c1c682c900b6020c3f7817707ea2bbc09283d103e5016e443861d15d2016c61f40e786ae017a072c05f01ca121c19e80bd07b6039c090829e82030b5412340e580be0e0c02f82170faa088408781050e5e1a1413c835700b2015c02780e5039214ec51881e901960324136810106aa0c9432440e58faa1a14027872f087e2aac1aa864904a209a416f80e484d30e9c050819d0d621b241308884844309e422381a5035e1a141f6835700b2015c02783e11115085e088805e83570c942644139861228745cb402f87aa00ba093c1611319048e20984030a39017e17281ab00be0f8c093813901e2048c07c82f9040a00b42ff840304e9048e02f8127051206ac09c8035024600d417983e30916147c26b82050d52194c3594139840a1b02093c12700be0f8c1728469027203c42dd850301f21c9c3e68403034f081c0d3418b840e09a209cc827024f017c19a83e3024e00d4234848b0a4e147c27c82e909ae062c394823d132609841b4821f0272224a093c1ab00be0cd411983e31271017e02f82e501e2088c3174035890a30541f28bc70a7200d42ca410388e6303c25f8bf280bf) (q (ReplayFast.packedGroup 6 0x8e451a824301aa006600c800700360c0a037c0150926115c04e81d9189e29ac355846500de1e541ae835506b617ac3de8775087a086c53887c505960712037c49308ae02740ec8a6b189e005435580a1020e17aa00aca7114d6313c04e849308aa27bc24b845703b2005403980bd03220bfc27b835506b60b4c1cc806704e602e40a5806e832307dc34c40bd8926115c04e81d9002a01cc05e849703ee044409f83eb03161a8a05ec9ef189e124c04e806706aa29ac1b6801508ae076409d81f700e21b14194891e80cf046403340738222125c1f58073016e124c22b809d03b229ac357807105e220f432a8c6f063d01ce03980b783ee0052039c49308ae02740ec807106d20c8c16f80150926119c62789ef00e60dec1854073816e0ff410f81e51162019e5ac8238802b29ac4f78a7100e602f408380150142174c2ed811100ce175200ac107002a27bc0e185d0817b00540398c4f13de1bdc05081070bad0056039846514e2313c53589ef06ba0d541ad80150e06175c374871d0e261c2c10d84050596226a00ac49313de0d6c1aa835d00e611945388467092e29ac00a87010e121c5c37385d503220dac20880bc802b119400a87050bb61bb4119870f04360b8c4ca8720802b0f4400a818b0dc900562088465080a0b2c15f8015138901ce538849308ae02740ec849707a2119c6278a6b13de19c433a841100e60d541ad80710cce1b141134073813a070c03941d5831607260888082838b10144ee40678822019a039c49308ae0764627849714d627bc2e1867102160fac33a841100e5070e2498457013a07646278a6b13de070c334866b0ce2044418d8070838727bc24b8c4f14d6028437886f70222070609f83eb03161bea0ddc3cf05a2075444841b7836e05340a88808836f201c0ad88ac836b22dc0a88816835b07dc37441a788ca0d7462c8c4f0baa0fac389821b06b61c5c373802f158210141ad86e68323086c4ed8082831b0ca4023418b8652095a07cc00301f21c1a0b0c1a302c106260018562830f28ec3f041478402051a0c2c3d508510606001855a8267000c3504095812a04ca0bbc0630d9d0456190811482c310142b0407980f2214c0a888fe813f064c3a24083810601c60b980710d82027c1f581ee80e301c4016408382fe1b0a038c003069601c409f84630cde1acc170818107a20f9c0bb86bd09ea0e1c23c813b09fe14541fb81b702c2082c10f80828303027c3d5866f083e0f845cc86bd028a103409d8415124501c6038835b0d1d01c635983ff05920a74038824f05ba060426284f103d605de33783e702ed01c63378b3500e21af20c0c6b30d5216a4153403b80760e64228409f813e05fc5cc86c2813f060436086bd07ae05fc36181870d02061401685ff059e19bc17b84f10a16027a0c3c22f02e506160c086c1081e00b20c0c0030cde05fc36189d70d7a27a4354826107d6065c0ca824882ff000c46d417785ee1af20b9c00303221b64100866e82e3000c0fb872482df284c4d940fd881e03f20b5c49d05ed059e08e8a0d0301053e001814f0059058e0e68090829f07dc3914109821219da002c111029e0e0c1c08005087e06240b381310f0212b40b141678222249404841638416083c0e58358829f053c45183eb0a6d053e4d98100828f07ec07b4143981e12fc1d741378922024207bc0030cee292430d81bd1366278c4ed8a1b024a027437e85dd08c6004c370819d02ee1bbc38883570e321f64073403996ce12fc01c40ed87ba1b6a049c66b06d619b2031c003084101361ff840f167100a60df81310099008e0118a411366278c5a78093005216240bc80610a1e036a014c0630052278a011c0630a1a008c4d980271426026a013c589002d008e0a1850d012e03b407b822d031a0c74011802702fe05ac0a38201026d051e2fb81f70c11050e0318143031a026a0a1c0f70459018e08e80630bf605064598a4080c7050c031815b02ae050446e4143989e2d62031c143189e05140a3800900c60c720a1c84702aa208c0a0cc4f16ad04fe001813f02821bd209fc13f0e71050600981f70d3904fe0fd86f4826f000c0fd85f4826707545a6412b800608a208dc3251049014e08d80530ec504861ff847506ce166208dc0130d92000c0fb871e81d705cc3144053800606b201ac3ff0b31001609089b302420d541ab8519026a00141228399072e046c02b80eb037a004c02981d8802f06f401a4005800a005c122825d138e046a090ca71020104262ee80a10df90406088809081fb0da458b83c881f3081433540f383ee07fc35840ef8c6e0f1a037c14100dd038e17e88cb0b99037e2318230813f101c04f40bf8262070205ec4050a3902ee2868240817308ac453829104ee207a05ac71903ee1b0a04cc69703ee1bba048c0030bf501e60a9815f105901ce337866900ce19aa000c003000101ae29a89b50875019e191806586d22a1c1e4405b87c2220202bc3b91555014e02a8512809701dc5174035829e0634520401f80e618d200ac21b03e5000e00a88670005005600f8015000627a401a4015803e000c00a8a7d0069005600f800300d601a400b803504ce038c001801f00ba01a4002831d00962b2400a403585420e9200fc3a90005005602e806b00d2019c57c8005002a06c409b82d08007000c4fa801e8053) (ReplayFast.packedGroup 6 0x20c1e883e500a604ec1b38143005900ae19080570006019c19f8339067a029c05a802b03ee1bf40358725059a02b40dc86ee815b000c37e835f02120412035c00303de186c17080f10e46153c2ee402b80ce0cfc1908339067a029c02b86a505c200ac1ee83e100a605dc60a80f103de053c12780e30e1a181a015c05700ce0cfc19c833d0642029c05687870d4a0b842b380f7000602c40f786070056093c078814f01c61c32015cc1507460e6c0298b5700d61df422c84530276092419b802a816303dc00180b502ee02c4127839b029e0e34029816b030902c61668057008e13342758a04815b1a9400180b500e6082401640a782fe0f8c02b83671271019e02b8067014e0f8c088806f00060d1c0bf80a986b6079c16381ec814f029c033806f0222000c02b82e306421c641a3835b0dde0b1c1c4829d0e45029e02b806700de0b8c190800303ee07fc0888347016a0d6c051c073058e0e2414e802c8143000c0bf871880cf015c00183450092019c02086c503ee023e1b3836b0e0101060208153029602844734041924205640af815d11ae20e402088f480cf2754001806680af015c03481f703fe028c047801513d22e641a286a70d6a020c1ee80e50059028e0098056813306f44d98571022e0362034c00301321c44034805700062e6438580150e1e27a41a286ff03161c2204cc0030132015a034c00300ae01a43888099840a004c33640698006275c38583eb000a124462c870908a611fc379839b0dfe093c15d40578006015c36b82010cda081c0a3806908fa275c62783e71112138c570870f067e184438486f3080e037c37f406980ae000c36b82010cda081c0a38069013204c45ab8611014e1c3c1f58005092e2c7c384804901460f7405040a78006015c36b819d042a0804336847107ae10442038199015a087c25a81748133015c00186d7040226cc336405783f607dc33f89b303fe07ec3aa80a709c607dc33f8ae10e6e1d3419780a90ea60f8409886230132101c02b83cb189e0cfc1a4405783f6029c054875303ee19fc0ff875509c61d345708737026202640d7832f00062d5c034813b00ae0cfc47940a983fe07ec5228754814f07ec0fb867f03fe1d54001845708fe11f43a18b5700d229ec130805707d60344124405787ba04ec3a18753035e104404c8bf511f2015c47b40a380060d241b481fb0dfd02861dd892100820c32034c0030e9e07ec385405d80ba01a40d94099833e068c311408f800602c2039c003013101c60b8817680df03cc07c401d87ce1a0a003c0db000e0072027c6970b9a013c30340478d4a2cfc35d404386ca260c171847704c20ca461a4039899e01ba015cb0d1211002e0058a47008500761a08203041d006e1c787a6802b125c1f58013002a006c24b83d114d627bc00e866b0056040c016402b802a29ac4f78092803b005400e801b092e0f44249846708ae29ac208802b0072087c10681110472035c038883d033610bc28383f90d4d00e620883d1094614fc27882bd005900ae00e801b002a075200ec013002a00b400e801b092e0f4407281c8803b005453580130d5d00560fb8111003a00ac4f78a710df629ac382801513da1c5a00eca71007200ac2498455189e29ac4f7835506da08cc1ad804705a6029c00e821300e60544439407380e60a2c141886c80e72564148885a8073125c1f5802b092e07dc1cc8273022229ac62784f7003627bc38282610e2e01cc19480b902ae2182015c039049e119400d8015092e29ac4f781f70222041c047821b00560d6c0d3818b05de1014372402b80561c0437882cd065e2cf2015c02b0381023e2e9818b0ba900e600d81f708ca27bc047818b007202a400d8411092e0f44249846713de028405140a98432087408586128143107c20381a106ae184a01cc9ef092600540fb801b04c2104420f8465092e0f44233845307420494050806f0072028c1ff80a906b61be2051ca170986151201cc01b0316124c22b89ef0436028c10f80390e2a042c2ec40a3847205e410540a18822134426584d509f212a417484b9165a2d9c227821f03a608e424c8ae4811f07dc2328a6b13de0444380808f0436041c2e9408f94d627bc24b801b002a0f4416682bf080a1b941ad86f10dfe0cbc082406f864a092a032c08f07860a2c13f8902803b09ac136801d0291011e06782fe8037313c4f7801b008e02844f78497189e006c1f5806f13de29ac627801b00ca0b344f78497189e006c24983d108ce0da401a81f70e3502860fb871280e70abc169404786aa011c00d8c4f092e27bc1f5806f83ee1c72023c01b189e27bc023840506ae06b2023c10b0036313c53589ef008e07dc37b4047808e01960fb8702808f0b7c0fb81ab0bad006e0888065092e0f44627801300e20da400d869107d61b1c19482c7008e10141e980a28037004c627801b06b61a7a032c01b189e29ac35589db0f29006e6278a6b0036004c355401b8026005408889ed00e1005600a849308ae02740ec8c4f003602dc34f806f064a29c4088807104ca019200dc49707d60054627809d09260d541ad845703b2006c03886b50d221b1c62d802c80370d6c1aa835d002a313c00d85ef0bce17b42f98c5b0be1006e10d846506b6005462782ed002a313c04e849308aa0d54535843d05fe119c4f78a19043e)))) (q (q (ReplayFast.packedGroup 6 0x1ccc1a380d3061e00ec156801a802b26cc00081fb001e07fc004862d0b0a04b400a81f513c50056002875d071e1edc3c3839b0e821ccc078824f08c60b1c57785e4801f0024002800103f6000c4eb83eb163e065c007802500a20d2404f87568003000c00a8377000200bc0158adb0cd6138c23e867104c20e14049835706aa199c3348325010100ae00a81cd005603dc10383e3039a03dc0098003037a278c4f289db013a04ac0028a7b0666060430481db080e0382015c01509c6115c50d801300060764015850d012e0a042b8402b89c6115c0ec80550419009600189d707d6125c0cb80490081005602b8001002a000c012871713ae0fac2488b1f032e26ac0478040804b00045cc80030012005401586df004a015c00080470df606e437681bf0c32085423183670e3a11c409187208057015c1b380010006275c1f58491032e26ac02040258012000401a8015000605cc33a800313ae19c423883eb163e125c09b866b06420d0c229836904c2061c33440098026002a000c0090056000407b4015802a00260098008802b00541f0800302c6024407b8207017e11a436c8609059a0cd4203819f006d00560018035002a00941a18047189e05cc338818b13fa19aa012c003004a0c84021832f064a29ac3804043804a0c84001813f065229ac3784025802a013401a83e10006010c027813f0da61b8c1668024809f107c01a83e100860b4c00a800300b21b9c36882cd0346013c1278b11035e068430582150c39013e001804f039e1b9202cc3e1002a000c164840504a2013c02c81a3004a016c38087d10a11016636c81cf0da9013e001833f0045013600a803507c2000c33281730cd20b3419780430cce00960b08ba90a21005601a83e100062e6400980150ce20c844f480250cd619a413080430226199a023cae1016629fa021c35b13d22e6400180430cd61bc43818013037e118c20886d502da183a021c003008604fc0c586f68087010c00186710e26004c0df82cd038e1b6c30a85111309010e23180030086020c00981bf08221b640b6861280870b34580836500d100d60158043005e000c0fb8201008e2c7c36a80350dbe275c36d80ed01ca1b7201ac6d508e60da41f082cd006a1b72023c00303ee08041f583e70dbe1b6c0c589e90da900be1008003008607dc0e6817315b61b5402b836b09c611f436d8345092e0fac36f8b970a7e150426c84a9023600bc0c4835b0da1010e0e6800a805707dc0b181cd001100961a180148017015c001802b002a00240fb81ff0ace002c03782e3004a1a94192811101060d94051836d058a0b340e381770a860f244f3840b043e07842a58a3f118a01dc15c83e8804b0444015800903ee07fc005801500de020c194835b00cd002e0158015001207dc0ff800b01e21732005c00b06b604440158015001207dc63f80830016037402b8025008e00540fb8c7f010611d41b3810f0085011e07d828d0f5e2d7c273404381ba000c107820d023a116c0e583a107362d3428c817b0136223425281df042500960fb81ff0d4a015c127825904a6011c26584df01d62b1c10f80d705cd002e088800903fe00ac00a807303ee020c163805701ba0d9c0058607009e01640718409004a1fc40b287f2804b0d9c4ee400b858e002c2a184ef1349002e0ff81f70c52087c5b08177029e0f8409040098056005402b800302220284021804d01ee0024326835b06ba1bbc2ee82c706ce002c30d81ef16c20f9410f837d150a0c4a005c21b08ca10244ee4009809a00ac00a800300ae009403781110142010c07b85790012002c1ad80a88017005407b80030c36086423280570dde0b1c20483670a35002600a800316c206a40b3810d01360c7403e80b10012002a026c1110099010e0888043009b000c07f80a68087015c0158015022202840018071059a010c001835b0c9a02b2021c6ef18b61c8a012c1110056005402b80030142009410283e3054a079c031826f046a19a2012c057005600540508365009a000c07b851700860094439815b02ae054449d88e51416247a012c089063a284c01288e503a22292021c365002a000c4b782cd058e1c94377805f10e601f40218443010e0102021c36506020f9402982610086259414d84f70561017e001815f02b605444bd893b123e0f945ac404d802a000c088832d065202d2015c04d068a00ac4f483d10642015c1f580b703ee020c05c86af0d8a2e6402f86aa817307dc5cc82e306ca11ec05c86c7059a0de427684d9061607840c640b988f60d94171813b04c227cc26d84f907620e1c01640b7805601341f5834506860c845cc89e900ae000c05b85cb0e021c5c389808f027102de5cc8003016e1c14381808f00bd02de5cc836505c6000c05b82cd06f213b426c89f301fa1c6a05bc0030df60c6c38e404d80560c8402b8003009a07dc1028111014202dc037834705c60d9405c872507ca014c4f9835b09b20aa437740b9859a03f439140b786420ce4058c1f7040a02a600186fd01e20424073404d82220132051c47b01062c641bc81e105b5019e02b82e30145018e00180a8809b0c84015808307a2000c03381ff009a11a41f2848b0ce2147c1748057050a00b2026c3d10642018c166804d0059019e015808300ae0f4407b806700e201ae16681210059019e02b80f70056) (ReplayFast.packedGroup 5 0x7c00b80c0801f003c01040178042031c5358016804300545318020804b20b40ad88ea804300140d78015001e077400a8005035e003c00b81d908ae138c00b8019000a06bc00383e7073227a400280030182018403a841d142609b41e7400f802e001c1f38015008e00640008003018a02bc06380ab00460b4404a8399072e04b4007811515fa02342504017800207fc00a800503f6005c0098768802f0054009800103fe00544ed81fb0e82118c0028017015606f40eb8125026218b40d2803d080e049c520401793c6005600a845708aa00640038003002e11fc2d64017800a000c1f688cd0279005600580350002001c0ff81fb0d1200361f3800103f600d40068083000a1a1c0ff86890d06062c4f4867c801b138c08040078002001c0f1814b02a600343ef80c911550036000800703c6077c09d81fb006a002400680910d062c7c54889a70cfa020c1a184b10cf500360048001000e078c0a681530006003400a89e30c86031445c400d8012000400381df029a054c00281ff01de01e449680c516960764066818f08ae252c14b8495096d001e0028001006a003401f815f0306190c00b80ef011603d406182c1113200940b4817d10fe01ec01088c701d2001a012c00d02be001401f86430306022c1608001002e03bc0ff81b1031e108c0658497096e0a5c1054017802e003401f8044802f003401f8643000a000c00f84f3001a00fc0c18643000a06bc0bc800103fe07ec01a8003004a005c3444025801a00fc000815f01de190c002804b003e06bc02e818303f600d458f8a91006619f41ba808306d22482006c00103f600d40068009004a024458f8a910cfa020c1b4836d12410096006883b01920024006883b0002000c077801b8a1a05ba006c005006a003400d802f0036004c00081ff000a07ec1f087688037001400081fb006a006c01b89b30036001400081fb163e2a4450983e106de1d243ad83690081003600081830c86009403c81e1100e00ac00d800d000a00040fd8035035e007c019803787c21a1a019c003025204bc58f878f060d00ae01286430306001400081ff03f600d401581af0aaa1a22015c013000a00d40174025800a00d4012802b005f0f840bb402b8c86000c01a800103f607fc0c180250026005434440258c86001400180bb0037001401a89d500260f741f086c6802b1434013400f80ca077c0194005800207fc0fd803500060024002868913ae0fac58f8683032e19f40ca8192800b292400081ff001207ec00780050b0a1d74001862d002a0f4421283e5007a014c09d89b3026a04b41cb839916ae06f44f189db060e1d0432582f50046)) (q (ReplayFast.packedGroup 4 0x240018097000a18e4003800d0012219c00189b313c600c4052839313ca06f404b800f08fa2ddc04c8890801f001c00688671366278c01880a5072627944ed809d037a00040ff81fb0e821794231800103fe07ec0028769026204b431680d9056e00e40994007800e00141f6800f001a002400189b313c614340138097000e0014008848d07320cfc29781ba8023003400180230022003c0068003001214344d98027012e001c002839906ae0b5c08a4011801a00240018023001e14344d98027012e001c002839905b20452007c00d0012000c00d400d800207ec01a800d0d0604ec00286870012087c00383d100fe00b2006c035000207ec0ff868907ce001a004c007000207fc0fd80350012007c344801d000e00240068011019e00540458551000207ec01a801f000a1a1c0078016801b00d4004801f000207fc0fd8689000e12340064011801200040fd8035003e001434381ff0d12003c00380d5010a00442a88c4f00321a0a008c00103fe00d400481fb003e1a246278009000207ec01a801f000a1a1c00786830276104428c801102aa105447c401f87e20844004800f000a005406a81af00da02ac0578028803304ec20887b11201005e09d8411036a07844804015801e00040db81e303c20092007c015002600640028003001e) (q (ReplayFast.packedGroup 1 0x502000c00b0006001c08e80010232051408f820a800300d4002800103f61a1c1f0805703fe1a2423e84e300d6020a003c0090016001a004c013000f) (ReplayFast.packedGroup 0 0x1c0018001023a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18702 : (runProg 6 (evenMask 217) (s18702,get4 s18702 0) p18702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h76 h80 h84 h93 h94 h100 h109 h114 h117 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s18702 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z6740,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u28 (R u20 Z1405 20) 28),(R u62 Z2780 62),Z5203⟩,⟨⟨(R u71 Z363 71),Z6978,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u36 Z1828 36),(R u121 Z3048 121),Z5345⟩,⟨⟨(R u71 Z751 71),Z7604,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2189,Z3805,Z5474⟩,⟨(R (R Z1124 u94 94) u118 118),(R u110 (R u80 Z2493 80) 110),Z4458,Z5733⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6801,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u63 Z1560 63),Z2884,Z5238⟩,⟨⟨Z459,Z7158,Z459,Z459⟩,(R (R Z1922 u109 109) u117 117),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5378 u117 117)⟩,⟨⟨(R u65 Z853 65),Z7630,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2242,Z3859,(R Z5503 u117 117)⟩,⟨Z1197,(R (R (R u114 Z2611 114) u118 118) u122 122),Z4654,(R Z5766 u109 109)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6831,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u65 Z1695 65),(R Z2929 u128 128),Z5272⟩,⟨⟨Z545,Z7264,Z545,Z545⟩,(R u71 Z2022 71),Z3656,Z5400⟩,⟨⟨(R Z964 u84 84),Z7730,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u76 Z2281 76),Z3884,Z5615⟩,⟨(R u121 Z1271 121),Z2658,Z4935,Z5799⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6865,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u36 Z1773 36),(R u62 (R u57 Z2966 57) 62),(R Z5308 u117 117)⟩,⟨⟨Z658,Z7548,Z658,Z658⟩,(R u57 Z2089 57),Z3735,Z5441⟩,⟨⟨Z1023,Z7824,Z1023,Z1023⟩,(R u110 (R Z2396 u109 109) 110),(R Z4298 u117 117),Z5644⟩,⟨(R u28 Z1347 28),(R u36 (R u20 Z2685 20) 36),Z4981,(R Z5847 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6753,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1487 93),(R u62 Z2792 62),Z5209⟩,⟨⟨(R u71 Z367 71),Z6988,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u36 Z1832 36),Z3071,Z5350⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z7610,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,Z2210,Z3827,(R Z5481 u109 109)⟩,⟨(R u71 Z1158 71),(R u57 Z2524 57),Z4548,(R Z5743 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6806,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1585,(R Z2899 u64 64),(R Z5243 u117 117)⟩,⟨⟨Z476,Z7206,Z476,Z476⟩,(R Z1949 u46 46),Z3335,Z5383⟩,⟨⟨Z895,Z7680,Z895,Z895⟩,(R u36 Z2247 36),Z3863,(R Z5600 u109 109)⟩,⟨Z1223,Z2623,Z4667,Z5772⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6837,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u65 Z1703 65),(R u57 Z2939 57),(R Z5285 u109 109)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z7340,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,(R u36 Z2042 36),Z3677,Z5410⟩,⟨⟨Z969,Z7792,Z969,Z969⟩,Z2310,Z4102,Z5622⟩,⟨(R u121 (R u93 Z1279 93) 121),Z2662,Z4945,(R Z5818 u109 109)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z6872,(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1814 u100 100),(R u63 (R u57 Z3019 57) 63),Z5317⟩,⟨⟨(R u110 (R u80 Z682 80) 110),Z7576,(R u110 (R u80 Z682 80) 110),(R u110 (R u80 Z682 80) 110)⟩,(R u121 Z2119 121),Z3758,Z5459⟩,⟨⟨Z1076,Z7830,Z1076,Z1076⟩,(R u63 Z2407 63),Z4318,Z5650⟩,⟨(R Z1388 u92 92),Z2697,(R Z5021 u109 109),(R Z5864 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6760,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u63 Z2830 63),(R Z5214 u109 109)⟩,⟨⟨(R u1 Z392 1),Z7022,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u36 Z1836 36),(R (R (R Z3119 u92 92) u122 122) u128 128),Z5368⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z7616,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,Z2223,Z3831,(R Z5486 u109 109)⟩,⟨(R u71 Z1167 71),(R u121 (R u114 Z2542 114) 121),Z4582,Z5750⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6811,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z1607 28),(R Z2904 u64 64),(R Z5260 u109 109)⟩,⟨⟨(R u76 Z481 76),Z7223,(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1973 u118 118),Z3446,Z5388⟩,⟨⟨(R u114 Z908 114),Z7708,(R u114 Z908 114),(R u114 Z908 114)⟩,Z2254,Z3875,Z5605⟩,⟨(R Z1231 u84 84),Z2637,Z4704,(R Z5784 u117 117)⟩⟩,⟨⟨⟨Z268,Z6852,Z268,Z268⟩,(R u36 Z1723 36),(R (R u57 Z2948 57) u61 61),(R Z5290 u109 109)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z7492,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,Z2072,Z3712,Z5432⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z7800,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,(R (R Z2319 u46 46) u61 61),Z4248,(R (R Z5628 u109 109) u117 117)⟩,⟨(R u28 Z1302 28),Z2666,Z4956,(R (R Z5828 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z6877,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u36 Z1820 36),(R u63 (R u57 Z3029 57) 63),Z5322⟩,⟨⟨(R u7 Z720 7),Z7583,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2136,Z3763,Z5464⟩,⟨⟨Z1084,Z7844,Z1084,Z1084⟩,(R (R Z2450 u109 109) u127 127),Z4342,Z5715⟩,⟨(R Z1392 u92 92),Z2735,(R Z5047 u117 117),Z6081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6766,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u62 Z1518 62),(R (R Z2875 u117 117) u127 127),Z5219⟩,⟨⟨(R u65 Z424 65),Z7105,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u36 Z1842 36),(R u62 Z3192 62),Z5373⟩,⟨⟨(R u65 Z845 65),Z7624,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2238,Z3839,Z5492⟩,⟨(R u71 Z1175 71),(R u114 Z2602 114),Z4602,Z5759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6815,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2923,Z5265⟩,⟨⟨(R u76 Z522 76),Z7246,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u71 Z2016 71),Z3570,(R Z5394 u109 109)⟩,⟨⟨Z917,Z7726,Z917,Z917⟩,(R u76 Z2272 76),Z3880,Z5610⟩,⟨(R u57 Z1239 57),Z2645,Z4724,(R Z5793 u109 109)⟩⟩,⟨⟨⟨Z297,Z6859,Z297,Z297⟩,(R u114 Z1757 114),(R u121 Z2961 121),Z5296⟩,⟨⟨(R Z620 u29 29),Z7499,(R Z620 u29 29),(R Z620 u29 29)⟩,(R Z2081 u100 100),Z3719,Z5436⟩,⟨⟨(R u28 (R u20 Z985 20) 28),Z7809,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,(R u126 (R u110 Z2390 110) 126),Z4278,(R Z5634 u117 117)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R u36 Z2674 36),(R Z4962 u117 117),(R (R Z5833 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 Z333 71),Z6883,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u36 Z1824 36),(R u57 Z3033 57),Z5341⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z7587,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R Z2162 u46 46),Z3789,(R Z5469 u117 117)⟩,⟨⟨Z1103,Z7848,Z1103,Z1103⟩,(R (R Z2475 u46 46) u64 64),Z4364,(R Z5727 u109 109)⟩,⟨(R u28 Z1398 28),(R Z2743 u61 61),Z5197,Z6718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6741,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u28 Z1407 28),(R u62 Z2781 62),(R Z5204 u117 117)⟩,⟨⟨(R u71 Z364 71),Z6979,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u36 Z1829 36),(R u121 Z3058 121),Z5347⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z7605,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,Z2198,Z3806,Z5476⟩,⟨(R (R Z1126 u94 94) u118 118),(R u110 (R u80 Z2495 80) 110),Z4462,(R Z5734 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6802,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1580 93),Z2885,(R Z5239 u109 109)⟩,⟨⟨(R Z461 u12 12),Z7160,(R Z461 u12 12),(R Z461 u12 12)⟩,(R (R Z1923 u109 109) u117 117),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5379⟩,⟨⟨Z859,Z7632,Z859,Z859⟩,Z2243,Z3860,(R Z5504 u117 117)⟩,⟨(R u20 Z1200 20),(R (R (R u114 Z2612 114) u118 118) u122 122),Z4662,Z5769⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6832,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u65 Z1698 65),(R (R Z2930 u118 118) u128 128),(R Z5273 u117 117)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z7275,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,(R u71 Z2023 71),Z3672,Z5401⟩,⟨⟨(R Z966 u84 84),Z7769,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u76 Z2284 76),Z3885,(R Z5617 u109 109)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z2659,Z4937,Z5800⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6866,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1805,(R u62 (R u57 Z2971 57) 62),Z5310⟩,⟨⟨Z669,Z7557,Z669,Z669⟩,(R u57 Z2095 57),Z3737,Z5454⟩,⟨⟨(R u93 Z1054 93),Z7825,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2401,(R Z4300 u117 117),Z5645⟩,⟨(R u28 Z1349 28),(R u36 (R u20 Z2686 20) 36),(R Z4987 u117 117),(R Z5848 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6755,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2825,Z5211⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z6990,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u36 Z1833 36),(R Z3092 u64 64),Z5363⟩,⟨⟨(R u80 Z800 80),Z7613,(R u80 Z800 80),(R u80 Z800 80)⟩,Z2212,Z3828,(R Z5483 u109 109)⟩,⟨(R u71 Z1161 71),(R u57 Z2525 57),Z4554,Z5744⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6807,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u93 Z1591 93),(R Z2900 u64 64),Z5244⟩,⟨⟨(R u76 Z478 76),Z7213,(R u76 Z478 76),(R u76 Z478 76)⟩,(R Z1950 u46 46),Z3337,Z5385⟩,⟨⟨(R u114 Z897 114),Z7683,(R u114 Z897 114),(R u114 Z897 114)⟩,Z2248,Z3864,Z5601⟩,⟨Z1228,Z2632,Z4668,(R Z5779 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6838,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u65 Z1704 65),(R u57 Z2940 57),(R Z5287 u109 109)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z7366,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,Z2044,Z3707,(R Z5412 u117 117)⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z7796,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,Z2313,Z4114,Z5623⟩,⟨(R u121 (R u93 Z1280 93) 121),Z2663,(R Z4948 u117 117),(R (R Z5819 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z6874,(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1815 u100 100),(R u57 Z3020 57),Z5318⟩,⟨⟨(R u110 Z685 110),Z7579,(R u110 Z685 110),(R u110 Z685 110)⟩,(R u121 Z2123 121),Z3759,(R Z5460 u117 117)⟩,⟨⟨Z1077,Z7833,Z1077,Z1077⟩,(R u63 Z2413 63),Z4330,Z5710⟩,⟨(R Z1389 u92 92),(R u114 Z2703 114),Z5024,Z5866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6761,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u62 Z1513 62),(R u63 Z2836 63),Z5215⟩,⟨⟨(R u65 Z418 65),Z7024,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u36 Z1837 36),(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z5369 u117 117)⟩,⟨⟨(R u80 Z808 80),Z7617,(R u80 Z808 80),(R u80 Z808 80)⟩,Z2225,Z3833,Z5489⟩,⟨(R u71 Z1169 71),(R u121 Z2547 121),Z4584,Z5754⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6812,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z1611 28),Z2910,Z5261⟩,⟨⟨(R u76 Z482 76),Z7224,(R u76 Z482 76),(R u76 Z482 76)⟩,(R u71 Z2010 71),Z3454,(R Z5390 u109 109)⟩,⟨⟨(R u114 Z909 114),Z7713,(R u114 Z909 114),(R u114 Z909 114)⟩,(R u36 Z2256 36),Z3876,Z5606⟩,⟨(R Z1233 u84 84),Z2638,(R Z4712 u117 117),Z5786⟩⟩,⟨⟨⟨Z294,Z6854,Z294,Z294⟩,(R u114 Z1744 114),(R u121 Z2955 121),Z5293⟩,⟨⟨(R u76 Z587 76),Z7494,(R u76 Z587 76),(R u76 Z587 76)⟩,(R Z2077 u100 100),Z3713,Z5433⟩,⟨⟨(R u28 (R u20 Z979 20) 28),Z7801,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,(R (R Z2320 u46 46) u61 61),Z4254,(R Z5629 u109 109)⟩,⟨Z1313,Z2671,Z4957,(R Z5829 u109 109)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6878,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u36 Z1821 36),(R u63 (R u57 Z3030 57) 63),(R Z5323 u117 117)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z7584,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R Z2157 u46 46),Z3784,(R Z5465 u109 109)⟩,⟨⟨Z1088,Z7845,Z1088,Z1088⟩,(R (R Z2451 u109 109) u127 127),Z4350,Z5718⟩,⟨Z1393,Z2738,Z5048,Z6089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6793,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u62 Z1519 62),(R Z2876 u127 127),Z5220⟩,⟨⟨(R u65 Z427 65),Z7115,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1871,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z5374 u109 109)⟩,⟨⟨(R u65 Z847 65),Z7625,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2239,Z3840,(R Z5499 u117 117)⟩,⟨Z1182,(R (R (R u114 Z2607 114) u118 118) u122 122),Z4614,(R Z5761 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6816,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z1689 65),(R (R Z2925 u118 118) u128 128),Z5266⟩,⟨⟨(R u76 Z525 76),Z7258,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u71 Z2018 71),Z3619,(R Z5395 u109 109)⟩,⟨⟨(R u20 Z926 20),Z7727,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2274,Z3881,Z5612⟩,⟨(R u121 Z1265 121),Z2647,Z4921,(R Z5794 u109 109)⟩⟩,⟨⟨⟨Z298,Z6860,Z298,Z298⟩,(R u114 Z1758 114),(R u121 Z2962 121),(R Z5303 u117 117)⟩,⟨⟨(R Z647 u109 109),Z7508,(R Z647 u109 109),(R Z647 u109 109)⟩,(R Z2082 u100 100),Z3721,Z5438⟩,⟨⟨(R u28 (R u20 Z987 20) 28),Z7810,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,(R u126 (R u110 Z2391 110) 126),(R Z4282 u109 109),Z5635⟩,⟨(R (R Z1339 u94 94) u122 122),(R u20 Z2675 20),Z4963,(R Z5843 u117 117)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6895,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u36 Z1825 36),(R u57 Z3034 57),Z5342⟩,⟨⟨(R u71 Z742 71),Z7598,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u110 Z2173 110),Z3791,Z5470⟩,⟨⟨Z1108,Z7849,Z1108,Z1108⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z4434,(R (R Z5728 u109 109) u117 117)⟩,⟨(R u28 (R u20 Z1399 20) 28),(R Z2744 u61 61),Z5198,Z6727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6750,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u28 (R u20 Z1409 20) 28),(R u62 Z2786 62),Z5205⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z6985,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u36 Z1830 36),(R u121 Z3059 121),(R Z5348 u117 117)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z7607,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,Z2204,Z3823,Z5478⟩,⟨(R (R Z1127 u94 94) u118 118),Z2507,Z4464,Z5735⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6803,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1581 93),Z2888,Z5240⟩,⟨⟨(R u76 Z469 76),Z7167,(R u76 Z469 76),(R u76 Z469 76)⟩,Z1924,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5380⟩,⟨⟨Z864,Z7639,Z864,Z864⟩,(R u36 Z2244 36),Z3861,Z5506⟩,⟨Z1217,Z2619,Z4665,(R Z5770 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6834,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u65 Z1700 65),(R u57 Z2933 57),Z5275⟩,⟨⟨(R u76 Z574 76),Z7287,(R u76 Z574 76),(R u76 Z574 76)⟩,Z2030,Z3674,(R Z5408 u117 117)⟩,⟨⟨(R Z967 u84 84),Z7772,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u76 Z2287 76),Z4058,Z5618⟩,⟨(R u121 Z1276 121),Z2660,Z4939,Z5808⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6867,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1808,(R u62 (R u57 Z2972 57) 62),Z5314⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z7561,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,(R u121 Z2112 121),Z3738,Z5455⟩,⟨⟨(R u93 Z1060 93),Z7827,(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2402,Z4306,(R Z5647 u117 117)⟩,⟨Z1358,(R u114 Z2693 114),Z4989,Z5850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6757,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2826,Z5212⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z7005,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u36 Z1834 36),Z3105,(R Z5365 u109 109)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z7614,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,Z2214,Z3829,(R (R Z5484 u109 109) u117 117)⟩,⟨(R u71 Z1163 71),(R u121 (R u114 Z2535 114) 121),Z4562,(R Z5747 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6809,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1604 u127 127),(R Z2902 u64 64),Z5245⟩,⟨⟨(R u76 Z479 76),Z7216,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u110 Z1952 110),Z3375,(R Z5386 u117 117)⟩,⟨⟨(R u114 Z899 114),Z7703,(R u114 Z899 114),(R u114 Z899 114)⟩,(R u36 Z2250 36),Z3873,Z5603⟩,⟨(R Z1229 u84 84),Z2634,(R Z4696 u117 117),Z5780⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6848,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1706,(R u57 Z2945 57),(R (R Z5288 u109 109) u117 117)⟩,⟨⟨(R u76 Z581 76),Z7383,(R u76 Z581 76),(R u76 Z581 76)⟩,(R u36 Z2047 36),Z3708,(R Z5413 u117 117)⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z7798,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,(R (R Z2316 u46 46) u61 61),Z4116,(R Z5625 u109 109)⟩,⟨Z1288,Z2664,Z4950,(R Z5820 u109 109)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z6875,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1816 u100 100),(R u57 Z3021 57),(R Z5319 u109 109)⟩,⟨⟨(R u80 Z689 80),Z7580,(R u80 Z689 80),(R u80 Z689 80)⟩,(R u121 Z2125 121),Z3760,Z5461⟩,⟨⟨Z1079,Z7838,Z1079,Z1079⟩,(R (R Z2448 u109 109) u127 127),Z4334,Z5712⟩,⟨(R Z1390 u92 92),(R (R Z2717 u84 84) u100 100),(R Z5031 u109 109),(R Z5869 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6762,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u62 Z1515 62),(R (R Z2872 u117 117) u127 127),Z5217⟩,⟨⟨(R u65 Z421 65),Z7027,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u36 Z1838 36),(R (R Z3121 u92 92) u122 122),Z5370⟩,⟨⟨(R u65 Z840 65),Z7621,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2236,Z3835,(R Z5490 u117 117)⟩,⟨(R u71 Z1172 71),(R u121 Z2548 121),(R Z4590 u109 109),Z5756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6813,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1630 u16 16) u64 64),Z2911,Z5263⟩,⟨⟨Z491,Z7225,Z491,Z491⟩,(R u71 Z2012 71),Z3528,(R Z5392 u109 109)⟩,⟨⟨(R u114 Z910 114),Z7723,(R u114 Z910 114),(R u114 Z910 114)⟩,(R u36 Z2259 36),Z3877,Z5608⟩,⟨(R Z1234 u84 84),Z2643,(R Z4716 u117 117),(R Z5791 u109 109)⟩⟩,⟨⟨⟨Z295,Z6856,Z295,Z295⟩,(R u114 Z1746 114),(R u121 Z2956 121),(R Z5294 u117 117)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z7496,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R Z2078 u100 100),Z3715,Z5434⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z7803,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,(R u126 (R u110 Z2386 110) 126),Z4262,(R Z5630 u109 109)⟩,⟨Z1322,(R u36 Z2672 36),Z4959,(R Z5830 u109 109)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6879,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u36 Z1822 36),(R u63 (R u57 Z3031 57) 63),Z5324⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z7585,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R Z2159 u46 46),Z3786,Z5466⟩,⟨⟨Z1098,Z7846,Z1098,Z1098⟩,(R Z2452 u127 127),Z4358,Z5720⟩,⟨(R u28 Z1395 28),(R Z2740 u61 61),Z5193,Z6513⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6795,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u62 Z1520 62),(R (R Z2877 u117 117) u127 127),Z5236⟩,⟨⟨Z440,Z7141,Z440,Z440⟩,Z1879,(R u63 Z3228 63),Z5375⟩,⟨⟨(R u65 Z849 65),Z7626,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2240,Z3854,Z5500⟩,⟨(R u20 Z1193 20),(R (R (R u114 Z2608 114) u118 118) u122 122),(R Z4642 u109 109),(R (R Z5764 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6817,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z1692 65),(R (R Z2926 u118 118) u128 128),(R Z5269 u109 109)⟩,⟨⟨(R u76 Z529 76),Z7262,(R u76 Z529 76),(R u76 Z529 76)⟩,(R u71 Z2019 71),Z3620,Z5398⟩,⟨⟨Z954,Z7728,Z954,Z954⟩,(R u76 Z2275 76),Z3882,(R Z5613 u117 117)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z2649,Z4922,Z5797⟩⟩,⟨⟨⟨(R u71 Z318 71),Z6861,(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1760 u100 100),(R u121 Z2963 121),Z5304⟩,⟨⟨Z652,Z7518,Z652,Z652⟩,Z2083,Z3722,(R Z5439 u117 117)⟩,⟨⟨(R u28 (R u20 Z988 20) 28),Z7813,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,(R u126 (R u110 Z2393 110) 126),Z4286,Z5636⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R u36 (R u20 Z2676 20) 36),Z4964,Z5844⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6955,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u36 Z1826 36),(R u121 Z3046 121),Z5343⟩,⟨⟨(R u71 Z745 71),Z7602,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u110 Z2180 110),Z3801,Z5471⟩,⟨⟨Z1114,Z7851,Z1114,Z1114⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z4438 u109 109),(R Z5729 u109 109)⟩,⟨(R u28 Z1401 28),(R Z2745 u61 61),(R Z5200 u109 109),Z6729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6751,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 (R u20 Z1412 20) 28),(R u62 Z2787 62),Z5206⟩,⟨⟨(R u71 Z366 71),Z6987,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u36 Z1831 36),(R u121 Z3060 121),Z5349⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z7608,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,Z2207,Z3826,Z5479⟩,⟨(R (R Z1128 u94 94) u118 118),(R u57 Z2518 57),Z4546,Z5736⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6804,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1582 93),Z2897,Z5242⟩,⟨⟨(R u76 Z470 76),Z7202,(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z1945 u46 46),Z3323,(R Z5382 u109 109)⟩,⟨⟨(R u20 Z875 20),Z7675,(R u20 Z875 20),(R u20 Z875 20)⟩,Z2245,Z3862,Z5598⟩,⟨Z1222,Z2620,Z4666,Z5771⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6835,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u65 Z1701 65),(R u57 Z2936 57),(R Z5277 u109 109)⟩,⟨⟨(R u76 Z576 76),Z7330,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u36 Z2041 36),Z3675,Z5409⟩,⟨⟨(R Z968 u84 84),Z7778,(R Z968 u84 84),(R Z968 u84 84)⟩,(R Z2289 u100 100),Z4070,Z5620⟩,⟨(R u121 Z1277 121),Z2661,Z4942,Z5814⟩⟩,⟨⟨⟨(R u71 Z324 71),Z6868,(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1813 u100 100),Z3018,Z5316⟩,⟨⟨(R u80 Z679 80),Z7564,(R u80 Z679 80),(R u80 Z679 80)⟩,(R u121 Z2117 121),Z3739,Z5457⟩,⟨⟨(R Z1072 u117 117),Z7828,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u63 Z2404 63),Z4308,(R Z5648 u117 117)⟩,⟨Z1379,(R u114 Z2694 114),Z5007,(R Z5863 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6759,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u63 Z2827 63),Z5213⟩,⟨⟨(R u71 Z370 71),Z7018,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u36 Z1835 36),(R (R Z3118 u122 122) u128 128),Z5366⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z7615,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,Z2217,Z3830,(R Z5485 u109 109)⟩,⟨(R u71 Z1165 71),(R u121 (R u114 Z2541 114) 121),Z4570,(R Z5748 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6810,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1606,(R Z2903 u64 64),Z5258⟩,⟨⟨(R u76 Z480 76),Z7220,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u110 Z1961 110),Z3415,Z5387⟩,⟨⟨Z907,Z7707,Z907,Z907⟩,(R u36 Z2253 36),Z3874,(R Z5604 u117 117)⟩,⟨(R Z1230 u84 84),Z2635,Z4702,(R Z5783 u117 117)⟩⟩,⟨⟨⟨Z267,Z6849,Z267,Z267⟩,Z1712,(R u57 Z2946 57),(R Z5289 u109 109)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z7490,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,Z2059,Z3710,Z5415⟩,⟨⟨(R u20 Z976 20),Z7799,(R u20 Z976 20),(R u20 Z976 20)⟩,(R (R Z2318 u46 46) u61 61),Z4202,(R Z5627 u109 109)⟩,⟨(R u28 Z1300 28),Z2665,Z4953,(R Z5821 u109 109)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z6876,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u36 Z1819 36),(R u57 Z3022 57),Z5320⟩,⟨⟨(R u110 (R u80 Z693 80) 110),Z7581,(R u110 (R u80 Z693 80) 110),(R u110 (R u80 Z693 80) 110)⟩,(R Z2131 u109 109),Z3762,Z5462⟩,⟨⟨Z1082,Z7843,Z1082,Z1082⟩,(R Z2449 u109 109),(R Z4338 u109 109),(R Z5713 u117 117)⟩,⟨(R Z1391 u92 92),Z2731,Z5037,Z6057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6763,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u62 Z1516 62),(R (R Z2873 u117 117) u127 127),(R Z5218 u117 117)⟩,⟨⟨(R u65 Z422 65),Z7029,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u36 Z1839 36),(R (R (R Z3123 u92 92) u122 122) u128 128),Z5371⟩,⟨⟨(R u65 Z843 65),Z7623,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2237,Z3837,Z5491⟩,⟨(R u71 Z1174 71),(R u114 Z2590 114),Z4594,(R Z5757 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6814,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u80 Z1640 80),Z2914,(R Z5264 u117 117)⟩,⟨⟨Z493,Z7226,Z493,Z493⟩,(R u71 Z2013 71),Z3531,(R (R Z5393 u109 109) u117 117)⟩,⟨⟨(R Z911 u84 84),Z7725,(R Z911 u84 84),(R Z911 u84 84)⟩,Z2271,Z3878,(R Z5609 u109 109)⟩,⟨Z1235,Z2644,Z4722,(R (R Z5792 u109 109) u117 117)⟩⟩,⟨⟨⟨Z296,Z6858,Z296,Z296⟩,(R u114 Z1755 114),(R u121 Z2957 121),Z5295⟩,⟨⟨Z599,Z7498,Z599,Z599⟩,(R Z2079 u100 100),Z3716,(R Z5435 u109 109)⟩,⟨⟨(R u28 (R u20 Z984 20) 28),Z7808,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,(R u126 (R u110 Z2388 110) 126),Z4264,Z5633⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R u20 Z2673 20),Z4961,(R (R Z5832 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6881,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u36 Z1823 36),(R u57 Z3032 57),Z5325⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z7586,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R Z2161 u46 46),Z3787,Z5468⟩,⟨⟨Z1102,Z7847,Z1102,Z1102⟩,Z2454,Z4362,(R Z5725 u109 109)⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z2741 u61 61),Z5195,Z6673⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6799,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1553,Z2878,Z5237⟩,⟨⟨Z450,Z7145,Z450,Z450⟩,Z1898,(R u63 Z3231 63),Z5377⟩,⟨⟨(R u65 Z851 65),Z7627,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2241,Z3858,Z5501⟩,⟨(R u20 Z1195 20),(R (R u114 Z2610 114) u122 122),(R Z4644 u109 109),(R Z5765 u109 109)⟩⟩,⟨⟨⟨Z141,Z6827,Z141,Z141⟩,(R u65 Z1694 65),(R (R Z2928 u118 118) u128 128),Z5270⟩,⟨⟨Z535,Z7263,Z535,Z535⟩,(R u71 Z2021 71),Z3653,(R Z5399 u117 117)⟩,⟨⟨Z958,Z7729,Z958,Z958⟩,(R u76 Z2278 76),Z3883,Z5614⟩,⟨(R u121 Z1270 121),Z2656,Z4924,(R Z5798 u117 117)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z6864,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1765,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5307 u117 117)⟩,⟨⟨Z657,Z7547,Z657,Z657⟩,(R u57 Z2086 57),Z3733,Z5440⟩,⟨⟨(R u28 (R u20 Z990 20) 28),Z7823,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,(R u126 (R u110 Z2394 110) 126),Z4294,(R Z5643 u117 117)⟩,⟨(R u28 Z1346 28),(R u36 Z2683 36),Z4980,Z5845⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),Z6969,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u36 Z1827 36),(R u121 Z3047 121),(R Z5344 u109 109)⟩,⟨⟨(R u71 Z748 71),Z7603,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z2186 u122 122),Z3803,(R Z5473 u109 109)⟩,⟨(R Z1123 u94 94),(R (R (R Z2480 u16 16) u46 46) u64 64),Z4450,(R Z5730 u109 109)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R u62 Z2774 62),Z5201,Z6735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18702 ok18702)
