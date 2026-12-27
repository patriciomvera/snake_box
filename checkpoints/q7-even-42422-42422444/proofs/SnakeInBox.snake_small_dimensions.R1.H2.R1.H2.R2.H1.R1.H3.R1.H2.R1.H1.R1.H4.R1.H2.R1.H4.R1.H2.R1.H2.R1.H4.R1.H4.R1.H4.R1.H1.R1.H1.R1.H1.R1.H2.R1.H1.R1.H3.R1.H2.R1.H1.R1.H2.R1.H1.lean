import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s35125 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 864779649745649808) (lf 1144026463994478616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624729795) (lf 954868679756480570) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 792727002032767018) (lf 15369789635) (lf 15369789635))) (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 10994520702000933650442) (lf 1035913683047759900) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928820162573) (lf 126456722931776) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638249700) (lf 7674539165976971395084) (lf 15638249700) (lf 15638249700))) (node (node (lf 10403094675) (lf 327687) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 1035927976698888232) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569923) (lf 125359358771296) (lf 14698569923) (lf 14698569923)) (node (lf 2023607) (lf 7453205266386399789082) (lf 2023607) (lf 2023607))) (node (node (lf 88521223397525) (lf 1106040) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244511) (lf 8412634126500250615852) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853197) (lf 1071933686255829004) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 909831590682116158) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 1035953265466703896) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 1008922871206674490) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134568226422339960868) (lf 111063023550538) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 6346382602072256233604) (lf 112159246352395) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 1008892084880998428) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 15435874376) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291535) (lf 855785093665898508) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108525670547) (lf 9060286522) (lf 117108525670547) (lf 117108525670547)) (node (lf 169328146415636) (lf 8053653544) (lf 169328146415636) (lf 169328146415636)) (node (lf 9003002017000365523092) (lf 81372988268564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 7453250305681208459296) (lf 2007229) (lf 2007229))) (node (node (lf 8117414157133615939724) (lf 94560953106456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 140200686117047) (lf 11543707692) (lf 140200686117047) (lf 140200686117047)) (node (lf 12913153249393756454942) (lf 720658412878430230) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 1008892084880736284) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106405347334) (lf 125352379449402) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407277777123) (lf 999907978054975558) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695883) (lf 112159246352408) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 116558702215196) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 125358016593996) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 7305631310497920057364) (lf 1007715) (lf 1007715))) (node (node (lf 18143619768341) (lf 1008918476045942860) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505339063) (lf 1144034160575987752) (lf 135802505339063) (lf 135802505339063)) (node (lf 1835220) (lf 1103509462390210586) (lf 1835220) (lf 1835220)) (node (lf 1153061708313116862) (lf 8560054952304818077732) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 12819112095) (lf 918834384642424856) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421881) (lf 864791192066850870) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202699612319) (lf 936833394015862810) (lf 140202699612319) (lf 140202699612319)) (lf 3457321))) (node (node (node (lf 1122439) (lf 3506533) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 819740898920677404) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 918839885153534016) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076843046387410583718) (lf 6272559594774731063308) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715085) (lf 954848888546885639) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 126454307012636) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 125358553464916) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 8560226080294565445652) (lf 1728691) (lf 1728691))) (node (node (lf 8043492070650799079562) (lf 14630871130) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12886417590) (lf 8412535047308448284716) (lf 12886417590) (lf 12886417590)) (node (lf 999920078253867162) (lf 1103509466953613406) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3383707) (lf 909828290939273254) (lf 3383707) (lf 3383707))) (node (node (lf 35736342732817) (lf 139646432919576) (lf 35736342732817) (lf 35736342732817)) (node (lf 7121298999747529801888) (lf 9371900852629469298742) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17248821471) (lf 792723703497883684) (lf 17248821471) (lf 17248821471)) (lf 3473717)))) (node (node (node (node (lf 286727) (lf 3522881) (lf 286727) (lf 286727)) (node (lf 1008911880453062800) (lf 1035944469373550616) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235375299) (lf 1144019866924613690) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 936842190108885034) (lf 15504007331) (lf 15504007331))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 864776895194464284) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 1008918473160097864) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040878251) (lf 7453205258689818394636) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013723795) (lf 918828891043889196) (lf 12013723795) (lf 12013723795)) (node (lf 450611) (lf 112155286781992) (lf 450611) (lf 450611)) (node (lf 51132995510293) (lf 9371981940512506298464) (lf 51132995510293) (lf 51132995510293)) (node (lf 25233924200) (lf 7453232287984164061210) (lf 25233924200) (lf 25233924200))) (node (node (lf 103914386186389) (lf 85764591550488) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823350956079) (lf 8265096202707324796972) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101304989) (lf 747678911131074580) (lf 15101304989) (lf 15101304989)) (node (lf 3424537) (lf 1044942878038360132) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 15435874328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839618) (lf 1144030862041055290) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108474179749) (lf 130854232850542) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 253969) (lf 85763786211335) (lf 253969) (lf 253969)) (node (lf 103915728511141) (lf 7822338307344378200092) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 8265096220299510841420) (lf 5302214727) (lf 5302214727)) (node (lf 17114718439) (lf 1044936278015803404) (lf 17114718439) (lf 17114718439))) (node (node (lf 116558702747794) (lf 1105978) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638307581975) (lf 1008918473160097832) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827015) (lf 134703463071814) (lf 1827015) (lf 1827015)) (node (lf 69826438225983) (lf 882806692772347936) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846491) (lf 123151745089560) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833759) (lf 918834384642457654) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321435) (lf 792716006916489238) (lf 15101321435) (lf 15101321435)) (lf 3244321))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (node (lf 125355399856260) (lf 6715389547731715719196) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177349128326) (lf 17046683706) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777063) (lf 1044946173352017994) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433759) (lf 123154362794008) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 8412697168098940895260) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 139651667968076) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 828753600833699860) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 112159246712908) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 1144037459110920232) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 134702523793446) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248821441) (lf 909828290805055524) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579355) (lf 1035927976698888216) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 1144014369366540342) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 747685508200841248) (lf 1843297) (lf 1843297)) (lf 3244331))) (node (node (node (lf 79174032212100) (lf 3309935) (lf 79174032212100) (lf 79174032212100)) (node (lf 8486322024707295297670) (lf 8264961085922410414108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 8412670166292385923136) (lf 14698537163) (lf 14698537163)) (node (lf 66527500755045) (lf 7231790286609372577804) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456905) (lf 981870490002604060) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622121) (lf 1144000075715772444) (lf 35737416622121) (lf 35737416622121)) (node (lf 123159329734800) (lf 139652204838996) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023543) (lf 7453205264187376533526) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 15033491552) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 864785690750566444) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321755) (lf 693631317556019212) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 1071957877524906022) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293657) (lf 1008911876090232856) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 123157516910646) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101305041) (lf 936838891574001700) (lf 15101305041) (lf 15101305041)) (lf 3408183)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 6644080675) (lf 1035947767908483096) (lf 6644080675) (lf 6644080675)) (node (lf 46734412161093) (lf 139646433034298) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930430971973) (lf 891809492369981488) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416811) (lf 8265006121918684200988) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301325) (lf 14227767368) (lf 121510062301325) (lf 121510062301325)) (node (lf 15973761194) (lf 8560027917512914272268) (lf 15973761194) (lf 15973761194))) (node (node (lf 7748434236364146507923) (lf 100064618414134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 125351036928040) (lf 3959873587) (lf 3959873587)) (node (lf 12544200348022960848916) (lf 126459138850916) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007725) (lf 909828290133966874) (lf 1007725) (lf 1007725))) (node (node (lf 103914654638229) (lf 85766739034136) (lf 103914654638229) (lf 103914654638229)) (node (lf 69823216672815) (lf 119858310889516) (lf 69823216672815) (lf 69823216672815)) (node (lf 8265136760400524181660) (lf 882786899952435220) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195163) (lf 1044949475108126800) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3293521) (lf 1597587) (lf 1597587)) (node (lf 3020234789) (lf 774704900767809564) (lf 3020234789) (lf 3020234789)) (node (lf 8412670172895966150788) (lf 119854821228602) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099004218327990436) (lf 936853185225162814) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81605370723245044590002182) (lf 9060024344) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580123812) (lf 8486421093999130017820) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731143) (lf 8265123241897275113548) (lf 7449731143) (lf 7449731143)) (node (lf 17114718383) (lf 7453160227091591118868) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650343447) (lf 12886007872) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578646) (lf 1144026463994478632) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630359) (lf 134704134160464) (lf 1630359) (lf 1630359)) (node (lf 141304358887647) (lf 999900283084193824) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2080595991) (lf 94561892663320) (lf 2080595991) (lf 2080595991)) (node (lf 1144019871287591070) (lf 1026920777309962294) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17114603743) (lf 909809597228335126) (lf 17114603743) (lf 17114603743)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3342687) (lf 11074183301) (lf 11074183301)) (node (lf 56628003282983) (lf 8043555121041219354652) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874309) (lf 12885491776) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526567) (lf 1071971069651173456) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187857) (lf 126453166161944) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 8486511165991677591580) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 119860995244116) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007267) (lf 855785094202769428) (lf 2007267) (lf 2007267))) (node (node (lf 50031738707987) (lf 1026937272601968724) (lf 50031738707987) (lf 50031738707987)) (node (lf 7010591510958326464662) (lf 1144039658134208552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584816600607743361050) (lf 114361558327376) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3252619) (lf 8560226089090658467876) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843104918) (lf 105557411708952) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744801) (lf 8412634131997808754742) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457348688) (lf 882793497022201888) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178801))) (node (node (node (lf 9664798854) (lf 3252619) (lf 9664798854) (lf 9664798854)) (node (lf 57727649128485) (lf 9371765730346996776988) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 119859653066816) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500754985) (lf 8191020978444014092300) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14027202705) (lf 1026906486276390940) (lf 14027202705) (lf 14027202705)) (node (lf 91880723694654925561987088) (lf 981879282806915112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107586627) (lf 123159932829786) (lf 6107586627) (lf 6107586627)) (node (lf 8523800679) (lf 7453250300183650320406) (lf 8523800679) (lf 8523800679))) (node (node (lf 15944730714125) (lf 15301640199) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104749883086422042) (lf 1144008871808286764) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321749) (lf 765688911594078220) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 8560081977201117233194) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972919820304) (lf 1144019866924613656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 125356540198966) (lf 5033730115) (lf 5033730115)) (node (lf 15101206689) (lf 792724803009511462) (lf 15101206689) (lf 15101206689)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 1035951066443415576) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 1026932871938015290) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134568226422340206660) (lf 1071953477465129008) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 864776898415689756) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989769868) (lf 15033172040) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315693645) (lf 7453250294686092181516) (lf 7315693645) (lf 7315693645))) (node (node (lf 5704458261) (lf 1008906381418037302) (lf 5704458261) (lf 5704458261)) (node (lf 100067571941522) (lf 12885426216) (lf 100067571941522) (lf 100067571941522)) (node (lf 117112149942421) (lf 139653412798566) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105589) (lf 828752502127362080) (lf 2105589) (lf 2105589))) (node (node (lf 121506572181645) (lf 1035913683047514136) (lf 121506572181645) (lf 121506572181645)) (node (lf 96114251527134608588390430) (lf 125355869110316) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034719) (lf 999880490264281108) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326235) (lf 8560226107782356140102) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 6778363941) (lf 85766739132444) (lf 6778363941) (lf 6778363941)) (node (lf 56630151028807) (lf 15033172026) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029942616103) (lf 999906878543347780) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433745) (lf 9328607256) (lf 1433745) (lf 1433745)) (node (lf 846773498580074636) (lf 8043735265026314502172) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966989007) (lf 8412724216084984234060) (lf 14966989007) (lf 14966989007)) (node (lf 1007735) (lf 7453178241490100633620) (lf 1007735) (lf 1007735))) (node (node (lf 10256632915856606773254) (lf 9060679752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 14227767336) (lf 101717107957927) (lf 101717107957927)) (node (lf 14161600663) (lf 1103472078591655956) (lf 14161600663) (lf 14161600663)) (node (lf 140203773386943) (lf 7674755349754201849888) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375596055) (lf 94566053412888) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 864791188845625398) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070927) (lf 720660611901685786) (lf 14967070927) (lf 14967070927)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 94568469331996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 8043699256020504772672) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805189808295) (lf 5682263784414951669772) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 774704906874748956) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 8486529180390187106332) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 8486511196778003169364) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 1071957876316946452) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 14228217940) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651826838) (lf 819749694074175532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 1103509465208782916) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 7453277330577507614758) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749209) (lf 123151745237016) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288670369) (lf 8265096208204882935862) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321437) (lf 999887087334047776) (lf 15101321437) (lf 15101321437)) (lf 3326257))) (node (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 954848888547131420) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1008911877701107776) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731139051561) (lf 828747003226963980) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1812111379) (lf 94567328481320) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 94566053412904) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 14630715482) (lf 14295916691) (lf 14295916691)) (node (lf 2089207) (lf 1044936278686892054) (lf 2089207) (lf 2089207))) (node (node (lf 10478164982626875818004) (lf 15436144742) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105565801250972) (lf 11543314476) (lf 105565801250972) (lf 105565801250972)) (node (lf 6241820701) (lf 891789701160681484) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 1044936280431722544) (lf 3326223) (lf 3326223))) (node (node (lf 106113677893777) (lf 8053653528) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 139650191573046) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 909818393321357350) (lf 1859683) (lf 1859683)) (lf 3211583))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 90117) (lf 90117)) (node (lf 1008894837821505680) (lf 981901273039798296) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161600707) (lf 1008911876090232890) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 101166479376426) (lf 15369789603) (lf 15369789603))) (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 11745468587) (lf 10469457948) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 12885884992) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908966) (lf 828750301761896460) (lf 1908966) (lf 1908966))) (node (node (lf 12013707411) (lf 327691) (lf 12013707411) (lf 12013707411)) (node (lf 105564995960976) (lf 12214255656) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569875) (lf 1026943868396666976) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161192) (lf 7674566195271317061658) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88521223397517) (lf 983051) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956091) (lf 112161729380396) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853149) (lf 675621317093015572) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 936853188446388286) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 15301640216) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 1026937269984591930) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425541) (lf 114361558433872) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 7526974222789667537028) (lf 123154362793995) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460059301) (lf 10469572636) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465223) (lf 983112) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 882806691430170636) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525670533) (lf 112159246352442) (lf 117108525670533) (lf 117108525670533)) (node (lf 20669825044) (lf 139646433034280) (lf 20669825044) (lf 20669825044)) (node (lf 1827027) (lf 134700241846294) (lf 1827027) (lf 1827027)) (node (lf 1810621) (lf 828759099197227040) (lf 1810621) (lf 1810621))) (node (node (lf 8117414155484147122316) (lf 3892641816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200686117039) (lf 139649520484396) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658228184424664121374) (lf 738672811387944982) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9463472261) (lf 9463472261)) (node (lf 94569074278532) (lf 1026906483658653724) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736546106338197510) (lf 1144039658134208570) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608643271) (lf 1044943974328762438) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302663) (lf 116557292929048) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 954848890963263516) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 9371972922318135263308) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 7453205263087864905748) (lf 1007699) (lf 1007699))) (node (node (lf 1261025489527685140) (lf 1026932874555457612) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101717107859607) (lf 1026943867054456872) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 101165808181280) (lf 1794139) (lf 1794139)) (node (lf 1148553160883421374) (lf 828759099465662500) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14966595743) (lf 954863182198259736) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421873) (lf 9371810780636921724982) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114587343) (lf 999883788799164442) (lf 17114587343) (lf 17114587343)) (lf 3522857))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 7527091322972686172188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 9371864829330008408128) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266164902) (lf 6493920523659648335884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879456909) (lf 954848891969896476) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 9371981903129110954012) (lf 16040583343) (lf 16040583343)) (node (lf 114912791199888) (lf 9371972926716181774420) (lf 114912791199888) (lf 114912791199888)) (node (lf 1108019663920054450) (lf 828747003898052630) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 981871590655615114) (lf 1026943867054456839) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1515702) (lf 100067101294636) (lf 1515702) (lf 1515702)) (node (lf 999920078253801626) (lf 1103512766159634536) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 936849888703545382) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293661) (lf 918839882200645656) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595545776) (lf 8412697182392592056374) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321377) (lf 101166076723236) (lf 15101321377) (lf 15101321377)) (lf 3506485)))) (node (node (node (node (lf 155659) (lf 3547567) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 14227767320) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 112155286896698) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 1044928581165973546) (lf 1859779) (lf 1859779))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 7527136358968959959068) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 1026932871938015304) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040681643) (lf 7674566187574735667212) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161207443) (lf 1008900883591462956) (lf 14161207443) (lf 14161207443)) (node (lf 483379) (lf 116553870164008) (lf 483379) (lf 483379)) (node (lf 1531274456545771588) (lf 15033368672) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1040507) (lf 828755800259641370) (lf 1040507) (lf 1040507))) (node (node (lf 103914386186381) (lf 819740897712504856) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956063) (lf 8412670155297269645356) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 792714907404861460) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 1044943977549987910) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1144040757645852696) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 1008926169741606970) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1099005867797004484) (lf 882809989696618558) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 385041) (lf 85770966892568) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 8043699236229295472668) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 8412670172889455689804) (lf 6375989323) (lf 6375989323)) (node (lf 16040911055) (lf 7453340366678639755276) (lf 16040911055) (lf 16040911055))) (node (node (lf 116558232961156) (lf 475147) (lf 116558232961156) (lf 116558232961156)) (node (lf 65424633159703) (lf 1026932871938015272) (lf 65424633159703) (lf 65424633159703)) (node (lf 2023647) (lf 108860778963014) (lf 2023647) (lf 2023647)) (node (lf 14093884496544902529118) (lf 891813892027105312) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214846487) (lf 125351036780568) (lf 2214846487) (lf 2214846487)) (node (lf 864796144030826654) (lf 954863182198292534) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195727) (lf 101165137199126) (lf 123710025195727) (lf 123710025195727)) (lf 3277089))) (node (node (node (lf 10000375941) (lf 3244383) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284114751620) (lf 774704901707366428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 139646433427514) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805324288199) (lf 1071967771116290122) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695903) (lf 125351036649479) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 119857237147676) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412365) (lf 1144026463994839116) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 7453232284685629177876) (lf 679987) (lf 679987))) (node (node (lf 32437673631771) (lf 1144026464598868044) (lf 32437673631771) (lf 32437673631771)) (node (lf 100617327796375) (lf 1035953265466703912) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 1103509463195516966) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304291655872) (lf 1044936279626416164) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 12819095703) (lf 12214255640) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744825) (lf 7822338321638029361206) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690051105) (lf 792721504474628128) (lf 53332690051105) (lf 53332690051105)) (lf 3260715))) (node (node (node (lf 79174032212100) (lf 3342703) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786663461) (lf 8412535038512355262492) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698504387) (lf 116561118134336) (lf 14698504387) (lf 14698504387)) (node (lf 57731273498697) (lf 7305577262904345001996) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14026940553) (lf 1008892087498440732) (lf 14026940553) (lf 14026940553)) (node (lf 35737416605737) (lf 819749693805658152) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 1144030862041350228) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 7453223278585886048278) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236565) (lf 15033524320) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104751532957909034) (lf 918828887084318764) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241869909) (lf 720652915320291340) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 7453340380972290916390) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293649) (lf 1026926274868150296) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602263833815416992) (lf 1008906380142968886) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101304993) (lf 999889286357303332) (lf 15101304993) (lf 15101304993)) (lf 3424567)))) (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 14630469656) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 954875276826345530) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930430971941) (lf 909823890879496240) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 8412580074508629049372) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 14630469704) (lf 121509793800333) (lf 121509793800333)) (node (lf 15973564586) (lf 828753600296828940) (lf 15973564586) (lf 15973564586))) (node (node (lf 1220629) (lf 954863185889493046) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 475176) (lf 3691405331) (lf 3691405331)) (node (lf 1531274456545656852) (lf 15301804132) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1007709) (lf 7453340374375221149722) (lf 1007709) (lf 1007709))) (node (node (lf 103914654638221) (lf 954848888546885656) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823216672799) (lf 8412724198492798189612) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826911) (lf 891794099207192596) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 1044957171689521246) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 819740897712603164) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276964839556) (lf 1144034160575987770) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1099005867796758692) (lf 891820487486259268) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1187979) (lf 100064618266648) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 112160655638556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 8412697194487219961932) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452495) (lf 828747003763834900) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84022336846697872777953286) (lf 105561169854471) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 981901273039798312) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023575) (lf 134705744773224) (lf 2023575) (lf 2023575)) (node (lf 140204310388959) (lf 1044936279357980704) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228112411) (lf 1008900880973791256) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588483047582) (lf 12214288438) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321375) (lf 936831194992607254) (lf 15101321375) (lf 15101321375)) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 56628540153895) (lf 8264916049926136627228) (lf 56628540153895) (lf 56628540153895)) (node (lf 1477237857751474244) (lf 105561169920064) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 127008828350631) (lf 1044957168468295774) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731789) (lf 1105944) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 123155772080156) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 981901275053113428) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 909828289731313684) (lf 2007251) (lf 2007251))) (node (node (lf 85231410240267290920763402) (lf 1035944471588290644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925158) (lf 15435874344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825607806998102042) (lf 134705745166440) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260675) (lf 828755801064947750) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 112155286781976) (lf 1318945) (lf 1318945)) (node (lf 106115557171377) (lf 112162400469046) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457348640) (lf 891800696276959264) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3211569))) (node (node (node (lf 9664798852) (lf 3375481) (lf 9664798852) (lf 9664798852)) (node (lf 10920940892388331929636) (lf 864776894657544220) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928820162635) (lf 981890279936835648) (lf 59928820162635) (lf 59928820162635)) (node (lf 57731273269289) (lf 8559955859918876213260) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7674638256168252833928) (lf 10470088732) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215841098488869093392) (lf 1008900880973791272) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1745107) (lf 1008926171352268890) (lf 1745107) (lf 1745107)) (node (lf 8523800631) (lf 7453277321781414592534) (lf 8523800631) (lf 8523800631))) (node (node (lf 51129237069845) (lf 15301927012) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953559213) (lf 7527136367765052981292) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 792710509358350348) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 909828291207708714) (lf 3244303) (lf 3244303))) (node (node (lf 106113677910173) (lf 116553870278680) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 9371972910223507357750) (lf 5033746499) (lf 5033746499)) (node (lf 17248821409) (lf 101166210940966) (lf 17248821409) (lf 17248821409)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 15033171992) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 13690830906) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134568226422340206628) (lf 104465953783870) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 112710479093893) (lf 3539327) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926672416805) (lf 9371810766343270563868) (lf 59926672416805) (lf 59926672416805)) (node (lf 990904631520952460) (lf 1144037459110920264) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315693613) (lf 8560054939110678544396) (lf 7315693613) (lf 7315693613))) (node (node (lf 5704491029) (lf 1026920779927552054) (lf 5704491029) (lf 5704491029)) (node (lf 3422855189) (lf 1144019866924613672) (lf 3422855189) (lf 3422855189)) (node (lf 14832804037) (lf 17046683768) (lf 14832804037) (lf 14832804037)) (node (lf 2105565) (lf 7453223284083444187168) (lf 2105565) (lf 2105565))) (node (node (lf 6936696433977169445004) (lf 10469212184) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96114251522628260181950494) (lf 1026915281094344748) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701903) (lf 1044916486538067988) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375389) (lf 8781695128555888640080) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 6778298373) (lf 918820090991149084) (lf 6778298373) (lf 6778298373)) (node (lf 12027628456416746422278) (lf 123153356161082) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273252903) (lf 1044942874817134660) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695889) (lf 105557411430407) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 8265096193911231774748) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 123158993305676) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 7674539170375017906196) (lf 974947) (lf 974947))) (node (node (lf 12282159251) (lf 139647037456456) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 1144030862041055272) (lf 101717107957911) (lf 101717107957911)) (node (lf 14966907031) (lf 134702523645972) (lf 14966907031) (lf 14966907031)) (node (lf 1153061708850118878) (lf 828753601907441700) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6375858207) (lf 100059450884120) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 7527136373262611120182) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587355) (lf 101165405634586) (lf 17114587355) (lf 17114587355)) (lf 3260711))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 774704905868115996) (lf 100617059360931) (lf 100617059360931)) (node (lf 12175256455500754599946) (lf 8265060184905422045248) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870068535266394310) (lf 5903624713299868942348) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436088337) (lf 819740903416971292) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 125354795368476) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 123159530176596) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 7453340371076686266388) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 1144030862913814612) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 7084369473998944649260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 1103509465343000646) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251))) (node (node (lf 18143888220177) (lf 125351036928024) (lf 18143888220177) (lf 18143888220177)) (node (lf 141300197695665) (lf 8412670160794827784246) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212113) (lf 1044923083607834656) (lf 123710025212113) (lf 123710025212113)) (lf 3375413))) (node (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 981870486714007580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551710733) (lf 9371954901322555981888) (lf 59928551710733) (lf 59928551710733)) (node (lf 66527500509225) (lf 7231817308207136849932) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1812127763) (lf 4832165899) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 1144008871808172072) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 139652607492186) (lf 1794259) (lf 1794259)) (node (lf 17114783927) (lf 828750302701420570) (lf 17114783927) (lf 17114783927))) (node (node (lf 10478164982626875817996) (lf 15435874315) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 909804099670196236) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 7453340386469849055280) (lf 3195157) (lf 3195157))) (node (node (lf 123705863938193) (lf 1026932871938015256) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624713411) (lf 1144014369366933558) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 936839991085629478) (lf 6913040483) (lf 6913040483)) (lf 3244351))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 1008911880453079196) (lf 1008922871206674456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15235342531) (lf 12885426234) (lf 15235342531) (lf 15235342531)) (node (lf 1892579) (lf 891806193835098154) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 85769960505372) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 139650862661696) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908964) (lf 7231844329804901122060) (lf 1908964) (lf 1908964))) (node (node (lf 14161191059) (lf 1138728) (lf 14161191059) (lf 14161191059)) (node (lf 105564995944592) (lf 1144014369366392872) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 9371972933313251541088) (lf 1744981) (lf 1744981)) (node (lf 206716307161192) (lf 7453223280784909303834) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 103914654638235) (lf 1138808) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356211759) (lf 9371864818334892130348) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 693635715602530324) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 909834889216999492) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 125352379449368) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 14227767354) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425509) (lf 122058139828318) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 7527046280383705464964) (lf 126452897726475) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 85769960620060) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 17046683720) (lf 6376005711) (lf 6376005711)) (node (lf 1648378493358686254) (lf 909828289194442764) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 85771907383428) (lf 116553870163979) (lf 85771907383428) (lf 85771907383428)) (node (lf 1499191) (lf 954875276826345512) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 134700912934944) (lf 1728711) (lf 1728711)) (node (lf 140753864720572) (lf 7453277327278972731424) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 8117414157133615890572) (lf 105557411561496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 140200686117023) (lf 864791188308705334) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913288357932668928030) (lf 747680010642702358) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3178785))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 125355869642914) (lf 10469310492) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893165251) (lf 15435874362) (lf 13893165251) (lf 13893165251)) (node (lf 135805726957799) (lf 936859782294929482) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433735) (lf 119852807421959) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 9371900838335818137628) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 126457528238156) (lf 16040714439) (lf 16040714439)) (node (lf 1007667) (lf 7674566191972782178324) (lf 1007667) (lf 1007667))) (node (node (lf 153933775577110) (lf 13690830855) (lf 153933775577110) (lf 153933775577110)) (node (lf 135802102669479) (lf 1035951066443415592) (lf 135802102669479) (lf 135802102669479)) (node (lf 52233044189211) (lf 1103509462792863776) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249067233) (lf 7453277329477995986980) (lf 17249067233) (lf 17249067233))) (node (node (lf 10671579287) (lf 981884780365135896) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421857) (lf 981884780365283382) (lf 106115691421857) (lf 106115691421857)) (node (lf 17114587295) (lf 1044919785072951322) (lf 17114587295) (lf 17114587295)) (lf 3162411))) (node (node (node (lf 1368199) (lf 3211631) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 7822239228152575868956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698520779) (lf 8043735284817523802176) (lf 14698520779) (lf 14698520779)) (node (lf 9076870067985174806694) (lf 828743704692031500) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 954848888546885643) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 10469965852) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 126458065109076) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007269) (lf 7453178242589612261398) (lf 2007269) (lf 2007269))) (node (node (lf 981870491076804746) (lf 1026943869671735392) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12886417590) (lf 819749698234925100) (lf 12886417590) (lf 12886417590)) (node (lf 990912328639266970) (lf 666609719791747084) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 999900283486847014) (lf 3195149) (lf 3195149))) (node (node (lf 35736342700049) (lf 954868679756480536) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933595545760) (lf 119858981978166) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490641) (lf 891802895300214820) (lf 141302345490641) (lf 141302345490641)) (lf 3522869)))) (node (node (node (node (lf 286731) (lf 3178821) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 116556286296088) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 125351037042746) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 101166882029616) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 7822284264148849655836) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 13690830920) (lf 112713566560397) (lf 112713566560397)) (node (lf 15235375275) (lf 7453223273088327909388) (lf 15235375275) (lf 15235375275))) (node (node (lf 12013756563) (lf 11543830572) (lf 12013756563) (lf 12013756563)) (node (lf 417827) (lf 119852807700520) (lf 417827) (lf 417827)) (node (lf 1531274456545771540) (lf 139653010145376) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1007707) (lf 7453250302382673575962) (lf 1007707) (lf 1007707))) (node (node (lf 121506572230797) (lf 85765799510040) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823216705591) (lf 116559775957036) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832803997) (lf 101165002981396) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 936859785516154954) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597579) (lf 3244369) (lf 1597579) (lf 1597579)) (node (lf 2751766563) (lf 983064) (lf 2751766563) (lf 2751766563)) (node (lf 1026932878448541828) (lf 1026940568519524410) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099005867797004452) (lf 891817188951375934) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 647185) (lf 85763786211339) (lf 647185) (lf 647185)) (node (lf 103915728511117) (lf 8265060165114212745244) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 116561923440716) (lf 7449731147) (lf 7449731147)) (node (lf 16040911023) (lf 7674755338759085572108) (lf 16040911023) (lf 16040911023))) (node (node (lf 954848892909928580) (lf 1138746) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437260579116744491030) (lf 13690830888) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826967) (lf 134703731507274) (lf 1826967) (lf 1826967)) (node (lf 14093884496544902529086) (lf 909828290536620064) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228128799) (lf 327704) (lf 4228128799) (lf 4228128799)) (node (lf 1144019871287656622) (lf 981884780365168694) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862875) (lf 882787999464062998) (lf 140202833862875) (lf 140202833862875)) (lf 3293473))) (node (node (node (lf 11074117765) (lf 3277151) (lf 11074117765) (lf 11074117765)) (node (lf 125355869642884) (lf 7527046286976412385308) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 1008911876090298432) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608413863) (lf 999913475613114448) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695919) (lf 125353386082328) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 981870488727535644) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 8265123246295321624660) (lf 53331750412361) (lf 53331750412361)) (node (lf 13651140118577370775602) (lf 7453250299084138692628) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 50031738724379) (lf 981901276328181844) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 15301640232) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 909823890007081008) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 7453340379872779288612) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 100063611633688) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 8043699250522946633782) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332689952801) (lf 101165808287776) (lf 53332689952801) (lf 53332689952801)) (lf 3309867))) (node (node (node (lf 79174032212100) (lf 3482023) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727112241189) (lf 100066027552796) (lf 57727112241189) (lf 57727112241189)) (node (lf 8043708269824413548682) (lf 954868682172563520) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 57731273498665) (lf 7453151215494289850380) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879587985) (lf 1008892087766876188) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 918828887084204072) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107603027) (lf 8412724223781565628506) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 828753600967917590) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 123154362990688) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957909018) (lf 1026915279751823404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869901) (lf 738667313829806092) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 8560226090190170095654) (lf 3326221) (lf 3326221))) (node (node (lf 87045020344130017658339344) (lf 12885426200) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1597507) (lf 9371954895824997842998) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 1044925282631090212) (lf 123709890896033) (lf 123709890896033)) (lf 3522871)))) (node (node (node (node (lf 548899) (lf 3260743) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 119854821228568) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 981896874993221690) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 936845488643768368) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926403964965) (lf 8486367050803601473564) (lf 59926403964965) (lf 59926403964965)) (node (lf 990906280989769924) (lf 1144034160575987784) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15168258218) (lf 7453232280287582666764) (lf 15168258218) (lf 15168258218))) (node (node (lf 1946361877) (lf 981884783653765174) (lf 1946361877) (lf 1946361877)) (node (lf 12282388643) (lf 139646432919592) (lf 12282388643) (lf 12282388643)) (node (lf 14295916741) (lf 139653278580836) (lf 14295916741) (lf 14295916741)) (node (lf 893021) (lf 7674755346455666966554) (lf 893021) (lf 893021))) (node (node (lf 121506840682637) (lf 981870486713761816) (lf 121506840682637) (lf 121506840682637)) (node (lf 96111964126363120197550110) (lf 123156845821996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034767) (lf 909808497716707348) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 1071984267011932264) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6778331173) (lf 85765799608348) (lf 6778331173) (lf 6778331173)) (node (lf 1630279) (lf 1026943867054456890) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 909834885995774020) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 100064886702104) (lf 1187975) (lf 1187975)) (node (lf 846773498580123788) (lf 918820093944234012) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448523) (lf 119860458373196) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452463) (lf 7231817312605183361044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256524826167014998022) (lf 1105992) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11437512784544503480342) (lf 1008922871206674472) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967005383) (lf 1103463281961631756) (lf 14967005383) (lf 14967005383)) (node (lf 140204310388927) (lf 7453340377673756033056) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375596059) (lf 1026915279751708696) (lf 6375596059) (lf 6375596059)) (node (lf 1144019320927797406) (lf 100063611666486) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862863) (lf 999881589775908886) (lf 140202833862863) (lf 140202833862863)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 8412490002516081475612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1144019866924679232) (lf 1663051) (lf 1663051)) (node (lf 135805726941351) (lf 1071984263790706792) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473613) (lf 9060679704) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 1008892086491807772) (lf 12819243183) (lf 12819243183)) (node (lf 12396576851988690042896) (lf 9371927890719907987540) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007219) (lf 999900282278887444) (lf 2007219) (lf 2007219))) (node (node (lf 85232590831888008332066826) (lf 14227767303) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925142) (lf 983080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350219) (lf 127555697860712) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 7453250308979743342630) (lf 3318163) (lf 3318163))) (node (node (lf 18144022470681) (lf 116553870163992) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557171361) (lf 918834387595395126) (lf 106115557171361) (lf 106115557171361)) (node (lf 1585320401457250336) (lf 909815094786474016) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244337))) (node (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 1333122667527872550) (lf 85766739279900) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 44535388921869) (lf 8412724209487914467392) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738633) (lf 8781316788803793485836) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1204243) (lf 10470121500) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 1026915279751708712) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 125358956118106) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 855785094336987158) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 15301640203) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 105564659515436) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 101164466110476) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 7453340383171314171946) (lf 3260687) (lf 3260687))) (node (node (lf 123705863954589) (lf 125351037042712) (lf 123705863954589) (lf 123705863954589)) (node (lf 5570617411) (lf 126456051843126) (lf 5570617411) (lf 5570617411)) (node (lf 141302345375905) (lf 882796795557085222) (lf 141302345375905) (lf 141302345375905)) (lf 3506491)))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 123153356161048) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 112158239719482) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134550210374361710628) (lf 107764488667204) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 112711552835717) (lf 9059893259) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403915789) (lf 918820090991411228) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989720716) (lf 15301640264) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7315497005) (lf 7453277316283856453644) (lf 7315497005) (lf 7315497005))) (node (node (lf 5704425477) (lf 12214919222) (lf 5704425477) (lf 5704425477)) (node (lf 20669939748) (lf 112155286896680) (lf 20669939748) (lf 20669939748)) (node (lf 14832803989) (lf 134705744666728) (lf 14832803989) (lf 14832803989)) (node (lf 2105533) (lf 828753601639006240) (lf 2105533) (lf 2105533))) (node (node (lf 8117288054694580748428) (lf 85769960259608) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691372719) (lf 9371972904725949218860) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451407) (lf 1071938084302340116) (lf 69825364451407) (lf 69825364451407)) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 954848888546983964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1144037459110920250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 909835985507401798) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302667) (lf 9060286488) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 8412670146501176623132) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1008918474770874444) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 828750302298767380) (lf 974931) (lf 974931))) (node (node (lf 12282224791) (lf 954875280517398604) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 1008926169741606952) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568218308758) (lf 1103509461987557396) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1153061708850118846) (lf 7453232293481722200100) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10805829787) (lf 864791188308672536) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028256) (lf 7822284278442500816950) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967070879) (lf 891797397742075930) (lf 14967070879) (lf 14967070879)) (lf 3309863))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 819740897981153308) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 8412634137495366893632) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266394278) (lf 6051198665889813790732) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436219409) (lf 85770967253020) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 1026906485001322524) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556881) (lf 1008922872817385556) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 7453367392674450538516) (lf 1859795) (lf 1859795))) (node (node (lf 120407194820755) (lf 1008926172627337306) (lf 120407194820755) (lf 120407194820755)) (node (lf 12886417590) (lf 7527091331768779194412) (lf 12886417590) (lf 12886417590)) (node (lf 120410684874907) (lf 1103509465611436106) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 882806693175001126) (lf 3514795) (lf 3514795))) (node (node (lf 35736342732825) (lf 475160) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197695649) (lf 8486457137089800208438) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025212065) (lf 747687707224096804) (lf 123710025212065) (lf 123710025212065)) (lf 3391797))) (node (node (node (lf 1155211) (lf 3506553) (lf 1155211) (lf 1155211)) (node (lf 10994466657705893576714) (lf 1008892084880883740) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928820162629) (lf 125357211287616) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638249700) (lf 7305604284502109274124) (lf 15638249700) (lf 15638249700))) (node (node (lf 5570256915) (lf 116557292929064) (lf 5570256915) (lf 5570256915)) (node (lf 864788446912544912) (lf 100059450884136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728707) (lf 1144034160576233562) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 7231844337501482516506) (lf 2023655) (lf 2023655))) (node (node (lf 10478164980977407000588) (lf 15436177510) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244535) (lf 8043699245025388494892) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305051) (lf 936825697434468364) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 7674755358550294872112) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454621) (lf 13690830872) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161584323) (lf 105557948629050) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 999890385868931110) (lf 15504023779) (lf 15504023779)) (lf 3277119))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 548869) (lf 548869)) (node (lf 1008911880453079184) (lf 1026937269984591896) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 105561169854522) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 909820592344612906) (lf 15504007363) (lf 15504007363))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452195) (lf 1144000075715264540) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301387) (lf 1144019866925072448) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040878283) (lf 7305631306099873546252) (lf 16040878283) (lf 16040878283))) (node (node (lf 10403111059) (lf 9060679720) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 105557411708968) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 126458870415456) (lf 51132995624981) (lf 51132995624981)) (node (lf 25233924214) (lf 828753601236353050) (lf 25233924214) (lf 25233924214))) (node (node (lf 86322065875085) (lf 17046757502) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956087) (lf 8043735273822407524396) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 720657313366802452) (lf 15101305037) (lf 15101305037)) (node (lf 3408153) (lf 936856486981271620) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 1144039658134208536) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 116556286296122) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 127555697967208) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046286980775231620) (lf 1105931) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460059277) (lf 1144000075715379228) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 8043735291414593568844) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 936849886958714892) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 954848892909928580) (lf 475143) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 30239992635415) (lf 981896874993221672) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728663) (lf 16443179144) (lf 1728663) (lf 1728663)) (node (lf 2089087) (lf 855785095008075808) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 112155286634520) (lf 1302559) (lf 1302559)) (node (lf 140200551833775) (lf 100060390441014) (lf 140200551833775) (lf 140200551833775)) (node (lf 12913288357382577569822) (lf 765694409152217110) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3211553))) (node (node (node (lf 11074084997) (lf 3162463) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 1144000075715117084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777987) (lf 983098) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777095) (lf 999910177078231114) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695879) (lf 119855827861528) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 8265123215508996046876) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 13691191372) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 7453223277486374420500) (lf 811091) (lf 811091))) (node (node (lf 153933775577108) (lf 13691314252) (lf 153933775577108) (lf 153933775577108)) (node (lf 105015642841255) (lf 15033172008) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 1103509463061299236) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067201) (lf 8560081973902582349860) (lf 17249067201) (lf 17249067201))) (node (node (lf 12819095707) (lf 1026920777309929496) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 12214403126) (lf 106115691389105) (lf 106115691389105)) (node (lf 9371954918371161129118) (lf 738678308946083872) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195179))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 1035927981531652230) (lf 8043600157037493141532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198019) (lf 8265096213702441074752) (lf 13893198019) (lf 13893198019)) (node (lf 1908841) (lf 7010429357724455305228) (lf 1908841) (lf 1908841))) (node (node (lf 10805715081) (lf 954848892238331932) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622125) (lf 139648446742556) (lf 35737416622125) (lf 35737416622125)) (node (lf 123159329751184) (lf 14228062292) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007253) (lf 828750302432985110) (lf 2007253) (lf 2007253))) (node (node (lf 981871590588432522) (lf 1035951068658057312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1573049) (lf 9371765739143089799212) (lf 1573049) (lf 1573049)) (node (lf 1810525) (lf 675616919046504460) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 1044936279760633894) (lf 3244301) (lf 3244301))) (node (node (lf 53328528744465) (lf 981890277923356696) (lf 53328528744465) (lf 53328528744465)) (node (lf 9445602264933595480224) (lf 8412724203990356328502) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025113761) (lf 909817293809729572) (lf 123710025113761) (lf 123710025113761)) (lf 3359031)))) (node (node (node (node (lf 548875) (lf 3162439) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 1144030862041055256) (lf 2885984291) (lf 2885984291)) (node (lf 46734143692867) (lf 589882) (lf 46734143692867) (lf 46734143692867)) (node (lf 1876069) (lf 882802293115224112) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098442) (lf 3506557) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 8043645193033766928412) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1144026463994478664) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973761226) (lf 7674584201973245181964) (lf 15973761226) (lf 15973761226))) (node (node (lf 14161240211) (lf 11543863340) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 123151745237032) (lf 417811) (lf 417811)) (node (lf 1531270608053633044) (lf 1144037459111116896) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1007675) (lf 7453277323980437848090) (lf 1007675) (lf 1007675))) (node (node (lf 88521223348365) (lf 864776894657298456) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823216705583) (lf 9371900847131911159852) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832738461) (lf 855765302188163092) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 999910180299456586) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3260753) (lf 1335443) (lf 1335443)) (node (lf 6778298403) (lf 139646433427480) (lf 6778298403) (lf 6778298403)) (node (lf 1026937276495052932) (lf 14630469690) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003056068993060733092) (lf 909831587460890686) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 647199) (lf 85771235328024) (lf 647199) (lf 647199)) (node (lf 103915460010125) (lf 8412634117704157593628) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 9371900864724097204300) (lf 6375989319) (lf 6375989319)) (node (lf 17114718415) (lf 8191264172823892541452) (lf 17114718415) (lf 17114718415))) (node (node (lf 116558702747780) (lf 105562176553024) (lf 116558702747780) (lf 116558702747780)) (node (lf 11437512784544503578662) (lf 112158239719464) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023623) (lf 111059802218570) (lf 2023623) (lf 2023623)) (node (lf 14093884496544902398014) (lf 936849888300892192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375612447) (lf 139646432772120) (lf 6375612447) (lf 6375612447)) (node (lf 1144019871287656606) (lf 1008906378532044854) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025195679) (lf 891795198718820374) (lf 123710025195679) (lf 123710025195679)) (lf 3326241))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 7822194192156302082076) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 1026926274868215872) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526599) (lf 1044949471886901328) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7600842271574581133446) (lf 126452897726488) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 8412724189696705167388) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 8412697198885266473044) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023669) (lf 7453277320681902964756) (lf 2023669) (lf 2023669))) (node (node (lf 50031738740763) (lf 1008922874092453972) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322647) (lf 125352379449384) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357895706) (lf 104465953677374) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 7674755351953225105444) (lf 3195139) (lf 3195139))) (node (node (lf 14966841503) (lf 1144014369366392856) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744817) (lf 8265060179407863906358) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332555735073) (lf 855771899257929760) (lf 53332555735073) (lf 53332555735073)) (lf 3326251))) (node (node (node (lf 9195012228) (lf 3359091) (lf 9195012228) (lf 9195012228)) (node (lf 57727649128487) (lf 819740902141902876) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 9371900858127027437632) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 7674512144379207122956) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14027071633) (lf 1026906486007955484) (lf 14027071633) (lf 14027071633)) (node (lf 35737416572945) (lf 954857684640038952) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704933443) (lf 8486511200076538052698) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 7453232285785140805654) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129505521691) (lf 1144037459715145824) (lf 51129505521691) (lf 51129505521691)) (node (lf 11585104751532957843482) (lf 11543199788) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869853) (lf 747674513084563468) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 7453277332776530870314) (lf 3162383) (lf 3162383))) (node (node (lf 87046200935750735069642768) (lf 105561169854488) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 8486529194683838267446) (lf 4765294659) (lf 4765294659)) (node (lf 17248821457) (lf 1071946880395362340) (lf 17248821457) (lf 17248821457)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1026943867054456856) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1008918473160097850) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 1044931879700856880) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964941) (lf 105563585773596) (lf 59926403964941) (lf 59926403964941)) (node (lf 936861435992506508) (lf 1026943867054456904) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 130857051963562) (lf 828755799320117260) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 46731190542357) (lf 1008906381149601846) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 1008911876090232872) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 15436021862) (lf 14295916693) (lf 14295916693)) (node (lf 208915397443676) (lf 8781559990880253329434) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 103914386137229) (lf 1026906483658555416) (lf 103914386137229) (lf 103914386137229)) (node (lf 96114251527134608856825886) (lf 9371954890327439704108) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701915) (lf 936830095480979476) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 7674755366246876266558) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 3020201989) (lf 864776894657396764) (lf 3020201989) (lf 3020201989)) (node (lf 56629748359235) (lf 1035951066443415610) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029942616135) (lf 936856483760046148) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302673) (lf 9060171800) (lf 1302673) (lf 1302673)) (node (lf 846771849111306380) (lf 9371864809538799108124) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448519) (lf 981896877006602316) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712428351662) (lf 7305604288900155785236) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10256632915856673923078) (lf 1138760) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015777091763) (lf 1026937269984591912) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967005335) (lf 1103509461450686476) (lf 14967005335) (lf 14967005335)) (node (lf 140204310257855) (lf 8560172043696106668064) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4228112407) (lf 11543085080) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 1144014369366425654) (lf 1581121) (lf 1581121)) (node (lf 140202833862815) (lf 1044917586049695766) (lf 140202833862815) (lf 140202833862815)) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 8486276978811053899804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 7822338327135587500096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 5534689831825006821388) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 139647037456408) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 9371954881531346681884) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292496) (lf 8412724220483030745172) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023651) (lf 1044936278552674324) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897477251082) (lf 14228185172) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076626847213796245654) (lf 17046683688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 1103509464806129726) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326211) (lf 828759099599880230) (lf 3326211) (lf 3326211))) (node (node (lf 35736342749213) (lf 119852807700504) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557105825) (lf 9371864823832450269238) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401323032608) (lf 936836692550746144) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3309873))) (node (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 1333122667527872548) (lf 918820090991296540) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 59928551710789) (lf 123158187999296) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500738601) (lf 7453160222693544607756) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1543675923) (lf 85770967646236) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681310224) (lf 11543085096) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916739) (lf 126458467762266) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 909828289865531414) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129505521685) (lf 15301959780) (lf 51129505521685) (lf 51129505521685)) (node (lf 12684992669) (lf 9371810775139363586092) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 882782501905924108) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 909828291610361904) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454623) (lf 589848) (lf 123708011454623) (lf 123708011454623)) (node (lf 6644359235) (lf 12214796342) (lf 6644359235) (lf 6644359235)) (node (lf 9445746397716005126304) (lf 891803994811842598) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 1144037459110920216) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 981901273039798330) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134568224772871192612) (lf 108864000294982) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 112711552966797) (lf 94567060045835) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 981870486714122268) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1144039658134208584) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8560081960708442816524) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 12214951990) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 20669939732) (lf 589864) (lf 20669939732) (lf 20669939732)) (node (lf 14295802005) (lf 134700107628564) (lf 14295802005) (lf 14295802005)) (node (lf 2007261) (lf 7453232291282698944544) (lf 2007261) (lf 2007261))) (node (node (lf 8117414157133615939732) (lf 1144000075715018776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691372703) (lf 126455380754476) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451359) (lf 693636815114158102) (lf 69825364451359) (lf 69825364451359)) (lf 3440925))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 981870486713860124) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736542807803314182) (lf 15301640250) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798918) (lf 936857583271673926) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433739) (lf 9328721944) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 8486457122796149047324) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 9371954907919625748556) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 7231844334202947633172) (lf 974899) (lf 974899))) (node (node (lf 819742003734659206) (lf 981896878281670732) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 14630469672) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843413) (lf 1103509462121775126) (lf 1843413) (lf 1843413)) (node (lf 1153061708849987774) (lf 7453250307880231714852) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10805829783) (lf 100060390408216) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 105565330604086) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612367) (lf 909811796251590682) (lf 140202699612367) (lf 140202699612367)) (lf 3326247))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 7084369465202851627036) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893214411) (lf 112163071557696) (lf 13893214411) (lf 13893214411)) (node (lf 8781695141208057757862) (lf 6124985642184786214924) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9731940489) (lf 918820094950866972) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 9371972895929856196636) (lf 12819226791) (lf 12819226791)) (node (lf 123159329751244) (lf 9371954912317672259668) (lf 123159329751244) (lf 123159329751244)) (node (lf 1859763) (lf 7674755343157132083220) (lf 1859763) (lf 1859763))) (node (node (lf 711654513434574986) (lf 14630838362) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12886417590) (lf 8043600165833586163756) (lf 12886417590) (lf 12886417590)) (node (lf 999920078253867210) (lf 1103509466014089296) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777241) (lf 8053538840) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197630113) (lf 116560447045686) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321425) (lf 765702105733611556) (lf 15101321425) (lf 15101321425)) (lf 3424565))) (node (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 10994520702001000833034) (lf 1026906483658801180) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535388872717) (lf 1026926276210622528) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638249700) (lf 7453178237092054122508) (lf 15638249700) (lf 15638249700))) (node (node (lf 10134659219) (lf 126452897726504) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961004) (lf 954863182198259752) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728659) (lf 8486529217773582450784) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 7305631313796454940698) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164982626875768844) (lf 126452897874022) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 35738356244527) (lf 8265060173910305767468) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853205) (lf 1044912088491556876) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 882809992917844030) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454609) (lf 112158239719448) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 918839882200645690) (lf 15235326147) (lf 15235326147)) (node (lf 1876195) (lf 1044926382142717990) (lf 1876195) (lf 1876195)) (lf 3309887))))))
set_option maxRecDepth 524288 in
private def p35125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44fe012801f00d144f684d808ca27729741c38a72a27304fc00e806a80e70124039513785ae0c0a89ac169040144ce07d81b10fad44c61629060a25f2044410c883104144b604082d1019d44ae0768202a2530f641005127869a0ed2407c80f110220a426c512580ca0b4c0675121836601dc892481381760334180477381621dcc43888132241449607d83290fad448e140801102a5448631e8442a21b44341cb511f8b92169288ec0bb06051de63bc80b08b4f1ca42d3511b85160c0288cc51f0a81445e05b80c906013f4e2e68fd28edf1dbc058424d849a095a3dec2550f7a213c3c18138a22b0144092511386d20e52888c3b905ed443e2e684d8a21b0edc18147fd90ce1ff2885c0b722130324181510785160bf2882c0fb036201e41b4832902a643c43c9d0810f2541de00b80b120ee1d3a881c84f0f99440612490ff84320ad287ec0ff20c520664008818a1f70f1c181509ba13602c287cc04d054a43de10c8242a1eb1dc40584fd3816213647e9876ea1e7436c1df50f181f604ca13dc07904f543be08081a4a1db0e0c1dd50eb912e1fc644487f0a1d342043d450e790ce1f2a872c04500d53f6603080451fb1438e41988010ed9438613e808921bf1f34427876aa1bb034418150db90ee201a3acc7591065436616982608e0b1c1486bc71710ea222444350d584e6434e3f087c190da1f0282dd05b03e1434605b80c321094136276856b20991d763ae883aa19f13a42e950cd8dd61c12837d06f0f9121064448840a19742043e4487790f221da3bbc777016120de44488369fff0c2c18f47c58f8a3ffc178503b87761fbe81d87eea1930c2c18e50c7838e0ed2862c311071a0db282cc0e120b1224e44a88932081430e25d80cea183131c2e3509981be4262831c0630396418a85fc3c901ce0802857c30b215d42f613e90bb816241dc3e350b991021f1285bc047201542d61db82f6a16721c43dc50b1864a1f5a09ac05b02691f5e02d87d6a15f0c74817836ca15b22543f750ab8be2081a854c0cb0769429e18e90a5a07e1c12843c7c7210e0bca851c0451fbd1d9644187649f77417417947618d9a1c5c7dd886e8e5f1d8439750a18ec2410284fc8830f8d42760fe83eaa1230174848509b8ede22043b1509980fa010c0504a5794ae08e456c509790321d6605887590ef142563b980b0a12721c440950918426095a847c18f040142361f98442a117011c7eb508981120bc43b2908791061f4a842c04500d1420e04184b5019d4206438877e8faf02c43b987518ea21dfc09c47558eaa1f5a82cc07d031e416283fc8670f2941f60d881328f6b22043da507b91061e4283cc881101d41de441877090471e544338822a0eb1e940f75073876e127c0f6905b8162416c3d2416380fe058a838c0b10ee641be3a8877f026941b606f8068a0d703fc09f47818f02219c3dd50698f4e1dee441877aa0cf1d543de5065808601a2831c33f027d09363de80b10eaa1dda122c245003e0932830c21304a9417e178905d81621f4482dc8810edd416602580a0a0af02dc05c83b4a0ab147c09550539f561c0a828c0210066090a7e6c0491f993eb6396876191261d84442c8850e2d1fb6074830082cf01fc0b343af8dd63eb21d6c3af01920eb23afc75f0fd940be81787eea09f088411186e2a03b0dd42c7901ca09b1434825c83b0e0e1d763ae887ca09315d40ef85d2a08f025424e50458dda19bc3815043829a05e2820c6eb2061409681287eea07f21d43eec8890fb91d6e43b875b100e0eea81ecfeb006940ee3b08802a0731bcc397503783d20ef281ac8030fcf22543f3503383c60ef2818c70b0e5d1f7e3ef83bd0eb6201a817c8950fb540b618f8fed8e2e3fb43ef502b8f3e20e643c8838a053051c3c5c75d0f1520fe44a883ea04f20fc812c89510e5408e3ad87eb066140863cf901f90f21f7a80ec1f9012a06827dfc6d11f7d406e1ba8724a0330b6c14450178b16108424a50158b02119424a50138ba213a643b887910a9137e26f80bb09d140463798387065d403e00e80310855403610c82a30511402e030806ea013040c09245ed880217b2803c0ff0249401662286711625400e092802f0491400617987b51fff22043e84ffd8e8e3fee1b987249ff302ec06582029fef019c37e844880d7039c0354ff590ce1e02325c4490c87190c32586e29fe7030406380349fe318847f7c71710ba3fb643c888a9fd7086c10e86e29fd30184077806a9fcf039c7f2c1bf04013f8e26380ce9fc3161c24c4fdf81ce3f5a423c881108d08262c3849c840b082405b82048bcf179c7eec4b909cd3f6e0308fd981d201b27ebc06100d93f5607683d906053f4e44088288beb0b5c35b45ed810612f423645e58bea17b439245db8bca176c3924fcb81060fec7e54fd180ce0fe42244fcf80c212dc2244fcd80c203ac0354fcb890a12d42364fc98e2e0eec443888910093f1e3698fc58b1e3f0e1bb87249f831b4c7dfc3751f7b163c3924fbb912a22127dcc21f05113ede382861b10ea216e444885a9f6b1b4c7d9c5870e49154e386859d0aa612b43954fb18ad215327d7c6eb0e16198433286670d3e3eb6382872d1f5721cc7d4c89511253e9e33d87089f4b1bbc38344f989ee13e401a4fa38e0e3e8635f831c9f3f1c3c188837d06d53e7610f82d904d1) (ReplayFast.packedGroup 6 0x202e440881e9013202c40447f790161fda3f2c80b0fc91f0e40587c28f47202c3d1478d90161e3242bc85910ad211642c88449077216441d481d90b220723d0c8590f41218e4368862903721b440d485f90da217a366c8950d992006400886a90a320044284833900220ca427c84f10d12136433884c8f57219c3d5474f91061d3a38bc8910e2d222e4478716910f221c38b486f911a1c5a3abc88b0e2d1b3643786cc802f1d5c00b47538ea6005a3a7c74f002d1d363a68016872b0da40d982c7072942fe02e9130a0fb03ec02d907c8f8f06a43e3506d80ca436280cc1c1217d40360409018a01301448044fb9810240322f3c0ef0bcd11b6041846c814f01f405340a580fa0292316c6e50c590986032826084d30194134426580ca0992131c06504c5099e0328266851302041444f9d81023ee2224c067089104fe031813e80e3018403840a380fa028a050c07d014118ae372862a8c671b94319462f8dca18ba318c6e50c611486373852082c301fc0b0415f80fe057a0b2c07f02c91f36075908a8f8b01247ef475180ca3e72058c7450e4901a63a880691ed63dec7898f75057e01dc10980b11e6a03643e28eab051e05b413e87cd109e1dac0448037201638ba3e2d06d1c5d03d63e2827c81633dd41098f1300ee3dec15f906b1db602c475580d5051e00e40b890e0816338bc035c06300d501a63a880690162384c07a8dbf1bf2381c1099139858237548b98d7a81eb381c6df906b037e0b0403181b306d244e409f82c1042603d489191799b2a05c46bd513980f23a54765828f01f205c413f879502a541ae0df806320d502c603480b11c251f1e03b80f902d6054a058c0690162381a3cbc60b00691dc624784e2816301a43a887971bf236fc109805d00f20b04031836905021f1c44187712272365407f813f039a06cc1608dd51c8e036405884af22c314c471e51398582084c07c912321a305ac6ea479780d21d443cb8213037e0b04031813f003a03d478b8dbe80df038403e80a1040201bc1b982b09e2f038403e912302d2028c050820304021d242c383730e4a1b4434a479780d237e2037c0e100fa028c050820304020abc3a48fb280d31d4403180691e1e3d647b7807703660da4165821305021f34427879720da3a7478b90891e4a05b489180f900de3b3a844c063037e04fa78bc07701ea03fc0a981711d9d01a63a882c11e2e01a4786807722723c8406c83b920da3a640b6819da112402a0cdc19d0e46066a844c037008e3cfc1358299211101be868813e80d30b040318079042644e483680691cfe3c04147827d0f8e220c3e9916104d63c14023806ea2e70354147816d22e901a6160821322f2018c8b9826b027e02dc868806922ee011c89180f91d8d45e607a80ff224645de8bb816d02d639b28bbce8902e23b0a8b9c2c100f2084c1b482810f8e220c3e99173051e3a2406c9110a2e70b0403c836905021f1c44187d322c23a2406a917502e245cc0228ec2a2eb01e41b482810f9a213c3b59123000a02228b0c2c122c145ce0b48e8902e2401c761516181b20ee4178515d851e0a34746512380f206cc1b4916102a53c5e1608f551e1201e40d9836922723c7c06c906d1d2a0a3c0b6827f0f9a213c3b587971e2d1e4603c87ab0f4e219c44187cb0f22448a836c04300c641b289cc063037e44e23a8d15d0ea23dac7bd8f131eea0afc03b82130efe3cd406c91471d560a3c0b6827d0f9a213c3b58089222700dc805477fa2923aac3bf8ef3a28a3d323bfc2bf00ee084c147827d0f8e220c3e980d504d60bca035c04300d51d463bf8f0f1eb23dbc779807703660da407d805d0596084c19487508eff0b048a390e50efe3c3477881b301f60ca43dc87bda16e3cfa3dcc05d041a09ac3de477f858201e4109877f1dca39dc0d9836901aa0a3c14087c70f9a220c42787d30ed61e5c77b87b91dd205b478bc089000a054a3dcc28f01aa4514775826b22d60bc23bfc21300f2017416081b7065241848898e7f1e02035414783b904fa1f243e3887111061dfc3dc87710ff2454c12c80b107323ae431a849f0d421c9c0228f171fae02e435b5113865206dc109807905820da414087c711061fe488983b7077245c61ae8f2ca0c30ca4109807900ba0b048b38e7f051e09f43e488710f724184135916f9fbe011c7825167865206dc109807900ba0b041b49166a1cb0b040308f551e123bbc74a807903660da407d828f04fe1f34427879702a605b40b88f1f21ca3b2a878c1b300ba0ca4878516d80b641ba3ffc7d7027216743c187ff073545ae1db835ca2cb070c2f18202a2bb38bc8b2915d1bf145a62f88204a2cb36fc71791651bf1459e07d875185021d443e45165859601740d980771c0e0da410982810f9221c43bf8db101f604e28b1c0ef09cd45863ca8280a2bf171c873c4fb0ac91e568738794a2bb0ca46d8515b81de138a3ffc84f0ffd4566165805d0366444c1f490608ff70b2c0d9836920c20e6c1f4c7b910e21fea1f0c3e90e3a0f828abcf6106523bda412c801104945563b1878f91021e3a8a9c0f7028204ca8a8c0e30605453e03f81c9228545360df80ce8eeb02c43ba8867109a168285dd0bb05013f6e0238fdaa2971dd4058514980863f7a8a3c04300c241b28a2c0471fbd441602e9104a28703c48a0c4b9019d)) (q (ReplayFast.packedGroup 6 0x428c71083c9233643f41ae827d1b620c943e481b101f641ba3e6c2bd0f9a3a94769828f01aa05c401c90de8f9b0af48cd827d22061dac8be80dd01aa3d3c6bd87cd1d1945f68be8fdf228a406401b91951d19466e147915d228a35ea7a7ce45228a3d3a8b9d173038203848cd83c9228e08041038d2d233b064c0ca9170a33745247105199804a090a8cbc2130f6a095419283aaa32b05a40445193864a1ee485f519182a61e541405115809a4454051812f055e162c8888724a30f3fac125517b898a3f428b8c5f30e4909fe3e98213057a01e4034827f22f63a2414780d522e145ee8bd80d51af63a9410982bd079245148ae827d0f9246168599186a2f7084c15e807922f635ec1479184a31f1ce41d8427f84fe45ca857d0af0f9109fe034827f01ba451c7228e2101c207041e490aaa31b0eb41d586f923170b8c39d427f80d21f4c8a38f751bce09fc710518985c6033c24f84c70eee06d4723427fa2ce34b407081c10792081c2f28e45231236c419f827ea3130f24109805d057a01e40d885e31c8e12943bb9067230f0954192835ca30b09f407a87c9076e42cc12a832506ba38828c1c3ef0879460637c873aa2e309f407a87c9076e42cc12a832522e145d6744917722ea3b0a8bfc0fb026945f66bd917922ea36528bdd145042645748a95175807202228b9d1471ba945b6121821d0d293dd610982bd051a3dd28b3c04d01c20abc0c980a0a2a70af47ba513d805e092a3c0d0bf0f0241f289cc2e3019d44c617183aaa24718a42174341910640240928625020a1b8c1a08362a24320fc2ca854a8fa71f4c6fc5115809604bc09280a1014e00bc0729017049544461e583608fa71f4c78f91471d2a05b415e8f1f01b23a5414790e5216e3cf2887c98913420ddc15a50e58076083c86fc08921be09f2843d16d04f91f4e15e87d31d2a0a3c06a90871bf143863b390d9a10204d2843d0a31d9605c401c80890ec642e413e820f228a3cf2830c0ef04053dee15e820f1eeb421c13e4ecf8e2e353640483bc87ff0ffc1fe86e28fa745246fc427f87560eb4171819d8e8a1be42d8873a80df1ecc3e4406980d20c9413f805d00de06747bd8f0f1ede353474e82c706d206cc03b821305021f243e5909f220642cc83f87fd0ed609641cd86f10fa63c940b680d302ae225480190f50b3a001414b86a10e56022c44b856d104d1f4e7bd821305de3b3c8518e128eff01147eb42ef82e20d620cec06f04fe0bbc3bf8f751c0e3a6479083b91e1a05b406a8077057e06723bfc2ef04fe0afc03782130efe427c3e990611e263c0473f83b901a60a3c17a506184fe01a41928213057e01bc3bf87c92166095413587cb0ffa0bbc83091391c5d418683090d9216e3d3286cc0d5051e400c8bb9065808a402a830ce891d560ee41ca477f84fa41941478e7e85df09fc177877f04d63cfc8a28e068eff01a413f82ef1e1a01bc74c877f064a418470350c581de1382830d061228a3cfa830c0d5057e00ec106829904aa1edc3da87650fa202241788169076e3f9a3bfcf7503660c9477880fb0efe381a3dcc7bb1fea04e23bfc2bf228a1ee479f42ef84fe0afc0378069064a084c3bf82ef1cfe0a3c13e87c9216609541358f05228a36fa177c213057e41943e487cb21661ff412a826b05de3bcc71742ef84d6084c1ca83b705d60bbc8308d7b1bce400c0b4917901fe4452830cfe71fbe05a402390031d191dfe13f806f00d20c943bf8f131dca41846df50afa16642fa3bfc213057e41943e4908121660954857877f1c5d42be13581b3215e42146d850afa28a459c7755065850209f41b4828f1d5501be8a38e13228e381c13f914700d201bc7178213057e0c946ea8dbf07720da41ca87f98502427c3fc4f178e020d4a037ce2f04260afc19290af037e41941358de71a5a36fc026806f031e3c5c07c8d94a15f084c15f8dbf1b620da40d980fb21430a04846c7c920df420409c506584260afc85f87b7213e0a041b48dbe86b303e444a435186a21b6c1ac427f80d20c947848f6b1eaa3d641b482c720ca3a54147827f0f961ff41ca83b707723c7c8378df8a10b03ec09c506f9d2a03547aa828f1e1243948a28fe71e7a05a41079002a0cb451c6fc47ff83761ffa81cc1b920dd03d615e80f4a0070b1c8ba4fb180ea44f2126c05d04991cbe385872e8c97019c3254895858e448a3fdc05d0ff52246252910e911f0b0488845a78966169a446c2cb22412226255908c910f1c2c850488380a2400a440c1ab22a501b6033806c90f303a483248718e1e42ba436c70f218921ae0288242875f1c2c1d748698e1640e22a7c70d0a9d152e386854a82a701dc0a9425580ba0952046c075011909f603c827c82ab01dc0aa443f80be10fa21ec05f0879022603a808888b301ec22c443b80be10ea221c05f0885110602f844082af01dc0ab425980ba096212bc05d04ad04e602d8138826f016c09b413380b604ca22bc07b08ad022e03a808a811f01d4047428180f20a0222dc07b08b51cae385872a86d71c3c1b545518e1a15422a6c70d0a99219e3868fb086e31c3c1b8436f8e1e0dba1b6c70f06d91cb6385872c84ff01e413f485d80c642123f5c8790fd51e2643c878890b321e442e48279112221a40fc889104d1e76444879c8f6721c43d9476f91021dba3a6c8810e99) (q (ReplayFast.packedGroup 6 0x437e84090f0a17305a484c80a11baa012c0b58d94a10f010c7eb4f3f9e7e37e280cc3cd038208027f1c3d9040203247ea4f7d876e0f641ca832520d6455a7bbc7470e793dbe7b58f5985aa0f341814f55839e0eaa7a7c58b0e493d161b482c70f1e42e47a2801105013d161b481b302a53cfe78480371e1e3cfc78f8f611d2a034c0b680e91eaa3d147b58f25878e3c927a2c2c70fa63f6c79e4f3f9ec2428c7658e9501d23d541ec91451e7a083c1778f6b1e4b0b541814f0f80d200da786c6951de308742ff82488f9b073c3e6406f841e09f4037823c8ea707bc3d587529d9b1adc74ec6050d29384e1f7843a80d3018443c403780d200dc7bb47a78eca1e9a01bc069006e3dca6f3c257002a10f207ac4c701e90d3e1a783490dc51f361718fe28f7b17fc34a427f8c0a198201bc0691e221f3410982bf0f7a01a413f90df006e402c71047bd80d23a94034810ba28e388207ac739216901a6034810b01ea3d647b787bd1c263a747ac82c51e1e3c940b680d30fa642dc7a247d3852643923dece13079207047b782c51d3a039c8a29019040e3d140b4829321ca035c2f88f7c81eb042c03487cd0fa603d46df82bf1e1a39fc10987bd20ca3ae23dec0d902ea00e46f3435d86160daa07ac0f51c0e0d743de90871de11ef60a090651d990d7607a8e0706ba09ac3de4e3588fe022a1aec0f51d3205b470381d31d3226240cd8045221e0a2c14c916d1e7d03d607a835d006e38d48058f4e9c6b0d7401b821301b20afc0a091131af63654147816d007a09f471a91030a3e1dac095808f006211bc215435d84260afc86f8d7b06ba39dc843d0630f030074805435d857e084c86f814120ca39b207ac213057e03d413590e906ba444c7a7435d80ba0afc109826b21d200140d4878106ba0a3c84350e9a1be35ec1aed0b71d1903d607a835c9e9f35ec6d8803921fa36521aecf4f21fa39dc147816d221d03d607a835c8f0303ec03b80d91af60a3c0b6919704f903d601b8781064a084c03b80d901ea0acc8ae89a086bb1e04192821300ee036415f90df1af63d3c109804521d23a3407ac35d076e44e407a50e984560a3415989a0a1bf03640b68de69e9f074c8bb819b1311379e14790de8fa71f3415f810b00d21f4c7868e7f1e020a3c06a8dbf228a4064782816921c91f4e3e6810b00d209fc74c8f211c0e0f2406a82bf228a406479f8169041a0a64135803b011246143b347cd9e121f4c7aa410ba28e042c70947ad863a1f7440283ba86833fac12442af896e1382085d1471c0e451c034911100ba084c3e687ad04d609bc6f38d2d1b7e3924026827f021606641a08197232507b61578724833303940cc84910145042e06c8dbf0352379c0268d2d057a01e46ca81ed028236c4831802f0216042429685330a621b8c7238e3d0c4a12bc88a824683db0af46df8d9502d603e406c8de7009a01e40f68db1067e3d3c89c827c83db0af40b581a901f2036403c919704fa0bac87481eca32f1f247a79081064a41f28cac6350d0544e6145916c8f9b4444109805d228e01a489c80b9016e02ec06880e10f5a09ac1378de71a5a36fc7228dd51c9201343e68d950682065c0cc919386ce0f2e1e587248f9b06a4696816b01f21f340a08db1067e418c1b283b50216042429686f907961b8c39d86410c4a19fa3e6c2bd00f21f3413e82eb03da1e943b784a3094e129471e8e4b1c8e191c39c86b68f9b1f243e69081064a0cfc0998db0a3170fe42155189849645f6019842ca2734444109805d057a01e48a3807d00d21eb41358de71a5a36fc722804d04fe06a406e91390ede1ddc3d2910304fa0a2c17580a1014a05a40f885c90b9a391c2a0901709e614ac8c347ada28e1eb46df5115851642f2874d0e9026910fe3df8819087d44463e98f08a0eb1dbc83a50b585c61ada82dc0d922a51eb613f87d300d21eb405c80b701be039472280d90352084c02e82bd00f2416c3bb90670eaa42be12a8325216a0eaa82dc4a50946416c7234f7582d204b23d6c0690fa609fc3d6917d01b206a487e8db101f634b415e8f751bce42bc0cb81990e4a464c88850af8096084c050911505160c94857827ca273127c25284a3094e391c71e8e4b039e019c89c517d80963f5a3c9c1350f26055282dc5291c793d3e0d487c90f96427c840907f0f5643d40aa81ef03da16541db8e47075a1ce472584b1026a38f478dc53b1b611f363e5909f0f5643d40f684a5094e1f323d6c0d90352017415e80791e3602e405b80df01ca3654722816b0f5a05046d8833f075614c429683b71c7a391c25785cd20b51eb605b80b901b206a47a783ab076e1eb40f65173894a392c39c8e469e9f0c9419f87811b611eb605b80b9057a1eb43d28755216a465a78dc1d304260af478d8f4f04fa0a2c14691471b2a379c0a0804d1b620284052833f039614b42c78533033e1c741ba83ad20df462c1d54f4f80fa03640d4805d057a01e484f910321ea451c6ca81411b62018c0e5852d2312391c2598e4a9e37084c15e8f1b04fa0a3414591471bce01348b64f1b81b206a4109805d057a01e43e487cb213e42cc83f87ab21ea095419291471b2a05ac07c81ef02aa07b42ca83b7075a391c39c86928f9b391c72583b70e720eb213fc7d300d209fc13591730f9a375485b8f1a8f9b09ac10982bd0f9a) (ReplayFast.packedGroup 6 0x2b40348e2121fa36c407d82d5078e084c05480aa81fb070484740ad81a203f40568d7b01a637540ab876a815b02b40cc88b89347268c06980db1d59268e74480d71e7122e675280d31e59066605682d501a20f340e081991fce2176103858903460ddc17e419981a2055c77b40fd8332365471080a901f2084c16a83c7067e36c4055d0d9015603443e480fc8333034484340ad878e0b5486e406b800a00dc035885d015a3f646bd80d31ba902b642e81991e7e001405680ab006e01a46ea80db1c8a084c717836905021f2c3fe87c9212622540098f8f134622e41ca83b7221e3b7245cc2530886458242ec06b006e3cfc00280ab01a2217445c8e77a146388245cc0ab01a23f641ec8d2d1af63e3c06b8e8d037e39140c885e5040d21760898085031e22e20ccc06b02263cfc00280ab01a200dc73b8ef303323f646bd4199806e3cfc00280d1015601ac0898e770332388405580d1022639dc779816910ba3d220ccc0d121720ab40258fd91a5a38bc6ea836901b6078472289d103320f6c3924e7782d23ac445cc8b91cee3882035cf3f0426001405580d1006e01ac81c8f5500d23cd67c080f9112a3aac0698f349f033b0c0698e6c9eab3cfc01b800501a202ac0358f5521c912467c0821309213d5679f8213006e001406880ab00d640e41ec8fe522923d540df82070b1241ae0d18377060940e671783591b293f9605580d100e23e3a7aac0d11fc501ae035917700d23d12035c1691d6239dc7a48ea500d638827a4c2131e923e3a73bc2131d1a3e3c8a48eab1eaa39da7c7c2131c5e36c47aac36921e2432c1404f499d4a4264145827d0f923e0486f8ef69e8b43446ca4f1389da152a787c51f085d3c368598254800b00dc0028eeb9c0e3ba607480709dcb443c1814edd81e20c0a76dc4a50edd3b4e03181cb019d3b1e435802f02490f4e1e987249d731be43a285b10e7d12462488ea49d1b06fc89444cb9d1a0bbc763449185de3b4a002cf3f006e00142488dbf01d20b5418183c71e21124624880b701d203b40788dd51c8a1dac0d482d5058a01e402e84cb07560ec4192907d1fea452c757c4a722e5132e1e38e2089231244265476b9b620cfc71044cb9e4a388209bc13721e903f607e82fc892312447ac84cb0f221dac16287d31e92011c786476b8ed61e46831801d1fad132e7ac82c5042601743c884cb0ed61f4c7ed8f489a5f17fc315476b82da3cb2265c08505aa01e41e3877f05fa45dc145827d0f96427c88187ab21ea1dac8ba8089011e07bc01c803d09963b747e68ede8923124469780691d4a0cfe0e582d5078e0cfc1d54d2f858a084c02e8eb91cee3a9416a83c705fa0a2c13e87c9210241f41928d2f1eaa3aba75cc7911e4a3b6c77b807d00c20b54162821300ba3ae40e78f8f1a5e446c13e4eb9858a01e402e80cf093e4254840907d064a3ae47964edb9e4a1e44162821321720a2c13e87c9210245fc77b4eb9819e41cc1d54d2f81f640e23c8c1a903623ba2248c49100d63a947ef801d20c512460ab91491ced055e0e083cd05aa0b1410983ab064a41f43be813785fa427c07ec28b04f9001679f82c5042601e402e803701fa03a407180ed01e236fc7178dd51af643a4722836902da1e448c882811e8a07bc002909f0ec643d4265808a81fb3cfc162803701fa3c4c6df81571e0201a473f81371dca34bc0ba885d1d7104de19480691cfe055c78081ad09220b14109829304fa1f24840813682af0b140ab8169229239fc697c7d309233f6c7824157a29239fc0ab8ee51fce0f647884157865206dc0ab90a31d71055e162821301ee04cc3be909f04fa0a4c8b740fd9e7e0b14109807900ba00dc2488edb21d23bcc7758d2f1c5e37541b4889520063d143c88281000a03f414b876303de1f2c84f808b0ae641fc87a88852242055a775c2c50fa63bac7ed8f4c9dd70b143e9821305de4414775885d1fb63b1a775cfdb1dd53bce04282c5042605b48bb8dd51e6a0da414087c9210243c442e8ee89db70b14109807900ba3ac476d8e2f06d206cc1779003220a0a046ca828b1b621f243e5909f20d642cc3fe90f5064a09647be839b0d42392c16b82fc9db70b143e98ef304260bbc7ed90a31d8d3ac604282c5042605a40b888b91c5e45e41b482810f921f2c84087fd21e23df47f28db0917322e48518eda91730b14109836905021f243e590810ffa43c445c8fe707b23df476948b9a1463ac2248cf3f058a084c03c805d006e124445c90e91e1e38bc6bd8dd506d2441403e8791050236c40f787cb213e018c83f90f502ae127c2ca8e47039a14ec0678e3d05ae12c47254f0f9e7e084c7878eab112a441407c8e7710ba39b2872cf810426225407c8ed2892300dc79f82c5042601e402e8169222222e487490e51a5a38bc6bd8dd506d201f485c816b05020ab46ca87c90f96427c02590810ffa43d405190f1093e36c403180cf039a391c25284b31c8a392c2488ecd0e4a1c9c3a2839703c62762872c2c50426451c8728eaa9173444479f82c5042601e402e88b91c5e35ec1b481b300fa0a043e4909f210243d4878849f1b62018c8a648b99e7e0b14109807900ba01848a48eab06d206cc14087c9213e420487a90f1093e39dc0df88b9019d444601b910f85ae1a4a874c1b303523cd2872d17706d221741408e770f92)))) (q (q (ReplayFast.packedGroup 6 0xeb21ccc2c704260ca412c83e907313df617d8373012e0ad27b9c2bd041e0a3413e4f6f819a02ec89f8262886712f42194f6b838e0b6c1d543058a7e10aa17fc30501720bfa7acd01f100d3d561c68fa51f5640c27a6c58f013e06927a4c2d507693d16375904c825f04040af4129825e00740944f3f85ba3ee279ec0e509c910ce2008448885310a401084329e7303940524f35809e1234792c3fb08553c8641d888a9e3f165c2b485d29e3720dc42d86190d8e142a78ac4f50a410dbe1c1836e9e03160437585ff08ca157c780868e9e231084290481f903e214a784c7010a793c1638083549e031a7c2c9872a9def0c241c383309de71b74316862b00aa0ff42154eef884218c2775c46500d53b962d485609dbf1fcc80f8ffe9d6320e43f94eaf8bfe1a3a756c58108ca157a755c5970a9d3a6641c850c9d2b1bac3834e8d90ee143435e87069cef39dc18f4e898246148273fc6030c0200d20bdc57502f539de35f87069c9713242e84e478a1a142c089840d034a12740e984c90bad38f627a855e9c5f13ec2b04e078db2157a3e9c56b0fa535ee86d83bc83eb07ec0fa80ce9a5b074c2fb49a3823605f245cc7170d721c1a43cc30b06e1217686b870682f701dc03a81e302f51ff642187f990ee1c1a3e9c4ed0aa11f2e16d90c68f4f017440b909320ce425400682568f2f01ec256876e8ed701f407080ce8b73007412144cb8b1e40741ba80cf00fa0682248c5810ac90e5e02780a2872b01441244369838603bc8a0435982ea022219fc6e504910bbe302868e850316240d241cd8afa161c0b0801d0145010e02180a2826f041c84441338b7213ec2af410b838a041c0af40ff8176181485a40fd81121e9c0f740ab81d201ca054c1b7065204ca035c4fb0afa16a42af406981ae00f423f808c806f057c0b1810f0abd001601b8eeb026e00dc05580051b7e3c0403080d310f239fa002c0ab026e01ac002803700d203f40548e21026e03443bf40a981520b141098fd91baa07940858db121fa03fc717836905021f2c3fe8395072e0c94393813f0192032c0e68e470e523b34725410b9fb21dac7448e2e81fb084c26580fd01a23f5c02188b881fb0184068887922ee3c9479a4069815604dc01b89a306b201a406d8e44815703f40558e7681fb02ac78880ab026e0344035803701fa17c408583cd0382081a085ce211fd2010c24840fd826e02ac3cb810b015704dc068803707b202ac07e82ef037e3a347ec8207031e06446968d7b01ae179472242ef806e0f6409b80d100d6084c07e81bf1d1a081c0b48589067e40e48a4906a81fb03f409b80a901a201ac109803707b20bbc8518db11d6203ec3e942ef87b217c41038205038205a4038903881fb04dc01b80fd03a6036c4d180691c8903f609b803706b20bbc09b806b01fa00da177c137006e0d6409b806b006e0bbc71091470f2d0bbe06883d922120bba3e9c2c5042638bc1b4832921410bbe0688f5905dd03f607e8e768f2f3e3406b8ea481fb02a406882c504263f641ec8db11c8a03ec06b8d7b20b203f41458e2f04fa0ca484643599baa01a44d142ef81a2084c17780d707b208040b49039229239b41ac8eaa8f2302dc18041a78c1a1e5a09bc06b0426001401b8137034e36fc6ea84cb1c4236fc3e980f10f223c9471747918fa603c416281a9042601741b487910ed60a046d887c90f9603fc85987fd0ff221746bd816d2236400a6fcc58d0e49217610982c501fe1fe4031849f01e201f406781cd1c8e12cc7258ecd0e4e44323fcc0c905ae04fc725832504b21a841cd47d39c4239143e98e2f05aa0b140d48079078e43f46d880fb1e4a02dc1d583b1064a3abc3eb47d38352084c02e8791094a128c7238e3d1e361dae10982c506d20a043e587fd01f60ca444a81dd0729132e6ea8d951e8a05043b59038834f3ba401b413780d60b141098037026e1fe40768213034e36fc265816920720f3474c44cb9d2a38820d3c2c51fb6069c78284cb02d21f4c8a48e7e899737e478841a79fb60b1410981a702d203b48a48f590995069e0768df9034d04de01b806b058a084c09b87f9a14636fc3fc83671c411fe61e68e2f06d21fe47be4137806e01ac09b8e21006e01ac09b8f11006e01ac09b80ed1c0e451c24882d5079a070442e4e0781da069e8a39019092104de16281371b7e3f6c8a48df91e0a39fc0b487d2826f0f6417780ed058a084c02e80791d5a069c100820702d240e416a833f1b6206c42f18e47094a04da0d3c1a70382070c7178e071c8d3ab60768fdb22923d646fc81690997132c75587d31e99132e44a84cb01f21f4c7364df981da3f8a177c2131c8a3c5476f80ed22923d6475682ef1f2d01ae0358df89d97101420186e29d3307048554e9587b245a2703c4a50f2101ae01b8fd900d51e4603c82c706d242ea035c037000a3f6c79e820f01d23c2476580f900d63c7c0a0816b1ec23bbc44a87911ed501ae01b8fdb1e7a3b2c784820f01d2452474a82ef1edd00160358e0700d6001401b8ee51e42034c0348e989dcb01ac00280d1006e3b941ec8f729d630b5476e4e8985aa0f1c76e43d787fe10aa0abc3df07ae1c92056c4b7089101ae002806b015736fc068807080d700140688f3f006e01ac05680ab1fb235ec0698dd51c4243f40ab8db0833304ac2c681a08157) (ReplayFast.packedGroup 6 0x339423b8cc4a2d31aa40ce514d89ba17dc3b58fe088ef11dc285512f88221a74790510983fe13742fb4f97819e07d40728d2d86ee06841408c818202059a4b0ceb906f616c435f857d1c5e05241b687f30fe2216440285b1033a1bb43778961229a32024b0ceb90afa16c471781c706f61d1437483b712c23e5a4acc19d1d720dec2d887450dda1bbc35f85670a7e2564717814906da1fcc3f88859100a44bc884896192c234b41de49618dd245a427d85b1033a01ac4b08ed38d5225424b0c19d09823ae417186ed0dd21aec1a48ed309ba1a1c37186e50d523284662894f1a212566171874512c215b42b5856f195a2f7c4ac895719ca2b041d486b303ea257426e80ce92c30b8c3a28be519ee257c668896107521acc2bc8577019e2b2c65a84dd22e707d44ae514d92b6440a897c19d1d7244241d08c818d523202884c19d22071aa45fa50fda1fa265c08c8abca1fb045408d8a06a1e322ac08d88c291c7045408c88e2a1ab0194131802b019d3cfe43a885b0c313c9637b873a9e1713cc771c7010dc5253e34c894e9d2f1d247fd496b8d920c824b2c6bd0d7e45324aec5890bed256e37d83a1225d254627d855f086614f24a7c4130cea18624a6c1c11fd1250e2ff87bd1e7e1a3a4a0c465093524fe316862b00aa3c9249ec5ff05061a42496c71b08be126248fc1210501243e2b485970a9523d61bb809f056923c61c383bc814f013c05348ed8106020474e48e991ce24b40028373123e24144be825300fa020415a82b705ca08ac86a90c891cf2614482867b126d236e2ba885c800b24b40028984916b0b143b74549818202cc041807d22110a5e80185d2800b247c8788363121e22d446d800511ea45cc05f807d010200ac03f856f029a0c443878f0b1cf23b8c14b87170fee0db419482611e0d001648788b511b623d43878083010200144a785790f7a259434d87170fca3a5a002c90f116a0d8c46d854911ea020c03e808100fe00143de876112a224f434d80870af639e40a6894d22d2158c881895a800b243c45a836311b6152447a85790ec2020c040807f0d2a1b742b280048ec3020c04087bd00fa00b400d919a8a93243c45a836311b623b42c3857d0ace0c44377870f000a020c04088f111ce23a427686950bf21d82002c3110e1e1bbc05f808300fa0204015807f0d2a17e43028269000a24fc34e80870ec239e42a48960927f250c49e876109da24fa476c56706221bbc38780830102253c476858112ba13b43de869512ca17e434d876091db0d8c4768941010e253c041807d005a006c04087bd12ca10c420b8ea2923720ec285491380fa00a400d807f0256068a46dd15d12d522d648788b511b6246c4894e9784724322478c083010223c248dd13f0e1e020c040891b11d215a47d28875104e23c634d87bd11e1246e03e807f06ea16340d18113122b467c7d2491391b6244c48a85670ae215a487e894c922b24540e9870f010601f48d288570bae13247d28875104e1a744a189198b1e126248ac3750331244e1b188db0dde1c3c03e808111ce15c438388750fba209c864829d052a3a5a46dc5c911b60dd448c48b586c6246c8d48913227e24540a681690b9202f4059807f234222d28d4c90f0aea1c3c8d4869b20d546a604180810f7a25da48dc575121e1c3c8d3891b0dde1c1c43a88270d3625da746c69f0e59246e48d8e8d022e22d28d3c08301021ef28d2c70f10fa222c7d2891a9d673af4759816d1cc9468e2be9168a343080c0ef8efaa33f21d43ee8ffea33710bc24d5197a3220c7a8c9d0c923231f9443f8706a30b01f404082b4a2ff217c3f051798612045418f516186120c7a8aec37500fa01fc8b049198e1e246c48c88b522ba3ffc74687e512261c5c89f8569122945de4278776a2eb0e341d74fed9fda43228b9d13f12c145be43a916d8fba43228b4c08300fe16b42b151618b1207f40d04e8d8ae2222c3ab883b1d19250e04180810d36250a8aec07d00fe044c08c81a30b1a244a89fc08300fe15fc89f515789da14328a6c50d22930c7c8a0c7e51079066603e8029003601fc0cc819aa27f13d42b25139803600ac121512f8e8e1cfa894c3030565190632086e2a2430dcc03e801b010200ac7fe833f867e0ada88dc86f10be186288ac5fd0dc5444e00d802b049144463af870292871ef44a1510f8e1e209a886c6ef2219408e8118898a21b0cc4383875f8ebe21fa48dc08301021a6c48d510989ce1262882c30b2059440e2c9838d110d43f6041807f21cd43c601480bd027d246e3de891a9d0305d40b58e80a1d302fc05983009d333a643ab4f219e42142a872c2d9043e098a86fc04f0149437638c90d1844a089c37150cb842e098a79ccf3906ee028a863c4a907e6110c897845a87fb0ff4279842a8e9b0174106874ca177035406c8d6aa173071c0af50b581da42ae0e080cea1433f2c2b0851b0bd2150284cc0ed0386033a847c2d106014236168829f21130864144508783820b541e683aaa0fb19bc3348c9c9127224c43950738dde1c0a838c47508e239a2835d0d71f490cd6262873a865b0cb435f8334a0b314a4202873b0c9e112281cc0510255406616a83aaa007215c4454fe981020b6c0674fe785be09827f2c10d02cd3f8e02d90709f73015401a4f9787560eb417185b11f1f1d1439d4f818b62)) (q (ReplayFast.packedGroup 6 0x215629f91d28bb30ddc48541e783ce25a21fbc6bf063d0fd643a87dd22c1004e009832780ce01846c9401380c236640f3806100ca36240318d831a3e3634291852b002616c42d485e30bb2177c2f08d871b2e06ac06d84a3065647e43928d8500ee03ec44687d71b1e0c948fb401380c236344b691b51b2e47a4251844f064e0fd48ca88a30026259a1fac0c3016a018406d80dd1b0e362c1ec8206864f018c0308d83018602d40db81ab1b1e24a46c3401380c236341958d2100ca36240318d831a3e016419380131b3a0c1c320432b80c201946c480c5016a0b2c15f8d8f21f6362a009d0952126110c00983f707ea1f5c1958854864f18f416690952126110c00983f707ea1f5c195832710ab1c0c366887283cf01842e485cf03ce46d46cb4789902a424c7fa9095001604d20f3c5c90b9e031c05a806700c2079c2738e3e83cf40c42e78855112a23643c4863d03cd236634f806700ca199c31b865f12fe19ec47f4895818e030c05a806500c601840118019004a139c6988e4d1bf636cc6f48e512072446428b851d024a38dc2958169089a393c124886b06ce0d8c34186251ffa18d437185c7066e150c71890c71c8a156c3458dc11c1203ec1098894914b113471b4789818e02d4032806109ce37ea0f3c69f0b9e40c406380b500ce01940308019004a0b340f384e71c9a37a412486830a56189433241e789621a7c2e7878900ce0194031806100b236dc32f81ab2232233c4528e3b03ce0fbc46c4855818e02d403085cf23791e262ea885510ee1e240a3912391623e9c46a5031818e02d42739030a12f17f43164e179c2e37fa40ec70908a6207443e503180c2173c11591191c6e11347278f118d0a1a0c2fe86309dff156c0b34e8786ea0d9a331c7dd0645197e33186d70cbd39f606180b5040d34ae0d58e5692e7009c00c9122832f065c05045cf80ce018410885cf1c3d257e31491b6848f18a4155824692af255c77f81711d0d255e0ba816b1cf9251e372872492633cfc384490d89e6162c78848f38dfa46ea453c6eb0e551dce232868e855b0ab417e45cf80ce084403080651bee018c6d784cd09a2030c05a85cf1ba6080c10383c91c5a06dc19482cb111a36f40c181811af2364c03a80f70fad173e033821100c215040318daf099e173c72184511c6644646c9814111aa230433a84211199173e33385cf00ce084403085411a56018c6d78d29099e13244c0894711a61c242c5814103be07a443a8d9311e624c43ee851f06ea13bc486882706460a6c39283db1c2113be04f849c84231334268844f08962604384887510e621f441b8fa910ae08444ab85710a26142c2e986bd09de13b44af87730282234a3b9c8a700ca018c03080591b6a36942dd898720621cac0d682cb0ee5236684b84428423236422784cf128e112c266821111a524a61e4820684230844031806112e636b2108c9810e1221f442b88750fba216c1088fff125125ce2108684842313cc2c588a700b2044c07b81410a42174c21087150cfa25cc31086190c6a084246cc44f099e112c06180b500c2389c8f38e3b2232366c2a0851b11a605048f2820707ba2362820c383208147ee1f98456a3f3030c0118166a3ef031406183c1076547d643a91f38fba0c726dcc235219123de8cf870891b31b9c39280c3016a0184011801907aa0dcc1ba80a102be2364477c8df1b0e35940b68d8491bf237c6b581711b71237e0ba816b1ad1236647b88d911be1c24210887511de216c8f8c2390d361882108c21107ee00fc00b8819088547be06180b5040e4752450c06100ea01ec4508d75091a38828f6c89d1fc547ae03380611c3e113c71351e980ce01846cd844f1b25479e033806300c236dc2278daea3cb019c0308ddb089e374a8f1c0611c394786033806123bf364c2258d90a3ab01848ea51dd889e394a8edc1190a251eb618487aca3b345fc18e48fd823223f28ead1d51b1a018c03091d7828236aa8eac0611b991ee63dc8258a3a7008c00c812aa3a3160439251cf818602d410383750405473603180611b6a37640a08d98a3970eec404889a9c2f09ac70b4f4d86ee3d328e4c7dd063d471e80f8854a38b031405a8302a387432445b50f191c643c28e0c5830e4946fe8a08ffea37b139c71151bb80ce01948dcc5fd0cc146de00c8025049146d606380b509cd0cfe390833ea3671a2c346865aa3630afc12651af821a040c0cf515581ae06d40b885471c6a455489751ad8b0606928d5c20d23530b3412b51a58092402a8d0c4c508911a5e3028696a24f0b7c893519b891a45361fd846ca25f03e40b88154a2071bec39e45598ab2059a842d04f04c106c60d890849f2f016c0dc877695c303840c180a0881313f420486e292fb02d405983fb00a600d24bcc58108ba04ca3c9c1b101f605ac0a087928f9f09f43e7896190021a924acd1770d49211621380510c611fd66bd870888ef1bb40ce84770d52311223bceb9033a0b8c2d887450dda1bbc35e86b912b2258488183a922d225f44bc86af019e11dc570858903ea14fc2fb8ce509ba3e5c6508cc5225e2e7a23bceb9033a0b8c376916912fa1bbc88183a912f21abc067896119ee25641bd85b10e8a1afc35e86b9029a0db43f987f50fee20e442287170aa211548cd853f19ca11dc8a68cc4a3371bb435e85850b0e) (q (ReplayFast.packedGroup 6 0x25bc39c87371c520d5c31e86df0cca259a6c2c96d00c238940318dab00ca37cc03383291b0a386a054c89d00c207344448e23089e004c0318dab01ee01946f980670152386c7208e250bc608444b68d859b3225bc39c87371c5218f44b386050cc9227603088891c460734251801300c636ac07b8dcd113a06ac06d85cf21b201840318dab035601946f9805900461ea484a81ef059605a40b58dbb1c35222603080631b5601946f981cd111238741f78d850f0a42446e681ab236a17242ef8e871c49361684880610026018c6d580f71b9a06ac09a4889818e02d4273888908de004c03087711aea00e40318dab01ee17c46e681ab21c22232444c0c7016a009c00c88888ee3031c05a87708927009c00c84931b0944660d5905f81ee04d2720c1b9026936f605a80270032028c21581691b7938fe06180b50032080410180a10bd63a5a719c2990111347e2c68d1e9bcb030c05a8e7d233a08026dec505023d173e2e485ce9b0b146c2154d798b021262694c5cf11d522063b280888f07030c011818b02bd0f2607b90d885fb00648cc42ad87a60bf20e6c06700c2004c06280b51a52387c1e48dd30f06073471f85e91102034c06c8d791c2246541e982ac910317a42e4806100ce018c6d781411a5222048ca41cd8b92018403380631b5e06ac07b8141026a42043d4878510a234a406180b50046036c0f7888102d205d40b58d791b7a05840e685430e4a178472084a50b411e0e030806700c636bc0098e1f0792374c0d580f7028204d484087a9236a38fc06d85cf03de05a40ba87831af1173e2e685ce8f07018403380631b5e06ac07b8141026a1e0c3aa8de51b0a38126f2c0db00c2019c0318daf035603dc0a0813521021ea40328df70186008c03c82c51fc6133471981ee9b0b02d400c80a10516019403380611bee36141508de51c2209ac15f80d905e522360ba888c9b0b02d400c82a501412236069808a8793019c03080631b5e03dc82f83c9236a38fa1e4ce7d00c2019c0318daf079238b40db80651bee0f6470882bf0652361406e91190fae223403a8dbd030635e288cc4cd12d1417e6c281fd06cd3616032806700c237dc0318daf018602d401191650402080c72083d9079217c47088e2d1c7e0374252888d1b09363e01380190b0a363a818c8b50ec5390e02091549103018403380631b5e06ac07b80651bee031406180591c8607bc3d49081110202a41928e2d07820eaa721c0c300ce018401181691c6705ac6c24d93803200940f68242824f1b742904013818e02d409384e7002536462a08d878b16347e2798520864f387c70e844b1c45004e19380131a3d35f603380611aef37446eb844b1ba5347e0338061114b22947198e3f08a2390a452c8a51c76112c72740138026164c031832722ae049c033903090ab112c6fd45179afa112c6bb41979c1e112c70a419180ea016415f80d511fe417a093c3270026019c03081971a3e049c28b8dd30322364a28bc1271a3e018428b8d910322374228bc06110aa17c46c3844d0a2e376a42ac44b024e347c03091570322375a3b6c075057e03543bc4197a2321724193801300ce01840d788551a4e363470f8e1d095e112c1f78e230bd23a1c3b68d75032e46523b6c76d018e02d40308059004601d4069803d0ef20b2c2718e1b08de022c0b4816d1b7742e46dd4e8780c2019c70f84af018e031440c88510886169431a863d0e4e1adc7144855864e004c03380611a3e049c42a8e331b263a1c28b8e42a32b17bc39241979c8a065a743c06100ce114471f85ef1d0e1c9242ac327024e21528c8c06700ca1bf43304127804600642f485850b12049c8ab517180c601846d690fb889636ca452c44f114921561938d1f21f61c942f7885522af01848f08d969a3f018401180190dce04ac68f50fba2ae01842268d911d0f3a1c87d5157a2ae1c8c3908019004a090c74b8366a2af3c4403088551b354466032806110aa362287dc023003204920c8c19122e1415614c808c8a2f164c341806700c61bf429e851723a540c62a085170a7a365637e868291130c1427043278032009c193903108561454009859300ce018c29e870106c50c9e011801920aa0c9a195c06300c206bc0dc8da0864f004c193832b21f611bc257806500c201646cb8d891b36121431d8d9511120fcc408882108b143ee195840d0cce114c40d887b0e1226026c1d1c507a70f6c1e9432b80260c9c257903121f6108419585c90a810cae030911908420cac0318d83037211bc06280c3016a01643ac80d701b603746b28d871b16124c2a085f307b20bf44a3837704011d663ac84d6a23301d403d8d65091a365287dc327089e01843428d9a8ebb1d74384489580ce018c36e86d70a790c9e44a8326a12317c48da503180c240c428f8d8ca06301848e98d8c9feb1b8436d853c9ca31c0c81f831e9c8b008c00c8377024938de109824c9b8345fc3104d9d858a42426ccc893219906460118019032204926c7c587085536160af8dbc9a630a647dd4439857e083414c8438832f02d400c819688733ec404684390ece42cc12b4d2180763ec24bfc26b236123fe0628061004a0a2c14488ff1ada0a346b84929a14a458247fc28f0532377a46cc02700321b9c372842e83cf15ac8ab4013802621540f348a3a3223ffa44ac51f23a5) (ReplayFast.packedGroup 6 0x16946e7872723ed04d600b8003039a004c09a82f10926031c05a80610baa1d342f0449391b2124c28d8725018e02d4030853f239e17862738dd68927009c00c842f11e6124a2eac5ef0be6375a249c06500c210e4249863b1bf642446e444938232254a21cc0611c9e42446ed42f1802e1034013801911aa175421784390e0e21ec40d82f12376124a178c8d5004e00642ea842f08721c1c43a87dd0dae0bc431645d5826a005c00980f700ce018c28a853f1192448c43a887d0fe2215c2ea85d70b2606e472085750ad214f43be87010df241ec45988d702aa21b445b4135802e10340098113028204d42e4854111aa448c43d881b0bc22434466867508a5178609a80130282448c43e885710f6206c46a8017081a23042b985d10b2622548c88493919e19bc22942f18456470a09ac013028223240d5840d01ee0734013801911aa14fc21788c3026a1e14428843905e21c1c25785a1015321d42b584ed015110e637486ed2376233a178c0130282235429f88c3004e00642178d8f002e10340e6806700ca1c1c43a887b10e620dc40d8fa905e2235c395869f0cbe233c31b845285e3019c03186f90b6246ec29e895109d6231c2b5850a830b1cac7d58706802f004c0138019002e05042e788c9060a004c00b81410b9e036c0d580f7030a108409a90810f5207bc0b490f0830b004c00b81410b9e232401380190a7e10ba020c20d12fd005e46c80130006044c0308041002e06148f28d6b0926360c2a08dcb01ba0bc448685e0886f46dc6e342f180c201946e482bf016a009c00c842d014a183c314828b1b8e00fc106826b047a1ec43d987b50faa0954178832522d5061646c80c3016a009c00c8203239e1d340c2842b0403146c392418591b23ef200bc041039a113c46c8003002601846c780170be6061421b8d7e830b23644af84a3018602d403280610e4a06c41ea82011bca0ddc0c28d6f1ae60d8447f8d6901ba0afc192889f226510de71f81fd1bc9005e0138019060a01846b5848d00ca37248f284c90d0a405c00b40418026073400180410a36236421c8437084222848e785e091431c943a685e18d0a479221bc439004e004c0e680030082146c01c88d901ee006421684370e4a17843a6c3dd1cf9178600c8027085a021446c806123ca18a46c18dc70572372c14c890b099e242221bc60f00ea23640328061239e37248f286290362371c6e5820d057e09ac14c823d0f621ed43a6843704ad10e600981cd000614fc02041b187a60d9a098c20d057e09ac82a84390ece04c4786404181ae00e404284c911b203dc032806100b2009c00c842b08de22842458541115625cc0d88dc91b8e01042f08d831bb2372c0dc826b0871010624581130bee16a48fc819b11c601020d8c46f018602d403085f30bc63ecc1ea820102d2061404583610ece0c9484081b1027206e46e148ab91b2009c00c842b0a8211bc06b8075089e128c06280c3016a01940308059004a47946ff85f30bc63ecc8ee83d5037208040b4837701160a243b188b51c1522860138019085613247f08540802f009c00c842b08de128c07b806100b237548f2807b07e625cc6e3803f041a005c4128458913b400c2eb48898ab6058242ac6d30d9e14f23bdc5e923291d3e03b807500f203140618061004600943a78d691ae20a241bb815e8e9f01dc03d80b500c200643c18f39091236fa39bc06500c221546fa4247818e031405a8edd09ce1a1418085e904231b9474b4191818e031405a80611a4a3b7427385e907a502a641b850a8083044c03088df033622aa001c06100c636ac02080610026044c00191d5039a478c22590911c45010602080610006004c693811323aa073406180b52122388c25180a923de08046c785f30bc638940dc819108de2284392816900ca01846f980c500b200940c983771aea0a2406b808b2062380a0c8c02700320c12054c02700320644123842b0a3602a20c8c3b700c2000c009811323aa349c8488e230422378c0e684a300ca37cc6c785e303fa389471f81b91aea055c706826b0321091e00180130226475406180b50406163c05442118006004c08991eb12e6084429f91ee842347ac31489730a36018469380a90032009474b824a815301940308003002637cc693811323aa018c8e780a90e49010603280610006004c6f98d270226475406180b500c600e4020803f1aea38746f1849322ce1c942f9820701530f441a88e1b06522472001c1cd0026018c0308019004a36ac07b88891c46112c25191eb1c3a08440dc87371c1a000c01c803f1aea091c6f14003922e11bc00180610026018c6d580f71112388c0e684a30896387410881b90e6e3834054877d0ef61d9444e91eb00ca37cc69380c5016a01644b389731bc608343a783f31c42122c24681571aea035c883808c92cf01840318dab01ee030c05a8505023e05a429f8202922f018400980631b5603dc4448e23039a128c2258e1d042206e439b8e0d01521df43bd889d23d6349c06180b5004e0064215842d0a0a146c31481571bc600fc89a811e800702a43be877b00c207344448e230896387400980631b5603dc03a8003114235d42378dbc8e6f01840318dab00ca37cc15f80dd23d9084644e8061039a2224711844f00ca37cc03380631c4a178c108896d1b0a245c1a8837b1b32))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec39f48a1914214426f4c30923e937962fe8dd98dfa1b8a6eac4b509cd37467ff831f06122ec25a5c67b0cde2d2a6e7c1e303ba285a6e5c9730e0d372681f87089b8f19d455148c391862a4a6e1c6f90dc536fe2c584231d111fe63f986eb0ff136f60f1837d11d524e600189389b770e1c4754db59e2218ca6d9c1c7076136c60a488789b5700c4010812a9b0b36143844da982260c7a6d3c119063d36963758da09b4743cc3834da1823241326cfc6cb0639364e37983870e59363e0898149034536162c7887510fa20dc42b8e469b071d1c39d4d7d8dfa19926bac11b1a9935ae817835c9ad31c3c8824d6787064334812835c9a9b3ffc81f90cc9a5b1bdc33247fd8dd61ff44b74d29838a041c0b04d278e0e22ae43a87dd106e22aa692d1f50e111f7e3ef91609a4721d438443f7904e1d5c43a901f07ee1c0a52ac11b0232267a4bfc13f0a7925ce331887492df13b4487491789da243c375891692db13fc37149699e3621d24b3c13b09fe04424afc5971b31257602a824892a73d641df4941877e436c381491d8042092248bd0270e05242e367872492130bec15c490789d21c2247fc879205e4322449c8930e0d23f61c18c4091e7353441e43f587ea3e92475cd7b1f49238e21288df848218c246eced11db21ca476a48d995ca046c67348d7a03e0c7a46ac4250939234e36b88b090e30e0c43848cf8e16209c466c875219923261688302918f21d438148c383be27aa45bc11b116d230600188dc916f144c8a08322916b078c0bc48b383c6320a458c5fd12a122ae28688a18d960c7a44fc70b112b1bac42e4891a1ae1c22447c5891a592236297905890ab1bcc7aa40198cd20062020c0d90081208e06e82f6873306dc1cc481d807641523dac58112811ece3738f0a8f63035c71a47a985aa42d23c7c5691d551e1606d88908f07036444745a78376169a2efc2210bbd091e2508246836307240d840fd81c603f23b8c039111913be2c784ee8ec3161c3b041cb8396449a3b6c38710d101b6074806c8bdf1d1c2f7432b83920caa3a7c2d91f391d3603b807910f11cde26382dd019d197e0fe895c8be3085c13045ef8742440a2f4c02f003a09222f0c6f91eed177e19c82648bb3085c13245d58dbe19822e7c5ff0c59156637083568a2f131c0e787390b8d14562dd8e2e895f1d1439f44398ad615e42bb8aaa87ab03a418143598e0214ec1ab432b821e1562021c0df00850bf627a8560825f072409742f18ade410a156c60900690a9e37590530e55091e1f8847108ad08f632391a0839b039c03841b1897e156c2e341978c16118c3474193832608c411a8a54832728c411c8a42826b1bf432d40fd8542013c05040c787de128c0348767212610ea012c6990c31006637685fb1e7e1c0a00bc6991f6d004e31e91a88007018c03080170006073400c8013004a348c6d090910e9a45c4100854080b3163c0d2402580c2005c0318019236a36cc2e789688027006400b81cd018e02d4009840d09ce45c2009c019239e018c0308017039a004c06380b51b4236b40128db309c21dc423784851ace36c401c84a907e6223401fc76310161162012c061002e018c0328da50006073400984a323ce173c06d895f1b4600fc10680591b520afc07e8d670f0600946cf837702d623aa07ec5cf002605d414c85d91a51016639187211b0501060ba8e32803304d42ef85f100c6018400b81cd0026348c6d08db506561dec00c874f0082359a00cc4af00c6018405a80190ee23ce43c18dad08de12246cf83ef1b6203e40b5854708ae208c0aa404180c6018400b81351a4607343bd85f10bbe36d419584af1b4217a42e480130186008c01c80d302ea01646db844d1b5a0104145837706b203f4471815f0ec614546cf878f214244bc2a38db08083018400b806300ca36940e6863b095e348c00180c5016a0bf46d18041055a36a202cc06100c601946d28059048e36a415f90f50eca38cc0448da305160bf20c8c7670f6608f2012c025016a018c030805900321e0c05280a11b3e12340c980f91b6236841f981a920ed0096062806300c2009403c80751b4e359c1538288826b005c03180611b66479c0e69171026a257c6d1413580c6005c0308003039a45c446c8d8f0026360c6d480651b4a09ac458853f11f904c62c58520815302a43844017802e004c07b8003039a044c03088d3028204c40cb84c90be217bc2ef85e91a4a37440c88895089a372c21c81350d0a364c318413580c217c46928134832f004c00b88d3028204c403380631afa178c42a8061039a005c00988d3028204c46be85e3032e38e42258e4c832f004c0e68003002e234c0a081311afa17ac2f980f7095e06e439b80610e4a06c41ea81971bca0afc28b836100ea035485841359ad642ec17841318226031c06180b50a8213cc290858d0b16080c2708d7c802f004c2068017026a199c0988141103a2352249c4eb0a1504c60018135002e073400984930262234a249c003026a257c8488667002e1034062806500c2114c6fd8de9103621ec7ea87091c2a09ac48344378ad613b4285413191b203dc08980c7016a019403080591b92375c3b882471ad6372c01c90bb05e21504270846f084204c421b42f180c201946e482bf00ea01642e4877b0bbe47340dc84af0eda1f5c42883250652) (ReplayFast.packedGroup 6 0x342c67c8c471a2e165c86486f124c907b669283071dc5030e11f86670dca0c6437186e904561d2c0f6858d01862fdc9338e4c81871c0c43a87dd219239345d78bad176e245c5d540238bfe1a542608083122208fc12091370046030c31583fb08da248437f86ad237649ba490c62b07f6130423692690b123b92061c5ff0d2a130448891370046090411f869f0cce498435b86471241018e03180c307620d42490c083124224e4497846b24dd24be49c86ff010649c42364921810649cc235926f000624ec497926b124149be2c4837703ea00d4937815b24eb024c0d052738dfe020c236802724e3101c2d9888f83ea033c049888ea4df162406781590b5e00d4936c5030ac116ce2d9813d0a7949ae1c183aea26f027c47a846505ae0c0c05b81fb111d24461bb82b70562024c89b402386ee17fc34a84c1010608fc12080230c560fec236926912211eb61be87aca4d3130404186d90a0600d406291bb0d6d244693586ad0dfa24427d7c26f1be524462c486e50dc646ec18c81f5235d008e26080830bfe49a423580230db2140c01a806500ce031400186b7127224ec4888921071a3eba011c46b0b12130404185ff0dca49ac35686450dc60c648d7802303e949ae2c484c11dcb020c35b80c5006a056c7725269898217fc372846d0062101c18c86e30c8a1a0a933c7db0fca3ea443f870317ee346c6c98c82a4cb1f6c3f28fa910fe1cac3818d1aa4c71d2c39252618d5a1a0a92fc5891d2d497616b873ca4b71bf432e4dc19b820c7292cc6eb0dde2fe28ccc2392331495e1b38350a4ab02e405b83b2a4a719d433b8b1ea4a31bac67d524f870e0eea926c6771631135e87184d6a49715ac5c84d9f8fca367a907d20f1109492626e84db019d46468c8861aa48f1bf437182ad8c0e0ab2922c41b0a41462602a9188a4831a6c92048938dd6224a921c5711665490611c87570c3f216480f8323063a044c364861f0a4148fe33b8b56a47b13f43038dd8a477438c26941358dbe04d291cc5c30e752bfe33b8afea46f19a433b8b44a28345042885235a38a033a919c417082a3222918cb290ada2cf2917c09b00b1369e1848da695e308d4578522d8292067a915c6bd10cd187e206861ea40f15c490352298ae215a46675227846a2bda912c415086d488e07381a4a44340dc40fcf59063d120e40f8482a10b0b84842521f8c560154121521d8e0e3eac396521b85ba178290cc6f70e79485e06584e4a42b13f46e14935800624d2909c4eb1bb1484627e86e2a41f20fc2a6520d908620e421b51f7a3ee482e02781a2a29304648a481e6913b133c44e5209881a10da903c56919a1481666d85771975480e2b98caca40304640f351ff861240b2317c5fd0c5d47f62a691f98b261cfa7aac1e9077d32a67aa8ca8a09710448258436a027404c38351f7833e068c07080a4999b007c019842a995332a42b98569194d32a6654856d19993a263728e88a3eb22e43f2831d0d8a1afc42e4fa38a1620f441d87e510fa3e8a5eec6ef0dda2f7246ac58f013623528f7cb470cf632628f6c3090dde0cba8f5c5710ad633ca8f4c2eb0775479e67984ed19b922f600188bca3cb15c428951e38ad2334a8f0c0ef208d36566ca86e2a3bb07040cf51d989e6370a8eac0b3017a081c0cc51d3840e06828e7c19f0346038410348b990fe22e2834c70910ee3494362875683df102c01a411f823e41a40f751cd8dd6465a8e5c4cf16f147160fc83e69b5313ac3658da8a387472c39651bd84620c728dbc113121936a66d48520a36b3fac12151b1829215428d4c2311c9946764138805077d459e8b3817e91af235c35c86c5232d466686691959f6e21d436491f2a3231afc8ec517192e61c228b5c1df02f1459e3cf87a3203e1c5c362831e916b15d445a51658ae615a46595157847208d45795155822a07743ef4cb7996e15b42b48cbc996f33cc2b98cb6a26b1bfc30486e295f308e411a8af8a26744cc679856f15a944ce2b48575159944be26785d0a24f32e42b68cec95e308e457851238ad228fa4a0c1e312814456029842ca20f044c8b048d790ba1d5c35f88d6a1e71c1c1158972a1e307a44ce50e184622d0a86cc3091a49435e86b8ab50ae62b5286bc57b0aea32f285dc3871f4a36ec43985cb1f5221a2850d0a10ae615d455750b58ae615d454550b18af62902850ccb90af62b3a65fd0a1197e15ec56b50a18ae615d455b50919a0a15cc66150778afe13d482cc05500a2148282ad0550ad215bc55d5055999a15d455c475b8eb61c0a829d013219941361c387ac9d0f0b94743491b8d36209a430c91b10c1400e2bc9002a08f163c82350438ad615dc6595031909e205a813c1190a193e863f28fa0a02f105428550038ad615c45634f9d80aa10ba7bbc4171e353d562b585770ae232c279cc1191a4d3c362bc8e469e1708c459b4ed9a292144a76ac57114d122760f4889c9d571b8c20684929d131c0488a4de984721e366f48fa4828f20f43c681469d0f074c1df4e038dda380a73ec2391c9b0c2418e4e478236349a71fce3f1c8e2aa42b98aba9c8f15d42bd8ca89c7f15dc2b88579155938e602680a29c6b315c2bd8a8c9c67078c7674e29870e3b3a712c2e50561349e4b28d268fbf0e1c3ef48cd9e362332710c11b12ca372a705c0430571380e33487029bff)) (q (ReplayFast.packedGroup 6 0x5c40b58e849cf739ec0ba8efc9d6f3adc735427f84fe1ada75fc0211fad3ad675a816d1d7d3ade760816d1d6d39e6741816b1cf14dbe0b88efa8cdb4db43368b54a6db4db45a6866916a54db633886771a2119b6689866d1a2d19e633c8d12832300ec14c819110390d161338263068a413a9b5c56d15954da649d8124a6cf1ab41438690a6cb0dd40d05363a1a20a229b0c1c7006d4d7e25f914c843f087c3248262a6bb4344806535b816e032c2715355803a4d529acc31106d94d5e0e4815ea05f40bc1b6505d858641744115355806210b2901c0330062480a9a9c0eb00e14d46023862b04910b6610f82d904c106fe8e781bf033d401e02290068257011409547a781ce081a00ac7a7087a003c00a824ca69f4d3c63d89f103be2a6a9a7d34f15ae077450f534f83d2078c4cf5031a0621a929a6c4b3094e1742199c05b00ba0cca9a5c46509214d262be85ad0ac14d1e1708266a68b408417851958afe14528c8d1950d7646428cad1950e054d0e25084d4a68315d414b507b897e11b2424c5a102aa41ec424533f8d3e0eba99ec39f07c14cee235855ea67315ec4675337a15a0db299ac05525393cf62448f3ca66718f431c8f8aa0471bcc8118868a66306f40af48f9810201f415988f8a65f020416c80cea65b12a41f9843aa65703e40d48154844f0a24113868e87a30f441e28724a65317fc3485315a62a201217ec57f05f947e68fc85d2a64f0e841b1532586f647e2991c5711a4d4c8618591cca63f40840bc531d86fa4c4298dc573104d4c6606e83bea62f115434753158fe24c42989c11b22c14c46185836ca61f0c44197530d829221b2985c58d2035433e8679044a61313ec2dd853ca60f15e428953058282376a981c7dd0e1e0c2c36688270ace36a2980c31106fa0cba88cc1270c61010601c804090470b0c411505582824462488c09f1221197e3a4865ea007400c82a481d81aa20728ebc57d23ad49b62c1926ca5ff1c2c61947ff80b61ffa3c4c05b0f11254e4a98ffea5fb0bec17c80cea5f715b43ab52e38e8a15f497152f983ba40aa97bc6f70d6a1cf297ac11b1ffd4bce029842aa5e303bc86152ef85e24bb68108ffe9af735ec38152eb86164ba608a9196a05715bc27681170a1a40ac17852e785ae4262972c3a50746033a971c5ad0bed207e40f9292a5c3078c2ba85d2a5bf165c43449098126242296ec6910e9e19928e9c07f00fa474a96dc07d0106126a96cc07f01061592056c433015a1252944c0c525114b5e3708f04a5ab180420f862aa59b160c96652d38dbe1b5c1aa52d18caa1b8a967c37503fa0a024ddc38313754b3637885650266072406752cb896a1382964c6ff0cc14b1e301823f0c594b160de8166a58706940d0810120714a5694a8c86a58307040cd52bf870e1d6a90bd2170b8d48463809210a41b48344b751d78b5238ba6c6cdcd23ae363295ec30b25594a461189290a5770a341dd4c338e1a1c3c61952b9883e13dc29052b7a54a2ea24b6c6fd12d94ad638e81a4a5670e0c8f451d3816602f48e9529d81064a72958c57116754abe1c3838316b14ab61c1836ca5572c242bb8b0aa55315c42eb52a786ce0d4a952c0c51dc549b60ad926c9dc713ec771515fa2be158a951c2d105ae1a42950c0b90511485e05b9216a50317fc3169281243f015431547b1807a1ec20e2c6df0436487a083c1c5020e04fa94fc1c702cd16e601785b8a53b0fec01a529b880e11b2011c5ff00454a6616f8262a52f1bcc77b529598960df45fd529387060ef2948d1e91eb24322947c1590ac144de37f80c50dc52f0689b8bc0974f0e0c5d3489d8ae62272939d2731bc54a361188272a51708c48644e1f889e387a944c70112d94a062ff869521ee18b2062c3152501018e03280c500c54a1e29985270dc54a1627d86f0a4e749cc706402380461a42941c4bb09c14a0618b8034a4ff0e1c1c68b06a4fb0b84131521d8dd648720c2c6eb030949ee2b99278924324848e74bc1980e0e345e05279899e175a93bc15b0ac949ce1358df2a4e3133c229526f8e0213fc18b86e2a4d7164c153526986163492933d0c91851499604f8918a4c30e0c1b5520586fa2782901c31907fd46ee029812a977b30041c68bbca26f0e1c1c18bb49f5f160c0ac85649dcb04f47844d6b8fd6226249dc103020a1b8a49cc0bb0196081a497cfaf1c1924860e1819e9223163c24d46f18b06157a0f6c4fd0815065686483831ad506361858309175d02d68b790cc804f094c80840238bfe009c316823f0c56015434a802306ee1b940f680b4818748142b89202816b0fec260808306ee11b48cd858f11ea0b5c18180b501da00d47a681010341009e4888667004617fc34a84c108aa1a7c1bb86e50456030c35686450c8e1d2c39285670b06163c23684070dc60c1c01385931a4a0c743ed9265107e33e435e854a804f1b941bb874b0e4a163c2ff86950b0611b4018823f080e1b8c18c802706923c22013c6e506ee1d2c392858f0bfe1a542c1846d006208fc20386e30632009c041858d0b061bc41bb82b5012606340ca80cf122f04f40e846f185560c0c05b80ed02ce40e40cd40c38bfe1a5426086b7004617fc34a84c10d3e0ddc37282d7018607b62c1926281870ddc15a88f50bfe1a5422a846d0062101c06185ff0cce1b9411581ed1a36) (q (ReplayFast.packedGroup 6 0xb5c0678303098e256a833c5a902cd1efe3df85ec80db131475f82d7280a006c0364819857e03640d5820d04ae419c2948e71094a3e5c71b940a8f7f150c2d044438c6a18ec3418e728027397c1068e6b00261efc8599067103212c4166863d00ba073472d93e9088639a40078049282639c49a98e6f1f9e4fe43bb5413839a396c0d7909501a23f5a861c2d72185504675f82bb05865014731540f84da09bc72e8fdb1cc55036165800c9f9f036c7e7540b80f6502c7304e138896384a75fcebf1ac9138e24284e2a8171a2c736540981b23f3e72d81cd1ac93afe05b80708f7309c48458e5c87e312841f88458836f4d4c73740119d7e3f3a006c1b700b60ca400590950fae42cc00882588017002c00687b8869b06ac0d68e57069a399a7e9c4a51fa5501e3268f6f0891501603080e9019d500e0b4815e9f730ffc7dc53fb81ba112c4168de29d6f095475b53f983564fe275bc0db00be128403d8ee91cc6087c75b9095035e06ac9fc8e70843f0aec15e82bf0586398472f821f1ce909562258223a34a39a209bc26b041a0afc251805f01ba02ec26384c11ce239b403d81371cb606bc84a9093265a112c9fd413780f6128c02f9403265a205c8499067212a09540dc81b5064a395c09b8e58844334d4111822116ed3f7e00e8fde89b3037426c5403889635943e28e68a80312c422047cf85921f3a9ffc33d1cc94ff61f893fb80e639a271bc0791c6d4fe62968e56a7ef09ac72e93efa16e35929f6d3ed10593fa606c81af049925867f48e6112c236727f4c4c3039e01847f480e71cb606ac9f753f5896212cc73593f38a5239c2126c63904de0afc126800d04ae25864b087be849b0afc02e824d1f76082c109828b201a39829f8ce570a7639c29f7c53b1cad40c61618637089e128c8188440a7db424c22053eb8a5a39c29f4c63d07de12c422153a39dbe4c42320c6450c814abe1bb80930349481634d869917093ace27993a29cf339e475948fd91fa31fa634cc690706308a5bbc52f0a4a1b8a5b4d20516b62da41c68b76a40b4abc5b3837d16e1273e4d4920513e126a64d489cea52b2f0494a53e79f4a2fca9f2c48b07a54f8e636811b1531295652a8a0e9e0b0314782528f8b064a3a9a1ce791d79438e0108448886301542184e17809604b26f8c0530259378e23893429b1708d44c44d7fa1c613526b9c3671e0935be7138df304da378a4dec99902322afa4ddcd7f1ae609bc6b7492f925e389a4d4c9bb137907160e28244934b26a44d24b1787060e1c5d749a9935207a40ef8a3693532c5c0ee8a40934b26a44d281e3131136266c58d891b353786086815e9b1309bc6c44ddd9c2e37c46ee8df11bc14f86075877e974f0e1c5d353df97c230a41be8c6e9be3385c138826d1be137761378ddca7bb078c1784dd989e6376208bc4ed022e1432812cfa5204a3e7a9edc07d00fe16349b253d9822a235a96dc58b08424b6a9ebc58901613eb63758faca2930c2c8a4515f818202f4041807f22bd4f5603e80810e3a0ada9e9c3a11d711a5e04180810d2d38ce2ba8e32903f0c2c40f4eb7a1264cb26b8c3770331255e4ab8eb69adb35c49e98d6d051a35ca9e9c28f052637829e8c0bf017a00141d545d58db6175230ace5d0c2a39a2700d0930879377e85693109ae335c46ef82991c014e3637b860527194f3e019803106314e562fe9394824f162c21081271ddd4f369e68a7d0ae229e29e6c5750af230829e5c0310a0212449ab855ea793319c2ba8a8ca78f1c549c3c677270d48d61bb9234a78b4f142b7856b14f14f1653d8579183d30ae9e28c2b0aea29ea9e2c56f0ad229f29e1c2f925fa492422e8fe0a78315cc2bd8a7c91bf109c46f53bf856e4ef607180a2a30316ec8c053bb87064c5494953b988be1a3a19fc02b0102006c03e833f000947ce42d91f30d9218728abc6992321085610682150639291e56f8235148d43868ab90e117254ede364831ca76b1b9434253b38dca011c1248219048a1c848a38fdb056948d697e92348913122407284b509c54e3e34d938ea7630afc12b480da0f220329d7c48f072d4eae07682b8805b00b49d553ad8dde35ea9d5c71f0dca1b9c00d8083093210c29d4c11914594e9e372866ca0bb037482e53a58dfe0d6a9d1d1a10a794e86342925aa73f1814348539d846a02d29cdc95b25ce17ba9ccc605272f1aa43484e2586fa3e7c1dd82791c4937e637383771bf14e5616c8664a72712449c8c12f0abd4e3e11c91909e373c6c463538b8dc61994827938aa71b1aa432d517d803e45f29c5c2df068e09829c4c03304c14e1e11a9190a70b1aa42f75289a51200d2973c4c725cd4e0e37c85c50e7d1d7e1c686ef0ce24c3c3af90cc919b10442bb86990cea23329c0c4c7097e0bba32ec6f70d5219729bfc4fb25354c3e129930e9c2f385c6f6430d861a0c7a9bec5cd03e10e5610b8394a3331bac34d9198a6f713d49a553798dce15fc39253758b2e229a08fc0f70356047a9b7c38d06220daa73cd37526de39e2800c29901aa4002082c101020a15829bbc58d0a414bc604082dd25e14dd60ba8e78a6e706b406d8778a0773e7c1be903aa45748ac7a58f7904d63d9a915d22b04e209b47ab522b9e8609bc79d472b8b2e3ea441f922b0e554dc63a392e50e7d3bf620980249d0b15e44134e7b9cf6) (ReplayFast.packedGroup 6 0x34ac00a406d802239ac0058e730026397c31d807b1cea239c0e68e5b00c23afc09b806d1cc504de72f801100f639d40058e7311ce018475f826f036e033c25d81371cdd06de0058e7304de0044735863b00f639d40e68e5b05ba0b8c7308e67036e36720f8c0111cd601ec73a800b1ce6239c0e68e5b00c23afc036d0c305ae088c73780cf1cda3f3c251844f098e0fcc738843d0b9a424c416821f09a5004e03d8e75039a396c170934721ca49f4865834d1cc2007c72e8fd700f20044735805f001639cc06880e901d6398c73782bd051a09c42518fba802301ec73a80130022397c110927c8023002c739807b1cea01b47318011216e397413881cd1cb607c441887550f06399c41690b30172502475f82bf041a42ba0f8c013001639cc03d8e7500da398c00880eb1cde502426281f10891004e0058e7300f639d40368e63002203ac737940911ce01843c086350cae397c15f826f00261f543ec90b31066095c105820d1cba011c01a81f187f210047348e6d08a2378a009c1f11cc201ec73a806d1cc6002c73986571cbe09bc15f8635002203ac7379409039a396c00982f31cae0a2c12688191cb9093602390f683e301ec73a806d1cc6002c73986571cbe09bc15f8635002250240e68e5b1b3a42cc3ea80131cae06aca0b8e36802301ec73a806d1cc613140058e7311ce073472d80611d7e033c15d82e105ba0b8c72f8e611cce09bc10980110c6a095c0dbd0b30faa1e0a008c1cd1cb601ec73a82e31cce06b416e8e6100f201b4731800b1ce60b8472f826f00ba0aeca0480111cde1e0c3ea87d121661dbc85f84a506524fc203dc00b1ce601ec31b8e6b0c72397c31a81b70172506a0dbc00b1ce601ec31a86371cd618e472f8fd71ede438a008c0eb002101ee03d81b6815f0b0c84a407b80f639ac005903080f7002c73980af017612dc25e8e6f1cda01ec73181f11fb601cc734849720e218bc30a8451191507c6057800b1ce601ec73181f1281e3dbc72f41f196a612f473684b71cde02ec0058e731fb601cc30a849720e218bc595407b815e12f4736807b039a396c2618e71035e12dc73785cd1f9e127c05d82c303e224043ac821f80e641c20f8c0bb00161ee473940af801639cc47380610f0202bc0f88e6304de09c472f8e5d008e085c01a83f9080a4d420f8c0af001639cc4738ebf01d24494a078e5e815f002c73988e71d7e02bc72f81f11cc603a489241f1815e397c11081cd1cb64ffc73381ad07724d4c73784a71cde240c480905c815f002c73988e72822073472d80af1ce206bc0f88e67049a398ca04821f0f0509360578e7103e2399c39481cd1cb606bc259800b1ce6239ca0880611d7e03a48968e611b3a38dc3dd8fcf109a39bc88f84e683e312cc0058e7311ce073472d8ebf1fd2398c16a9404815f002c73988e72822073472d81f1015e06b44b08e6683e3002c73988e72822073472d81f11cc6502410f87831cce4fd4126421f80ba002c73988e700c21e043ea87d121661e5c12b91ab1cda082c72e8401008e00d20f8c00b1ce6239ca0880611d7e03a489694051cc20b546ce8e670f7621340f883292832395a0f8cd9d0f6e208407487811d7e087c13287fb03e109961db8d9d0f6e427c109838304f60a2c17f421f8f023afc8ac81f19cb2059c2a1855b1cda12b49fe845a8027073472d87810f06399c8318e64801b0afc251844f0c76136441690932166379a005c00b1cea0034735823d0042402a006c00b1cea3ba4731821f26a639bc7e781cd1cb607c472b81ab00b6128c8d290b71cd23974225800d212a424c41188170886397a006c07911f639841358e5f0c924392005cee91cc6002c73593531cde0cf472f93f70025002e9a98e6f094e1a7c7748e63043e3f3c0e68e5b03e2395c0d58e6504ca397c21d807900f601dc7308e6d1cb210cc31a800b001a399c29483251ed510ee9f993531cde3f3c25381f11cae016c7748e63043e073472d81ab0ef221442e6875908de10ec3df8e6c88774d4c73791a520e1099669a864d280e177c1108405242209920f8c1b7039a396c3c08ebf03e206bc0d48e711cb214ec7358eb71dfe39b20f8d3eb0a6212940f88e63015639a440a8fcf1cd6112c1f7880f0875088e26082d7280907c63c08ebf1a6a07c47358e6500e204fc80580bb0a720cec010864a83e307c41114815839a396c2e693ea83e3128c10f81cd1cb63f3c22583ef0a5a39c42e68e6500be073472d87811d7e418c733843b0772205484987ab212a07c403b9402902f128c2259182867b128c77480712016208c73180b9003e205c1618263109e5052009ce6b067a4fbc0098e5c867b0cf43ea90931047128c03891a5201602e4734801f08960fbc131863508790cf60e68e5b10461e0c1db8e671cca0cf41b04255839a396c25184c71ce209542e684d8826f39ac72f93ef1cba04dc73a80131ac904de09b8d64a807500c72c541d87f208f2a0cc7811d7e04fc29d83251ce21ca42d387fb0a865062a0dc22104c550660b38e58a18703c486150319ce63ba48188e629ed73dac3e587471e494ffe16f93ff04c11e063c08d64a82f03ac2948e6f094a39c2a0ac6350d49504e75f826f1cc650146b246598e661b8a329c6530cb21b8a968c65125a1502e39a86890dc54fe639d86d70d1d3f4e0d78fd2a7d3)))) (q (q (ReplayFast.packedGroup 6 0xb7c133494f8ae6105c78d4907920e412242cc7570e0a216435d894e9ccb4a4c86d8e9492d325a4384418b831635e23f5c7eb065d20563a388148deb1bd49874e638e0a1c0c3608f3e8163161c0584e61822648b272fc5fd1ddd39762bb8f769cb7071c0b1466b8cd617ec34c8fef1df9396608d93069caf046c2bc81789c6f38dc00c45098a12006271bc40d1c0621d498188729c0333ec0a68ae69bcf12ec2734de3821a4cc26e0c26b200116fe2df80cf0b824dc22dfc5bf0d5e360a6d5d2cd08d2033c6cec5bd251d359635482ee9a6b1a543478d2b85ba1ada3fdc51f0ff5337603c90bc9917014c787420781da081a62ad3cf1d950d561858320801b0d541ab82df00190ece0e383b29697165c8244815902a1cfa55cd035065d2826827927c93af1bbc38249a9846a217a4c3c5e10d22177e1bd85de90df16ec18dc4fb1d590a3e18d92ad01f20a3a2e5cd990b961fd2147c35d255a0a3c7b944d58946135242fc86f0e2e217c3f288fa92d7275c9bd89d292c31a6c11c885b0fba23ee9db861a913717e435d8e8d0d211fa613d86dd2695051602d814486b30e0c44f8e95112621fc2e583588bab0e0c195889286b3202494941efa046225c44d87dd0fe220240f78ffe8657164c2e58e2f02924eea13fc6f3070e0c2438588270e2e1cbc81687e9100a1fdc2cb8ef703df4a4c3c992ac839f45bc74a40ff8ae2217207ac0ff0dce09fc17181cf0e7225844b589a906ea0694080807f01ea07bc0d891bb093507be37286e724921fec24e40f581ea03fc37286d10daa1b9c13f88fb12c226a41ba81a505c6073c39c896b00fe131c21481ef0362137c76687cb06564194079432b839e0f1c97e908d1e221d3c1ac92c883df04040e7906681ff0b8c0e78739076a0b8c0e7873912c225ac4d48375034a040494f827f11f607bc07a80ff1dc60d1c29485d483df0b8c0e7873912c225ac4d48375034a040494f85a90ab60cac13f88fb00fe03d407f86470c820c540f78986937b3ac49884987825646ec3da84df01e60f3e1e78724930315cc89741ef8246147c0f7427f8e72164c13f86670d3e2604153898684ff03d439c82e3098e019c03286fd04fd26a617181cf231d25ae9b283b092c3160c2c4851691f71ce40e782e30f9a01fc1d8936522ba160c86048b7822a0464546484da1920c8c08a811914f120c61858dc0814317fc13d8db50f6a013415280a0904719249a348198dee16d4359873a902f19a437690a6902b1d1c1f283e325ce1cf2407c15f02ca07242af47fb80a636ac21747d9937a1f5608d811514111f462bc88b68f7f41bc39f47bb86fa0e3462a47b9896a11b23dbc1a10096067a3ccc051009a068a3cbc7570d8218623cac1df24f11e269c890e682c304040b0478381c2012c05147818cca198434f8667054d1da634a82b70982466a32dc6751695120e2b984cf090649e22d7c5af251d19563678e968ca300cc14482dd032d14ee11a853b064518ee306827a8c731c3c42e463790b61f744b5861a8c2b105c0124607884604c22f8c6c11f6d177e13c836a8b4b0ddc0cf453ba2fe1872271c607088e196a226c44d24a10ace15982b90e461a2c24c44b7822a40b222bc6b91121113623b8cf0888700c401081248883046408a8ac0887f046408a8ab8851b1934219420b84163a7c748828d1d3510f608a8ae4887732d434c8cf4880f07240b34405a4fa1a421f6c6050bfe19f21a6c0f11fb90cf618492e8865315e408d91bf0a250bde34f932885e703647dd428f8f2a055213dc4650d29028605080e52029099601a84f908364dda12bd1eb23c6337212ac58d0136108c24d41bb894a06ec3b7424d85c642aa111c1291b1902be06c80ae844326a44e78387071a274210fc37507cd001e25280d708ea151c0aa879920fe20943b48457000e022a105c20b1ee20a4c7a3420b85320a3c7a041f18e364ad20dbc1c7258106ae06d8eda826f013c94e407b8d6e130434a406d81c60a84847406188be0bba00ac48d21bd004e85c900d02ce160c95740118b9a1692007c4b509c5002e0058d64801b413c131400b802618d4006800b03e2398a005c00d002618d40088e6b00f639d40058e7311ce018475f800f1cde12ec7e680cf1cd20b8416e844d07de397c730826f087e3672007c00d002618d40088e6b00f639d40058e7311ce018475f84a3089e04dc17080cf09820954736882d07e63802006c0130c6a0044735807b1cea002c73988e700c21e0469a80b901d203ac7318e6f0946113c0068e5f0caa003c1388e5d1cca011c2f88217067200d49688fb907da101c734843d1cda424c9fd400f8026002c73980e91cc603ac73780111cd6113c2518635001e395c40a8014801f002c73980e91cc603ac73780111cd6113c25180130c6a003c00ad3ed09b1003e009807b1cea003472f865101d639bc0748e6301a218d40088e6b001639cc0e68e5b1a6a17242e68e71001e0af41608e611cce0b6428b83471dc5003e0d5844f0946017c00a90790ede003c21e40158356113c25187d105ee07a43c48440801b0044735800b1ce603ac737844f094603a473180d1017602e4009863511ce073472d9413057e00540064013802239ac0058e7311ce073472d80131cbe18ec03680b90176034407480eb2826398c737800d057e128c2278015902a) (q (ReplayFast.packedGroup 6 0x1bcc1c6872311261c1c2c988751c5e1fc4986488da5da395a3c4d0290fc511860f481dd14f90aa66938229984a07be08d8a8282630df418881ef0ed9044676f886c80c708a44bc83770e4613ec390871d0262018c2dd91951e1e042c4468f0880c70dcc09885d900c61c84391837704521184154870109f64b6446987890c0e303401a80c51e0a0d5c088825f1b651e26391837709f6248c3c4492f8ca60d5a491c4650451234e09885d90e421c8c1bb82290e0213ec6068951001a16f46f0934a8bb30dcc1b3413186e60d7c1b9871d0bb208a41bb872308ca0eb427d93930aca01ac098810b040a313c8a38fcd1af117662dd91950df21cfc0e387be858f3b4479381411de90aa638084fb062a413c606835684531c741638229051e13ec1bb83730e4623f429f82050bb2148408982a911a6248c9a78c8f0cea3cdc30b91709247081474a88750fba3ffc53b8c0b17fe305c19181e30cea185c79b48d393f6317460c8cc31d7e32e22ecc37304521c8c1bb85d90a7e0814147871d181a23f428f83fb085a01241b387959b1a27ec50089ff13a63a7c4d345d989f61e24407847da6aa1482163c2290d090aa655a8c1d18c232f46208cca84d30b2c1638f5284530dcc147847d08421c74391837711fa107c21384fb25b2150c390853f0a3e081411485930b7a14ac2ff86e3060e378413482a912964d3c55b92a5022a0d8475e42a98552252455a8c61254a45545ea42a98dd6224c15492e915150aa61c1838712464ada134c9e3140225ac78889fe84531c8c1bb8c0d11a61c8c7178e3d06ee303423e8421083e109c27d8721045214f4371810d1ded08a639183770a7e11f428f8c0d051e13ec96c86db0dfa1c0449a8229005e0dcc1b08377040a108413486830c5a0aa48d28d8d125e269a114c41f084e00d411492c688fb13ec1bb87230a4211f436b852b128511f6391837709f6148429f8c0d08fa17641bb872111be4da22ecc5fd0d0511f61bb8373040a13ec39086330c560aa480486d70bfa0d9c832800d0bb224bc4d28dcc851f1e5423e8d2f0f2a0a3c213847d25aa1c74391837711fa0dcc3908ea10a3e14fc60682051e7a2a22750c51f084e4b5438e872306ee23f41b98721181a3a8479ec3670e0213ec96c8063254a03142fe800c9d43074c1b983ad06c2402c627cd8d0442386a23ec71d0e460ddc3ca828f08de23f427d92d906e61c84333847d0a7e148495c8c0d081a109c3118205189e0eb41b08a89269e22cc92c870310f6206c7228d8d00863a846288aa322aa2f1a750c4530902133c7508e47962e31da722ca1b13da078c4cd4c4fa54a0d9c0314a8988de0eb41b08f27044236340218fcd1d061204797447d8e3a1c8c1bb8795051e11bc47e84fb25b20dcc390853f0a3e39142218205189e391c1b08a8909be11f2723c5ff11be4a92544c6671511313e85b8db488fb3ca423e8f2e95130dcc1b0811306ee4d3c45992590e0621d43ee8c4f1512353461c4a8986e6078c5448c509167342c4598ae4989f0dcc1bb8205022637343a88a89031a0c7a544c71506ee1c8c26790530bfe164c4a1c8df020a04923a8c991151207a455042698ea209a417093288453188c314828504524d1c9944871845621c2147c79508de150c1bb83730e461c8438e8c4f19ce31ac61285ff12860c2c78786670e1233a4692887510e621fc6a687f11f5220241474c4f8e2a0ddc6278c471c8e2a0a627c3771e7a328c6278ae49e7b1e54237837706e60a2c18587230e421c7478685ff1286291454b8f0f0cce1a0c5738d250c6a0e0c6b3822d11260ebc25987ce8d0f1a1c2af428f86164ab41478f1b82d64a4a147c30b07064ab48769041036a0a3a788c38311253c3e27d85bb0a2a1be439f8dc31dff071c6f04ed3981a2542681d35b02bd327e8eb85a9266217da4a1c5ff0c5a24fc4a14c7f95b633847238d128f2b1a643ca837715b630fc6708c9d189f10441944c4183c6207a606c52d021638ba56ecce31e1a2b7a3cac37706e61c8c38e86990a7e1e5447e8adf193e4d3c513811518863ffc68291c724f523f62dd9181232a1be40858ed28f2b14fc34c88fd0dd62b7462085931c5e052434c87151d2a21d443e87f110ae313c95e8c0d14fe1e544ed4c4f8d321c546278a930f2a27aa56ecc35159e4bac50b48fd95ba289408a88fc98831a6438a88931d2a21f442b8c41225e0e0c6274c418d321c54606912f186923f66208c7f1a06289447e830b24413bde36f8067085a4a7410d82250c5a08f43484dc79b8e2b6a19ac5c306690d1e1a3873c901f203c2b24edb821a0592766c38d10d1397634c8e5c822f15ac08b4ebf83d2399275bc571202d37663738dd888c311849e54eb186ea471274fc677273924261ba8908934715e44d14e9b895247ea1f8c47107e1379e0788de68cab161c32a4e138946384a748c5c90899138e37e84e29d1b162c922465d8c0a1972304c60926cd39d625a8f3c9ce705ac995406580ca4cba734c5871cd120663a288189c7b15fc71e4783831e1e0a016c07d005939c607293ae9c531c2c71440c78896031a737c4fb259938862bc8e209cdb0e8c90d45b38e0216ca735c315226939a63a4910888070fe420185209ccf03841cb4d3180a240f22acc04f07f6123421643cf81aa34c21e1c3c3079d0b7e36c855884cf) (ReplayFast.packedGroup 6 0x4c6098815d0af227946008c6d022a4c820aec70b0eae407c44f828c826331bc0ae89f10af24f62085c0670a7e475c0a4837711a604c4085816f022a29543fc822882df05cc11481190ff22b12085c37711a6019c8eb81490262018c08587230a7e05bc2d4872111ae063456285771dd62ada0c6ce95239a1fe443a86cb060e0c2453c8a75106e143c52e84150e023b8c4588a7e82e7267c3fc898c82df14fc8eb814902de235c2bc8a0f0ff227520b7c1dd0e4614fc2d484fb11ae15e46748e951cca1f7c8e6887f17560c1c40487011e120ef44a8837b129104c61bb872300ce14fc8eb810b0b520dcc469806309f6057409887011e1225441b3812902160cac6f08de3016e071c1a8865711ba01c46c6816e826304a41d6836117823b44098816f941a046c4ce413182160b1c9988fdf1c35019e1b9837700c6019c37486fd0e0204c413f870b02de05cc46d835914ba2a041c3906b0b9619bc53a417382de09fc1b9837700c6019c38081310dd21c2c0b98ba514e615d483541739126297c2ba863882df09fc1b9837700c6019c38081310dfa1ba463b816f052e29f20b7c18d162e05bc5d7915513b105be31c81731ffe207c3ed816f266d05ce0bb8173277509fe1b9837700c6019c38081310dfa1ba4469827f15ae30f463d8d0917da063431c837d193619bc7288177275909fe1b9837711a609fc25b8a9a84ff0dcc1bb854300c6234c03386e90e0204c413f84b7183a2a1a25bc0670e020dcc1bb88d30a86018c374813104fe15d431c8bb706124ba44e7427f84fe2a6c6048bc30aea1c3c835427f875a09fc5438a710e1e0c2c83588a318ba23ac3c9910c84ff38cc1b08d4e8263234c0988ae91a1e321c6258bfb0aea078c2ea413182622b5463c8beb22aa2872098cbc10e161c8c0988a99180e15d4185902d022a27ba098c70b0a8638cc0988a8504fe29ba14bcad114d21d7c520412f822a2952033c12f0e4613ec03385610b26439c1b9837711a6018c25b85d9269e0a5c50f93d908ca32fa14bc575052e4f6438789e08bb32b5c5438a9b133e2a9c387889d08ca2ada2eac70f06fa3b3a25bc59311a624ba097c72309f6019c2b0837306ee018c09784b70ba904c6542813114dd12de385872309f615842c9837306ee018c2ec84fb0ac2164c1c190e7096e119486b44b78e161cbc35f87f315aa12dc50e47f3904e214c14b92e121e11756385859318f22a642ba882710a641244f7428d851a301a097c5d5025e019c1b9837700c61fca46dc70b11b51fce39190e7113e119485a45d586e631dc097c72300ce439c1bb812f0fe615d42b985d508ca29da44ac3671df51fce39184fb00ce15842c98f11187104be031889e80cf24c43f980670b26018c1bb870b029204bc2ad88950dd60dcc1bb88d300c61c8c4b585750af62a44601830b25d227a2548c4fb152a4f3460b8521121a1034630818500321a7c1778c3692d725ac53e8a91152b410487592bc92d713ec2b98bd5151625ac290890d081a2a4c0c280190d3e0bbc54a4bd58ae613ec2ea93cd14ee1484486840d14fe061400c869f05de2a02498c7f30e4213ec1bb80670b7a378437185f90ab604bc1b988d300c61c8c5ea8cbf18822b5c2b88ac50a422434553840d15be19d44984c41997e13ec2a185750af2337c290890d0a5208149a78a1f081a341408a80191d82431c7614bd58fe60ddc469806317aa31045434bd58e1e1fcc1bb80670b260dcc4698063269e0a5c50f93d915ad1fce1bb80670b260dcc46980630fe624be5748d0f190e312c0f185750e1e0a5a3f9c37700ce164c0a4837300c61c2c2ec87f318f22a642ba830b125d1fce1c1870b26224eec3f987f7203e1c5c7ff817721e22b522eccc3b180e2f54542428da7c63ffa0aecae9189633ac3878a8880cf057427d87230abe0ddc085853d0e42019c2ec828c98d3305c2ba8a7698834f644f0492f8e162214856892f15324af4542492f8e162214856902d022a27bc95e89de91731c3c448443d887a28b23cac5730af62b4a033c15d06ee1c8427d810b0a7a1c8c4a8860516ee37840e380671d5a02dc6f1830702920dcc469806324ae0ce432b939f04f21e5465f8d1b11721fdc1b88c43270e2c523cac10b029201c449781130f2a36345168e95113e21d49e087f106e124be38591cd21ae40b2195c721125d0a3620084bd02160a343258eff06a1057627d872306ee042c29e83730e42310406480b702ba0c6c4a8860516ee0c6400f90d11fd6028c894427f865609fa630cc3518ea1fe46824c5d8aea3174377870710ea1fc46308a87263a2a6a630c57510da42ec5394c5d94ba29c43fc8a5e989f15d44484c4189f61c8c2af8377021614f43908de10dc618142194c1d87060df45384abb90da05ac93d4a05940a2b145468abb13260e0c81b4a05822a29544f28a051817078c9494bd583c64d02544c579023644124b5d3c90af215c4548494b99d215c4686492383ba207a147d147234a4d4c24e4063851e16a4031854080cf13ec391855f06ee38bc0858f090802019c96c89231d12425c12080c4924713ec391855f06ee38bc08584331e111fe63fc92bc851f0ddc3918063051e248a4a4c7210ca60d6a4a1cc6919c5248e27d855f08ca1c544fe8441195a349c66348d389f61c8c390871d0b7646043438f0e9127))) (q (ReplayFast.packedGroup 6 0x19c38e856f04f2326c37c873f0b26153c0b7c4550f7903560338c9700ce0dcc63b800906160884033806306ee3ffc3f087db0fc61f943e090ad0f4221fc70180d515a233bc178814d246e2d141b68235077209da06ac22100123ffc3ed90ad00ce018c1bb8ad301aa053467840d586164c7495e8be906b23432004c06718720dcc602806306ee019c110871d001229ec61580d508c2263206ac16f06f603548cb831f0dd21bac3f1832b150d035635f83090e0e297443e870110ae174c78f85930e7e2a1a004c06306ee019c615822103c600241df8da3100a1afc8e4400983c605bc1bd871d01aa00246e583230dd21bac3f1885725c2164c39f8c488013235c0f1816f0582184c138830d0e0e1afc18f87e30f42215c0bc817f02f64b842eb81b3094a12041e7800903210c3643a887d0f3a1f7442b817f061a175c240819081ab078c0b782c111ae0a2c384917110ea21f43ce885702f205fc97085d7036600ec06a84a50902249c7d8443f974e3042207c69918350e3e0e0938287171b2431f4389818a00d430687b2852f19d434c885884430dcc1bb8221052d0e0637686710e0507561c181d486ab214c40281e906aa40da1bfc6750eba3ada1acc71d0d52440c2ef939e86ab4c942e9432b90ae47e2154c67b1481042e06b810a851b4c541de422184420aa40f4811300ce150439184f30a420ddc1b98067040a0d9c8d28dcc84430ddc19588c1051a0c2c110811300c61c8c3908995131626441ac899706aa264c1bf87d90bfa26247d3867b10ea349441b822b086e1034318437f8cde41146928875045620dc9048db486ab1c0445784f30a424ae41aa435986ee264433a8d8b1a490cae154828d00c60a2c08a832b1446044c110828d055215d408d81150516018c195837f117a078c1b9806706ee081439187210e3a0e041ac85fd06ce150427992b91bb2237c76d8efb2686053403e913713890d6608988d10faa0d644e443819cca044c3379045219e1fd443e887f0b260dec42b880924f60e0448689c31bfe28121c0c9c11bfe28021bfc8bd0e461c8445f89f513e626fc1acd2b909e614843808355884e03142ff86e2865727dc2ba81e3061619d43848d250fea21d443e887f045e08d41bf83810f3a1fc442b880902f6175c1df84cd09a2454c7dd8879029a2312154c0671436019c1bb811515a50a361bb89dd022a2a0a110c37306ee0a34154806300ce30ac192871d044229f44c68fa503d221f44758dbb10ae0dec54385d30df24e0c195422186e60ddc14682a9064a019c38e811513b2078c7d288eb10fa0dec110885727061be4970832b8b261efa154ca73022a2742146c37306ee0a3414bca97022a27b2146c3110dde0a2c1be8fa511d6443443a887320aa1fc43f3877d1f3e0cbc84f827f858a084c13e41db898211b20eac3bd21b6433208bc14d022d04b601880210259063660d8699187d05ce0a6811b1119054635682ee829f297408d8baa828f047489d41439f02463208ecc1d023a2a6a097d00f1be104761c68a5e822f10fc08d8a02821711d42508fb080cf17240318377051614fc03381170e4e04bc0a386eb0e0e050c43a887f132a264c4c688ad115226440b987f1106e20240988437023a0c2c1c181cf1cca43b40a8840f01b2042a0a3cacd11b22b0c0988a8482871bac38388750fba21340a193c5055229e20a1c6eb0e0e21fc40488750fe21f7418583831ffe1fe47328f1121da0dac90e8119087e053c0f2859d0586083c4708cdc825f045c033853f00c60ddc09781dd022a207c0c69155278a0e241c58147184e249460f86eb0e0e47346d1887510e621f4365830f0f3a21047d4878b02fe050c06a87ff0fae229c256854a828f04540ee881f1a4e30c40a381e6831b04540ee818d02de0ef46188805106e079a097c12f11b2046c11487f9029a280a097c12f141a4c844ea412f8af2349c50a89df03ce0c2c0a68835215a4ab208bc0670a7e018c1bb871d022e04bc2bc811b1a4e075437c85b10e7e0dec0ed8a1513be079c0a689bc83b7046c2bc8d2700c607740ed8c310f123ffa0edc1dd023623cc0f341d5945e312c97c8cfc825f07541bd8eb9025e283c6148cd51ffe07749a241d5941606360ee811502de309c9778cd282df0ef440288070fba21dc73b411786ee14fc0318117158a29e4561816f0882264a0b7c4771145045e2e48117159a265453d844d02bb046445141178ad6045c1548a84822f04c408b88d8826346fc0f341178ad6349c08c899a82170db41b5814f041e1d4a033c53f00c60ddc1b9806702162a3c5468a99131e15ac79c410b8a7e1c740858f0d18ca27946378c01022a1be42d8873f061605347ff837b205d042e29f871d18e631b446c8c87180e079c37c85b10e7e053441a837b1bbd019e1b983770516019c385810b18e631b446c8c07126627bc2b5814d09da045c8158e99106a20f40ea81db107e42b43d187e50aa2153498889a306aa12ac1c7847b1a41042e03387270e161bac08589e7117627944e8856b029a13b408d850d1d3220d441e8fa9107e42b43d187e50aa215342a9931105e2268c1aa859f071e11ec01d80d31f61042e08a813111461c546938c0080cf2a3c5468a991b4a263a031c37706e6018c46980670a7e042c0ae8a9b153229cc4c7830b116e47320aec53f11a6) (q (ReplayFast.packedGroup 6 0x279615e8f5293c30e849e88922903f207c0d149df843e4c9c1f549d982ce4d924eace4d22c2274611589cf8226270a4e4d203085916761d3859c938b11946b249c39e9a3a1c3ca48af86ee22ba0dbc7bf036e1cfa0dfc107037d27064d181f5019e039414049a9838e477249ad3c71351172e49a85ca88f724d423d4751926a1d422a9c9350aa5167e49a859e871324d41c449bf926a34c21dfc935077d26f649a8daa8b7f24d42df4815926a20524d1c93522e50ab649a82ac933324d49234995926a420a09bc935026d264e49a8fb8932324d499a498d926a430a4c4c93527d1093649a824c84cb24d4132496b926a4f0a4a7c9352469253649a9136929324d473f4933926a4e6a498c93526e124be49a92f0924b24d497e4923926a4b9248ac93525cd23f649a8e6e91e724d494e48dd926a4a9246dc9352491031649a80c4911f24d444748d7926a2532469c93521311ea649a87a88ed724d43b541f5926a07d2265c93509950da649a83688f9b24d43e648d1926a453a464c9352285033e49a80ce806b24d401a44f9926a13e2463c60b242923162d68eac91831be476948bf9c0e224a01bc0370ac522f61dd827905ca23d23f4c7f1263a3e7c0a482790fd1218679086bd10b91e2e2dd895a804b15dc20b878b0d761af443080249177397446345358a6a4d8a45bc377013e24440d18455236122d630292dc916309e434848af813e0ada456ce5d1a4522a69c685ed1ac9229e21388450a41228e2c0846526c2158a44fc683127d227649a8553267600d244ac6e3034f24d40d348938b5a3e3a446c5b110b10bde13c82f690cf1be4717810712a121663548f24909b15fc47e48398b02119475685631f82140c0af48358e1e303a40fd2c50349106607688c887df0fbc20c47ff84561e323fcc6990f451fce3a4837521391f861b183e08fbf15fc78a47d98a8611b23ebc5a912a11f561be92bb1f3d1e8e38692fa82f70c240bd479586ee027c15c47938e8a48623c5c699129d1e263548d2c8efb1dcc36e8eac8ebb07e493a475380a6482a3a8d2e510291cde37686ef160104d636f86db0dc2198484281348e5f1a3c34a82dd26c51ba6374817102da3b12374c00b02d63a2a33cc6391aa5195e75481751e6518e631c863fa4a6327433d8b4c8c73328c33c8b548c27002415c45df8756360c1da45d98dc6155c25f929a8bab0bac5d045cb89f214822cfd211251116763a292f68aa7140c28080348a9f31f49268c828a9717fc0a8c1511a69143e02682488a1b15cc85844cd945a10f46238c831246346a25bd2f519c112b628f812889431834142869089031e545598575197511ee0408736828f02dc06584e6823b051c08e8a8688c31b9c7a7444d9f4a3eac6c943cf8882046c4cd43bf8e7a4b9c39f435981e2139a186d0d304ed0a3634d86991705035637d85ad095d019e0a4828c80c71a0c2e7400980060ddc57280670006018c18680091876035408a8a1c8013000c0318cf9001205340018c468013002408d830d03c6000c0318e570f3e407c41c81e725ea30c2004c30d03c6019c001837700120dcc3908359077e08144ef8367022a3af41e78789063d0f3e279830706122ed4380800d200e37321dfc00300c633e418682a9029a078c033800306ee018c1b9871d051a4eec1bd8a2f2706058c102889486b3000c673435595720ef2154c11505510c36001837319050bc60b281631a52043c01880cb089214f2110c7f110820db43658866832307240b1400986e6000c641806300060bc4618800900ce30ec0f1822103220c3462583550fc6215c78f430d80060bc411089df00c6019c61d819106ee44cc38e830d06ab0c7c183832b8c0a3762186c6fd0fba0d52178c00300c633e4004806300ce000c0c880d505534bb49ee40d581aa33ca110c19100ce000c1bb80632266002437e8c470e3a3ffc3ed87e3107e42b43d08221029a33e2110d311257a22d41bd8d0f19e6479c8fe4191801204540018a2c81ab3ffc3f187a105e2077450d400986ee2b94001c00301aa0024110819111ed06ce8cf8fa6832319ec1b98b1882f71bbc7284179a14a3ffa001c00906160884033806306ee1c747ff87db107e42b4001817902f6353472886bd0dd21bb4226856f029a0db443c854d0aa20dec13c859308aa1cfc74e8d0882f71c741bb80630442002406a800302f2019c33d8b4682f33ffc3ee88050fca21fc3f188570f423a5445a903311464b841bd86e90b261cfc7004003844200247ff87e510fe0354033806306ee000c8018fa71a4e28f2001c22100123ffc3f2887f01aa019c1bb800305521c22001c4f3044200247ff87e510fe1f7406a8003122a018c1bb871d1f4e3a544518709208a1ba40bc817b15c60d544cc417b91ce199c1bb8dc706ee1c8496a90970bfa090489b8a3282f315a456540d580120884033806306ee0dcc38e80d502f224540bd8fff0fba201454f8a610ad2064481b899083231c047ff87e310ae0dec1c18aa70e7e164c3a885d282f73ffc3ee88050fc6215c3d0871d0aea078c8198c0b27ba0dec5e28c950e0247e20bcc37318a103560338373189a0024185822100c603540bc814d089a465a0bcc06706ee2a8206ac06706ee05e406a8aa082f3019c0318cf081ab08840048fff0fb642b4185836d06f64af443c883f01aa) (ReplayFast.packedGroup 6 0x1e5420c88ae9d0f0f3c75e4e7f80e2451c83292229ce3048c09089489bc71b642574ad389de23cc9324441a3ae15021e7c3cf0882282a4f4c5c513d12aae34e8577082221824ebc57313ad265e6f18aaa83d32a5c0f48ad29187265c6e788c318e92a8636d8aa095ab0dd456a475d86e61d722f8c6b90be1004625280109a9f036c7384c958db6353a19ac6f906692f163a28bc48c03180464a44f789ee3a326c2c5711b09370615f8dc08ed31da43484e778ae21c12009c1c7002521260da8848937b13ec4de45f18e2217c219ec6ef067906ae0d781aa802306bc0084007836a001a738c1af26f92a4e3878fec932f2a4c4cb81e9159d39be4e3811514d5399622381ec9caf45948934d4f8dc2353c9a44e3783ea067a1ffc6e307fe14649794e3597d215c45ef4e3399c615c46824e1f97b615c45f34cd7a452335a703c5e10b86248a700c1fd0b124b3c0809364988b31143348c3e9bff2c4c33b8c3e916f103445b4df18ae22d0a61bcc3716ad34862598774996734842bd8cb299b3044c3ef4ad180062fc43348bf4957f2afc2b8857915a12afe66c8575157d378e2b48aac9bbf290c2bd8b2a9b97000c5f886771605371e6e38ac10aea336a6e3c5710af22b4a6ddcf0d14d936ce1848bb29973289c4e3838713d52fbe37786ed17dd04d636a813498c3410c655856d199d300e611857718312ed66308bb4974f1b74601894894fb29f45d38cb8976b2ed455e4bd9970a15cc5cb4bcf9b662f3c2bb8bd89b6715cc2b88bca92ff2d1427d926d12fd29a653485750af62f3a55bcdb3158a15dc55b4db38af215ec6574a3b9c6a15e42bb8a8a889b11345ec857514c914362868b290aea28ea630c5790aee2aba534ca630ae629a262ecc610af2317257fc00315fe2f6a343c57d0d0d36ae73882b88d0f1b5c3434da5991a15ec5514da389e649026cecd9d26d62aca6cec57b0ade32d26a7c5ad1a9d362e23b92589af338046244d4f9dfe12ba698c5fd0c5d27d637389f49a53387c7114bcd8af615bc5e64d2389e615fc2af8565159a16f46f04d21959215b45574cb38ade32ca68ccc350ae6306266fc22b19bd342637280b099ab08c458f486199aa2182679ceb90b6239a44914cef8456000c66fc78d178d3356361850a99a715f4407444d8af23b52179cfa510fe202422684b31b76493c0d782f299971bbc1848119232d32f68b09297028236ea650c67513e5326e0a0910c8d0f1b742d686871125325e1bb8946992b10743154c8fa6521ef4357846c84c743941314c87967219c46724c73924a07fc1b983e698df013402881a48a6f3fac29b835a983b2ce4561cf3913590f2e2dd857f12a1000e603863f0dca239c00184f31cd60f2c20f8ac2879717f41e5462f884218aa2cec94f0b21000e473862f0c7e312c60e81192646349c8f785770e8a4f4c40c859d178a11dc0ae80031835312e59c867b192130764d6867b13ed000e2d887450dca02c446d800313460de22e5c1130b9528a62c48749203518be317853f183a19c46258ce51a321bac3388a2902ba3112625c63f0cce17f460e867b192227dc65281190dd643cc3164c1d980e312c1158c1c98cb136c2fb4c61964a15ec51e4c5d8aee28ea625c63f0cce425a620c6671a5d30de3388d189857199c2e7462f8c5e301a60ecb57039e2c4a169c6270b3d098e13182d30561302e3768d1898132d1c2b88b38980f301c58f86711941301e33d866f16a518be317863f0a821b9433385fd0c5a090447392d509e62532317c63f0bfa1b94473862f20a2150427983cb00aa25321e5c6670c550f061e083ca8c5f18fc2fe88e70cce18bc2a08bd5883e376418a8ac295c72b8c59c4ac38bfa109c5614a8797aa199c96a86e511ce18ac36e86d7150d300e090937698031b942ff926e880b43942024bfd8e1e30a25fdc42717d703143d94bd591ce199c319862d084e25225e4c2d306892f1637d83a90b6e1cfa5e0d0d105612ee634c931a976f15f43924bb58af632aa052c01d01492ebe279853c974f15dc66b4ba58f6e02949b24b4589f63672113c2270d252c5e27d85bd1dc92c061ba91ac95c715c42bb8b2895af02dc05d85c695ab07e40cf4acd8dce13d43714ac38dce13e44a64ab9874e033a553c04b05712a86370834b0a792a7e00482b6953b04540ee8ebc95370ac428782b495332a445984a958dd615a42cb9012952315dc79c4a87937e1482542c95b098e17ba540c5790ad62b2235ad0c91eb243b22d5c5ab08d2157a359c6b50d66033a53ec5730ae232aa0ddc2c1037529d608a8a2294e70e7c0674a7189fa26623f9c0e30fe529be04c842c823f050408f4a618fce47b2110c38d25be165c0a68221112d297e2b584ed22823ffa52ec46b0d1d295604f858f0341287e1c68fa9215a21a42c98a1f26b128ce40489c2943f052417e4a158e9207f410f4a0f84f2226a506c577119d22de2c788b68f771aac35680ce887f10fc5dc843f0f762ff221fc43f06fa2e9c5e4464b9d96192a502c6e72615280e2fd86ed1c6d27d627989988feb23dc0bb87f493e718e464e8c0f19461c2443a87dd1b722c7a4f8c9f10af615d464449f1954215cc54e48c18b7623024f7c6f70d521d0a4f4c5c3019d0efe3a383cd077d11e623c89e793ce11d42388ea293cf3e1423f8ea488f33a9c7c684791f0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32d665a8c9315562e4284bc50b20a6233c674509594b22d8c8bc89b6a11f0a14011508d8c8e17b47574b1b812602643dd8a5c962b21fc40488750fe22c1458a8e251635421699f9328946f15ec51b50838e922eda6fecb0b086e2c325aec6990d362d7257acb6b0af6292a146c28d15e937ae375870b219a1c1443a8af512361a645764af595ea1a74595426d9bd609b46fe4c69a78231a283cd3291d5e0a24066914ca09f413c5b75071914a27ca473c2850ed117565ca85711719082e579857115dd03062ea8b54817b02f404080b3017e030486a8fd711ce01f410548f9810201f405980bf2251082e1058ddd11f141be3549328a0db469c82e4ebf8df63afc1ad4d2d8866468434945d58baa320a321c6050d5219743218d2ca0cf199c32e936ca0c710746da4f6ba73227bc3548f6aa0c34e649ae89eea0bb1ac435780ce964f2c9c9185053995a1a745c6504f8d3a306a822c60520871bdc35490331aca17b43325023a0462d3281ec74707464bda81accc50d323442819c6a905b24e7a4d2c9a51e6540c613c816ea05f2d8c34e8bd28aab1bdc35485551ac93a8e27a86871d4515562aa8ffca0571a6465650298d322f4a811c6991659403657b869d16592c9e2b48573164d1b06381870510ea1c3c36188370a162c2a30ac7030e0a21d438686c10e1e30b442d8c1f0c2a30522aac5551b053fe67fc8ba09cdb39b484441439d721d148eb81c702853fa63548a5c8f271d14354939f10b21e4c141900c9f1f3fa432e45d98dee181442c85d91ac938567c78d009c1f383c70a4fe191b63f8280dc4fb1b85405e57285751a150ea606789e90752245a80ac4250c6138ae71589f2a0271b74305842d0a413ad634a868f0d62422273dcc8f07f61ef223ec4f308f9002e73d8eb5001540362db83aaa00f1a44349860b08d940060b181c703921cfa7fcc69d198d17062e0928e9fe7119c7f7c6af0d1d32ee680869919752a3650d89f694cb299453c902515192a3e62c8f9f151d1cce399907b0d1d3dbe236935f1edd3f769028fdc8ca3069c328803494bb3c1404081a714ba00d27f6c4c71a69231646285790ade2e1a7f4c74f27313f9e34d8b629fbf30fc34d8b6e9dff46542dd8e479dfe27ba6f1c57f118129465ed857717a1293e60d857718492316527856b14a1228e2d688c51146378a678c5711869308661c857118492fb62bb8c208b37481c678856b19b506169a6859b0309276e4e9869913b521267238bec81f703ec4244fdd99861a745ce4cfd8e161c3467e4b738d321a6c5b9497992f2119469a4fcf883a00d27dcc8270e2e20143fb8e248efb164c34f877c9f6f07d41404fab8b5e033a096c51f02593e9e219917b0d1d39267248ba0963b2c746cd412d825a38427c7c69b17293d3e3068f4e9f1b041c29682fc97771ae47314ba997520e341c38bfe97532ea41c18bba9bab375424d4f4f834e3d3c0408f049f0f111469a4c7b9f0e344a61ec60b0ca319447a44bed987a31ec1be8bec9e9f069c34480bf1e9d226685b8d288fd71bcc39687eb11313e1e34c8cc69f0b4efc1584bbda7be2ef41c1838717553e0634a82dd0d1d3dde7bb8a2c93fb27f434c8a229eef19d45114cb18aea32c27b9c449234210cc0668226901f00c42bf846b101d3dc632486909edf1abc3a04f598df21abc91c4c318e1a1c3c6184c2d8e1a1c3c6164f4f8c163c147f986b69e93118c34a413388d204ca7a3c71b07be4d9279ec70f1885394e1468b990d3a3302721ce43136d392634d8d129c871a6c5114e3b91da38b2718c549034d38ae33e8d28876b02dc1da42ad8dfa0ab4332400781f2001a6d7cdaf1c55365e6cb8dac9c5b18145384dc596ee19826dbce4f1c76394c6e28e431c91365e6bb81411b2d29c64b68a710069365e8ef8d969647125421988a496432d1c2678b2c963b4c146db4a39963a2c8451c9339164536be716844b1c61286e79e8a1a90470b6441193289b5b36b487d8dae9e8301542164f3f9a5227ca79ec4cf13f93cde2c5849a9e43161474b4f1b9b6a23cc3de4f1580f61a42787c4670d1d0b7616e82889e0b1a443498083034d3bde8368fe707cd3846029842e9bf717948304487890e4b2a101c0b90192080a6fbc8cf167537d66fd8df5089637da707ce0f0896384270ece231c4e114470e4d299a52389a77acd0f03be2ba276fc4cf198d3b6e06690a89dab4a641ab47919ff2458a16ac3eb07ca3d2416a8790928f160c4a3494992922faa769c42702461f7a5d3d2db08422e9a563c5730ada15ec5634ed1949e15ec5bd4b7d96fa15ec2b68a5096fb29342b78b7c98b331642bd856d14f5316660a856f14ed2a3e5478c590ade2a2a667c6fb11252a065408ccf0ade2af2556c56f0ada2ab2520ca410ade2cf2633cc5b082e319a5e6d2bd1e363ffa533c699119d13a693d84e91f4d298e5e68a630ada299a535c57914d536ee6dd8bde8f2f21d443b885b0f2d144636385109d4b044c75248b783ce10dc08988b69d9f020403e82b69d17044c1158e8a951f15ec2b68a8e99db15cc3824cd799ae48a42b58cec9d972e3c8d48b3a9d8b15dc6644ec3a28e02ac15c4ec18ae6304a75fc52d0e7d3ade1be931d02d64eb2752c40d0fbd3a8e37b8c950dc53a861bb809f1b093a7611a8e4c9d3317f46ec4e8d83ba07a2745cf4d1d13) (ReplayFast.packedGroup 6 0x50a17bc53f18561bbc38188750fba36d420687f1030a403436092ab05aa3b2c2bb8b3085ab45d417b936e83f716343188e712231061608e818503f6173c34185ff10461bbc61582d5211a1e2438188750fba46a41ff85cf1b6a1a0c2ff908d0f12109c20f91a70b1a0ddc6fc8ec310921d2c01a83df235e37621ffcb9517062e448e58a9517450b5608e818503f6173c6da8683081a469c3778c2b0e06426443d881b05aa37e432184810e950b565bc8b9524e22e0a0fdc6e5145207ea0c2c11d030a0ffc16a83771b6a10342e786ef18561c0c43d881b10320d7c3418ec314720eb421f8e1a903330ac1ff811d030a0ddc2ff8db50ed2469c48486ef0e0621d441b87f1050609e420687cf10f24dbc1ae814906f620640bc87470226247c0f9905d019e1a3c7f98f6e923f0ddc0cd82a107cd206667d843719d11f3e617843718490b56372858905a912065a2848087ff36d408e81850b9e208c61586ef06ee251c38183ff10ea1f742c18645121201cc1ef87cf220e16923e7d3d502b21206484858306ee1202322c5ff1b6a1b9480d874a890304cc4de892505060ac21efc3df07ba49ca1ffc11d0b061b9416ace9707fd08b60fe874906ea0d8c16a41858b9e36d4411818506be20620c2c11d0c8a36d42068c2b123e0dd437786e50b0647043a3870310ea1f743f88837235206142068b7b16fe2dac5c291e5022621b40a491f6830b1bbc38188750fba46a443e88570fe212042b98ba316de061405a917526de08b43af87ce890329ec5c485770901247e3778703213221d441b88ab971a10dc5c846458dca28a44554481919e2e5a0fdc5cf1b6a1a0c213841f0bfe208c8d3832909020bfc951830306ee423c0fd8093123e00d21ffc35f0bfe173c4118db50dca22ac1bb8ec327ae1a0c8078ccd063249cc01192a3083201b4181828107fe25f432282ee91570d7c2e788231b6a206617f900f199a49cc024807325423c6a2ecc11b12ca22ac38145918d8622420d9c11b07ed047608e81b31b750ca640c86a90dee3594449914c823b1bbc2e786831b6a06cc8078ccd081a17fc08e8c2b0dca1c0c43a887d0fe220dc42b85d91c7e26cc18c892904520ca42aa899b195a32445608ce91576336a194c3731c7e10342c8876906523ff413c936f19d1266e909850a8bb330ac377870310ea1fc42e786831b6a06cc8078ccd0bfe0474372874913660dcc84183190ed2176413c8929133608a24d9cc2b0dde1c0c43a87dd036613a48d48b8d26262962274cb3926262912240c3631b39114e07482b8836706cc5e981b30a7e32345598c2b0e1221d43ee887b103636d420691791436114a0d9cc2b0e1221d43f88481023a0dcc6da84271f0a26cc29f89f117d209e45368bc709d22ecc1858a8f036527c6615870910ea1fc4240811d06e636d42138f8504f2103429f8a69158a173c3418c0f26de0d744f88ca4958b1c2443d881b24e129a613c85cf0d0630e49b7835d1a1a27c61bd86a90bc126ce581848113e214fc08e8a6905f630ac377870310fa215c43a87dd22c22cb426f86e5148a2c7c590927b1b6a05d41cb89b31d4d29a661586ef0e0612044f8811d06e60ac413c88750fba45845348b2c951f05ac1b84a6990fa215c43a87f1148a2c7c93d816b10f22c4a4f8c53f168d26ce28d83d2890314fc26f89f118561c2443a87dd151e29a44d9848116f22e0c267889106c635424d9c53f14a62dfc2bd93d9136529a611891a914d247d2547d02f2352425253dd02f23522e524f8cc2b0a7e0d8c80684df0a1a22444f88b211aa129964d68b0322f22912494ce5112520c2c5d9499ba6de35e443c46599cf2266a182c99f23b62b12100c70f14f50476182820106be19646da80091d8630ac1d68709023a386a32ccdb5001210846848540823b36d443a8837040210842068bbd1cb2047201bc4650ee6160469a84c7019600da248c4650ee609ec14280350aa61244756810d0cb1212614284a10f7a1aac23642019b6a173c2ff86e514ca13ec1008ccd201e0c646ca443f887e212422984cf17523322532c35f1b6a0c14100900f02ca17fc00488e7063204bc3b48279081a173c8d38c2b0dca1a0c3848a710dfa21d402786e30fe220dc15c84eb151e10642858e7914c908066da83050012410c372853f0e960802821d043214e36d42ff86e5203733348078319203501be162806ea14f0c1482190a70c8713d42ff88df0dca41bc35490330c860a1452e810d2329429e6f1904293e320d44f88890a087173c5a0c683147317fc82143058b9e17fc372806316820c1423287730c8a218627d872e860b36d42e78063060a403c66688231682429417f835f081a469c61586e510c249cc03980490172154c78d8a5d0c8a4d8a430c70910ea20dc8068860860b173c6da882306be0bfc6ce806316824294615900d14720d7c18284df0a1a2c846a88890860b36d4213841f0609429637286f709f642762dd90609683173c031882306be0bfc6158db5081a2d0472f8d9d0e1221d441b8a3d1cb22ce25a0c0630bfe173c411908d0f1236d417f835f18561c2443b8b411b3b46949394b41a01a2d046ce88ce96832cc43d18b40947b28fc21b8a3ca13308c486c486198ba21846fb43298a2610dc1148329159532d665a9053195a1e8c6684cb5886e32d2547ca8f14c5)) (q (ReplayFast.packedGroup 6 0x2f82285c6e71e410ed605c83b507cd11c61b982b9228e1a1469943cd8ffa2a542388436851b004c1e6850b051a3f74001938f270e2bea146c50b079a000c14691990b222bb474f8b6a8b23004c29f8003233218842c88af28c43004c3268e530006433443a885b046a18dc3108113081a347a326c53f000646643268e9f16d616ce34c9386851b0f3400190cd10ea1c2c2858013233216cc14689648b67394c9c3450b802634541e6800300261c2c37590cd10ea1f745cc8e530e0a142c2d9928b1a31142e009853f0006433443a87dd128e394c467928b18050f36009863f0799102691f8d14879b1024009850b079a0a343e791990e162bcc57689d715d50f3600984090a160f347ee8235271e17c45ec885e879b004c204850b219a21d43ee83cd0e1624d2285c50b0b661f3a285c91f219a21d43ee87d70a162e023ebd0cd10ea1f74375870b0fae1a7467690e11c9a2f9a3ebcb930ae61f5a07dc4b301f523e608c8636881323e4009853f12fe2cec57d8b5116622c1420b8409133745fc8f8497f851a1c2c8668875128e46644b2caed15de15dc413494796562cdc2bb8dea923f2fcc84c8b9c91f323e40098d15271e2e8a47cc53f002623e48cc90cd10ea1f74285869d119e46a452848f9a19a21d43ee88f9079a4e1a47ccb8b170215dc3ebce53119d1f3e57d938f16a119362868dea8b672d0c59585918ae637aa285d1a917a111061338d6e87fb0dd41fe440995f639f45a843fd86c60f8a1e6ce9d16b9029605283cc86530b8c1f3411da79e102208bc07f0106158a009c11d01fa018c08b80130bfa237c318841f11f2031474c401380c6045c07e83290bfa18c4666900f0d524e5c6b2893d07f63cd4979800900260ae488e914c80271aa48c0800909f616ec38d82b913de1584181841900250ca607e80630bfa045c318900f11f218b408e91bb065211042a08377211a403c2c4881f01323cd404983fd1d5e16cc3dd444198560ca43848875106e1f3a194c0630bfa045c318900f2376333407e88f900120ca42c18023128e2d1409982830e962c6c7db432980c617f408b8631201e03f419492a3060602dc0af8440865313ec00482b91e6a334c2a0411780c6047408b85fd234e2f546da4117822e018c6da83290a81050e2608d7c822f018c6da85cf01fa0474615859101fa018c6da840d18561c2443a87dd023a173c08b850b0dca0d9c48f81430fe2469417f85fd1dc616a4183864d24e64aac3eb89af153233a2326c64d1541247e5278b1925162dd22c8c40d022e030c285c70910ea20dc2c89096822f103437f86e50e2a414c806870910ea1f743f888370a1613ac36591bd0286413c5ba87d7213a045c5c2491784623d0a424c13b0019208e34f93169037469c6da8c010bd5206660d8bcd15651f5e930838304f242123e7cc2b1b6a10341e788f70f9d1e26380857d181a072a3b4c25d06b5199636e8e7126ed196643a86438e06433460545eb884e107c4a444cf8b1a0074091881e887f16341ba83d926ca06940908166814b4a7c0528222879b07f42c4837517490e7e7628ce884b729c401a86e1088e14f2111c1fd0b1238044ec41cb8afa1f5a07ec11d234e36d42ff80fd083e2fea0c2c25b1e2904be0f9933c81fb03f42a041178d3a2e8a07ecdb501fa04742ff8427234e107c5f540fd823a469c0c28305022e36d43a486e5145210fc17d83730bfe420c3b480fd234e0c1474b85cf025e1a0c8078ec30dfe42340b284cf073e0f343dd86650396088c32c44cf8e9217ac1f2443f86e60ae473383ea860b1d241d085ef150a2f14639905c822f04743728a29030a0dcc6da85ff21061da413c8e970ace10342e78c2b0d063b0c37f843f01fa0f1c1ec82fb060a1c2443a87f1106e37f451e830b11ee045c1b8430585ca36d480781650b9e1a0c846840d0bfe469c08e8c2b0e1221d443d88370f820c141278274860b1bfc094866511de1eec18287810b26245a21fc37314521d2415c8e67009e0f9c19b83d687ff0e8437d8814830b1b9451487491b6a173c0c28723028636d480791d71a06327a0c2c6e52106173c6da81438bfe1a0c66690790d561ab48a682890d29047608e81850b1a050c61586e5234e36d42ff841f084e10fc3c48377099e3ff41ff8a3911ce3e9c01a851f0c85133e08e81851856050c21f87891bf2469c3a58bd317d22fe45e384cf152a12045f24789a05e2f4c5f48bb30ae622e2360c747140919162b988ce887f14fc0c242f797be02a45f242d58bfe42343c4418582862f7c5e98a911395050e0c2811d05ee10fc6fc85cf02860b545a0874a8c87163437c91d9037e2ebc0868920887f0bdc08e818502860b541ffcdb51bf217fc3a586431f4e0ffa16ac18518561bbc17b811d0e06163421f418598561bbc32287030b9e061416a90450d05191617b81430d8204741bb8645128d1b0608e82f70b0630ac3778703087f06143728ffd05a90f7e5a3857316590bde0c286ef18560f7c17b43ff8b761be44bf43df87be173c852868285ef403417b43df98560614377870305ab21d43f882d485ef1c0c43b8b3f0f462cb20a1c1430dca04741bb93d718561bbc38181851b6a28a41d6835f162a3b0c93f8e1a85ab2d5c16a8b12828714fc0a18db5081a30ac377870310ea20dc43b8cb48287047417b86e51452) (q (ReplayFast.packedGroup 6 0x1f5e34c93870ed615ec0f0800300261c2443a887310b63ea430c8a470f9f359c1c18a0e8f17103429f8cbf158e33646a6476b8af628d213ecab714f2238447286eb1ace0e0c0ea875b057a09f46cc83af01b2427c25981af21e9193634c938700061aec1fb840d022619343ef92ff1121193634c80030d76105c6fb454f8d324e1c2a7463f8d0e3254566454f8d3207840018013271e464431f864d0dce1dac3878a030a9e15cc2bd8b7d14a63a8c52b476b83c2000c9c7869914962bd41fb8115136119360f08003271e1a6432686bb082e2bba31fc0030d324e3c31f870f112215ec518463f94964ce45b845b38b6602940f08b070e1e000c51b854f8d3222420f0c1e10cee18fc2a747378fba3a722a7d029270d115e2a185ec882709e493041e1965a02940098699082619a43e7854f148a2c0c5a9845716ae240c48081e08827104c62e853f0a19104e34c86bb0826004c4f941e18e1638a41c38fc903ae07847d68887058612cc4ac46bb9cc61aec35c911a823f036408f46f5979a2daa14bc699052e104c5dd46c5974637a45fc46a78fba258484a464d9da215dc2bc8a4c87ef0fdc35c86c51ca1185627a880e8be32b1c4cb454b8c163fca261c56915590ff63058f488797162471b42cd816631ca06dc0db1fa50a3637c83ca84cf045c44e41b3819a152a052c28d014a17bc13382d7150a004c2f881b306ea0b341fe893303e61dac04082b687fb0bec2f782d712b635c44f442cd851a029413385ef00260b5c1d085f103661bec1ba830121d2445c0718815059a088c21f854087472f241ad42cd851a1e2c0524267851a02942f786a9051a004c2f881b3014a0e843a38eb10bde087c0f9867f20ba02f600d80bc814b0a3413386a9051a02941fe864d04ce0bec1d288e920b9099e14680a507fa19343a38267074a3c9447693811249099e1468747002617c40d980a507fa18543269087078e0e8c1d281690cfe099c4748f4b1ece3ccc492849f1f2a0b3414587270dea12fc46484c30d263e4499982a101b61a9c75488650076220237ac49f1f2a0b3402e87271f264fe40d785ed096a4ccc7c8897b0d4e036c8bb464d851a0ff400985f1036602941ba91851212248c322c7471eb111060d28101253d0ff6052828d002617c40d9874707fa0bec2f086a911d24e0c82e436d86c62052052c36d0c8a004c14685f103661aa43588441014a0d8c37a44418c8a0a3400986b10be219340d9436d80260a342f881b30b06191435786a90d621f5c1bd89e106da0d8c220436d8e6e11cc3818e5110ea044c3f88ad515ee05244b0836d16211f5e358864d86ea1d1c1fe830103f20d8c1f246458c2a004c14685f1036617841d180a50c8a0d8c32686f58026394c33f84411aaa2c9c39b87048c9b18146b293a1271241ea322c28d0c6f1be46c1444184ce19fc22087ed245502961d2822306c61fcc05244418cfe110230ac28d0e8e46022f8c0030cda115e81990668367004c0d990230c2a14342f841b3851a06cc2f7801308ae4e1c0c686a9046a0c2c40b90348c2b0a349e981b288af0a340d9801327a6428430a84570e0a1c3c61f46159976256c2c98adb120e27f20d9c0130c2a06cc28690230be322443878b1283670a340d986150c6e08d42f893c70c8a40a442f4645851a06cc30a86370c7f08d486c463780260dcc48f90a10e8e4de46168637187e1c1438b830b17de1fdc3548605130d18de0098adb17e21bbc18492e913f918560d9828d002618dc81183730e8e142c62e8615111a1cda30ac6150c7e16b442c867e8c7f1c1430a8d1d176d18de31b8013051a06cc75c83a506e61aa435788e90cfe4d1c49189251bba037c15c4637833a0a32310c6e723b106ce00981b31ca64e1c2d5d38f15ed11ce184830b15f906ce00981b3169a004c72990a1187e2a4c1e6c231173106ce0098e53079a2c446ef8a430e1e06cc29f8b36879b004c14693d322d23ae41bd8bef187e2fc468891110de90a3614680130c7d0a361e6828d08e24e1c5ab44718d3233221e6c28d00263452146c013051a25fc1e686450fae2cb21e6c28d08e230e474f8b46851b004c66085ab0ae618841e6858d219a21f442b887510821f741468373002630fc7ff88cf022618dc67a8f1f152a074c239819f02921e3a31bcdf927aa12022d5c471002634021e6c4710dd61c2c00983cd12fe16ac3268e77128d16ae009897f0dd61c2c676870b219a21d43fe8a67278e2cd21e6c28d08e218840098d011982433443a883712ee33841e6848119e911c6146850b002618dc4bf86210dd60a34238864d0b562c240ae89a68b57433443a8e9f046a23e44e94471a4be1b4c48490cd10ee21d438587fd08e20be42d589ae8c6f1884146801324be2424369847105f216ac63086368b5745742c485ab1f5511c6238925e935f4e1c3d18b32928f305c74f8b288ffb15dc3fe4621802618844b2894712ff1a643eb902292cb428446789fd0dd606349758ada928f233c9c3850c926b38fc34c8ab30bb232b248fcadb1e1a3382310c28d0a1618823e7c57b1489188600986210f9d1ff634c88268f9f004c3e746378dd61c2c38289fd1e723382310c6370c421f5e74f8c1a8f9f433443a87dd176a233c0c684b7896e2b6a310d0230c4119366098e9f164918de34c8621a70e317446745918dde) (ReplayFast.packedGroup 6 0x1a9e0bd86a68d73006411182a90e8e0dd423046178b1e44841ba87471f7e3f1c04f8f4d26ca040435c861707cd1ae694f87730e723ab221cc3a50872025411789e08873163c1ba843900b1185e485873f0e7a072416b88c902ce156c24c45e18cfe354a2dfc27f137d088e11185408b6b03ac823456d812a2c0470887b48a1311943b9827b1f021eec23d892f003e34d441c856315c224b2283c4650ee613a43dd8d3489d3163c23281590ac5136e73a86951f021a3c14384bb0f761ada21cd365020246ec16cc7b502cd088e00c82a90b1e07f416c84db013e19549b28439039213a411144db803245743a4858f06ea1c9436784390b6a16dc26d809509ba411c9678e012375136e4f0905d0bc110e68ae865f1cd2136c49842d980320aa4307843905b113a60fe858f013e4d940e4915d12d6156c47a8a1505b63f8221cc7490d0a3f141e4c3631aa50bde7f38e9d15ed0b66116801885531c2443a87dd014a08ac42d850711f509fe019891c84fb3ffc7309310849b0914052422fa0ba4ee20ebcedb049a235c348414ba7320b6432e4019a4a6052c377870310ea1fc40eb817b022a00644f68eb713b9075e00c938f0296436411a822f0dde1c0c43a87f10dde2a5c5418f9f06fa4eb482d875a8297052c5368bb300322efc21c886f17ca075c6c58be90552272a0ebca6d03c6394408a89ca82ef09e49cc414b803205dc145827d0dde0c2486c817b0e0608d443a887310fe1fc47d487e710120bdc0a58eb718921bbc199924f1b2623c43b6901101b20afc25981d712563eea0a5c6ef0e0621d443987e702f6301464287f10fba45e418486ef071a4dbc43691ed066209fc0a583c90f910bde00c86ef0e0621fc40488750fe243641158a9715060024712427d84fa43345fc427d85ee29b45d9827d17f10bde00c8bbe82ef006417b870310ea21fc3ee87f110124e3c5b484e902f62dd41de8a591d6e05dc2b68b7089d32d9c5248b5b179a2d62226cd930efa1db217bc6eb0dde1a9a00cd2530031080630789f28033142436680190dce10e42c58ffd17f2436411a8b5680331b3438982f700321ae4377844d1121006617b87130dea10e438188750032400c413870d0e1e08047868c1e803311942df8d65081a006455f879685ef0bdc3778dba85ef10e437a886f0e0624a443a82290fba432411a861709d20bda100c70d04011c4e6c583cf12511bd62848ce91e1a2b9a2dfc74706e6160423291d10f6a448436786d1012e1a5414185be8d9b4e3c5b1922721b11a9e9c78b668c9b4dd4411890e8b6729042ba91228a13142486688750fba3a74532456da19a21d4385891b0fba4252284c56d0a122f945368be90b2e241c4e5456d8872433443a87f10fba11942b684f51c7a4d2c2c98149054e1a7c349827910f22ecc74e8b128adb14242b6843909f6433443a87f1269605244368a831e1a30922b6c44d14da17645ef4509887214242c38e970a160d8c09483cf1a7514363b98ead0d3e49aa284d0cd0d4e21d221cc60f0871141e86c90288873141c33b84391659141e0bc822b21b205e41159029232110e60bc822b0d3232848c843f78a42014489e812483c70c2c6d9417982f2078c0098cc084fb21d443f87dd0fe220245e641e3887205e40098507214214340f1800307ee233c13e85090ada045450b8c2d189d15b60018ac90e1a224213ecadf022a289a0f1c1e302f2004c850827d00122fc461f870f1f71153e3858f3c84fb078c0bc8013214209f42b6854f173115b613e81790026373a2a7c08714ea459a286c1e30a0e004c0bc843904fa1434284856d187d14360f1801302f2141c2868d15000605e400989648a1b05e4009827d19762fc46de8c3e8a0f14fc21cc17900262ed463f427d82f2004c56d41e3814a004c0bc8c7c83c31d145e286fb20ba1cec88185b5157105e613e843902f207840f18003270e141c387850d1121141e63485070d763a941fb41e383c609f421c8ab304fa02940098c5f08e2153c0c6856d997610ec15489fc8a9f05e4284cde30b764654723832a83c71a6c21c827d03c2000c05290cd0a9e21d443f87dd0fe220242b68003219a21fc40488750fe21f7437581e3179a0c2c97489e283c7000c86688750f3a1bac0098bff182e078c4a082e50e2a002415c808502fe04544ed450798b222443868c14887314fc0bcc1791c7e09f40f080030a0e10e4326450782f20784001893488734e1c1fb811b164905e613e81e1000602940bc8a3b0a0e2adc21c856f0af2329c60980d506f61fd221cc715000629dc5548439199e1aa4558850911ed141e866887f101221d43f887dd0a0e15e45e68c128a0f43344398fa90dd61c4c53b8aa9061635343e785070d9905e613e81e10b6605e2326c8b914ed05e60018ab3195a306c6648477023605e231fc11b0646185c45045b383c2000c866887f101221d43f887dd119e1a6c13e80a50a9e206462b8d7517fd15b634d86f516e5153e866887f101221d43ee8a8b14ee43b49498d671d3e432406c8f7a84fb1a640f0938704fa153c2bd856d18ba143437d863f147d153e34c938703c2000c35d84170a9e22e400186bb081a0fdc08987df270e22443868b0c8a9f078400188b9161509f60f080030d3216cc8c8822f270e153c145864d0af615dc13e876b0f161f5a3f6c6051299)))) (q (q (ReplayFast.packedGroup 6 0x328c3758013181e35340898127192205744fb41779142328c0b485d902f208ac6d2883502ee1c5c7d0870482ef328c0b485d902f208ac45090d9178e21a43738c8d126e1a6434e8c9d16f208fc12085ff09f2227437d8c0f0f2e1b8c64980c5029a4b5447f81770d052276651889d1949228665181690bb233bc0bc45d9994622e464885790bb2328c45c800311422f1a45cc201193a10846208ca3040232742108db5045646dc8b848ab8af21762434c86919452286648811b07ea328a434cf0d19210cbe379832f1ad621a2443c7dd106e221a44ec0b5181d18fe41b87dd1d0a15e431f489b84560292446c11503be4bba443c31f0d96409a3b4c22b22d9171e2e38c7c8db31b8436c876891032e441758b3e8db7432460845db8bb6485a1eac6db0dc20c9c19d853c8747090411f8034868b1b5c36f83a325a50b86170834525a2192419c8134841b08346e0826b276104ae0d281a1020204aa168c723056e0ae416883d483d307a40ef8e8d18ed1b267858b8a88271b24209889a83671ef40d9908890731b947d944e989d220e2432c00906b20ae2424c29f0489101643a887310823ea43264185a1ca061420244d588961352411c283056d20360d2880d034520668a3845300e1205e49c91628f4f314c5528a9d13f11d4638e871b03e2068c0de87a68d6f12ec35b4633884218ca374c003075d171e5a682eb173113f64ce80b5133d0b1627e81ed0a7a12fc2e3421384260b1466e4419856e106415c400b8016255c22586e91e061ba47408eba87cb1d441f24815884a36d2407c701018a212401a46038c0608fc31844f98dba237c27c480d837a081a0fdc42103f51fd623292808fe70c5c4b345f189f617c23ebc5ff1e2917c637285ff0be11f3e8248ae487ff0dd41ff47c989ea1b9c83b91b48f3b17fc3b946238c4619923cbc4f50afe17fc5668615114e03123a7c6050e9e3dc23c5c41d084a03123bec6811fae35ba0bfd02102fd1dae68587538ae2339a3a8d12b07c51ce62779265081a1154906472b8e562cd42b58b3c8e5715a492140f3812e03ca389cc770ae231aa105c239046a082a37ac239244d1b366ea84de8d371a6c57b46c584721b12293c527069d1b1611a89a08d73296c08a89b88d4f04f40e192d71e1118ee22184f68c331634091875326ed1826687857119d5118e6858573198d102e302844708c6106c20545fb88c624422fccc6d0ae231e22f9c70b17f917c6232872e8a93342c76f8ca289872b1c26145199d5a11940e844c38be2130c6584509a5622d2226dc67d114910e63dd869087df20341f743fd850a063a1edd39f0d2a1aac94d4197832e00d2140c58b07fa106c23182a50935075e3ee87f104f9051e00c800f03ae08b41bb809f028e163c30782810be6178c2308fc70bd240e4756881e8503027c1bb858f25861b9c3bd828083af051c29f81470c1e27cc77581d685ef0a1445742a98f760182140c58f093a1fec14041d78cea1c2443a81d7082a25845c641d78e1221d441b938f115507467f6868e828f003c00c860f03a2051c0eb8dca828f051c0e8426788c600d20e8c00f0032183c1b081d106ee475411685e904fe1a142a08d531bf213cc3a58dbf0df23fac01a422fa072207a116c09f06ee163c74488af0f2a3d340d08283050a3b740808303123225f424e41d18032150437381d1227e13d46df934b1d5a056c328863b0a5643420e8c00f0e1221d43ee81d10c1e09141b086851aaa3d2c44890e10ad22bc2111c6a920c214a445a41d78f1a3a2c1fa41d18d360bda0c7c58324da099a02cc37500fe3d1c8c2400fa4a6003a002c3750b1e1d1c48586c1000a0efc02c41478cee183c6e58de915ed01660f981f900b20dd47df81d707c501662c783750e8e3efc485822f0ea1001600283750e8e0f947df8438801f088c373800f1e420064154858f04461b9c007809f06ea1c2443a885b00b207cc0fc8147081a1524392815711ea1e54141822b019e1874496845f0bf212ec347414780320164154800f122213bc25a916280b30aa400c858f04461b9c0078ffd06ea4f6c7a686cd0242016420d8519006a37e40d38285094223d47be88af0d2a13042fa83db1fae086c3208e2680b3006411182a9001e3d3409083750d9a4f6c48884ef08c600d414284a11bce23d2007c01900b207e40fe81f30d72088c37382a90b1e0dd43078005028e106c2118fd713e6063c39283dd09e6003c0e886050dfa0cac284872f1fca12340d141d18cfa3dcc694400f8b1e179c247800f22c63ab440f80cd097600bc1448692831f051c28f8222828f0aa41118d870552006402c81fd03f2088c2c7818f1e6e127422f84e680b3016400c86b90459016615486b904461b9c00c83750b1e1c2443a87f10fba216c439860f09e6051c20681d10bf217ec02c86fd06561cbc8d78465091a147c40f40598b1e0dd433e89790a3e01640cf8559228e0524083868f163a1a7c5158a190e5628420e8c0190c1e18647ef8fe70d8a0e3413e414785521ae411186e700320dd42c787250c1e27cc27986cd27b6361c0898121034e19442da8147208e127424a86a7030e117c16c86fd0c1243740678f050d3e0ebc153837b0b2607442988363064d0b6633e8b22828f051c26d818705b1136e2c783750342407426d45b58b6a3f5a366c123245d) (ReplayFast.packedGroup 6 0x415a119c49108ba3d8c119941d0c8e3d746f9843301d2037c7b089e71eae3a4c240876310160fc2119c4911ed2126c7b284d71eba14c4776805b037208cc6f944a7816e02e405980c50bbd08ce22e8f63094e034407480df01ce3d5c7498f1d058601d484d823289af126c7b2845d1ec6129c0688df301d2037c0738f571d263c7423f84810b9a135a24dc529092311747b18df31ebe112c8d28f5c84670124240846f08ea3d841fd82330856147c7644481903a42dc79d4233846601043148f3a88bb03ac6f9437d82d205b47838101111109de3458f5284af4cb43458f60846710b4645846f03171dc476441519a7a1c92087c40d1221030e23287730a32074469a86d30ac612ec0c5872480cb09dc2cd8c09129630840a886670186043c03287150e26126c959838304662014401885b0fe23ea4209861a8187030c232810f00ca1e743de869f04f21c4c17592b3070620148e187f10d7e49820a8cc211812095c03282eb01860a2c3fa81510d6a252a13bc0c310de166a12bc10f0e25082e118827710fd043e08780c282a30194145820b21c215c4364410f84ae1dac274800302a20194145837d021e14249c780b51be21b221bec2570ed613a400181510902433443a87dd06f910761ee819e84af13a412b85fd0ace371c2cd86e502a2457c1ba806505161074828849108ba237446a916318dd1246032828b1b8e41442fe86e50ace457c24888dc8a0f11940d9441d8b36095c2fe85670dca13a40a8915f0ed618c427c841c89d3166c12b8065051613a438c84650dfa1822274c76b001e371c1ba849b0dca3ef20a8cdc70b360194145874703f630f4232815109d23efc7e0868f0d2a3ebc23d425784ae3022240d3c71c650df60328715270e4a2c33b425784ae1dac9e3849a84af30846e381fb12961dac03282571a0e19c486688750fba4a2a12bcdc70b3607ec4a5806505161dac2b88ce50ebe38d438085f082a307e42b6410f961e15c45854065821e095c1be8dc70186175403285f919ad043e6e3837d0186175404f806506ea159c23285fb0f6a1cac932915f021e12ec24091c10d2609ec28381508903027c3da80650da209ec2408507850a25720a8c46502a2499404f879512123d1c46885068d271b7c36b860d0d12264c457410f813e1ed42fd84650ee6128434986dd0dbe1b4436b82832696043c4c982b88e57185c7fe912103f207cc368905d0ee519de6788c228c131814430437d86fa030a2a9c1a304f236c21bec5530ea60df22a9c5530ba917e638a872a8aa719dc38a938718110df62ea837d04ae154c43786088aa7371c2a985f906ee159c418437d86fa1c4a395d3870e550df62ea86770e2a0df49c38b0e86fb17546e3837d06161c2447b8d25114221fa33bcdc70046126a1bec37d0ed517967ff87db215a0c2c1bb88af0f2a09e4172837112a605240e98a548aa7309c2b88c3a889b154c93b803486fb1c4c0018dc706fa32a4011814719ad0df6001844d179e19dc53e80130456179472687ad15c60df43ed826f14c119de226867715c511360018dc700461f0c0a38e1f1c6642ec2268c350fd2225a3e1cdc70046000c4e28c45028e019c1be8e1e83af074c0eb45fb82b6140c9a545e58bca2fb460b45e58ae23b021fec37705720ac404c83fc893733842b88d008923026c212849a814302842ff827b050a3c042128552883b109446e427785d61f0c13b42a980624d543ef846c83d30e949c141bd83d23912011c37700463d3452a81010379043e2c7926511a2157a011c10f037a008c0908540837b06f42ff88e3234e0e8c17b8034837b10742fd410f80460aa41bb858f013e068c0de91a7004617fc47186e50e4a01943a58491103e3f940878dc28047469c2c786e506ee1c94032809f27ae1794011892d050607d2154c09f0b1e00cc0188021083a2b4c8f086cc80cb163c3728ffd013e0ddc2ff8725234e0aa4317862d00ca4b0c0ab81f903e623d414180cf08be24b435b8eae855317fc47191a706ee0aa47a68a55020222e44578db5050a3f3a45cd1a70c5217ec1d142a98b1e1b940ab81f903e61e5447a8629050624444ca84ee80cb469c2ff809f0b1e0ddc372862f0c5a4b0c0ab81f903e623d425882a900ca496a3e9d2f50fb620fc85687d3206221e2450c22b1012273a438c71b06ee024c9d592ae80cf019c0898fff0fb61f748568805117a0d72033c58f013e0ddc7a681a303a6019a418c383013e20c440287dd0fe23ffc6c7931090634a4c87681d305ca29543ca814910e11f36336883082ff15d408a917903be05fa288c83b0a21156e3728a2882df09e40b78550896323b43dd41558ab641ea07cc171007203e403b805f09620b0c8a590f520fe1d940aa808b0a8611bc23645d783be15d42eb444f9bb6374c2278dd681eb1f3403e80f4913b2fdc434c00f17e120d61b991848f2f09142ec8d468e0b0c9c07e45d995f22d3c1188b9a89f3418c00941fb86ea1b943a38fbc81fb03f43338ca3000627cc66f85ce81fb328c607830b01fa05de1158d2481fb303c27c8ca501fa31444f981771546328c49b801324d217641bb81fb1a12324464c93230e12044c519887e8bb333545bc40fd89f232944f98ca30dca05dc55183750e8e3ef407e822b24d2303a27cc9f31946433443a87dd09f208ac8648c0e89f3)) (q (ReplayFast.packedGroup 6 0x1434467856b167d15b638a856d169a1a6c2858c1d16a915b62b88211201a15b47758b3e8adb1b942b68b128ae316242c285870afa291459c9023167e1144589456d94522914228853489af1c2c3868b5709ae2cfa2a9ca4516aa04542a9800311ee2c4a2b0c1150aea45aa2a9ca45067a2c0a2a3cccb16a914d629f8b3888270e0c209452b8dde41341c3822b18561d6a293c0032199149641b884104ad084e06c821289d317fc010842711be323c6da90891d6a0c36066846c83971b947fe41898df21b9c7598175a79e231a0b8d017116605c48ce8c8282e31c3c623405f80be0812082c231061a46f206acd1b0706320a035c5ad0e8a21640c4806b25c62f148d186fb02e21a1c06a85ad0e8a05d4082857d1182072c4e087210a4d06262d6857d10cd05d62d6857d096a12ec45f41058b5a01ac971857d020a05d445181291a060bf20bac06b25c64f8427d934903124f5c372866d0cfa34ca035d1a309d21bec03581750f1113061b38ed480d713a466784c100d513a62748eb88a13236400c90fc89d3070426b91310339136633780fc89af16b44ad85ad0afa45a443344d591b6268a269c573248112be77780128187030c01b449b8f6a13d43ef8101269512469519150829f053c191448180a23b1a23fd21f0c59104620887d088e70e344e6445d8d3a1d5a228c14d0fa510ae38092a687df1b946f2418b8d8a062a1dcc5d91e950df630288b0853b0a7419042ff8c5e108496d8664857b39ec620412ba28e04aa0f5c1eb26324aa2134c7470dca1aa481e88590dee09a214cc41101f909de9c1894e84e313b42024101809604040c3812484d341bc29a88b482d7204c0b5425789da22da123c58f06ee027c2a988ae8467020404186948433026415a41f587061ba20c5c9b5046226aa060c24501822e641b3818a818318e406086f50b56464438488750fba36e47ef41ab8b0e16240bc418b85fe171c48b8b4c81830bfc06082450bb20d9c7a1417583ea05c62d6889305c612ba0b5c7470602248c92e416188e60c7a0aacd8d145903e66ee8a091c3239541388dee81db381c31b40e19eda3e6c31e8f98811f0af43d8408b898e033a01ece13007a11fc1f7405f9a3e1502008d1130b7d00066f98071093605547b282471e3a11747b185cd094a08cc068807500be134c4158829105e1d943d580111a9e022c000803b03563cec6f98fdb1eae0b9c047401181c23b241238f1d002202dc0b4816d01f1017e22e8f6308fe017c7ae40e188ba3d8c0aa8f65048e3c742e684a50466034401c817503163d7402f923b0115017e008845d1ec602ec2378475229a3d82008c15500221b8422e8f630a86017c0b08f070ac21c8c2c080e11d2605b40b88f1d1d92039c0768f5702d6014402992731e760ae47ae829908fe2bb20b5c0110a86017c0b08f0701c23a4c0b88ec90206055417e8f7481c30554008854302c20bf4783805f02d2038478e816b1d92040c70b416180be05a400880b71bc1017e13b845d1ec605547b284a5002202dc2e681af00be3d6c0b08eed0b42212c84090551d9241946f9418b88fe48ec3d8405f82aa3d9422e8f6309223a4c02f8d4f0772086202fc1551eca06bc22e8f630b9a01d4252823301a21e943d788471066168c269872908ea3da47b0868b04d211443b7805f1ebd05860848349027d05566f9818b02c23d7406f8e93007a11747b1847f1c262044410876502a9062e2948f5e82c346946f9415581be3a4c0738f1d0ee23b2406880b70116095c0b4816d0a8603e60b08f06802311747b180d103163d7c2488e9300223d7423f837c802337cc0738f1d01d23d5c2488e9300ea11747b1818b1ebe128c02f801101a202ec024848108de11d47b083fb26be055421585431e0e147c0d48ec91ce603e483f8f6922961a2c4f244819be603a47ab84911d2611747b1818b1ebe128c11980d109023cec6bf881c890300441198d490a56148c371862713e50af615e876686fb135441682bda126384a12bc0d1016e1dc40458e9b06f9062e294801188ba3d8c7b280110b9a09da06dc52f0a4a192a008cf6503163d7c2488e9304ee01d402f845d1ec608cc06d801108ba3d8c25282331be603a47ab82bd1ea61204416909304ad00467b484d71eae03b478e805f046611747b184d90f0a20b441484e9108e1a8c00844e98466424ca0044d99e3a01d422e8f630466036a26bc07500be11747b182330586036c13bcf1d048f039c6f9418b9eca135c0c58f611be603a47ab82c3057a09dc7b4418b88ba3d8c25284d9105620843b2818b04333d5c0748df2831711747b18d4905820b0c15e8f5b1ed23d4c2488e9308ea207479d8219048e3d7402a8df301ce13a40c58f1c848f091c3d885430a8e05a472d8f0689d302ec05983f9006a11247fb864f12751366119845d1ec6034426984751d26038c26c8f5689af114424dce930923037c6f944818466117426c8f6288a311747b18f65094a08cc06880750a623bb402d81b90ede1dd4414854309a611bc23a849a86fb3b241be8f60846711747b180bb0166352424882331ece11446f98f5d01d2037c073804907f214a47ab8e931e3a112429885251eca17340d78eed00b6135c1618f690c9e253424044d788ba3d8c252807501a21d643ba846f08ea150c24dc5ed1ec112061608f5b0d52) (q (ReplayFast.packedGroup 6 0x22ca0e4d07b0f720f520afc69103b61a5202bc00b00120ae40af851b1dd2015a0afc4f30016181c00680a30dbe237c29f80090dce148407e8049039208140af41c985720f4c26f86851a51057e00584f30a42012429f8607001a028c0bc813b01fa1b7c46f8021001222cc131868f0392057a131d07b1fea0cec6e6413b801a002c051801b0a7e0c5c18a86df0e0200242bf8d23162e1f7c9bc8133181a41dc09b9309057224943a540a3803600246fc8099099e41dc43888231379002e29f800d062e0c5436f800909e604ec40d8ecf006a13dc00588f307f21a3c34a828302ca028c2c68df910e223f440f82a10322169413181f301160f74258892f154249cc336867d01fa2c847c8426392423b948e74191862e101c77281668147003418a8317001204ec767803509ee206c051415f82be06420e4cde71b55064633e844e82cb451c2298fd682bf35941b740a382f2402c31c8685087a366a005c00d062a0c5c004813b1d9e00d427b881b0a7e1b7c38084f30dce1f7c29093770e3605e47c2800b2016028c0af81650a7a096c2008f8682cb04f41a4833b07c9057e102836711663732051c95b10b217e2005c0fd00123e1418b8165062a3b3c01a86df0a5214b40f6868b02f21c04805800b0bde1cf49c585f8801707b425f82c50bb62b5c0e18d970146002c4ce413b801a1b7c119800d0dbe0c5418b813b039208ac29f8701001213cc37380350502057c30a81910a421c6c294852d03da12fc131862b216e0a9c16285db15ae070c71c866701fa365c47784fd13b90a9e380868305aa1aa41a34263862a09220c8c00d062a0c5c0c841c9801213cc2c693770392068a0afc13b001a0c5c18a86df001213cc17e815f0b1a4ddc40f81c991e60a9434a415f801a0c5418b815f032317ac124415f801a057c19d8315062e00d4140853f0a6242dc26f870482bf04ec0068315062e00d4140822b0dbe1c0427986e70a7a096c21a83f90802100c222868f0d2a1c6c1528d350d3e14fc380895b0e7e137c10283371cf211e45588ab509b20e2a09dc00d062e0c5436f870109e61b9c03f80350276072409e8ee504b60fe43ef9377032104ee0068315062e01fc01a815f0b1a4ae4124405f8e120a9c43a87dd0db50036006813b0f6617fc1958ef1008e0d9c340866d1c4d003609d832b0e02002427986e71d9e00342608894801b04ec006853f0f660cac00484f30c0e098c9bb805f103205e407e88b30c160d6c69684df1aed0d6e2ff85f884c70024767853f0bfe1b9c28d804f00921c944118a9f0d1a17e4004887111fa133a09dc7b30c1617fc306832b0e02002427986e706b600a400e813b0bd2098c340900b0b36203a1adc00d0a7e1ecc30585ff0c1a0cac279835b049242dc34080550c0e41dc026937702ca18b414f84df1a5a229407e462d8bfe19b4340860d00122a6c34690e509be05844dd8d8901fa22942948db68c37387407e435b801a14fc19587b30e02002427986e71d9e225430385ff0c1a098c340866d014a345c1a98a9b05721a248a3804f013217bc6ee87df01fa435c67e8b2f0cd62d3a1a9c0a51dd2152426f8e4e801b1ecc2ff860d06561c0400484f30dce00341ad853f0a3a18241e983c30022098c1a946098c1617fc3068009072a0144022804b02462a7c2fcc2050d0218221cac03523aa04921adc00909e61b9c8c28895024617e2006c32b0dce13cc3d9851d098204ec2ff860d0e020024006835b072a098a006c3c1001918261b390e50cda35bc4d245f9a30a110c4df8aa7024917c669480fc8b370d6c1e3859a898304ec18b802f0e0213046b945df9eee03f2169c6e50f160b4a1c5c6ed0e0621d443d87dd10c60e2c18e45d780061c222eac71b0e3a1e62287c307063903b632286f9126203b435889e88117070c0454217842e143a0efd0e10316077c0c945cd933639f22e3c8570bad10be217804f057116fe34c8bf08b5b04244b645ab8c0a191c2f6868e8b473ffc61c45a189ea1f7c2ac85648b3737740b04571a19230e22b6cb61001e2d9229dc8e70069028601180a08a2308d4191853b0a221f8a2a9c23502c1151e1b98460824f08ac08981270025135e3198e5f0d0510662ff862e83b3076408983f482c307640898419160605843f2887f1f4a2d5220ccb5516260764089800311ed0f7e20c81f083b32d5426b8b1303b20f7c387854700062c0c835878d204608ac00945478e1e2244384902310ea1da400944d7962614d42a38b5500061c2443a87dd0fe243241158127169a1bd412384d68a8f2d545818535028e2d3409384210456310486c453596aa076459c8065158500f6225803c84330ddc10c440b89e6102a293c1c10d4d016603e805883cb1d240f244cd8ad63c4a030c6ab00c1096e37e825a86df133457243058bfe404a178c6d70e6506460c882f085ab0b5432e42cd8c0a3d3a0f2c0b7059907665aa853f167226b41828b190a6a2d5c2a38b030232172448189010006149c43a87f11e8a2cfc8eb814916260dbc0ea8f1103ea0b240f281d91a4114d60358b3f16aa11dc29f8b391b4226b2182c53509ae162418244d78aa626b2182c56d09ae2d541828b4d0ab629145448b12860b15b4482800f0006166c182857116ae2834596459b801e000c2d5457180061d2448283731ff60c147da86d116ae) (ReplayFast.packedGroup 6 0xa6004801d0a7e163436091d30dce002c0ba86f909e600a402a8619232a049401a8121012306fc8e78921135227bc0c4874280ab007436086e7001605d429f800909e6024402a93768123048c0908101025e0e5202ac0290012007429f858d0d82474c373800b02ea1be4051830513921884086831907460a141584029803a1b9c37c84f30f2a008c6df8340803b1b9c005817500120074014918500aa1aa419582ef094200d40868103232a03d42f68d8700aa0cac00e800b0dce05d404880090052461430286a9094200d42d6810d232a03d417781030df217b429489ef094e14fc1028365060e108424682b91cf208ac8458d8d0bbe34944ce40f5a7321aa437c938d272a1a1202acde3001200a48c2801d00161b9c04881750a7e1be41b280550c424da407a80350212402c0b2851b1f4e1c947fa85c30e621a3c7e5846d084238aa0b2c53f09e6361c29084df0e361c147ac844881eb1b9c00581750df20024279808b02e2361a014c00b0dce024429f86f9001213cc07a81651bc605c41b2851b0e4a01543108029063101562ff8054805300a429f862125463e9c0848ff50b8a170c398834d280a1a44715829f00c505c67f5860d11cd0596172801d01221b9c00581750a7e1be400486a927321a5c1958605094209e414f82a1006a16b4086893b06ca08140b28d8d1cf227744c7903b131503d600e800b0dce02440ba853f0df2002407a862102e21aa49cc869709420a7c150803502ca16b4086893b06ca08146c68d871cf205e44ce4171801614fc3738175012203d400e86f9001213cc6f1836526d2361c29084df02be1c6c14f8f5902ca112438240f58bfe181402ac3ed0cda013e1b282051e66011e459801911850076048853f001613cc373801f003a0c646e1832b008e182430340478016007c00e83190dce02442798dc30bfe27cc1f6853f09be013c172804701ea05e402a819081eb31ec0b84047812213cc0238049008a010c1688520809f14fc00586e70122137c279801f003a0c646e183ed0012013c0238e0a809f1b9c279800b003e007418c8dc30bfe27cc07a804f03230d9470e40f58016002415c805506ca186a048c6e7001605d400487470c8a11849bc80f501da02dc17d846d1aca064404884e9057227cc02a804706c61a041f58dfb1c390646373800b02ea1914004874726f211842368d65089203d407682fb0a7e1be40c884df056a323c02189f31392136a0c8c19100121b9c07a80ed0e8e11849bc81250c8a1be4005846d006a359422481c30a7e13cc3738517281604240c441c39aca0bec75789f31392092415c816501ca136a0c8c00901ea1be4005836c81eb006c07a413b8e8e002423080a4826f1a141b18f90825f43fc15c41258066022a07ac02b234e0032045c60d01150386124821d01170a140af405fa0b20922025ca6f26ed00361248ece80171c0427986e7001a1b7c18a83170016012c02b808b010623cc01a853f08d6100423381250b1a017c85190c501c214f40e182c51ffa0d9c38240e186761c1202fc0e10096003418a83170116002c0418035080204946fc858d09e611ac0c8853f0dbe002437381a1054a0aac049869101ea017c2c98ee5025e3fd207ac701069e03d429e405f801a1b7c07084f30116012c18a8317010600d4200846b0322002c09280090b1a0684152869101260aac6fc853f00be04f4097c33b20ba0f843a5405f801a1b7c07084f30116012c18a8317010600d4200846b0322002c09280090b1a0684152869100ae23cc29f8467012613848a38df902260c1c380853d0e624304064805f06721c1202fc2a50d221a7c8a382ab045616341a8827f06ce2a1c3eb83b700be32dc2a48d0b0ba2214c3ee832080bf18d43c0805f1aee37d46d78dad1c1e0364a0683991c0a128c70440e189e6012c006831700160c540458083006a10040928df90b1a11ac0c884670a7e1b7c02b870100121b9c40d81370d220a0c097833b067214f415680e10542234c0d040e180120ae404984e106ce029431c8d170d061524070412f801204ec15c87830126033c1d4812f0e9504ee00482a103423d1c2938206826f020c004868b09be0ac454f92a30f06024c1d4874b014a04ea045c00b0a3e012c0068315062e1b7c34a8081006a07b422284470a7e1a3c00580570e02002427986e7024a163426f8d2b1ffa04dc33e89f3011605941b38e1c826f1b7c341862a81170c5c373801080af014c34a8081006a110c20d891080a7020c133404b8016014c028804b0a7e015c2c58f37093a117c4324057801a002c02980510dbe2114025812300ae05e4618853f09860c1c0898c7b2059015e00482b90a7e1b9c2bf9379093604cc432817902ee3bfc460400b801a0c5c18a86df0e02002427986e70a7e002c30388df0146015c045857f1a461f7c9bc813320ee04dc294817905722a7c43282fd21721a2c3a181778e9604ee2a4863907a61a147c8408b80ae003436f84f30016181c2f6868f0a7e028c46f8021060e08f426f808b0a9218e421e8ee08117000c0bb817880af003400586df11be13cc303853f00ae015402380fd09be1a144524057801a1b7c005802109e6181c09d815f0506028c00d853f001205e402b80910086013c290871b01fa0a840e4868f25061c04193833b066e14f40458d7707ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4c40a8ba7095d01c608c888680831b2c6c24001811601c40738f3301d23de405d80b9228e3aa46a9900b216e419400f80211e963b5c22480410c6a1d9c1069081000241541308ef9069614e4329408b80e2039c0758f91228e3aa47c59065234a3b5c7c48657011d01fe22580fc80f71bf48dc4079a28e0dcc77490b7057101de0f1831c80eb14fc67393a9188e197c0fe83750b121d2418589850a7e339c095813119f24a145a28e2f091212d40a492c300ea4e8c1bd821f05ca03c4492912516aa2e84136810480eb164c32f81fd0e9201d44ad8fff2746346c3ed837b0e5242b410f887926a6197c0fe83750b12261429f8ce7026233e49428b45091212d4492898d258636045d082931bdd01d65fb853f145a339c8a48cf900d6044468d40738b1e119424d85fb09ea095420d8e310a3227d4226822504f501a6089824680b7149439c88531c950166101836880af015c4ba855300b1015e02b898300b630ac384405b8456016603b807911fe24aa02bc92b10ea1fc43a6405584620582025c64924f90126307800f028e011c0038043172a012430789f30ae619d414b40498086051c5c18047028e003c3078006808f051c3078065008e336c9198057191232ec024404780b2015430789f300b2012c0a38019008619d41bf84150e121b1c43a887f10b61fc4404861d04562f4c5c18377008d01660a3805717963e9443a8bcb0e6e2c9202bc2010cea019414b404b801e012c6358147001e317c02ac60f19420092025c00f00ca051c62d8c6719b6313434c80498cea25a2023ce251835010e307803d007f0a2c060403d801e000c9c74039873a29ca003c007005214fc102400780160d7c0038029001614fc023400780863a0c0038029003a002c14580311e5e00e479580c7025a3ca201ccf2f01ae01d401c8f291b9a01a43b1877f0a6214a477492551dce3cc47918f2700b606ea01cc3f9222900c629f84de800f002c014853f06ca08140238ebd00863a0c0038f2b00623cb41f984a900720a2c26f8f2f01ae11d401f808c8063002c014853f008e08141b28043000e3cac74185050096012401893550f723ca401e8f2e8093002c014853f008e08141b28043000e3cac74184f30a0a01242908f29007a3cbc24380eb1b9901268be88f300923732025c4550a7e011c1b282050afe3e343ef847d081a45f44798991009205e46c687a7144a28744ff86990905001e014853f040a0074005828b0a6214a400384bd0bda10cc154832b0fbe45f418c40079dce3cc40dc8ebd01ee3a0c03a8f2d0956001c15780d101e249540758f231e4e36341608fe2800f3cb47738f3103723af407b805b1d0600e40038f2f01ae042c23a82bb011a1d9c840905f0272012c1d982c680970e441c28c62800f39e475e8f2f1e623a0c77d80071e59010e00583610a7e00a40058043040a011c6e64029805201cc02a858d001201640d1809f09e618649bb80910a7e002c02b804b257217f426f8dd900f61524711407b8bfa004c1528629026a14a4717815e809701542c6800900b2067c0f980730dfa068c04f84f326ee14fc00e800b00964d542d08403027e2ebc860868509c501ce2c680090a7e007437387250e9613cc02c93770b1a002402a86190346027c1828fa70dce1c94048819f0a7e0f7426f80730d06018c79f407380b214fc02a858d0012068c04f84df033e1b9c39283dd09e64ddc30c83051f4e024415286950ab218a42f84059805201542c6875d0a3e14fc00484f30c3201cc090801d00161b9c39282cd00b201fc26f80df13e601ec0518683114a14c4297852918aa2544045803480f7163429f851f00aa1d7403f86e7001213cc30c807307a601ea06fc12109e6002402a861900161b9c301862b006a0c6491e86828147002c00484f30dce1bf46ec831904362f0203fc09f0d9a13ba03dc53f00aa163426f83271c3a14a43418e2f0b5501ce8518fd701be068202bc00b06c50156005853f06c60154090807f0246069c37380090b1a1c940c3800b020e0074279874b00ae0ad434a8a9f1e0a0be40d8807b0dfa3fac12d4057803a1b9c004858d0e4a1d2c02a812100fe048c0d3818100161f2c14283e1063200d402b829f247a137c03180a502ed0156279937700aa107c27b802100161b9c03986fd139101ce039853f00aa13dc26f80090b1a13cc9bb80210122107c01980290016041c33e866d01fa028c0fc818305720be409b8fd504c21df459040a389be2c74546813681231f147eb80df034901ce279937700aa107c13f4055805213cc9bb858d0a7e002c083807f003a0024373805500e6028c21684df01220e8c3148627021a39fc1b18b770be1024600486130562060c3e587e080e713cc9bb858d0a7e007400580090dce0bec0398091085a1a1431c905906a502461b184df02ae0f0c0d28d8d0556277454680131f0611cc5174055805216343738f4d02ae13cc6df809f0046002488087948053163429f801d00121b9c931401d80160024373853f02ea00742c686c1005201540838091101a028c04f82a1060a4e64146815e81230154004801d0a7e163436091d30dce002c0ba86f909e6048c0908101072a26fc1428a9e80ab002400e853f0b1a1b048e986e7001605d437c84f30c32465402a8121072a26fc17b808a80ab163429f86f90121) (ReplayFast.packedGroup 6 0xee2000c747000201640e580cf026e161407085dd03ee07fc83685ff10b2227c75740e1800201640e580cf035608fc09b874706e6059407080e31dee0b52071d3d3019d038602c80010396033c2c2813702ca1a0c07083a11de61b942ff8d2f127e39ec097816e81c33ae4067c0cf01c602ec07040e38cce052c60340e180b200042ff813106e61b940b280631b6a239c0968e3a81a321d43ee8076819f033c2f783a1150a000402c81cb02ca1d1c8d386b100164e0c2ce40cf8e8e01642a38540817b1d1c41c858719e616c475c83c518c9016605e85ef0d620004134805900c6432c4ad83a1234e17fc37c86e50d0618ac23f81c50a6e0b4a05ec001017a09a403140c7915610dc56540bf971a22ac52c40bd800209a460380bb8456372403b40b38f1a298a03dc5fd00f6462c315405982ca00040098e6d20a2323a006d0f702bd00063a381e9000100160d08c8103490006006805900020dd43a380b30b1e1c9419f8363000902ce126800d81660032022c73f098e1cf2006c00102ca1d1c022800d043e185c49286af0a961cf41788740808b01641b1800103f20dd43a383e305f201140528ecf0b1e02ec06740b380b2000405981f9210e20d407640bb81763f0c82e86cf0da20342059c001017a026404f800d0166059405f80c681a31cec25f8fee818f049406840bd8002059405e858f018e066c052827f00a20382068c54b0069031e0008165017a163c94f80bf8bd2029205ec37508824d92006c375001902ce492818300010166000837502ca1d1c37d8a850742256c2f780b322ba07f450a8bc500b2249405f824c816700041ba80bd001a02f4000895b018e07cc2f781f908f602cc54289150d6623d433f80a509ca09fc84584310a5241c2063c0bd000217bc1d08a8506ea1d1c0cc805904ed02f605985d710fa215c43a87dd12b6164c00085ef07422a1437d837502ca1d1c126858f0036244c05e821f00b202fe2c78375222e05ac265809521de101a05ec06503a6174a059c5d710fa215c43a87dd12b6164c0008165016600a4126801b017a074c2e9856901d502f62f783a106ea1d1c0cc821f222e2624071843e816700041d083750e8e0ffc1f180b3017e444c09d830081074324207408182f208ac3ee802da19230fa00dd0e10ae1000600d802d0e8e0dcc23080010bde003c0cf866d00fb2b6c4558ce0805b059400085ef001e30b43a3801b06e603440cf866d02f208ac0c84001833e1a14016800102f201f48a2827f23423d04838407d8976456a022d1130df20efa000c02d033e19b400d83730d0a27cc3a3804507b2354c0588de700fa00041c783351249011600d802d06e6461402285e7097603bc8b186551261011600d802d008a256c2f18100808b067c02284c5086646847e886f9092a1c7c62a4045833e19b434289f306c60002019cf9d085d00b6022801b0d5e00b40bc803322262492019c19f0cda006c1b981650e8e0f9c1d0800f01a200ca016c6af00360114016874706e60164230807d124a033c1f380f31efa025c1d087350d16031c24b8f9d2766480a03ec373001901163a381e8805b1d1c00d837300b212ec022802d0b6e0e949ad86550e7d016616b8328808b12ec00d819f005a069c474874702ca006c1b9802d034e003c068819f0cda236c019c179045630b40c8402d8036067c336837306b2139c8c280e500660ae4007822b17de1c0c81f81868037067c00d89f30cb621a400d800f033e43641848bef03264ba40c5402b801e227456d833d1445006e0cf868502ca000c2eb86fb12b617bc43e869f10ae4f4c00d802b005a00cc3909353048a164c29180f91bda16cc87081df0ba500ce4ad83a10e8e01641f3402da7a60934016863b0a8100b612693d3005a402c8d280451b2100b64f9868500062a140cf84490002093400d93d30bde256c1d087471a6641c4291854105c2108c0628ebe80030004694402b849a4f4c00d802b003e00bc01983890a8100ae2f793d30036067c34282dd005600b436a86df150a008422485ef1bce1bec34a807d01d205aa03ece2b27ca41c2016c5ef07421d1c93e8ebe805717bc16b93d31bce006c54286fb033e1a140b2874720020b7461e86511a5a445ca0287f3095a41c200dd3d30bde256c1d0819f0d0a00ac040801b00fa020c12581790a5a148c05e8de7092e00b41a28694834f0dcc1d08bc503ca033c006c02b00360032068c0d11965067e3429385029506460bb889083132ec48bc8a7e830f43243c68bb083070dd43a389de830347d40bbc78d0b7e2f420bad0c9209d05c6032889082df502c757416582ca01ac2a041658e8e2814426413f81ba12940824139a02a004a09bc587042104d62eb88750006209c4678c32826309044718012825f403c6668318825b1b547fe87471aca15547ac848b2299015e02b82f28247015c83a40af80ae02ba08ec05726e5044602b8f968217015c3bc410980ae452a083c05721e9041602b87768207015c7dd41018016150207bc56f215a20fc0a6816f10f103d64408c7081e33c3466840eb8e8e07ec67a8a13167e010c9e38f39172237e466840e799a23c3456540df97224e3c67a40d7817202ec44740d188c22a02063c2b302f1028e12387ef1385024686490d91759023e13990c9042a0b2c1cd83e904b1023608e846c8117)) (q (ReplayFast.packedGroup 6 0x3c54055868b1ac643946a5863d0866356a071c6e5109102ae37286e7004a038c37686d1254634d46ae868f093e1adc2628d5f1ab60fcc0558703102221d4410883708b60fc421b8ce08157356c6af8e131a6602ac6ac40e38da21b9c01292a31e2a038c3738e0310ea19a44b080e51719038e33486ed117619a437380250cb219a436886e7004a4a8c78a80e301cb0a7c2a98d4681c719a436886ed0dce009438f871912c22e0c0618b911b4226da06fce9f02c1034636882328147176469c409381960f2a02dc59700b5024608980a2811f4364093817a811b07540e9838304f901de2ff81310bae21cc7d488750fba469c3728009180201dc115812c80ef17fc09891a71b6a004c27c80a10a7501be00e8024808f175c43a87dd21923f7a020c8ab14d900960378001002a04a41b38205037a3a1a00ac08d06ee00940378047002a160c020809100ee2fbc7b5851480ef009400a80910b06045c03b806f008e000402086f90e0e21d43ee808f01a2037c35880e304560adc04989bc81c7011c032818081bf49b43a186911e0a1b7410c85c12031034693685830d160a0c142874314ba0eac0e381c10f6d023e2c181170002158c37881590dba1efc347905d030e023c6e840918b760052047c22b022621c2046c04101dd01de4378014808300542ff804100ee11944e28eb500c501de00a80250bfe1be402080131d6a11a400086e500ee4dfc7f540778b7221ac1218319009a1b8c2ab855d0baa06da020c5ff004604c4009823f0b76063a00ac06f004a019400a804100ee008c009812504c208ac16a808d01a21c243838c410d7a10347d1408d984a2f748c94077808201bc012804700ca30b4047866700ee2214445885d107e20ec3778bef15fe2f8c12b88a880ef01bc0128047000231f40378025008e01dc43a8fa517e101de0478667008201bc012804700ca000403b880710ee3e945688aff17c614944544077808e30b4032808d00ed023e020806f004a011c616800100ca05c4384887510fe202403b8c7d011b02345f185bf0a4a2f42046c7f10fba0ddc4ea81770456389461f40778fba011c66d8c6b17b603e44ea8caa8083000406080250082199c6158f8f045613643c68bf480831c2443f880910ea1fc40008025008231ac07280e280831c2443f880910ea1fc43ee8025000201040748090808321d441b87dd004a10dc2068db5045601da00ac0250df202e406686b10082023c06f86e50bfe4ca475782db050e023439e858f11aa1c74029893b09fe1b8c08681a3002a43dc6da40df80021ac402080c1011f03342508283127a401c277895d115d010606680b900de139a012c0250082008c06f8c3d0002469c2ff806f0bae21fc404887d10ae21ec3e0887510821f74001832502d2019437c8727025e08ac75a857121920c7422a8465124e30145b786cb061e30bc0f584cd0aa216642ca81530a6a41fc175928d23d2023c1288108825f1b942eb8875106e04e431880c51d55037e2eb88750fba2e3404b8c2480830094000804118d6010c2eb887f101221d43ee8c25219227447ff4043971a010c6704041804a175c43a87f10fba01bc0328001008208ac06f812f1c2a30e403485a2825f00040378065004a0104115858f2646044c0778377013e20343ca40df8bae21d48878c39104e1b0c06080031d4101062eb88750fba000c2b890690bae21d43ee90c900063f7c18e8377013e0102012c06f0bae21d43ee8065004a08ac06f91f52192063206fc0ed234e17fc372822b048208fc2eb88750fba037a096c23f01bf0c74183859e804b04b4037806500260094097870f01bd04be79c89fc804b004c61c8c1b0006009461f412d80de336c096870f184904b62eb88750fba3094864822b002632b407ccbb919c1037e2eb887500ca209a04bd28b02c101be06f809700de03e43a285891f8600043c98c9706ca178207cc7450b1200043c98c9726d9037e04b806f06ee037c2c4891281bf2f1403580d703c101be07c812d025e00040358e9117ca037c6388b9121b23e943078237046221d4439887f185e1fc43f3880900dd04be035866709b23e3c67b412d9d720dec07c9169000211dc0968c6b17be339418484d91ca2282c64d8d7a825b15ac00084770e0e078c43a887f0fba1fc40388809063a27744e589b70faa27b207cc5d7000601ac00080f9025a04ec0978c708277175c001856b18d604be1058160825b492c5c640f981de03b404b8bc51d720e9c07c40ed8bae21d43ee8003002608ac07640f98b621d148d38f5909a903be00080c0816723149c78a80812f000404b80b306f2342406040b382f208ac03580f901de1f9443f85d7016503e60bc822b012e01ac75c819d05c642248b480f9057a394c5498c4481f3025c0bc822b1b9203b60ba9068812f03b45e287451eb23ae42d88009074e03e42c387611a12078446d80970bee08247f087a907f600ca07cc0ed02f2175c43a87dd045603ce8648229064503be8648c5881db03b4000879301de19b4284817a81df03b400c8bf081db03b407780010f26018c11590d881df00043c98c0681db00043c98063045603ac3f2887f17ea0e040b040eba192053a037d3010faa01bc81240e9972230bc5f287d518e103965ef8b8d0faa3092071d0d917bd038611583fc819f1c349074059848a) (q (ReplayFast.packedGroup 6 0xac013805700522e6201fc02b007d01c60029059230d017600286f909e6088a02bc02b004a01cc43987e710ea1f7402e86eb015e0a2c02b807117b632f4635405780e621fc40488730fce3ea443a87dd138e232c65c89eb0eda39348f6924f057e09ac02b40af804a0174375870b00e621d43ee80df02d221fc40488731f5202bc4e388cb1972281c4da89eb0eda39341dd921d11d606bc14d82ed05ce12cc07f8122815f1bac012807310fe202443987e710ea1f740388c6b17b64a5c478814122c101c6012807310ea1f740ae8da71761017601280ae805703f4015805d001e000403880af97e6289c6658ce280e30014007800100e621d43ee883701be0dd438586eb00e2281c4da8aab13f6163c721885d00ca1d2439240718dd601c400a8da101a501c6007800100e621d43ee80df02d221cc3f38fa90fe2150c03885c901c62f6c18480af1845038e08c80e281bf43f406f916114d6349a038c001001e01cc43a806500e2010a02ec53f113a03f4007802b00ba0054071800100e621f442b88730fce3ea443a88410dde0c2419980e71a2a03962cb885501c9039e3ee8e4d0fe234145c98c3926de21b442a82950a8a443a072c5690b2e4b7c9ba8a951e3e26041c98391269a134408e8109104a41fc3e3878f0a9a13c422c405d801e000403988750fba01747ff83f517610176000800f0a7e01cc43a87f110ee21cc2bf802b02261f7c02e80e706ea47dc0a480e51fba42448878c4281cb003c000854f01d2039450f8bd117ce15cc22e40e59832346422e405d8002003c039805d10e901ce74a93e680bb003c29f8001227e1f7403980e500ba21cc74a405d80ba39bc50f80e481d315b44368b6c81cf13d42bf817923120fda071c3f5113900ae071802a81cb2fcc56f833d144d038e07180290a81038e002925f000a1d241b9800f000203f428587252106161c0d580150456038c37580e5157a412c55740e5800a1d241b98725035608ac285800f1c422f6c31c90d881c72b7c67184111985037e8b08bda81a7003c67040d181fa028e33d8160811f03f426f918b1131022e94881608077433443f880910e63ea443a87f1257a359c0ea904121da07d40da82c901b212cc66e401581a2028c0458cf918e205845f280d301ea14ac01d8cfb01fa005433d808e81a733e401d8023002608ac86c867b01f903460518cf902c233d40a3843b270d028e0698cf50076028c67c85d710ea1f74011801304560342051cb9119f2175c43a87dd0145034e2a98cf90bae21d43ee80d1a19230ba045c08b19f2000467d80df185d022e0458c2e81974144061c5ff02be422418681b2811733d467c800119f6022c615822b039d022e002803b19ea156c2ff91a7018633e40008cfb219a02d443a822b106e02940458db50b9e04e461e8065081a1a0c027805516be2e1c24987ec818733e401d8023002608ac0008cfb039e30ba027d0cd10ea1fc48ba804f26dd02be379838d1d9a21b439680fb0661024604885e48157105407e406d8c1e030201dc06d19f200ec2eb88750fba2e44051c161251630ba044d1a7011101b601d800b00d9022660085ff09e6162c453838880db039c67c404f8d3e0df201dc03b19f2006467a403b99f22f94565803b0ffe30aa01dc08f01e1009e192801918fa0c9401d8635004e009483e853f0cfa013a013c3250032009c68a403b804e00ec204803b0cce0c940a5936c80770c9400c86ef0e0621d43ee803b15b245e4510403b864a1bbc00c870310ea1fc43ee803b273209e47cf805d8312277201dc3250dde006438188750fba009c56f9179144d009e1928019004e0174044838700da23c406c86ef03b225c46ff826f05d20c4401d4089a49e01b640388771f49017601383870dde1c0c1d78d9910e621fc3f3880907760b0c259838711e206bc06c86a51002213c085811100ba0cb2013c089064a00641c386350dde19b40ec897115b61c0c1d78d9904a621cc3508d7b0fce06bc0ee80af004e0cb4840806c811318d4377866d257d01b61898e4080771fac1aa832f09661a940d7884f0209001605580890076001438f86e50e421b9c85b914702560ae446c806d014502ae0e6803a811300ec0e6803b0e3e1c8437390b702560a3c0bc406d8dce04a2022c1610dea0f3201dd3b5011234ca002c06d0d9e00ec00286d1276a14c4330403b80da011401d80050d9e1b541ab83c7274901b69da8045049e00ec172806d07b20d0c0448d451a7e02ac51681610bae21ec3e0827481571c7c3908719028234cc7ec815081131b9431c406d8dca19e2022c6e50d0a18e41e4403b8dca1a1431c80c2800b1b9433f86e50cda03946a983d91a8a0f1c6ab81ad0156345c368871901d20a2c17c800501964e0c2fa8f151a6a358c872806d01c6352c69b8d4700ba18f401d80d31ab6100402286a11a35011616780cb1f62042c237885108da150c2de85a71ac1001607280ab01d20be41458d5307b235141e38d57035a034438f86d10d9e1c8438c8925093e011478a813321ca01b40718d4b1a6e00146a3805d059600ec0698163020e35043b2816d011103a6372879681cb1b9433680c386ce354a055c0ab274e039468e86d10dce009438f87190c8621d441b8ce50ffa331407e80c3244a33da072c0ab0dca3442055c6e50cda1b4437380252546) (ReplayFast.packedGroup 6 0x1ee08380c080c3175c43a87dd003501363028015004a175c002800f0099012e025860501c6376437f80a10c0a001400a84eb0256014e01285d7001e32ec026c4051a29012e30280e31bb203a437f80a1003e23b400483db024a0a0c07d804b0b12045c05b8099060608bc15c404b8bae21d43ee8005001e05e411590fd0645007e002800d849a0302002c605234e013c37f8c01000a004c0068dd901ce028407183a31de6057c84690f701e204b2006c04f000a0c1c2eb88750fba004c115831c800b013c00685d710ea1f743028053003e10940988139009a08ac104850f000a01842c386ff234e181405080e501b622d402582df00f64e92078c6050d5a097c6be40e589ba1bfc09e85390f7622d2029c04f001a00142c391a7180218140a080531b6a13e43c5811d011e00d2029c0051802469c302862901ca0c5406280531cc903968d38587000a30040a086ff0c0a0284085808f821a0b7c36c807b82120d9a002c6ff234e18142e78d2f08fe0012006d1a7009e300437f8605001a173c697847f0bd601ec002c2d30f160974002407b8dfe023c072833900f5003602781350026003412080f120ee019407640f1826a004c00682410042007c02786ff0c0a42340af82dd1169003609a8013009e1814080813b01e200320a0c64904ba065a09ac04f026a150209dd05109f104d62058088826743244ee410383de4c8c61c40f18c4a44e482880de81c316e4828894881b3433443a87f10fba02d4034889a81af4a2c5cc408d801e30fa041c0250b1a4b6c17f84d70c461a0c82884f3114e03c2039c00b009d01268ca8014807b0c6c00a40198562124415b401780be0292007c00f007a00a400c8141001f494c00b8083007a0124007802502660a2c6c58bd31992251462f8703070e21d4439887f075e36643f887e7101212cc60d931d26024a4c7cf90ed0352084a00bc08d01ae020c0078025177a494c041800f18d60094039887510e621fc43b87f11f5220243fc83bb002a0b946748019007a1bac2099041002e164c07040d7984a023634c84170aee494c35d40838006023445680830266306a041c03d01ae03642eb88750fba04cc081889b0105040e2eb910f10e903662b380bf00c9035e387808d0bae21d43ee80250266035c23888270aee432411a8b3081af023400188ad0bae21fc40488731f5221d43ee8133007a0a2c62f9041252643b40fa84b301b206bc16189451b72040a046c133195a04cc81580250bae21d42f98827270e4aac00185d710ea1f743f880d7007a00942f98bb919b6045c63581332056209c9c383770ace023459d40d7826605e4115800322ad02de05b80d6818f031c1044133828e000c099822b01fa175c43a91f3082a1f74864803d00163092099c13b026a00f411681328283002c01e413b807a002c0a34135807a049c080814682670f3c0a385d710ea154c33140a38a7e3bac059406d86ea163c051403d807a01b400785d710ea1f7437a90c916dd04be2af8014807b00f4036412d803e0084144815e8167000c05981348257009400a85d710ee1e8c09a8c610ad64f1c5924091952608ac0484129812208ac86487db0fc620fc41d8256824f161c05f402b8bae00aa091c11b171901a68648fff045601a2035c06b002900160028dc4823f00147e140db800a036a008c0050021047600287ec822f001492f4111800a4702086c005250d042e0028e2c821300141e04107800a28a2058c005016104160028ffc81ff001439740fb800a167a07cc005078503d60028b7681e300144a640ef800a0f42074c00524dd039e002921081cb00141eb40e3800a3b8a06fc00511b9034e0028e6a818f00143bd40bf800a3a5a05dc00502ad02be0028fea8147001439240a1800a1b8a02bc7cf1a15013e07e802b014602ea020c0052272090c341821b133100ae02b8015005636d420685ff095e30ac0548bdf009e00ac61585ff095e03f46da840d00ae0054054807310fa215c4398fa910ea21043ee80410142336c4aa80e502f5028637580130bfe12bc6da858f1856156c6358d93070e1db434f8d7b0b263abc0e98485091a17dc88381f0809f00ac61585ff095e36d42068057002a02a40274073804a43342c8870280af00ac2ff84af004a004c2e7827b08ca01040118f81044a13ec00287730c821462027c02519d101060158c2b0bfe12bc020802524b21c0c4398fa910ea20dc3ee85ff095e00946da840d234e004c615804f15822b9c06380a1017e46a40b0404f985617fc2578025115633a4031804f184901060208bde807f160400a402b804e012407e8675005600fc0a3842900e6433443a883700ae10544669225015e005202bc0fd004e19d403990cd10e63ea443a87f110b6051c01f805701a62f2c77e84131755034e07e80270cea01cc86688730fce21d43ee80570092172400c8169070e1bac726916104764a5c3ad811f1af501ce01f8027028e009402b80fd0cea0064384887510fe1fc4404807317c232bc9c79157171e08ac1bb8e25185101ce3ee8e5d17ae369c5004057804e012429f80fd004e00ac63584150092015c03580730cea051c21488bb18c602be0358365075a2ea47bf40738dd61bbc5e1405781fa009c33a802b002a00fc0128c6b244a20ec43e90cd20e62f0a01fc0270a7e0122013cbf1007e)))) (q (q (ReplayFast.packedGroup 6 0x2a603280130002018400d830b001e04643088ed8814b078c18f40a38aee0a6428940a18a7e041c1e7409f813618e42fe804c803301dc00c409d810604ba025c2350001006602580188137026c0b0402f813200fc7c08015025e00bc9ab409b8ce603f200ac565002902662328014812b11ac00a40938b520052047c501002902362818014810715fc00a408189f6005203ec2d901f901ee437801480ef01ec29f807680f7004c2bc802680ef00942ba802680bf02bc02f40758b76005200cd1ff003101ce0ad801480030004689406f80023bd202bc00100ad0166000805880db000403a406380020552030c0011459014e00080d4809f0004231404d8002345a025c0010d71011e0008548808700047fc403b800231ea01cc0011c9100de0009294806700044c2402d8002320a015c001198d009e0008ae4804b0004685401f8002346a00dc001188d00660008b64802f000457440138002339a008d179022a4c7a007c1191ad10036000888d145900160008bf680072e84000c00100e60042000c001001a000c00b8011000a008c009822b016a3092006c003189500060028011002e008c009822b0002312486487e510fe00040064003809e175c43a87dd0006141400280170022008c009822b004a3ce40994005803200440008017000a003c3368d1501b230fa00cc01b002a007c00c8027000a003c3368c3f18fa0e0c4af4019802e162400c402780220a2c0028161001e33fc4b18c3918ea19c43af8d67016a2f9c107803a803f003c0008d148037005c2c18019801e005c0088377000200143368d15187e31f4321838303aa075c43a4011803600040028c070c8621d43ee8063045600440b090c903c646f45b740118002003c00c854f0022175c43a87dd002e0584060810700ca209c06b8fde803300440008017000a469c2ff8063030a06cc00f858f187a141c22f85b900320dd40369039103e026c04a90f9018a00e478a80c902ce107478b4019800a17fc00c800500c6000400f8c3d0bfe06148d380c521ee4ca478a82e30855007e000800500c6032c000800500c606cc2ff801f234e11ac06f40258002293c05a839e803f00142ff80198d0611fa008c001002e001400c8021003617fc2578ed30022030a00cc01b234e17fc07084ae8003005c000802500de013c37d8019018217fc257808320a243dc3e4815e803301bc00080c1009e01bc012801701063b4c27440178032013c00580168033013c0b080fd0cf6007c0028683003234bc3c4840d002a02a40134019803205e41158005004a009c015864310ea1f74864810280570014012801902f208ac61b81cf2009009e002801902f208ac64380250c8621d48b68c2480330014341816101fa19ec00f85ff002e001469785cf083210341158025006e190c00a887501521f7493380770031007e0078027002e002c0164017802e006e122802b10ea1f740b0800f17324a2c61f4017800a05842ff80170462006c008804f0bae21d43ee90c918362a0c2bd80ec8037058400b823101e61f9443f8025001b001400640199c9a03aa00bc5ff000a058400b8063173e2964008822b0702048c4b9401782f208ac0028161173e29641c088750fba0c8c08a89b680231a0c317400d81a2190a002c005001e009c00b9169000a00440068005002e00cc4768011062e0c1c2eb88750fe21f74302801b011a0c7418f822b022602940bc81ab06ee006440f8279050602641b880c50292024c47680b70c0a223c3dd8f0e8037005c01988ed00220c5c18a83070dc2175c43a87dd0afa02fc18e822b02f2047c2d78b1b06ee0c7418f822b02260f7a008c0330dc2000c0028605001e00442868d14802300cc00b801f024e161c18b86e10dfe001400d809f06ee08b4008881e8037001400d802d800600b200fc005001e00cc18a801700360c1c2eb88750fba18147c080c108ca041c0598047063e1b2408d8192803714fc00bc033062e0c5418385d710e63ea443a88410fba00143028161002e08cc080801b1f02030432884650002005400f864d04e2010c2c584231b5100b6007807c803f003c8de8b9c802f001400685d710ea1f74002800f002e0294115802c802f00cc002800f0bae21d400b801f0a9e02041bb83070fe21f743028c3f0e96209c6fc8111002a4324115801904f20dac4a184ed00a5007e01985d710ea001400788ed062e0c5418386e1004a4e646b28279009630fc040858d0fe21f741b881490c323ffc47985ca802f00cc18b8315060e1b842eb88750fe20014302800f0ace01948508e571a32005c02f801f06ee37e400c874b04f23fa41b881490c31012e151837702f100ce025804d00c2002430280e3002a376401280e90dfe028427585d710ea20dc3ee8005001e00cc03d858f013e207c08985a303ce1014671407b804a21cc7d4887510821f740078add0c9a336c567811b0b45018630282330172032414184388067012c02680090c0a1bfc09382331bb20094074800500664a9c12e80fb013a1a1403088db1fc208244c880190c0a03d48d94061827a35ca019c605024e161c004823301ce37641d8910b00c20a1407d809d0066031a030c0090c0a1bfc050801915360ad410b808e809b012c30280051bb2038c37f80a109d6013403080250bae21d43ee8005001e01ec05184b71fbd) (q (ReplayFast.packedGroup 5 0x1182008c011008a010c0058365002e00dc1d6853f102e06f4793401780160d9402080010a7e007440b81bd1a863c6401c80188023018401880450016004429f8d87022602943f180270b8e0092008c53f008600c4242848f081a018402280770b16010400584f300960d6430980490e161c34002809d002a01d40a4801700de0042025c043008a1e447e68031090a123c206804100c2162c00584f3097212ec09786370e1a012400482b906c61a1407c8e1b1e663e4c7ca872900dd012603b8001007200647f840458062162c0218041005201240228107091e12140259163019a12ec113404b86ea1fec0d24045808200a42798dbf0b6a0112024c04100520302018c03100870104021804b02c1010e0208048803308e400c403b8076010600583630082010c2798521084e14fc486804709be402c7114043808214fc486804709be002c02190b706c6388a021c043008224340154043809e010c02680410106243429f800b000a00940288003003a007c110801a80a3011c26f808700aa3a3a027c58d004d01366da80410e46163438d890d0016109c0538e67072e4ef400e83b4808701042c6853f121a013a020c51d0016013421080411a621804056804306c63e2c7c48e2700fe4f847c84043809a0104210809f0c5501060218041201213cc1f7868280830134021805109e600a4090804105fd013628f8c410a7e011c26f84f300e60484026804300a200840208f9080e7010c240804d8086002c2798029201241941b183ef009a1a0c04d8e2680e30014012817f004d013e00584df008e0d9410281bd1e5d010e28f8db480430d8c005c02100861c0400584f3103602bc12140218086109c0108701001613cc2ff8089103634bc07f90590d06020c3a787d908ae050a024c6851ea1010e021800b20ca011602282450c721a146f640438a7e002c01c800109e600cc0018025009e1fcc024801f0e16010c290840d0dea134c920802b00ee36fc13280d30f9a006a021c53f0016010a024c00b0a7e0124021c58b0085012629f8025009e01242b4870d0002002c6d18002809f14fc012800b000600e4000870109e6052402786f500e6020c03a852100e2187c4ad812f00c21e7c403802d0ab2158481b8f55004e0dec172873f0e861d443458d6c80e7000400586f50a7e009401c8569016d013e0a4853f004a002c01c8001003e013c2cb85690dea0252027c01f0e1614fc0058003006600042798083248201dc02780731b7e13dc1c44043809e010c0018161046202de549801a812b1c3438b8d9f019d01661b18058811f023c04a8014816b1c9c00d805300ce00b2059cd690035) (ReplayFast.packedGroup 4 0x5400d4011802207ec00d80230026000c00f855b004a002c00c896f08aa06cc6da840d086e20f43f280968033210c80f8096801717fc04c803d0f7a3e0400581d08023006c01680110032007a008c0230706000c010829b052a00448764021832a0a4435a400b844a002a00ec081005d005600a8451007d00562ff88e325ea11443ed8099215a1a5413c828510f205240478015011a00d200cc0610026046400b801b1ffe1f8c41d920100f5005e00d802b0616005c18f87e3107600140518012802f0014009811900c100463f7835c801702041f740078292026400a4005808218e429f8017005201dc008822b0082000401080050076137c0238d5110bd001600280170052004402088831b0d001600583630a3e001c00b8005003201e403140198082004428d84f30a66017a002c00b0082000400b8007003a00a4206853f0022146c030822b23e6214c3c383b70516074c8a2879101de02ec0a28e231c1a386c06e82c1000a007c02b82f507261d5409f4007800e005a008c0410002002c00884c9006214fc00e80470b160064206849d228e017403e40318a7e005c01480110992002c023858b00c2009c0028025003e01c48bc80850fc6126442b8b4b0131006600185cd0009005e020800b0d0a0162003c041000e002400e853f0e96))) (q (ReplayFast.packedGroup 3 0x4c004800700072a4c02a8002801b00b43938013000e006c029800d005615dc007c00f00c1003600d80670116000a004c0650ad601aa003c0170022002400980390036049c0128015004e4bd43f187a100c200342b0803f0102001a00ac009002200e42c78105003e0004093802500261c5403080a90232016c0b085110132043a004c02d002200e400980010e220054013863f100a00241de81dd00c1002601380090036014c058807b037a05ca00ac011007200b40098715016a006c00f812900f50046008802700261c541e780150006006c2ff830b003a13b40a680f70f361f6c14e817c802b004401380130066) (q (ReplayFast.packedGroup 2 0x2a4a001c007001e006c00480650046000a004c00f001200342ad80090026009c00d8137014200cc7ff87db017a002c27680f6801b000400480a10026006c006806d012602ac52f400f802600ac2bb8007001e006a004c009001b0f3c03b8007016500260038013005a003400f80170012006c048800d003e) (ReplayFast.packedGroup 1 0x50036004c00080270e1e001c544400180361c3c0048065001e001c38b87e50fee01a400480030002006c03280070dea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35125 : (runProg 6 (evenMask 217) (s35125,get4 s35125 0) p35125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h76 h84 h90 h93 h100 h107 h108 h117 h118 h120 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35125 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z805 u76 76),(R Z4858 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5511 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R Z6818 u4 4),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u53 53),(R Z4974 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1940,(R (R Z5644 u56 56) u120 120),Z1940,Z1940⟩,⟨(R (R (R Z2716 u84 84) u100 100) u124 124),Z6927,(R (R (R Z2716 u84 84) u100 100) u124 124),(R (R (R Z2716 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5097 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R (R Z5840 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7301,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z679,(R (R (R Z4722 u56 56) u120 120) u124 124),Z679,Z679⟩,⟨Z1556,Z5262,Z1556,Z1556⟩,⟨(R u126 Z2382 126),(R Z6730 u4 4),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,(R Z7735 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z4889 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,(R Z5544 u93 93),Z1755,Z1755⟩,⟨(R Z2586 u58 58),(R (R Z6842 u4 4) u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨Z294,Z3931,Z294,Z294⟩,⟨Z1105,(R Z4995 u100 100),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2842,(R Z6992 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z473,(R (R Z4374 u93 93) u100 100),Z473,Z473⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5136 u84 84) u100 100) u124 124),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2187,(R Z5959 u4 4),Z2187,Z2187⟩,⟨(R u126 Z3206 126),Z7428,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z702,(R (R Z4751 u76 76) u84 84),Z702,Z702⟩,⟨Z1586,(R (R (R Z5310 u56 56) u120 120) u124 124),Z1586,Z1586⟩,⟨(R Z2423 u43 43),(R Z6749 u4 4),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R Z4914 u84 84),Z909,Z909⟩,⟨(R Z1790 u43 43),(R (R Z5575 u93 93) u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2640,(R Z6866 u4 4),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z326 71),(R Z4006 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R (R Z5018 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R (R Z5740 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),Z7075,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z547,Z4528,Z547,Z547⟩,⟨Z1374,(R Z5171 u84 84),Z1374,Z1374⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z6286,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨(R Z3261 u125 125),Z7510,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4802 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1633,(R Z5441 u124 124),Z1633,Z1633⟩,⟨Z2443,(R Z6774 u4 4),Z2443,Z2443⟩,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3782,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),(R Z4954 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,(R Z5606 u124 124),Z1902,Z1902⟩,⟨Z2663,Z6889,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z362 71),Z4081,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R (R Z5048 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u100 100),(R (R Z5776 u56 56) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2963 121),Z7165,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z647,(R (R Z4640 u56 56) u120 120),Z647,Z647⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5216,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2344 u125 125),Z6702,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3341,(R Z7591 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z772,(R (R Z4825 u76 76) u93 93),Z772,Z772⟩,⟨Z1653,Z5472,Z1653,Z1653⟩,⟨(R u108 Z2486 108),(R Z6795 u4 4),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3619,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z810 u76 76),(R Z4863 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5520 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6824 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨(R Z1070 u93 93),(R Z4979 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1954,(R Z5656 u100 100),Z1954,Z1954⟩,⟨(R u117 Z2758 117),Z6940,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4210,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5104 u84 84) u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2154,Z5846,Z2154,Z2154⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7326,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z684,(R (R Z4733 u76 76) u84 84),Z684,Z684⟩,⟨Z1562,Z5270,Z1562,Z1562⟩,⟨(R u126 Z2390 126),(R Z6735 u4 4),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3434,(R Z7746 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,(R (R (R Z4895 u56 56) u76 76) u120 120),Z859,Z859⟩,⟨(R Z1759 u100 100),(R Z5550 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2602,(R (R Z6847 u4 4) u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z304 7),(R Z3973 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1113,Z5002,Z1113,Z1113⟩,⟨(R u7 Z1990 7),Z5710,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2862 117),(R Z6999 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4410 u56 56) u93 93) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1358,(R Z5141 u84 84),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6002 u4 4),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3231,(R Z7445 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4761 u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1598,(R Z5420 u93 93),Z1598,Z1598⟩,⟨(R u107 Z2428 107),(R Z6753 u4 4),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4922,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1814 u100 100),(R (R (R Z5585 u56 56) u93 93) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2646,(R Z6872 u4 4),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z330 71),(R Z4022 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),Z5030,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R (R Z5751 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2946 57),(R Z7097 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R Z4546 u124 124),Z599,Z599⟩,⟨Z1379,(R Z5177 u84 84),Z1379,Z1379⟩,⟨Z2313,(R Z6410 u28 28),Z2313,Z2313⟩,⟨(R u126 Z3306 126),(R Z7525 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4808 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,(R Z5453 u100 100),Z1638,Z1638⟩,⟨Z2454,(R Z6780 u4 4),Z2454,Z2454⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3824,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z969,Z4959,Z969,Z969⟩,⟨(R u117 Z1911 117),Z5611,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2668,Z6893,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z366 71),Z4092,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1187,(R Z5056 u124 124),Z1187,Z1187⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5787 u56 56) u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3018,Z7196,Z3018,Z3018⟩⟩,⟨⟨Z652,(R (R Z4662 u56 56) u120 120),Z652,Z652⟩,⟨Z1461,(R Z5222 u93 93),Z1461,Z1461⟩,⟨(R u62 Z2351 62),(R Z6715 u4 4),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,(R Z7596 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z777,(R Z4831 u76 76),Z777,Z777⟩,⟨Z1657,(R (R Z5491 u56 56) u120 120),Z1657,Z1657⟩,⟨(R u108 Z2491 108),(R Z6801 u4 4),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z821 1),(R Z4878 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1723,(R (R Z5531 u93 93) u100 100),Z1723,Z1723⟩,⟨Z2572,(R Z6832 u4 4),Z2572,Z2572⟩⟩,⟨⟨Z285,Z3879,Z285,Z285⟩,⟨Z1080,Z4984,Z1080,Z1080⟩,⟨Z1965,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1965,Z1965⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6957,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z436,(R Z4322 u100 100),Z436,Z436⟩,⟨(R u57 Z1248 57),(R (R Z5109 u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2161 u58 58),(R (R Z5854 u56 56) u120 120),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 Z3181 62),(R Z7356 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z690,(R (R Z4739 u76 76) u100 100),Z690,Z690⟩,⟨Z1571,(R (R Z5289 u56 56) u120 120),Z1571,Z1571⟩,⟨Z2396,(R Z6740 u4 4),Z2396,Z2396⟩,⟨Z3443,(R Z7761 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z875 26),(R Z4904 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1763,(R (R Z5564 u93 93) u124 124),Z1763,Z1763⟩,⟨(R Z2611 u118 118),(R Z6851 u4 4),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3978 u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u118 118),Z5007,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1996 7),Z5725,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2866 117),Z7047,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z499,(R (R Z4458 u56 56) u120 120),Z499,Z499⟩,⟨(R Z1364 u28 28),(R Z5147 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6010 u4 4),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3245,(R Z7450 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4770 u76 76) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1603 u93 93),(R Z5425 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u107 Z2433 107),(R Z6758 u4 4),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,Z4929,Z924,Z924⟩,⟨Z1830,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1830,Z1830⟩,⟨Z2652,(R Z6877 u4 4),Z2652,Z2652⟩⟩,⟨⟨Z334,(R Z4032 u76 76),Z334,Z334⟩,⟨(R u71 Z1158 71),Z5037,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,(R (R Z5765 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u121 Z2951 121),(R Z7128 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z618,Z4568,Z618,Z618⟩,⟨Z1388,(R Z5182 u84 84),Z1388,Z1388⟩,⟨Z2320,(R Z6551 u28 28),Z2320,Z2320⟩,⟨Z3322,Z7559,Z3322,Z3322⟩⟩,⟨⟨Z754,(R (R Z4813 u76 76) u93 93),Z754,Z754⟩,⟨Z1642,Z5458,Z1642,Z1642⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6785 u4 4),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3854,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z983,Z4965,Z983,Z983⟩,⟨Z1925,(R (R Z5629 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2675,Z6898,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z370 71),Z4100,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1203,(R Z5065 u84 84),Z1203,Z1203⟩,⟨(R u57 Z2100 57),(R (R Z5820 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3029 57),Z7232,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z657,(R (R Z4681 u56 56) u120 120),Z657,Z657⟩,⟨(R Z1472 u30 30),(R Z5234 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2360 62),(R Z6719 u4 4),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z7641,Z3384,Z3384⟩⟩,⟨⟨Z782,(R Z4837 u76 76),Z782,Z782⟩,⟨(R u1 Z1666 1),(R (R Z5496 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2498 108),(R Z6807 u4 4),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z4884 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R Z5536 u93 93),Z1734,Z1734⟩,⟨(R Z2581 u58 58),(R Z6838 u4 4),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,⟨Z1088,(R Z4989 u124 124),Z1088,Z1088⟩,⟨(R Z1974 u118 118),(R (R (R Z5690 u56 56) u100 100) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u62 Z2789 62),Z6976,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u26 Z456 26),Z4344,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2171,(R (R Z5867 u56 56) u120 120),Z2171,Z2171⟩,⟨(R u126 Z3200 126),(R Z7401 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z696,(R Z4746 u76 76),Z696,Z696⟩,⟨Z1578,(R (R Z5300 u56 56) u120 120),Z1578,Z1578⟩,⟨Z2405,(R Z6745 u4 4),Z2405,Z2405⟩,⟨Z3449,Z7825,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z882 26),(R (R Z4909 u84 84) u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1771,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1771,Z1771⟩,⟨Z2620,(R Z6860 u4 4),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3996 u76 76) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u118 118),Z5013,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2012 71),Z5732,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2938 57),Z7062,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4506 u100 100) u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1369,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1369,Z1369⟩,⟨(R u107 Z2230 107),Z6114,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3257,Z7474,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4782 u76 76) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R Z5431 u100 100),Z1614,Z1614⟩,⟨(R u107 Z2438 107),(R Z6764 u4 4),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z943,(R (R Z4934 u56 56) u120 120),Z943,Z943⟩,⟨(R Z1894 u53 53),Z5600,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2659,Z6885,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z342 7),Z4054,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5042,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u56 56),Z5769,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2956 121),(R Z7136 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,(R (R Z4580 u56 56) u120 120),Z629,Z629⟩,⟨Z1392,(R Z5208 u93 93),Z1392,Z1392⟩,⟨Z2334,Z6622,Z2334,Z2334⟩,⟨Z3328,Z7582,Z3328,Z3328⟩⟩,⟨⟨Z764,(R (R Z4819 u76 76) u93 93),Z764,Z764⟩,⟨Z1649,Z5466,Z1649,Z1649⟩,⟨(R u108 Z2481 108),(R Z6790 u4 4),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z4969 u93 93),Z1023,Z1023⟩,⟨Z1931,(R Z5636 u124 124),Z1931,Z1931⟩,⟨Z2682,(R Z6922 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u1 Z392 1),(R Z4124 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R (R Z5071 u84 84) u124 124),Z1210,Z1210⟩,⟨(R u121 Z2119 121),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7255 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4698 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5255 u56 56) u100 100) u120 120),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 Z2367 62),(R Z6724 u4 4),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,(R Z7695 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z798,(R (R (R Z4847 u76 76) u100 100) u124 124),Z798,Z798⟩,⟨(R u65 Z1689 65),(R (R Z5507 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z6812 u4 4),Z2507,Z2507⟩,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z806 u76 76),(R Z4860 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5514 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R (R Z6819 u4 4) u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1053 117),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1945,(R (R (R Z5650 u56 56) u120 120) u124 124),Z1945,Z1945⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R Z6936 u28 28),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5099 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z5841 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7302,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z680,(R (R (R Z4723 u56 56) u120 120) u124 124),Z680,Z680⟩,⟨Z1557,(R (R Z5265 u56 56) u120 120),Z1557,Z1557⟩,⟨(R u126 Z2384 126),(R Z6731 u4 4),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3428,(R Z7736 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,(R Z5545 u93 93),Z1756,Z1756⟩,⟨Z2589,(R (R Z6843 u4 4) u28 28),Z2589,Z2589⟩⟩,⟨⟨Z295,Z3947,Z295,Z295⟩,⟨Z1107,(R (R (R Z4999 u56 56) u100 100) u120 120),Z1107,Z1107⟩,⟨(R u7 Z1984 7),(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2843,(R Z6993 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z484,(R Z4378 u93 93),Z484,Z484⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5137 u84 84) u100 100),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5962 u4 4),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3209 126),(R Z7434 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z703,(R (R (R Z4754 u76 76) u84 84) u93 93),Z703,Z703⟩,⟨Z1588,(R (R Z5311 u56 56) u120 120),Z1588,Z1588⟩,⟨Z2425,(R Z6750 u4 4),Z2425,Z2425⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4915 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1791 u43 43),(R Z5576 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2642,(R Z6867 u4 4),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z327 71),(R Z4010 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5019 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z5742,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2943 57),Z7076,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4532,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1375,(R Z5172 u84 84),Z1375,Z1375⟩,⟨Z2295,(R Z6311 u28 28),Z2295,Z2295⟩,⟨(R Z3263 u125 125),(R Z7512 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4803 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1634,Z5442,Z1634,Z1634⟩,⟨(R u107 Z2444 107),(R Z6776 u4 4),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),Z4955,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1903 117),Z5607,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2664,Z6890,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z363 71),Z4082,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5050,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5778,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7178 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z649 u93 93),Z4649,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5219 u56 56) u120 120),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R Z2345 u125 125),Z6710,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,(R Z7592 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z774,(R Z4827 u76 76),Z774,Z774⟩,⟨Z1654,Z5482,Z1654,Z1654⟩,⟨(R u108 Z2487 108),(R (R Z6796 u4 4) u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R (R (R Z4865 u56 56) u76 76) u120 120),Z811,Z811⟩,⟨Z1706,(R (R Z5521 u93 93) u100 100),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6827 u4 4),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z269,Z3876,Z269,Z269⟩,⟨Z1076,Z4980,Z1076,Z1076⟩,⟨Z1955,(R Z5657 u100 100),Z1955,Z1955⟩,⟨(R u117 Z2761 117),Z6941,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4226,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5105 u84 84) u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2157 u44 44) u58 58),(R (R (R Z5850 u56 56) u120 120) u124 124),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z686,(R Z4736 u76 76),Z686,Z686⟩,⟨Z1563,Z5271,Z1563,Z1563⟩,⟨(R u126 Z2391 126),(R Z6737 u4 4),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3437,(R Z7752 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z4897 u76 76),Z864,Z864⟩,⟨(R Z1760 u100 100),(R Z5559 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2607 u118 118),(R Z6848 u4 4),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3974 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,Z5004,Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5711,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2863 117),Z7003,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4411 u56 56) u93 93) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1361,(R Z5142 u84 84),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6003 u4 4),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R Z3232 u64 64),(R Z7446 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4762 u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1600 u93 93),(R Z5421 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2429,(R (R Z6754 u4 4) u28 28),Z2429,Z2429⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z915 u90 90),(R Z4923 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1819,(R (R Z5586 u93 93) u124 124),Z1819,Z1819⟩,⟨Z2647,(R Z6873 u4 4),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z331 71),(R Z4025 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R Z5033 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2032,(R Z5752 u124 124),Z2032,Z2032⟩,⟨(R u57 Z2947 57),Z7101,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z602,Z4550,Z602,Z602⟩,⟨Z1381,(R Z5178 u84 84),Z1381,Z1381⟩,⟨Z2316,Z6442,Z2316,Z2316⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7529 u28 28),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1639,Z5454,Z1639,Z1639⟩,⟨Z2458,(R Z6782 u4 4),Z2458,Z2458⟩,Z3522⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3825,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z971,Z4960,Z971,Z971⟩,⟨(R u117 Z1914 117),(R (R Z5614 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2669,Z6894,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z367 71),Z4094,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1193,(R Z5058 u84 84),Z1193,Z1193⟩,⟨Z2083,(R Z5788 u124 124),Z2083,Z2083⟩,⟨(R u57 Z3019 57),Z7209,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z653,(R (R Z4664 u56 56) u120 120),Z653,Z653⟩,⟨(R Z1469 u30 30),(R Z5224 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2354 62),(R Z6716 u4 4),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,Z7599,Z3378,Z3378⟩⟩,⟨⟨Z778,(R Z4832 u76 76),Z778,Z778⟩,⟨Z1658,(R Z5492 u124 124),Z1658,Z1658⟩,⟨(R u108 Z2493 108),(R Z6803 u4 4),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,(R Z5532 u93 93),Z1724,Z1724⟩,⟨Z2573,(R Z6833 u4 4),Z2573,Z2573⟩⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,⟨Z1082,Z4985,Z1082,Z1082⟩,⟨Z1968,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1968,Z1968⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6961 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4332,Z440,Z440⟩,⟨(R u57 Z1251 57),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R (R Z5860 u56 56) u120 120) u124 124),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u62 Z3182 62),Z7364,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z692,(R Z4741 u76 76),Z692,Z692⟩,⟨Z1572,Z5292,Z1572,Z1572⟩,⟨Z2401,(R Z6741 u4 4),Z2401,Z2401⟩,⟨Z3445,(R Z7766 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,(R Z4906 u84 84),Z877,Z877⟩,⟨(R Z1764 u100 100),(R Z5565 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2612 u118 118),(R Z6856 u4 4),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3990 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),(R (R Z5009 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),Z5726,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2868,(R Z7058 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z514,(R Z4461 u124 124),Z514,Z514⟩,⟨(R Z1365 u28 28),(R Z5149 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6022 u4 4),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3254,(R Z7451 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z719 7),(R Z4777 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1604,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1604,Z1604⟩,⟨(R u107 Z2434 107),(R Z6759 u4 4),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,Z4930,Z926,Z926⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z5596 u100 100) u124 124),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2655,(R Z6881 u4 4),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R (R Z5039 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R Z5766 u124 124),Z2052,Z2052⟩,⟨(R u121 Z2952 121),(R Z7131 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z620,Z4570,Z620,Z620⟩,⟨Z1389,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1389,Z1389⟩,⟨Z2321,(R Z6562 u28 28),Z2321,Z2321⟩,⟨Z3323,(R Z7568 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z758,(R (R Z4815 u76 76) u93 93),Z758,Z758⟩,⟨Z1643,(R (R Z5461 u56 56) u120 120),Z1643,Z1643⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6786 u4 4),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3858,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z992 u28 28),(R Z4966 u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1927,(R Z5630 u124 124),Z1927,Z1927⟩,⟨Z2676,Z6899,Z2676,Z2676⟩⟩,⟨⟨Z386,(R (R Z4110 u56 56) u120 120),Z386,Z386⟩,⟨(R Z1205 u56 56),(R Z5066 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5821 u124 124),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3031 57),Z7242,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z659,(R (R Z4682 u56 56) u120 120),Z659,Z659⟩,⟨(R u126 Z1541 126),Z5236,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2362 62),(R Z6720 u4 4),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R Z7646 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z787,(R (R Z4839 u76 76) u100 100),Z787,Z787⟩,⟨(R u1 Z1672 1),Z5498,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2499 108),(R (R Z6808 u4 4) u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1743,Z1743⟩,⟨(R Z2582 u58 58),(R (R Z6839 u4 4) u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨Z291,Z3886,Z291,Z291⟩,⟨Z1089,Z4990,Z1089,Z1089⟩,⟨(R Z1975 u118 118),(R Z5692 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 Z2790 62),Z6980,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u26 Z459 26),Z4348,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u26 Z1296 26),(R Z5126 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2173 108),(R (R (R Z5872 u56 56) u120 120) u124 124),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3202 126),Z7405,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z699,(R (R (R Z4748 u56 56) u76 76) u120 120),Z699,Z699⟩,⟨Z1579,(R Z5301 u124 124),Z1579,Z1579⟩,⟨Z2409,(R Z6746 u4 4),Z2409,Z2409⟩,⟨Z3451,Z7848,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z884 26),(R Z4910 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1787 u43 43),(R (R Z5570 u93 93) u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2623,(R Z6861 u4 4),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z322 71),(R Z3997 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5014,Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R (R Z5735 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z7063,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4510 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1370,(R Z5156 u84 84),Z1370,Z1370⟩,⟨(R u107 Z2233 107),(R Z6130 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3258 u125 125),(R Z7491 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4799 u76 76) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5432,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),(R (R Z6769 u4 4) u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,(R Z4935 u124 124),Z954,Z954⟩,⟨(R Z1897 u53 53),Z5601,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2660,Z6886,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z343 7),Z4064,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R (R Z5044 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R (R Z5771 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u121 Z2957 121),Z7139,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,Z4588,Z632,Z632⟩,⟨Z1393,Z5209,Z1393,Z1393⟩,⟨Z2336,Z6646,Z2336,Z2336⟩,⟨Z3333,(R Z7588 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z769,(R (R Z4820 u76 76) u93 93),Z769,Z769⟩,⟨Z1650,Z5467,Z1650,Z1650⟩,⟨Z2482,(R Z6791 u4 4),Z2482,Z2482⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z4971 u93 93),Z1044,Z1044⟩,⟨Z1934,Z5637,Z1934,Z1934⟩,⟨Z2686,Z6924,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4143 u84 84) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R Z5072 u84 84),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5836 u56 56) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3057 121),(R Z7297 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4699 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1553,Z5258,Z1553,Z1553⟩,⟨(R u62 Z2368 62),(R Z6725 u4 4),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3413,Z7699,Z3413,Z3413⟩⟩,⟨⟨Z799,(R Z4853 u76 76),Z799,Z799⟩,⟨(R u65 Z1692 65),(R Z5508 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z6813 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z807 u76 76),(R Z4861 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1701 65),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6822 u4 4),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R u117 Z1056 117),(R (R Z4977 u93 93) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,(R (R Z5651 u56 56) u120 120),Z1951,Z1951⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z6938,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5101 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2136,Z5842,Z2136,Z2136⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7314,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z681,(R (R (R Z4724 u56 56) u120 120) u124 124),Z681,Z681⟩,⟨Z1558,Z5267,Z1558,Z1558⟩,⟨(R u126 Z2386 126),(R Z6732 u4 4),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,(R Z7742 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R (R Z4892 u76 76) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1757,Z1757⟩,⟨Z2590,(R (R Z6845 u4 4) u28 28),Z2590,Z2590⟩⟩,⟨⟨Z296,Z3955,Z296,Z296⟩,⟨Z1108,(R (R Z5000 u100 100) u124 124),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6995 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4383 u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1341,(R Z5138 u84 84),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5970 u4 4),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7438,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z704,(R (R Z4755 u76 76) u84 84),Z704,Z704⟩,⟨Z1589,(R Z5418 u93 93),Z1589,Z1589⟩,⟨(R Z2426 u43 43),(R Z6751 u4 4),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1802 107),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2644,(R Z6869 u4 4),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z328 71),(R Z4017 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),Z5020,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R (R Z5744 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2944 57),Z7077,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R (R Z4541 u56 56) u120 120),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨Z1376,(R Z5173 u84 84),Z1376,Z1376⟩,⟨Z2299,Z6342,Z2299,Z2299⟩,⟨(R u126 Z3293 126),Z7516,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4805 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1635,(R Z5446 u100 100),Z1635,Z1635⟩,⟨(R u107 Z2446 107),(R Z6777 u4 4),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3820,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),Z4956,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1905 117),Z5609,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2665,(R Z6891 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z364 71),Z4083,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R (R (R Z5054 u56 56) u120 120) u124 124),Z1182,Z1182⟩,⟨(R Z2080 u120 120),(R (R Z5780 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7182,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4652,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5220 u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R Z2346 u125 125),(R Z6713 u4 4),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,(R Z7594 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z775,(R Z4828 u76 76),Z775,Z775⟩,⟨Z1655,(R (R Z5485 u56 56) u120 120),Z1655,Z1655⟩,⟨Z2488,(R Z6799 u4 4),Z2488,Z2488⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R (R Z4866 u76 76) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z5526 u93 93) u100 100),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6829 u4 4) u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z270,Z3877,Z270,Z270⟩,⟨Z1077,Z4981,Z1077,Z1077⟩,⟨Z1957,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1957,Z1957⟩,⟨(R u117 Z2764 117),Z6953,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4242 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5107 u84 84) u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z5851 u56 56) u120 120),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7337,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z687,(R (R Z4737 u76 76) u93 93),Z687,Z687⟩,⟨Z1566,(R (R Z5274 u56 56) u120 120),Z1566,Z1566⟩,⟨(R u126 Z2393 126),(R (R Z6738 u4 4) u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3439,(R Z7754 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z866 26),(R (R (R (R Z4901 u56 56) u76 76) u120 120) u124 124),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1761 u100 100),(R Z5560 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2608 u118 118),(R Z6849 u4 4),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3975 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1116,Z5005,Z1116,Z1116⟩,⟨(R u7 Z1993 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2864 117),Z7022,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1362 u28 28),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6006 u4 4),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R Z3233 u64 64),(R Z7447 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1601 u93 93),(R Z5423 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2430,(R Z6756 u4 4),Z2430,Z2430⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4926,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,(R Z5591 u100 100),Z1821,Z1821⟩,⟨Z2649,(R Z6875 u4 4),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z332 71),(R Z4026 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5034 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2035,Z5761,Z2035,Z2035⟩,⟨(R (R u57 Z2948 57) u58 58),Z7112,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z609,Z4560,Z609,Z609⟩,⟨Z1384,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1384,Z1384⟩,⟨Z2318,Z6511,Z2318,Z2318⟩,⟨Z3317,Z7533,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4811 u76 76) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,Z5456,Z1640,Z1640⟩,⟨Z2463,(R (R Z6783 u4 4) u28 28),Z2463,Z2463⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3830,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z974,(R (R Z4963 u56 56) u120 120),Z974,Z974⟩,⟨Z1919,(R Z5615 u124 124),Z1919,Z1919⟩,⟨Z2670,Z6895,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z368 71),Z4096,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,(R Z5062 u84 84),Z1196,Z1196⟩,⟨(R u57 Z2089 57),Z5817,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z7217 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,(R Z4666 u124 124),Z654,Z654⟩,⟨(R Z1470 u30 30),(R Z5229 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2356 62),(R Z6717 u4 4),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,Z7625,Z3380,Z3380⟩⟩,⟨⟨Z779,(R (R (R Z4835 u56 56) u76 76) u120 120),Z779,Z779⟩,⟨Z1659,Z5493,Z1659,Z1659⟩,⟨Z2495,(R Z6804 u4 4),Z2495,Z2495⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R (R Z4881 u76 76) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,(R Z5534 u93 93),Z1726,Z1726⟩,⟨Z2576,(R Z6834 u4 4),Z2576,Z2576⟩⟩,⟨⟨Z288,Z3881,Z288,Z288⟩,⟨Z1083,Z4986,Z1083,Z1083⟩,⟨(R Z1971 u118 118),(R Z5686 u100 100),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6965,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u26 Z452 26),Z4340,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u121 Z1276 121),(R (R Z5114 u84 84) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2164 108),(R (R Z5861 u56 56) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 Z3191 62),Z7383,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z693,(R Z4743 u76 76),Z693,Z693⟩,⟨Z1574,(R (R Z5295 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2403,(R Z6742 u4 4),Z2403,Z2403⟩,⟨Z3446,(R Z7768 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z879 26),(R (R Z4907 u84 84) u93 93),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1765,(R Z5566 u93 93),Z1765,Z1765⟩,⟨Z2613,(R Z6857 u4 4),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),(R Z3992 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u118 118),(R Z5010 u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2007 71),(R (R Z5729 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2869,Z7060,Z2869,Z2869⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1366 u28 28),(R Z5150 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2226 107),Z6030,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3255,Z7455,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z720 7),(R Z4778 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1605 u93 93),(R (R Z5429 u93 93) u124 124),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2435,(R Z6761 u4 4),Z2435,Z2435⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z938,Z4931,Z938,Z938⟩,⟨Z1871,(R Z5597 u100 100),Z1871,Z1871⟩,⟨Z2657,(R Z6883 u4 4),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4042 u76 76) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R Z5040 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u56 56),Z5767,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2953 121),(R Z7134 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z621,(R (R Z4577 u56 56) u120 120),Z621,Z621⟩,⟨Z1390,(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),Z1390,Z1390⟩,⟨Z2323,(R Z6563 u28 28),Z2323,Z2323⟩,⟨Z3326,Z7572,Z3326,Z3326⟩⟩,⟨⟨Z759,(R (R Z4816 u76 76) u93 93),Z759,Z759⟩,⟨Z1644,(R Z5462 u124 124),Z1644,Z1644⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6787 u4 4),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R Z4967 u93 93) u100 100),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1928,Z5632,Z1928,Z1928⟩,⟨Z2680,Z6900,Z2680,Z2680⟩⟩,⟨⟨Z387,(R (R Z4112 u56 56) u120 120),Z387,Z387⟩,⟨(R Z1206 u56 56),(R Z5067 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2115 121),(R (R Z5825 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),(R Z7248 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z663,(R (R Z4683 u56 56) u120 120),Z663,Z663⟩,⟨(R u126 Z1542 126),(R (R Z5244 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2364 62),(R (R Z6721 u4 4) u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,Z7654,Z3386,Z3386⟩⟩,⟨⟨Z788,(R (R Z4843 u76 76) u100 100),Z788,Z788⟩,⟨(R u1 Z1674 1),(R (R Z5500 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2500,(R Z6810 u4 4),Z2500,Z2500⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R Z4887 u76 76) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,(R (R Z5540 u93 93) u124 124),Z1744,Z1744⟩,⟨(R Z2584 u58 58),(R (R Z6840 u4 4) u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z292,(R Z3895 u76 76),Z292,Z292⟩,⟨Z1095,(R Z4991 u100 100),Z1095,Z1095⟩,⟨(R Z1976 u118 118),(R (R (R Z5695 u56 56) u100 100) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u62 Z2792 62),Z6986,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4358 u56 56) u120 120),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5127 u84 84) u100 100),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2175 108),Z5947,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3203 126),(R Z7413 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z700,(R (R Z4749 u76 76) u124 124),Z700,Z700⟩,⟨Z1584,Z5302,Z1584,Z1584⟩,⟨Z2415,(R Z6747 u4 4),Z2415,Z2415⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z887,(R Z4911 u84 84),Z887,Z887⟩,⟨Z1788,(R Z5571 u93 93),Z1788,Z1788⟩,⟨Z2632,(R Z6863 u4 4),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4002 u76 76) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5015,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z5736 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),(R Z7072 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4516,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1372,(R Z5165 u84 84),Z1372,Z1372⟩,⟨(R u107 Z2241 107),Z6162,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3259 u125 125),Z7495,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4800 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5433,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),(R Z6772 u4 4),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R Z4952 u93 93),Z958,Z958⟩,⟨Z1899,Z5602,Z1899,Z1899⟩,⟨Z2661,Z6887,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z344 7),(R Z4074 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5045 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2071,(R Z5772 u124 124),Z2071,Z2071⟩,⟨(R u121 Z2961 121),Z7146,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z638,Z4624,Z638,Z638⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5211,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2339,Z6666,Z2339,Z2339⟩,⟨Z3337,(R Z7589 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z770,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z770,Z770⟩,⟨Z1651,Z5468,Z1651,Z1651⟩,⟨Z2484,(R Z6793 u4 4),Z2484,Z2484⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4972 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1936,(R (R Z5640 u56 56) u120 120),Z1936,Z1936⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z6925,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4150 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1229 u84 84),(R (R Z5088 u84 84) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5837 u124 124),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7299,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4700 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1554,Z5260,Z1554,Z1554⟩,⟨(R u126 Z2377 126),(R Z6726 u4 4),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z7718,Z3424,Z3424⟩⟩,⟨⟨Z800,(R (R (R Z4856 u56 56) u76 76) u120 120),Z800,Z800⟩,⟨(R u65 Z1694 65),(R (R Z5509 u93 93) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R Z6815 u4 4),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z809 u76 76),(R Z4862 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z5519 u93 93) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6823 u4 4),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R u117 Z1062 117),(R Z4978 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1952,(R Z5652 u124 124),Z1952,Z1952⟩,⟨(R u117 Z2757 117),Z6939,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4182 u84 84) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R (R Z5102 u84 84) u93 93),Z1235,Z1235⟩,⟨Z2143,(R (R Z5844 u56 56) u120 120),Z2143,Z2143⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7322 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z683,(R (R Z4726 u56 56) u120 120),Z683,Z683⟩,⟨Z1560,Z5269,Z1560,Z1560⟩,⟨(R u126 Z2388 126),(R Z6733 u4 4),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3433,(R Z7743 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z4893 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,(R (R Z5549 u93 93) u124 124),Z1758,Z1758⟩,⟨Z2596,(R (R Z6846 u4 4) u28 28),Z2596,Z2596⟩⟩,⟨⟨Z298,(R (R Z3963 u56 56) u120 120),Z298,Z298⟩,⟨Z1110,(R Z5001 u100 100),Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z5709,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2851 u53 53),(R Z6996 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4409 u56 56) u93 93) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1355,(R Z5140 u84 84),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z5990 u4 4) u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3211,(R Z7444 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z705,(R (R Z4757 u76 76) u84 84),Z705,Z705⟩,⟨Z1597,(R (R Z5419 u93 93) u100 100),Z1597,Z1597⟩,⟨(R Z2427 u43 43),(R Z6752 u4 4),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z913 u84 84),(R Z4920 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1805 107),(R (R (R (R Z5584 u56 56) u93 93) u120 120) u124 124),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2645,(R Z6871 u4 4),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z329 71),(R Z4018 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z5029,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R (R (R Z5750 u56 56) u120 120) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z7089,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R Z4542 u56 56) u120 120),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1378,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1378,Z1378⟩,⟨Z2310,Z6394,Z2310,Z2310⟩,⟨(R u126 Z3294 126),Z7520,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4807 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1637,Z1637⟩,⟨Z2451,(R Z6779 u4 4),Z2451,Z2451⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),Z4958,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1909 117),Z5610,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2666,Z6892,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z365 71),Z4084,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1184,(R (R Z5055 u56 56) u120 120),Z1184,Z1184⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5786 u56 56) u120 120) u124 124),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7192 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4654,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z5221,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2348,(R Z6714 u4 4),Z2348,Z2348⟩,⟨Z3375,(R Z7595 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z776,(R Z4830 u76 76),Z776,Z776⟩,⟨Z1656,Z5488,Z1656,Z1656⟩,⟨Z2489,(R Z6800 u4 4),Z2489,Z2489⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z4867 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1714,(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),Z1714,Z1714⟩,⟨Z2560,(R Z6831 u4 4),Z2560,Z2560⟩⟩,⟨⟨Z271,Z3878,Z271,Z271⟩,⟨Z1079,Z4983,Z1079,Z1079⟩,⟨Z1963,(R Z5662 u100 100),Z1963,Z1963⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6954,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4244 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5108 u84 84) u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5852 u124 124),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7347,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z689,(R Z4738 u76 76),Z689,Z689⟩,⟨Z1568,Z5276,Z1568,Z1568⟩,⟨(R u126 Z2394 126),(R Z6739 u4 4),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3441,(R Z7756 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z873 26),(R (R Z4903 u76 76) u124 124),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1762 u100 100),(R (R (R Z5563 u56 56) u93 93) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2610,(R Z6850 u4 4),Z2610,Z2610⟩⟩,⟨⟨(R u7 Z315 7),(R Z3976 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1119,Z5006,Z1119,Z1119⟩,⟨(R u7 Z1995 7),Z5716,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2865 117),Z7024,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4422 u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1363 u28 28),(R (R Z5146 u84 84) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6007 u4 4),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R Z3234 u64 64),(R Z7448 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4767 u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1602 u93 93),(R Z5424 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2431,(R Z6757 u4 4),Z2431,Z2431⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z4927,Z917,Z917⟩,⟨Z1824,(R Z5592 u100 100),Z1824,Z1824⟩,⟨Z2651,(R Z6876 u4 4),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z333 71),(R Z4030 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),Z5036,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,Z5762,Z2041,Z2041⟩,⟨(R u121 Z2949 121),Z7122,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z615,Z4564,Z615,Z615⟩,⟨Z1386,(R (R Z5181 u84 84) u124 124),Z1386,Z1386⟩,⟨Z2319,(R Z6535 u28 28),Z2319,Z2319⟩,⟨Z3319,Z7552,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z751 71),(R Z4812 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1641,Z5457,Z1641,Z1641⟩,⟨Z2469,(R Z6784 u4 4),Z2469,Z2469⟩,Z3525⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3833,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z977,(R Z4964 u124 124),Z977,Z977⟩,⟨Z1924,Z5616,Z1924,Z1924⟩,⟨Z2674,Z6896,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z369 71),Z4098,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1199,(R Z5063 u84 84),Z1199,Z1199⟩,⟨(R u57 Z2091 57),Z5818,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),Z7221,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z656,Z4670,Z656,Z656⟩,⟨(R Z1471 u30 30),(R (R (R Z5232 u56 56) u93 93) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2358 62),(R Z6718 u4 4),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,Z7637,Z3382,Z3382⟩⟩,⟨⟨Z780,(R (R Z4836 u76 76) u124 124),Z780,Z780⟩,⟨(R u1 Z1663 1),Z5494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2497 108),(R Z6805 u4 4),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z4883 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5535 u93 93),Z1729,Z1729⟩,⟨Z2579,(R Z6837 u4 4),Z2579,Z2579⟩⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨Z1086,(R (R Z4988 u56 56) u120 120),Z1086,Z1086⟩,⟨(R Z1973 u118 118),(R Z5687 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6972 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z453,Z4342,Z453,Z453⟩,⟨(R u121 Z1277 121),(R Z5120 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2166 108),(R (R (R Z5866 u56 56) u120 120) u124 124),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7387,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z695,(R Z4745 u76 76),Z695,Z695⟩,⟨Z1577,Z5297,Z1577,Z1577⟩,⟨Z2404,(R Z6743 u4 4),Z2404,Z2404⟩,⟨Z3447,Z7782,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨(R u26 Z881 26),(R Z4908 u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1768,(R Z5567 u93 93),Z1768,Z1768⟩,⟨Z2619,(R Z6858 u4 4),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3994 u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u118 118),Z5011,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2010 71),(R Z5730 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2876 u120 120),Z7061,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4504 u56 56) u100 100) u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1368,(R Z5151 u84 84),Z1368,Z1368⟩,⟨(R u107 Z2228 107),Z6094,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3256,Z7466,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R Z5430 u93 93),Z1606,Z1606⟩,⟨Z2437,(R Z6762 u4 4),Z2437,Z2437⟩,Z3500⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨Z940,Z4932,Z940,Z940⟩,⟨Z1893,Z5598,Z1893,Z1893⟩,⟨Z2658,Z6884,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z338 7),(R Z4046 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z5041,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u56 56),Z5768,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2955 121),(R Z7135 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z623,(R (R Z4578 u56 56) u120 120),Z623,Z623⟩,⟨Z1391,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1391,Z1391⟩,⟨Z2332,Z6594,Z2332,Z2332⟩,⟨Z3327,(R Z7578 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z761,(R (R Z4818 u76 76) u93 93),Z761,Z761⟩,⟨Z1646,Z5463,Z1646,Z1646⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6788 u4 4),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z4968 u93 93),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1930,(R (R Z5635 u56 56) u120 120),Z1930,Z1930⟩,⟨Z2681,Z6911,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z389 1),(R Z4114 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u56 56),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2117 121),(R (R Z5829 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3055 121),(R Z7251 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z665,(R (R Z4684 u56 56) u120 120),Z665,Z665⟩,⟨(R u126 Z1546 126),Z5246,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2365 62),(R Z6723 u4 4),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,(R Z7691 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z794,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z794,Z794⟩,⟨(R u1 Z1675 1),(R (R (R Z5506 u56 56) u120 120) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2504,(R Z6811 u4 4),Z2504,Z2504⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z4888 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,(R Z5543 u93 93),Z1746,Z1746⟩,⟨(R Z2585 u58 58),(R (R Z6841 u4 4) u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z293,Z3907,Z293,Z293⟩,⟨Z1103,(R Z4994 u100 100),Z1103,Z1103⟩,⟨Z1977,(R Z5697 u100 100),Z1977,Z1977⟩,⟨Z2825,Z6990,Z2825,Z2825⟩⟩,⟨⟨Z462,(R (R Z4360 u56 56) u120 120),Z462,Z462⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2177 108),(R Z5958 u4 4),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3205 126),Z7417,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z701,(R Z4750 u76 76),Z701,Z701⟩,⟨Z1585,(R (R Z5304 u56 56) u120 120),Z1585,Z1585⟩,⟨Z2417,(R Z6748 u4 4),Z2417,Z2417⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,(R Z4913 u84 84),Z897,Z897⟩,⟨(R Z1789 u43 43),(R (R (R Z5574 u56 56) u93 93) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2634,(R Z6864 u4 4),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4004 u76 76) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5016,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z5737,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z7074,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4524,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1373,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6226,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R Z3260 u125 125),Z7506,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4801 u76 76) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5440 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2441,(R Z6773 u4 4),Z2441,Z2441⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,Z4953,Z961,Z961⟩,⟨(R u117 Z1900 117),(R (R Z5605 u56 56) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2662,Z6888,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z361 71),Z4078,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z5046,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5773,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z2962 121),Z7158,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4638 u56 56) u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z5214,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R Z2342 u125 125),Z6682,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3339,(R Z7590 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z771,(R (R (R Z4824 u76 76) u93 93) u124 124),Z771,Z771⟩,⟨Z1652,(R (R Z5470 u56 56) u120 120),Z1652,Z1652⟩,⟨(R u108 Z2485 108),(R Z6794 u4 4),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1047 u53 53),(R Z4973 u93 93),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1937,(R Z5641 u124 124),Z1937,Z1937⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6926,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4170 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5092 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5838,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3059 121),Z7300,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4702 u124 124),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1555,Z5261,Z1555,Z1555⟩,⟨(R u126 Z2380 126),(R Z6729 u4 4),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,(R Z7733 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z804,(R (R Z4857 u76 76) u124 124),Z804,Z804⟩,⟨(R u65 Z1695 65),(R Z5510 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6816 u4 4),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3611⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35125 ok35125)
