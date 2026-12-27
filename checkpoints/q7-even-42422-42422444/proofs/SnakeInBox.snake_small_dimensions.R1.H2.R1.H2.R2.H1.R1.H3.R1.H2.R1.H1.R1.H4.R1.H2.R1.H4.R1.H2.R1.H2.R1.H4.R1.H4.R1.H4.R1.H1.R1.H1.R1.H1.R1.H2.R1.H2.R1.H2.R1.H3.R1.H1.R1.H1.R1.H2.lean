import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s16019 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7305658332095684329492) (lf 90117) (lf 90117)) (lf 30239321546787) (lf 1827027) (lf 11543085067)) (node (node (lf 614411) (lf 936859783234404374) (lf 614411) (lf 614411)) (lf 1450033) (lf 9445746397716005126304) (lf 13422362688)) (node (node (lf 10134659219) (lf 7305703377987562766374) (lf 10134659219) (lf 10134659219)) (lf 860289795624386718) (lf 15906480301) (lf 936830095480487944)) (node (lf 121506840682637) (lf 129207314800843) (lf 3293467) (lf 7453160222693544607756))) (node (node (node (lf 1335443) (lf 8191237155624174780436) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 136354475966664) (lf 85764591550488)) (node (node (lf 112711552835717) (lf 1044928582373425178) (lf 112711552835717) (lf 112711552835717)) (lf 1499191) (lf 130307497435301) (lf 15302656096)) (node (node (lf 954848892909928580) (lf 127557308858410) (lf 954848892909928580) (lf 954848892909928580)) (lf 15235375299) (lf 140754200363192) (lf 6272586614173472079880)) (node (lf 6375596055) (lf 130306155323589) (lf 3350935) (lf 7305649320498383061004))) (node (node (node (lf 10000375941) (lf 6051252714582900473878) (lf 10000375941) (lf 10000375941)) (lf 97318390292645) (lf 14832853197) (lf 16643522584)) (node (node (lf 1433745) (lf 7231916398394055458848) (lf 1433745) (lf 1433745)) (lf 16644513974) (lf 1071984270166999206) (lf 1117015866581188684)) (node (node (lf 85232590831888008332066826) (lf 999907981276201030) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 8412670170696942895236) (lf 2105569) (lf 828755799051681800)) (node (lf 53330676293661) (lf 14027448519) (lf 3514795) (lf 1044957168736649228))) (node (node (node (lf 22541666164741) (lf 936845489583030294) (lf 22541666164741) (lf 22541666164741)) (lf 3288719403) (lf 14967070927) (lf 1117015863359963164)) (node (node (lf 2214731785) (lf 828753601907441700) (lf 2214731785) (lf 2214731785)) (lf 855787295844155546) (lf 131407546245323) (lf 5460866824533992112136)) (node (lf 18143888236557) (lf 15638077641) (lf 3293453) (lf 127557308579848)) (node (lf 12013838499) (lf 1745107) (lf 9060220952) (lf 8191048004439824875540)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7305703368091958116372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 88859811084653856798556166) (lf 1826967) (lf 1867787)) (node (node (lf 1663115) (lf 6272613645666841002010) (lf 1663115) (lf 1663115)) (lf 97318457409680) (lf 15369789603) (lf 2031680)) (node (node (lf 10403111059) (lf 127555698212902) (lf 10403111059) (lf 10403111059)) (lf 175926222913568) (lf 16040943823) (lf 5903633718300100444168)) (node (lf 8117414157133615939732) (lf 8634058124478226456714) (lf 3277089) (lf 6272586616372495335436))) (node (node (node (lf 1089541) (lf 1044943975133790228) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 1558297154224209946) (lf 136349911056408)) (node (node (lf 7527046280383705464964) (lf 909828290133966874) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 101717107957911) (lf 1062977070777794724) (lf 16644915306)) (node (node (lf 10256632915856673923078) (lf 127555698294832) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 117111747289283) (lf 1941725) (lf 1044919785072312328)) (node (lf 12819112095) (lf 121509793800333) (lf 3227973) (lf 828755799320117260))) (node (node (node (lf 13221666949) (lf 7010483406417541988374) (lf 13221666949) (lf 13221666949)) (lf 103915460059277) (lf 15101304989) (lf 125359358738456)) (node (node (lf 1695883) (lf 891813892027105312) (lf 1695883) (lf 1695883)) (lf 2031801) (lf 136904835916005) (lf 81373255860236)) (node (node (lf 102814874558611) (lf 122059750834270) (lf 102814874558611) (lf 102814874558611)) (lf 12027628456416746422278) (lf 3227907) (lf 1044931879700398088)) (node (lf 88521290514576) (lf 14966972619) (lf 3408241) (lf 6124994653782087483412))) (node (node (node (lf 40134926082057) (lf 891813891356016662) (lf 40134926082057) (lf 40134926082057)) (lf 4228243499) (lf 1843297) (lf 13422362664)) (node (node (lf 10805715085) (lf 7231889378995314442276) (lf 10805715085) (lf 10805715085)) (lf 12685107357) (lf 131407411765419) (lf 6272523563778688778248)) (node (lf 88521223397525) (lf 8560226109437932765320) (lf 3244303) (lf 6124985642184786214924)) (node (lf 15235080355) (lf 1794259) (lf 119852807421963) (lf 6493974571253223391252)))) (node (node (node (node (lf 1335429) (lf 882806691967041556) (lf 1335429) (lf 1335429)) (lf 1035927981061849222) (lf 122059885166742) (lf 2031627)) (node (node (lf 81000833945388945089052676) (lf 7305658335394219212826) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 11879694480) (lf 15772442819) (lf 16644669516)) (node (node (lf 7748434236364146507923) (lf 828759099868315690) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 13356277955) (lf 24696963120) (lf 6493929528659879837704)) (node (lf 2214846491) (lf 42336231399437) (lf 3162407) (lf 936833394283855884))) (node (node (node (lf 4630585349) (lf 127557308678164) (lf 4630585349) (lf 4630585349)) (lf 8633913990596238000266) (lf 120410684874907) (lf 123151745089560)) (node (node (lf 253963) (lf 7453376403172240179226) (lf 253963) (lf 253963)) (lf 105015642841255) (lf 128108608643239) (lf 125359358738496)) (node (node (lf 819742003734659206) (lf 127557308907568) (lf 819742003734659206) (lf 819742003734659206)) (lf 125908377215173) (lf 17248936159) (lf 7305631303900850290696)) (node (lf 14966579355) (lf 8707800064226900869260) (lf 3260747) (lf 7305703363693911605260))) (node (node (node (lf 73735) (lf 1044923084546768918) (lf 73735) (lf 73735)) (lf 103915728511117) (lf 8265136760400524181660) (lf 85766202261532)) (node (node (lf 1433759) (lf 7305793446681575456800) (lf 1433759) (lf 1433759)) (lf 105016045559963) (lf 128108541542600) (lf 111061009776666)) (node (node (lf 120409073868947) (lf 1044943978355015748) (lf 120409073868947) (lf 120409073868947)) (lf 15503843527) (lf 3178761) (lf 909828288926007304)) (node (lf 123156108132496) (lf 16040845519) (lf 3187075) (lf 7305586274501646270484))) (node (node (node (lf 900799099506311300) (lf 936853186164539414) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819243183) (lf 17248821471) (lf 14227603496)) (node (node (lf 11879456905) (lf 1044931881579446308) (lf 11879456905) (lf 11879456905)) (lf 35738356244535) (lf 1071986469458493610) (lf 1044912088490803208)) (node (lf 103914386186389) (lf 99740291179273090748661770) (lf 3195157) (lf 7453151215494289850380)) (node (lf 10773096719422698307588) (lf 14698569875) (lf 774704907143184412) (lf 936836693355659284)))) (node (node (node (node (lf 1597575) (lf 999900282278887444) (lf 1597575) (lf 1597575)) (lf 26940786663433) (lf 1843401) (lf 1008916276754251848)) (node (node (lf 112710479126669) (lf 7231889373497756303386) (lf 112710479126669) (lf 112710479126669)) (lf 12282388627) (lf 128108474425509) (lf 15705210986)) (node (node (lf 117108525670533) (lf 114361558712362) (lf 117108525670533) (lf 117108525670533)) (lf 13624729795) (lf 15168323762) (lf 7453160220494521352200)) (node (lf 2080595991) (lf 114912724082829) (lf 3375405) (lf 7231844329804901122060))) (node (node (node (lf 9463472261) (lf 7231817313704694988822) (lf 9463472261) (lf 9463472261)) (lf 26941055131661) (lf 990912328639266970) (lf 1867800)) (node (node (lf 81605370723245044590002182) (lf 127557308727322) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 828762948696850582) (lf 131407143526599) (lf 125358554284104)) (node (node (lf 18143619751945) (lf 999906881764573252) (lf 18143619751945) (lf 18143619751945)) (lf 125908377182341) (lf 17181819070) (lf 1044925282630533128)) (node (lf 8191210140627843104918) (lf 5302214727) (lf 3318163) (lf 127555697999884))) (node (node (node (lf 1122439) (lf 7231871356900223533078) (lf 1122439) (lf 1122439)) (lf 8707655931444491223180) (lf 1843423) (lf 16644276252)) (node (node (lf 1187857) (lf 936857584882204704) (lf 1187857) (lf 1187857)) (lf 105015911211163) (lf 1925227) (lf 13960036394)) (node (node (lf 8043618171440365453450) (lf 1071971073811923014) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 15638012103) (lf 3293449) (lf 7305766411889671651336)) (node (lf 2885984291) (lf 941365585509941392) (lf 9059893259) (lf 6272586620770541846548))) (node (node (node (lf 1138699) (lf 8191237156723686408214) (lf 1138699) (lf 1138699)) (lf 16040452267) (lf 15101304993) (lf 16644407340)) (node (node (lf 14027202705) (lf 936857585150640164) (lf 14027202705) (lf 14027202705)) (lf 12819325103) (lf 15906726093) (lf 6493920521460625080328)) (node (lf 88521223348365) (lf 129206375243971) (lf 3326231) (lf 6124994649384040972300)) (node (lf 94569074278532) (lf 14832804037) (lf 9060220968) (lf 6493992585651732906004))))) (node (node (node (node (node (lf 155653) (lf 936839991890591764) (lf 155653) (lf 155653)) (lf 30239724216359) (lf 1728711) (lf 136350984929291)) (node (node (lf 1155211) (lf 999913476552638486) (lf 1155211) (lf 1155211)) (lf 3288703017) (lf 15504023779) (lf 1736768)) (node (node (lf 10403094675) (lf 1044931881713664038) (lf 10403094675) (lf 10403094675)) (lf 35738356162593) (lf 1957999) (lf 8191020976244990836744)) (node (lf 103914386137229) (lf 129207314768067) (lf 3473693) (lf 936831195260567564))) (node (node (node (lf 1597587) (lf 7453376399873705295892) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 1794139) (lf 10469212184)) (node (node (lf 112711552966797) (lf 1044931880908357658) (lf 112711552966797) (lf 112711552966797)) (lf 34638307581975) (lf 1062977070778040516) (lf 16644833376)) (node (node (lf 116558702747780) (lf 882806693846089776) (lf 116558702747780) (lf 116558702747780)) (lf 8338874188302428700867) (lf 2105581) (lf 828747002958528520)) (node (lf 6375858207) (lf 114912724033677) (lf 3408193) (lf 6272640659568023879692))) (node (node (node (lf 11074117765) (lf 6125039690877872898070) (lf 11074117765) (lf 11074117765)) (lf 97318390292621) (lf 14832853149) (lf 136353132675096)) (node (node (lf 1695889) (lf 1044931881311010848) (lf 1695889) (lf 1695889)) (lf 16644513974) (lf 1044962122311188646) (lf 1117015867520712794)) (node (node (lf 87421711769747) (lf 127556637884486) (lf 87421711769747) (lf 87421711769747)) (lf 8412670172896167501956) (lf 17249018081) (lf 828759097586614280)) (node (lf 53330676293657) (lf 14966989007) (lf 3359083) (lf 5682272796012252938260))) (node (node (node (lf 40133852209157) (lf 8191147084731138834454) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 14967070879) (lf 819749693805658152)) (node (node (lf 3288473609) (lf 7305658340891777351716) (lf 3288473609) (lf 3288473609)) (lf 846779546229620890) (lf 131407546245291) (lf 5534653800828964536328)) (node (lf 15944730714125) (lf 14027399305) (lf 3326221) (lf 1044957168468213768)) (node (lf 15235063971) (lf 14698586323) (lf 109960223064088) (lf 1044919785877618708)))) (node (node (node (node (lf 1106053) (lf 7453277320681902964756) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 1630359) (lf 15435874315)) (node (node (lf 1155085) (lf 828750302701420570) (lf 1155085) (lf 1155085)) (lf 11879694508) (lf 15772475619) (lf 14228717640)) (node (node (lf 12013723795) (lf 1044939578295173158) (lf 12013723795) (lf 12013723795)) (lf 4765294659) (lf 16040943791) (lf 6051207670890045292552)) (node (lf 8117414157133615939724) (lf 8634058123378647646346) (lf 3195173) (lf 828747003226963980))) (node (node (node (lf 872488965) (lf 8191264177221939052564) (lf 872488965) (lf 872488965)) (lf 6862972516324592599178) (lf 122610245066955) (lf 94560953106456)) (node (node (lf 7527046286980775231620) (lf 114361558581274) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 105015777091751) (lf 1892455) (lf 1117012566569861174)) (node (node (lf 10256632915856606773254) (lf 1044939578966261808) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 125907840311491) (lf 1941693) (lf 6051252706886319079432)) (node (lf 14966595743) (lf 130305886822541) (lf 3162439) (lf 7305676342096147333132))) (node (node (node (lf 13221798021) (lf 7231844335302459260950) (lf 13221798021) (lf 13221798021)) (lf 130303739125901) (lf 14832804045) (lf 136354475016216)) (node (node (lf 1302663) (lf 114361558630432) (lf 1302663) (lf 1302663)) (lf 1531963) (lf 128108608659657) (lf 93467883945996)) (node (node (lf 120407060603027) (lf 15570960568) (lf 120407060603027) (lf 120407060603027)) (lf 12027736546106338197510) (lf 3252619) (lf 855785093397463048)) (node (lf 1008894837821505680) (lf 16040714443) (lf 3457393) (lf 6493929535256949604372))) (node (node (node (lf 79790579942186610048679940) (lf 114361558548502) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 193520556818464) (lf 1736744)) (node (node (lf 11879456909) (lf 7305676355290286866468) (lf 11879456909) (lf 11879456909)) (lf 12684992669) (lf 129207851638955) (lf 828739306377019400)) (node (lf 88521223397517) (lf 1663051) (lf 3260687) (lf 6493920523659648335884)) (node (lf 12013887651) (lf 1728707) (lf 123154362794008) (lf 828750302298767380)))) (node (node (node (node (lf 1597573) (lf 891813891221798932) (lf 1597573) (lf 1597573)) (lf 1035927981531652230) (lf 1843413) (lf 109960223064128)) (node (node (lf 81000834017446539126980612) (lf 1044926383350136858) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 11879678096) (lf 15772442787) (lf 14631469146)) (node (node (lf 1220629) (lf 7305703380186586021930) (lf 1220629) (lf 1220629)) (lf 13624713411) (lf 1859795) (lf 828744803935240200)) (node (lf 2214846487) (lf 114912724082885) (lf 3227943) (lf 1044919785340747788))) (node (node (node (lf 1409392645) (lf 1044957169273520148) (lf 1409392645) (lf 1409392645)) (lf 8633913991695749628042) (lf 999920078253867210) (lf 16643325976)) (node (node (lf 385035) (lf 936857584479551514) (lf 385035) (lf 385035)) (lf 105015642841239) (lf 131407277777095) (lf 136354475016256)) (node (node (lf 18143619768341) (lf 891820490707484740) (lf 18143619768341) (lf 18143619768341)) (lf 125908377247941) (lf 17248805055) (lf 936836692550352904)) (node (lf 12819095703) (lf 8707854109071898132620) (lf 3391835) (lf 1044931879968833548))) (node (node (node (lf 188423) (lf 6125057705276382412822) (lf 188423) (lf 188423)) (lf 103915460010125) (lf 1826911) (lf 1008892084880736284)) (node (node (lf 1695903) (lf 936856485370560544) (lf 1695903) (lf 1695903)) (lf 103916399583387) (lf 1117020816129425608) (lf 12349341728)) (node (node (lf 6862900449933387776138) (lf 127557309071428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8486430125394151096454) (lf 3211529) (lf 114361558433800)) (node (lf 123156108116112) (lf 8781650092566125297862) (lf 3219847) (lf 936831195797438484))) (node (node (node (lf 900799099506311300) (lf 8191210135125922136086) (lf 900799099506311300) (lf 900799099506311300)) (lf 16040468655) (lf 15101321377) (lf 123151745286184)) (node (node (lf 14026940553) (lf 891813892295540772) (lf 14026940553) (lf 14026940553)) (lf 96111964126363120197550110) (lf 1062978719843958954) (lf 5534689829625983565832)) (node (lf 121506572230805) (lf 120410416455883) (lf 3162391) (lf 936830095748923404)) (node (lf 10773096719422698307588) (lf 14295916741) (lf 136349911056395) (lf 8191075026037589147668)))) (node (node (node (node (lf 1204363) (lf 7305766418486741418004) (lf 1204363) (lf 1204363)) (lf 26940786647049) (lf 2040033) (lf 136352864723016)) (node (node (lf 112711552868493) (lf 7305676349792728727578) (lf 112711552868493) (lf 112711552868493)) (lf 12550824099) (lf 125909316706469) (lf 2031828)) (node (node (lf 85771907383428) (lf 127555698245674) (lf 85771907383428) (lf 85771907383428)) (lf 14161600707) (lf 17249018089) (lf 936831194992132104)) (node (lf 4228112411) (lf 121509793849541) (lf 3457325) (lf 7305631306099873546252))) (node (node (node (lf 10000343173) (lf 7305604289999667413014) (lf 10000343173) (lf 10000343173)) (lf 24741897609229) (lf 999919527894007962) (lf 2031640)) (node (node (lf 1187979) (lf 1044925284241145888) (lf 1187979) (lf 1187979)) (lf 855785096552431766) (lf 131407143526567) (lf 1117012567777820744)) (node (node (lf 1269787) (lf 127556503666756) (lf 1269787) (lf 1269787)) (lf 8412670172896167502018) (lf 17181687998) (lf 828753600028393480)) (node (lf 1318945) (lf 6375989323) (lf 3342687) (lf 7305766414088694906892))) (node (node (node (lf 1237127) (lf 936839992024809494) (lf 1237127) (lf 1237127)) (lf 8707709976289488486540) (lf 14967070927) (lf 125354795073564)) (node (node (lf 1140957193) (lf 1044943975939096608) (lf 1140957193) (lf 1140957193)) (lf 102816351084699) (lf 61030076604459) (lf 111062486171696)) (node (node (lf 8043618172539877081226) (lf 999913480042299466) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 128106595147913) (lf 3178765) (lf 1044939576281907208)) (node (lf 2886000675) (lf 1008921229322190992) (lf 9060024331) (lf 828747003763834900))) (node (node (node (lf 106507) (lf 936857584211116054) (lf 106507) (lf 106507)) (lf 12819226791) (lf 17248821457) (lf 1117021361991925804)) (node (node (lf 1543675923) (lf 1044943976207532068) (lf 1543675923) (lf 1543675923)) (lf 12819325087) (lf 15906726061) (lf 828743704423596040)) (node (lf 103914654638229) (lf 129207314784459) (lf 3162395) (lf 6493929530858903093260)) (node (lf 1026915284114751620) (lf 14832803989) (lf 109960223064104) (lf 936838892378947604))))) (node (node (node (node (node (lf 548869) (lf 8191102047635353419796) (lf 548869) (lf 548869)) (lf 56628540153895) (lf 1728663) (lf 524299)) (node (node (lf 1269899) (lf 127557308694550) (lf 1269899) (lf 1269899)) (lf 4362477613) (lf 15772459235) (lf 14630469696)) (node (node (lf 12013707411) (lf 882806693175001126) (lf 12013707411) (lf 12013707411)) (lf 175926223028272) (lf 7449960551) (lf 1044916486537379848)) (node (lf 6936696433977169445004) (lf 8043708269824413548682) (lf 3211553) (lf 8191029985643268849676))) (node (node (node (lf 1597603) (lf 936857584076898324) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 52232909840411) (lf 116558701756440)) (node (node (lf 6346382602072256233604) (lf 882806692369694746) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 105015777091763) (lf 1062977070778040484) (lf 2031844)) (node (node (lf 84022336846697872777953286) (lf 891813893100847152) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1459208065340948484) (lf 2105565) (lf 7305604282303086018568)) (node (lf 10805829787) (lf 121510062301325) (lf 3473729) (lf 7305658327697637818380))) (node (node (node (lf 13221601413) (lf 6493974572352735019030) (lf 13221601413) (lf 13221601413)) (lf 95119232770189) (lf 15101305045) (lf 123159530176536)) (node (node (lf 1302667) (lf 855785095008075808) (lf 1302667) (lf 1302667)) (lf 16644513974) (lf 1071984270166769830) (lf 1117019166055645274)) (node (node (lf 102815008792731) (lf 114362766786634) (lf 102815008792731) (lf 102815008792731)) (lf 56629748359235) (lf 3162371) (lf 7305703361494888349704)) (node (lf 87046200935750735069642768) (lf 16040730831) (lf 3457387) (lf 5903633724897170210836))) (node (node (node (lf 40133852274697) (lf 855785094336987158) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 1827023) (lf 837764092583575592)) (node (node (lf 3288604689) (lf 1044926384021225508) (lf 3288604689) (lf 3288604689)) (lf 855786745484361882) (lf 131407411962059) (lf 5682227753418909384712)) (node (lf 18143888187405) (lf 128107132035209) (lf 3162383) (lf 5534689831825006821388)) (node (lf 11476983971) (lf 14295916739) (lf 112155286503435) (lf 6051252713483388846100)))) (node (node (node (node (lf 1138821) (lf 936845489448812564) (lf 1138821) (lf 1138821)) (lf 819750800901554310) (lf 14967005383) (lf 15704342539)) (node (node (lf 42334217805837) (lf 7305631313796454940698) (lf 42334217805837) (lf 42334217805837)) (lf 97318457409680) (lf 15504007363) (lf 16644636744)) (node (node (lf 12013756563) (lf 936857585284857894) (lf 12013756563) (lf 12013756563)) (lf 5033730115) (lf 1076488969238724782) (lf 6124994647185017716744)) (node (lf 8117414155484147122316) (lf 8634058124478159274122) (lf 3227941) (lf 7305604284502109274124))) (node (node (node (lf 1409359877) (lf 1044946174157078548) (lf 1409359877) (lf 1409359877)) (lf 8633859947400709554314) (lf 122610245066907) (lf 4295295000)) (node (node (lf 139275) (lf 127555698114586) (lf 139275) (lf 139275)) (lf 105015777091735) (lf 61029808136231) (lf 136353132675136)) (node (node (lf 12282159251) (lf 936857585955946544) (lf 12282159251) (lf 12282159251)) (lf 125908377182403) (lf 1810621) (lf 6493974564656153624584)) (node (lf 10671579287) (lf 8707854109071898132676) (lf 3227975) (lf 7453250294686092181516))) (node (node (node (lf 7231862348606289805445) (lf 936836693489877014) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 103915728511141) (lf 14832803997) (lf 136355146186776)) (node (node (lf 1433735) (lf 999900283084193824) (lf 1433735) (lf 1433735)) (lf 34638576050203) (lf 136904835899593) (lf 13959790604)) (node (node (lf 120409073885339) (lf 127558248497246) (lf 120409073885339) (lf 120409073885339)) (lf 13490512067) (lf 3318163) (lf 882806691161735176)) (node (lf 123156108132508) (lf 14966972615) (lf 3482023) (lf 828744804740546580))) (node (node (node (lf 79791760533807327459983364) (lf 999900282413105174) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702699) (lf 23623114784) (lf 14630469672)) (node (node (lf 14026940557) (lf 828759099465662500) (lf 14026940557) (lf 14026940557)) (lf 103916332482716) (lf 1071986469458690250) (lf 7305541231908302716936)) (node (lf 121506840682651) (lf 58829979623499) (lf 3293455) (lf 828743704692031500)) (node (lf 15235113123) (lf 1728659) (lf 128649974185995) (lf 7231844334202947633172)))) (node (node (node (node (lf 1204359) (lf 909828289731313684) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 1745097) (lf 16644104256)) (node (node (lf 95117487743109) (lf 6494019610548032061466) (lf 95117487743109) (lf 95117487743109)) (lf 12550856883) (lf 8634112179769926238370) (lf 15034122336)) (node (node (lf 10182728842672787832836) (lf 7453277332776530870314) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 14161584323) (lf 1859763) (lf 7231799291609604079624)) (node (lf 4228128799) (lf 121510062301387) (lf 3309863) (lf 8781343810401557757964))) (node (node (node (lf 2483134469) (lf 5903651740395191353366) (lf 2483134469) (lf 2483134469)) (lf 1417261) (lf 999920078253867162) (lf 94562295316504)) (node (node (lf 647179) (lf 936859783502839834) (lf 647179) (lf 647179)) (lf 855785096552530086) (lf 131407277777063) (lf 136355146186816)) (node (node (lf 13745439023113) (lf 909834889216999492) (lf 13745439023113) (lf 13745439023113)) (lf 117111747289221) (lf 16040845503) (lf 1044923083607244808)) (node (lf 14966579351) (lf 8707854107422429315212) (lf 3473755) (lf 891813890684928012))) (node (node (node (lf 319495) (lf 936838892513165334) (lf 319495) (lf 319495)) (lf 6936768500368374268044) (lf 1576312652513787934) (lf 14228357148)) (node (node (lf 1695919) (lf 1044942876427452448) (lf 1695919) (lf 1695919)) (lf 105015911276715) (lf 136355080093896) (lf 108862389141536)) (node (node (lf 8043492070650799079562) (lf 936859786455629894) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1646665) (lf 3227913) (lf 999900281473581064)) (node (lf 1335331) (lf 1008921229322191048) (lf 3416479) (lf 8191029990041315360788))) (node (node (node (lf 109960357789828) (lf 7305793441184017317910) (lf 109960357789828) (lf 109960357789828)) (lf 11745452199) (lf 123710025113761) (lf 136354072313896)) (node (node (lf 11879587985) (lf 114361558663204) (lf 11879587985) (lf 11879587985)) (lf 11732412989545260630046) (lf 1071985919098699946) (lf 5903624711100845686792)) (node (lf 103914386186381) (lf 129206509478091) (lf 3211543) (lf 1044916486805815308)) (node (lf 125905692565667) (lf 14295916693) (lf 1105960) (lf 1044923084412551188)))) (node (node (node (node (lf 1335435) (lf 1044939577087213588) (lf 1335435) (lf 1335435)) (lf 58827831877675) (lf 2040009) (lf 16644734987)) (node (node (lf 95118293049477) (lf 7453250302382673575962) (lf 95118293049477) (lf 95118293049477)) (lf 12550824083) (lf 130307766132933) (lf 126458467762266)) (node (node (lf 116558702747794) (lf 936857585553293354) (lf 116558702747794) (lf 116558702747794)) (lf 15235342531) (lf 17249018041) (lf 8191029983444245594120)) (node (lf 6375596059) (lf 112713566560397) (lf 3391803) (lf 7453205258689818394636))) (node (node (node (lf 11074084997) (lf 936833394954944534) (lf 11074084997) (lf 11074084997)) (lf 26941055082509) (lf 15101305051) (lf 14227603480)) (node (node (lf 1187975) (lf 1044926383752790048) (lf 1187975) (lf 1187975)) (lf 855784546461073558) (lf 127008828350631) (lf 136354744303688)) (node (node (lf 50031738724379) (lf 909835988728627270) (lf 50031738724379) (lf 50031738724379)) (lf 7822338331541218279556) (lf 15973728446) (lf 7305658325498614562824)) (node (lf 35736342732825) (lf 6375989319) (lf 3408225) (lf 936857583540027404))) (node (node (node (lf 1368199) (lf 8191102048734865047574) (lf 1368199) (lf 1368199)) (lf 8707709974640019669132) (lf 1827035) (lf 136349911351324)) (node (node (lf 2214731789) (lf 8781541979780278698016) (lf 2214731789) (lf 2214731789)) (lf 855787295844221098) (lf 199018987479114) (lf 1704120)) (node (node (lf 1286173) (lf 127557309120586) (lf 1286173) (lf 1286173)) (lf 15638012101) (lf 3195149) (lf 936857583271591944)) (node (lf 11208532131) (lf 1008921229322158224) (lf 85770966892568) (lf 7305604288900155785236))) (node (node (node (lf 221195) (lf 8191246163922941165590) (lf 221195) (lf 221195)) (lf 16040452263) (lf 15101206689) (lf 119858981978166)) (node (node (lf 1812111379) (lf 127557308809252) (lf 1812111379) (lf 1812111379)) (lf 12819292335) (lf 15906676941) (lf 7305577260705321746440)) (node (lf 121506840682645) (lf 120410416439491) (lf 3195163) (lf 828744804203675660)) (node (lf 125355399856260) (lf 14295802005) (lf 123154362794024) (lf 8191093040436098662420))))) (node (node (node (node (node (lf 548875) (lf 1044926382947483668) (lf 548875) (lf 548875)) (lf 88858040197222780681601030) (lf 1827015) (lf 1736715)) (node (node (lf 1400971) (lf 1044957169407737878) (lf 1400971) (lf 1400971)) (lf 4362477609) (lf 15369789635) (lf 1867840)) (node (node (lf 14161191059) (lf 114361558679590) (lf 14161191059) (lf 14161191059)) (lf 175926223028256) (lf 16040943847) (lf 5682272789415183171592)) (node (lf 8117288054694580748428) (lf 8634004080183119200394) (lf 3244321) (lf 6125012663782550487052))) (node (node (node (lf 7158066364012550996100) (lf 8191246162823429537812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 129204227498147) (lf 190221820583962) (lf 125354794778648)) (node (node (lf 7526974222789667537028) (lf 891813891624452122) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 101717107957927) (lf 1062975421309026468) (lf 16644882534)) (node (node (lf 10256524826167014998022) (lf 114361558761520) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 117111478853827) (lf 2105533) (lf 7453178234893030866952)) (node (lf 10805829783) (lf 130306155323533) (lf 3506497) (lf 1044926382410612748))) (node (node (node (lf 11074183301) (lf 828750302432985110) (lf 11074183301) (lf 11074183301)) (lf 130303739125925) (lf 15101305037) (lf 136354072313880)) (node (node (lf 1433739) (lf 882806692772347936) (lf 1433739) (lf 1433739)) (lf 16644513974) (lf 1071983720075411622) (lf 1117021365481586784)) (node (node (lf 120407194837147) (lf 127556906319946) (lf 120407194837147) (lf 120407194837147)) (lf 56630151028807) (lf 3195139) (lf 936845488643506184)) (node (lf 87046201075363972919787536) (lf 13893198023) (lf 3285391) (lf 6051207677487115059220))) (node (node (node (lf 40134926016521) (lf 882806692101259286) (lf 40134926016521) (lf 40134926016521)) (lf 3154468903) (lf 1826975) (lf 116559775629352)) (node (node (lf 9731940489) (lf 828755800930730020) (lf 9731940489) (lf 9731940489)) (lf 12685107373) (lf 131407411962027) (lf 5903588682303826657288)) (node (lf 1279039888305635340) (lf 15638012041) (lf 3211535) (lf 5903624713299868942348)) (node (lf 12013854883) (lf 14295916691) (lf 119855827861528) (lf 6125039689778361270292)))) (node (node (node (node (lf 1204357) (lf 1044931880505704468) (lf 1204357) (lf 1204357)) (lf 1035923583015338118) (lf 14967005335) (lf 2031751)) (node (node (lf 80999653353768227677749252) (lf 7305649328194964455450) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 97318457409680) (lf 15504007331) (lf 14228750412)) (node (node (lf 14161240211) (lf 127557308825638) (lf 14161240211) (lf 14161240211)) (lf 5033746499) (lf 24696963120) (lf 6272568599774962565128)) (node (lf 8117414157133615890572) (lf 1679437) (lf 3309861) (lf 7453178237092054122508))) (node (node (node (lf 2483101701) (lf 999913476418420756) (lf 2483101701) (lf 2483101701)) (lf 8633913991695816810634) (lf 122610245001371) (lf 14227406872)) (node (node (lf 253969) (lf 7305793443383040573466) (lf 253969) (lf 253969)) (lf 101717107859607) (lf 131407277777123) (lf 136354072313920)) (node (node (lf 12282224791) (lf 1044943977012838448) (lf 12282224791) (lf 12282224791)) (lf 125907840344261) (lf 140753327849660) (lf 828750301493461000)) (node (lf 12819095707) (lf 8117504253868195217548) (lf 3162443) (lf 828759097855049740))) (node (node (node (lf 1105927) (lf 8191075027137100775446) (lf 1105927) (lf 1105927)) (lf 130304007577765) (lf 14832738461) (lf 10469310492)) (node (node (lf 1695879) (lf 127555698163744) (lf 1695879) (lf 1695879)) (lf 172627486793754) (lf 1117020816129425608) (lf 13959856148)) (node (node (lf 120409073901723) (lf 936857587298123844) (lf 120409073901723) (lf 120409073901723)) (lf 15503777987) (lf 3482023) (lf 891813890416492552)) (node (lf 1008894837821505680) (lf 16040714439) (lf 3252619) (lf 7231799298206673846292))) (node (node (node (lf 79174032212100) (lf 127555698081814) (lf 79174032212100) (lf 79174032212100)) (lf 11879702695) (lf 15101321425) (lf 1867816)) (node (node (lf 10805715081) (lf 7305703376888051138596) (lf 10805715081) (lf 10805715081)) (lf 1564735) (lf 1071986469458690218) (lf 936825697433911304)) (node (lf 86322065875085) (lf 99739700883462732043010058) (lf 3326223) (lf 7305577262904345001996)) (node (lf 8338730055520019054755) (lf 14698569923) (lf 16644104216) (lf 7305631310497920057364)))) (node (node (node (node (lf 1335431) (lf 114361558532116) (lf 1335431) (lf 1335431)) (lf 22542605918217) (lf 2040021) (lf 16643522571)) (node (node (lf 95118293082253) (lf 828755800259641370) (lf 95118293082253) (lf 95118293082253)) (lf 12282388643) (lf 128108474425541) (lf 1867988)) (node (node (lf 117108525670547) (lf 891813892698193962) (lf 117108525670547) (lf 117108525670547)) (lf 15235326147) (lf 1728691) (lf 7305586267904576503816)) (node (lf 6375612447) (lf 130306155323595) (lf 3309867) (lf 828750301761896460))) (node (node (node (lf 4630618117) (lf 828747003898052630) (lf 4630618117) (lf 4630618117)) (lf 26941055131685) (lf 999920078253801626) (lf 1736728)) (node (node (lf 385055) (lf 1044946174559731738) (lf 385055) (lf 385055)) (lf 855785096552530070) (lf 128108608413863) (lf 1117004871196311624)) (node (node (lf 18143619768329) (lf 114362364133444) (lf 18143619768329) (lf 18143619768329)) (lf 125907840311429) (lf 17181819102) (lf 828752500516749320)) (node (lf 14966841503) (lf 8707854109071898083468) (lf 3277151) (lf 114361558466572))) (node (node (node (lf 581639) (lf 8191093041535610290198) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 15101321435) (lf 123155772080156)) (node (node (lf 7600842271574581133446) (lf 8781532972581023940640) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 105015911276699) (lf 136355080077512) (lf 12349390886)) (node (node (lf 8043618172539944263818) (lf 127557309087814) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 40136939708425) (lf 3260681) (lf 127555697967112)) (node (lf 2617548835) (lf 8265082710607389065360) (lf 3383707) (lf 1044917586854330388))) (node (node (node (lf 109960827576454) (lf 936856484699471894) (lf 109960827576454) (lf 109960827576454)) (lf 12819226795) (lf 15101305041) (lf 14228488236)) (node (node (lf 14027071633) (lf 127555698196516) (lf 14027071633) (lf 14027071633)) (lf 12819325111) (lf 15906726117) (lf 6124985639985762959368)) (node (lf 121506572230797) (lf 120410282221763) (lf 3227927) (lf 5903633720499123699724)) (node (lf 125905692565637) (lf 117112149942421) (lf 327691) (lf 6125057704176870785044)))) (node (node (node (node (lf 1597579) (lf 936856484565254164) (lf 1597579) (lf 1597579)) (lf 90068884478223274941366282) (lf 16711950549) (lf 136354475016203)) (node (node (lf 112710479093893) (lf 936842191316533274) (lf 112710479093893) (lf 112710479093893)) (lf 837769598262853778) (lf 128108474179749) (lf 16644784218)) (node (node (lf 116558232961156) (lf 1044943976610185258) (lf 116558232961156) (lf 116558232961156)) (lf 14161633475) (lf 16712016057) (lf 1044917586049024008)) (node (lf 4228112407) (lf 121510062301381) (lf 3309887) (lf 828752500785184780))) (node (node (node (lf 13221568645) (lf 8191048005539336503318) (lf 13221568645) (lf 13221568645)) (lf 1351106279510458380) (lf 14832853205) (lf 15301345304)) (node (node (lf 1302673) (lf 828759099197227040) (lf 1302673) (lf 1302673)) (lf 1515702) (lf 1071984270166999238) (lf 1117021363870974024)) (node (node (lf 85231410240267290920763402) (lf 114362498351174) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 8412634141899923931268) (lf 2105593) (lf 1044926382142177288)) (node (lf 53328528777241) (lf 14027448523) (lf 3490145) (lf 1044943974596919308))) (node (node (node (lf 1630343) (lf 7231916392896497319958) (lf 1630343) (lf 1630343)) (lf 8707709976289488437388) (lf 14967070879) (lf 1026943870812553244)) (node (node (lf 3288473613) (lf 127557308776480) (lf 3288473613) (lf 3288473613)) (lf 855787295844221082) (lf 1630363545428901930) (lf 13960298570)) (node (node (lf 18143888236565) (lf 127558248693854) (lf 18143888236565) (lf 18143888236565)) (lf 13490495625) (lf 3244301) (lf 1044946173351772168)) (node (lf 11476967587) (lf 1008921229187940496) (lf 9060024344) (lf 936833394820726804))) (node (node (node (lf 352267) (lf 1044943975268007958) (lf 352267) (lf 352267)) (lf 16040583343) (lf 17248821409) (lf 16644522042)) (node (node (lf 1812127763) (lf 828759099599880230) (lf 1812127763) (lf 1812127763)) (lf 12819292319) (lf 15906676909) (lf 7453151213295266594824)) (node (lf 103914654638221) (lf 129206509461699) (lf 3277083) (lf 7231799293808627335180)) (node (lf 1026915284114751620) (lf 990909030104334484) (lf 16644104232) (lf 6494001592850987663380))))))
set_option maxRecDepth 524288 in
private def p16019 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa4e209841906790a2e14980c1051528fe22780a3031d048e0818152823b048c007811c947b03b41ed434386320d4a19dc33b00260d0a51dc0ed015128e6022839d146f0c4c19e4a3587c60ffa519c33307fd28c619984a6945f08a44bd4a2d890a13b2515c44106f610ca514c443029a10d2513c489004d289608c83fe9447122424380269443053450fc3e908692876281853694370b9c2974a19850a08fa13fc27f0a75285e11484ee942b08a416e416780fa01ec0e081669427020c07480d68b3f003c0fc42f5808a029a166c2cd05e915b602381fc85e7122c276426584ca0c0c2b6859f05e52846224818e80db16ac0364a0f8072029a22dc45b141b0fa42194a0b835a04240a94a098a020ed24f1c08f13c60712503c4050865067e0cf82a3024928161f4843d08ae10ca4f0c4f713c1280e0a98157021e10ca4d4c4931351256e4ad83bd12a9280624a851893ff113429749fd86c601da4fdc31d063614624fcc315067927de1e0835287870f0c1b183dc93eb047c226818a8b23075c4e28591040d27ce07c829088eb11d40e849f180d6008408d45418a82116429d49ef89f213ca4f6c485094527ae06881c893d3112c29749e7859a066c09f49a584e206dc4d249e5838a02444f1c55d0b090ace159851893c3121427949af935e071210fc239043d277e4bc81fc93bb147c26b45cd8b9a154212cc2590589276e012833e93b311bc1ee49cf802e07e22c5c235015102e605c858b08a91586071826100fe08e40158560936b25e40ff49b3879e0c441a949a7860209fc29b499f81aa0c022ebc4fb04ad0966150820684ab096429582548ba713e429745d1893e0d022e7c1070a3117362b98126862f13ec12d421f811e26d410f4315862e0c5428c45c781ee0f5a0c3c179030d04ae07f812a8b5b01ec2d6454d80aa15322e2c0dd134d170e1dd899e8b83064c4e741278326049a035c04703f10146028806a80db0144036413f80fa04fa103c055040d024e03d8092843f01fc10f414180fa0502047c07b011d0dc604083708693015c1a4434b80ae0d2a104c055041104ae029812a8253014c094412580a604921b7c08106dd024603d80908013173c004458d8b9e16322dfc5d1136515162e885448b5f17442d745bb8b8216fa2dcc5cd0b8916de2eb85c28b4316842dd458f8b72163a2c5c5c70b6d16262e385888a8f174c2a345498ba6162a004c5490011151e2a380088a8b151400449d38322274a4c5c0871315261e04389869313021c4c4497f808e25fa4b9c0f712e50e1604483848157020c05540a9810602a2106c05d04190e1e0448386871702241c5421180ba0842107c05d041d084e02e82128467021c119422b810e08aa116c0870459258604389608463021c1184965810e25921a9c05f06a504c602d813080ef016403b40a78106029a052c083014901ce02c807282ab02140aa4153810a054a0acc08502b125d601f897493af150429749d589fa14ba4e9c07d01fa057c09f49a98922009a2cdc3a307b1165e2e6859a8ad3038c4d4418781d207220c2c1870a5a06122b0c21f0b2e16e42b08569011d274601c80e700dd167e2dc859e8af717442bd49cf81f604cc09249cd81d60a424b1c08712c515ae02c803d00e502e62b580b8934b03e41e180d68b5b269404945ab8b5615422b4c15d039115961c783d8871302241c441cb81ea072a002c0b90aca15a42e885cf0aa216b4036800506910e36044838c9397017413780d69393035414649c781860a422b7c56f0171049e0288137024d26ce2b280b88a9b15341044595936616524e2c051042e00bc03549c3817e034414849c181aa0f722d4c5cf0b5126fe0ef825a8b03167c2dc8580934b269405c49bd808609144ddc1df03f1159e2b380b8937303ac14445d58aaa157a2cec5d50b3926de28f82c8936b165c4d9c5b90ac116ce2ea85b28adb15b405c49b180b606cc1568130930300f44c045938b9e164a4d7c5870aab173c2aa49a980aa08644d449ad80a6049a2a5c0530a9526ae07b847d03a101c601d8070935300b4035455d8ba615724d3c19102c202e404889a58aca17442ad49a38ad202e24d0c5cf0b59267e187834a9333266405c45778b9e15da4ccc5770b9e15a22a5c0b90ad2152c2bb812a8ae717442b949978172265c2a84591933216424cec27b057116c62e885908afb174c2be45ab8ba216aa2bfc57f0b8e16c20abc08502ad266e05c85690a9615dc09349998ba215422b8c5d30ae108be043822e92ef02244bb454d8b2a02e42a6856c845f09dc117415b810a04240ad49978ba2159203ac05900e9172e1fe811e8a1f143c2a7c54f0b952656009802503f1264e042815a83d3079c0f48518932302641db498f92f2009a4c6c10d0a31262e0f682790459262613b822a930f09d411643df889613f419983ac87ab0f5406183de930b14fc2904983801e008c19e498180b20d9c03a497f820a046a4b6c31912d925f604483c706320e324bdc2e705c501c602c80ef00e125e60f081e30a3125de1e4838c80df0164037497581de01641af807083a702f406581ce839b074c05f81cc92e711d44b8c3c307b925be07a829092db02241e3838492d702241898393077e0e124b4c44f05d614ba4b3c44f0a5d2596271896384f208ba4b0c1e504550f9e1f283e7004d) (q (ReplayFast.packedGroup 6 0x135424f84ab0b56170c03481370fce0d1c3f245c380ba013c00187f70436177a2d5c05d009e1ffc3f4880b0ff204dc2e185ab1389179e2f3880c83f70e3c1de80cd00b61f4c1d1847d0eca1f140cb81fb13e61f2a0fdc05b00b21bcc06d802b0fae01743e4804f0016005c10c8263068e16b40fd87c68c330d5454686ce8bcf036c015805d1006013c00580170432098c1a385ad0ff607ee11a849f03f5168603d80810dc20e7437f40b980b22b0c02d86f30342013c05c426580be099430c8824840f075c103426588e2115c1aa8ab10c3211dc02f87e108f614bc23e801900161fbc132833d083f107c16442a3819600544c982e902a9099602c805f0dfa016c3e8813701c2068402e880108d2114c065804f071e0e4c1d188230ede02041dd802b00a61f741328a0302ba2792132c05900be1bf4070805b0fa2017440080cd017a013c16582e705a20a3c40d880905460992029c13701c2014a238c47110422a42238c5a106aa00640058821067a0e4c22b80cf017a20541ee847d0fd6281423885e70fb710943ed48218b420d54410482788fa2a32410c0cf017a104c1ee45a18c32205a22ac5a108a9049628b841080a703fc092400381c6086413185bf00a6154400180508fc3033c05e87e0900b0a0410c88e28ffb1c943f9c2e702a50d1e13181d7047a16b404983470abe164c10447e187420f623efc0cd017a0a323eac0cf017a0e5c1ec445788ae1c0e2fe8abe8c330ff454845fd88262a422ecc3d909fa135a22cc05f00b20d5406780bd07ba1d7222bc45908ae017c02c8ab70df9116622b805f08b2209a2e8c46f1561115e1aa80cf017a115c41889d91065115e3818ac106aa115c5468357103e174444687fa8ba3017440182170bf9115e1aa870306ae115a238c0cf019602f400a899302aa0ba42cd8a10824b0584092445780ba016c02780190016104c22b882f100a1f54410847d08f60a4c2e88aa50fe618641c987fd01c227142ec8a05105600bc0eb8553155a0c3c3f080ff0a8d115e209805d00b60064005845708de1f4c401881f0ba22a9419e847308e21fec55687f10fbe03842f080ff0b9a2712562c41b04991c0e02c870308b2016455887009587016402e86f7019a02f413182910df12b062348abf957e09341644abf819e02f41aa8059156e0f743a9473f890612922fcc5f90e7d2af626b84d50906129a55dc0cd017a135c27f828c9573033c05e83dd0e92234a55bc24d05920d5406780bd156e0f7440b4ab786aa093406780bd00be10841fe83dd156b24fc559c357126d2ac61aa8a8c8ba3006400585d0952f2a5454b488d893e2a3a092c07b005602442af855b0aaa15dc2df8051040604923cdcab1111a058c3cd4ab182ca057c3c64a3387c2112c519425184a20a22094c2a304d604a2557c50101460eda556c0cb002a05540cc89929557032c05e81d10fd52aa602c8704954f016c02c871e8fd7016c02c87ea954b0064005849d06812a8e27f852e92030a1c18448e380be017402c873d11c6086c48047eb8f9a1fac37d805b00b22a7e09987128fd7016c3e680590e5d1f363f5813702721f323f5c7eb026a211a54cc71b02661c02548c0150016047a51fc13510d51d2606580bd03a1186609a81370fe517e610a87488bc70bac51f45e1826e04e43e9424d9522147c20e853f019e02f42fc8a9f0bc218642f581c10bba0f742f180cd017a017c02e801900162a64550890f12ae08641ab893112a60a24126824f0a5e1134227833c8c3301640e1861900d22a343b045e1819e02f430985e100d20f74550c0590ec12a7e06580bd03a2033c1ee88de8bf3032c05e81d10bbe17f42fc81c3151a237a54ec0cd017a0a4254dc4430a5d2a6602e80590ec2243c10b88fc952310745484a9780ba016439d88ff0436238254ac219042e23b2548c0cf017a0f7402c875300ba241c06680cb017a07441488a91124e2a4e10c85de9523016c02c886b0ea604dc46548f380be01643a7821711e52a3e005801703f92a3606780bd07b91536131854c94ff0b9c16f4039807229fa545c3cf06a52a2624584f4950f230c10c88bc950b034c06181d095070e741898384885b10b44c9496783d208320ccc2e912cd04ae0cc812a95030fac1908518824705bc0914a7f81ce01ca53ec339008e129a53dc3cb09ca0c841c345b98b7216d253cc3e10a3129de01d807494eb0fa42198343082128de25284a3009628da539c2eb0a02028c12d4a71808a02aa537c2ef0a711ea611e87a8886f02240428443086d29b622783b28edb1fac3ed81610ed929ae27f81fc93eb020c00d800d010a27d40c24a69801a00740fc4a67881214ea532c25b14c7031c05d829094c3120c28c4a5f801a00740fe443b8112021421d4a5d849e0a3252dc3dd07652966044808507d210e221dc3e908ba10ea52bc27503ca083a52ac26f14a507ae0f581ed0a31294e0ee820e8a8b28ec17580a687b703e41ed405580aa075c2a24a51835e0b640a94a4f81ea06ac06b4a4d83be08aa1a4c99b01ae0214171406d80da0d22525c3cf0a6d2926203831d0a6e12e41a94a47884a0dba3d1c26104c61e8a522c047023d266e043827701ad168e0868992860f168c183405380a6266a521c04b004d2906246851893330354061820f002201ca1a1c3c7068504a60c989990251) (ReplayFast.packedGroup 6 0x61c466826b834226b20c3c26b0005049e2a8857302c20d5c001805b126e219c07d818708fa049c463418782c20d5c558893682c3017c0b0818706aa209c49f425983ae098c181855f0b260962181c23d011d05860c3805f06aa05844138956806f113401b416182c2000c0c3828d0a3e0c0c09a85ee8607017c02d887a851b0d544134253819602f43a481c908f211fc0bfc17f0a5d061e0c3805f0da9061e0c38a9d02c2000c09c805f00ba016c486887b125a03ec129426b81f61732129c5cd0ad1091e1fc833c840315a41318996814b032c05e8015001605d43f980a4830f061c0c9805b00be065c2e8887c830f0d5406780bd030e0f72004c57701f617041008008838f17542b4418782c2000c09c80e1005a044c05e800b038e161c2aa8051048e061c12985450bba033405e805f0016005c2f1828d03f209aa129c35504a311dc1d3424782c2000c09c811304a2284412385dc84a30584001813901c200b42c385550b0a15741aa80cf017a09441298565012109ae40288e3138a23ba132c00b139d094e02f80cd00ba1e942b489f30f61094609c80cd019602f402f805d002a05740b2879b0f4a054c2b482e704a1071e2348161000604e407080cd019602f402f8015038a071c0ae8165030e1e6c0a9824705ce0b443dd830304a30a243d842478196057400a805f000605840c3879b02aa10f40b287b506aa07ec3df846f0a3e091a0fdc47b0a5d061e0ae80bd0016029c22383a30732061c1aa83a6830f02f40ae800b014a057c09c80e1005a032c02f805d00b6013c00a824904a60b9c0a988b1111e226c457889110760c344e280fb03b6154a0b0c05f00b2000c1aa80cd017a016c38b80fb030e1cc40998193135a15dc2c384590eba11dc0b080dd01ca1bb43a28251074d058623b846900b2017c02d8717032604cc0e2816102ca0e9c376419f82ca067a0edc07f03b6151a0cfc0dd0121061e3a4847d00b2017c3ae416180b2017c02d8717032603ec02e873d019a032c0278161038a161c2c285770afa17040cf82a10eb20c0416582d113a61c920b0c05f00b2059437680cb017a017c02c8015001605740af87fd014904a60b289e48063144c1ff400386aa033c05e800307ba00c2054c44b006f0f841ff4031806201643a9803115420994001845708a60d5402f805b0a3e04a2001c03108ae017c02c80a9000600dc398847d0eb900de02c803708fa0d1c37a4037877a11a406680cb00b2013c132828f0e6606840c386ef12de1d1c22a807b04c6037c2b74003815211a4018800308ae0d5402f8059032e07ec37d874f0e9a0ef43a9847707e600dc37583a7030611c201bc563019e02f402c804f002a01ec06e80370ade09ac13383d90e961d041c7809102ba0584528872287e7016402f874f077a11521d3c47b0a5e033c05e83a707b10a3e02d80590e3507ee01881fa84cb016438042478a4614a41fa848080d70d5402d80590e361c7c23b847b0a3e01aa0fdc059136e17f438240a98062017402c85fd0ded00c622b845300be0174147803104ca2002035c3f50a5d00c60fd8031051e115c229805f00d6091c55b846908ee11f423d83f3032e107c409852f015211c600a800b023502a602d805f10d20384005801702ba0bac05481f911e5107e02f89b71052107c54843f380be09943f74247851e115c229805f04ca2092054c137135e0142035c28f06aa017c00b83f309b602a40ed81d7048e11c448e806b11f1091e066805f0016005c48f88fb048e08b427b81fe89b7017c412882908e3147c1fa43f383f600c4147800308ae0d5406780cd017a017c02d804f002e2ad443487d5104e06841ec893d11920e3c28084f9074e0eec070822d0f6a245c13385ad04720a3449240a9851e0d5402f805b015221fc4ab882711b604dc06680bd00be177c10c8217125e297447d40a9851e115c2298355019e017c02d80190a3e2aec1fa887b125a0fcc0d080e3043202a42ed84d70956153427e84f707760e1c4ad43f5819e02f42ec43f38a52148c229805f00b612040944093847a024a054c0cf019a032c05e805f0032002c00b84cf09fa13dc27f83d9070e143411680a912aa256448e83f30f7907ee147800300be07ec4a7406b848e01aa1f9c4db0ac107ee1aa80cf017a0f74001828f00be016c43a847d11a204dc49981fb12a10a3e1fa835700060fcc1fa828f06ae000c02d847d08e21f3c09b87ec88e317f41fac28f06ae000c1aa805b157204dc546887687e717f440f428f86aa000c1ab80cf017a0a3c1ee8703103d0d1e2298264851f106c2f7426580be016c20883f5152107ee28f85ee825310841fa841081730a4c1eb400380160d5400c8003067a0fcc22b845300be016c2084003802a002c2e5800280a7016c02c819703421c22001c38f08ae09941de835508a6033406580bd00ba013c30c844703f6068405c8aa91062201c3f08393074611f423d882d0eea1fd4297808101b604dc029800302521f8c407881d05a20a3c2f18a028173115c132861908d20ef402c83470e0216841d1847d0dc21bd406e80b8868f11c422b82650c3207ec0d083bd153a0d1c2d583a30d9d16ae02e804f0ee61da43b5839308fa1dc43b38081026e000a1a3c3bd071e07ec0d0851f153a179c1c9847d01b600ac03d81a1077a0d5402e804f09ae))) (q (ReplayFast.packedGroup 6 0x12b430541d389ee28b205cc1b10171071e273898a838b14fc29c41a384ea25820cfc389070e0f8c18983fe833b05340cbc4350a2e0b8a0cac14d015d06462648407097d05860ee820c80db0a5415a40078c12001c27f8601050617da003c60909fe1804291807b00fe181411f80070b2e16945378304800f020403d807f0a06001c300823f0b3216dc26f860d09c613841458914800f13fc30440058042003c0fe4001800a0004003806c8283008417282dd03d20ba41f48154827f0a9c1084129890a13dc25241278a2e0ae208ac45d143d039e023812081bb120c25f40b9821e10b205bc0e7141d02be1f18434814b146418a806b891e009a033c4b31515017e0f2898680ab043c2188992809f13e4248837909d9002611482568007074c004800306aa033c05e83dd00b61d24426400380aa002402d81d302c2000c1aa805d00ce00b409c806b071e013c546885b0f062a740cf81c710c1013e0358355009e017c1d28246809f0d5406780bd07ba04e4070805b00ba013c123885b07560e7454e852f1102218404083b904c615a42a885bf032a065c4388533110501ae1aa813901c200b402d80cf017a017400c800b07ae091c42d8885067e127c54e885510c2085c0eb89c50aa615742a4805303e6162c3c1406780b2074c02d800915621c6a02ac00903a605841aa80cf017a01541ab83dd051d0156004874900b601640e9816100060d5406780cd017a0174027801700aa1c3438482490e2a1c6c1eb8067071e0e4c3718719006605941dc830f033e156c2bd85af06de0dc421184d905461c1c07e81910b8a04fc13382cb04661c3a02ac74900b6044c02e802d1562091c442885b111a215410b884d0bc203844e285510aa6157413585b100b6017442d81d704c608241a280530f06029441e807d01fa0152029c165060500260e9800902c2000c1aa824d00a60d5c035802d08ee11bc23d847d08d2016c06780bd0a5e09443f0884b10f21dfc0708139032e1594094406b86ae00b4237847d06aa0334065805d00b601ac05b80af01ba04e40c88195032e221c43c883f10e6217405c888d05a20c044318857054208642c840dd815e016c065805d002a212c4218851109e019c28f80b9111a06740d18777108a210441a884904320b440a9815d04b101ae1ab802d08de11f402d835500ba013c035884b10862144427806701720ef43bb884500f6036c10c82630ace1524446884103ae08f40f8406b86ae11bc1aa805d00b6013c070813900d6037408a887910b21dfc1de80b9014a217c41c82630ad201f44cb411580b60174027806707261de43c2878101720ef404082010ef5037605e805b0032002c2a282930efd01ae09c80e1005a11a402d805d02ca04a40e289e3071e161c11a855500a21f7c132806b0432086c429406b86ae016c00c800b0526217a029c24d08de11f402d805903a600240b0800306aa1c2438e805300d6049c0a0811501ba1b8a0a0c3bd00b6016405e800b00ce15140528715071e0e64383830b0e3203f40af842506de15fc0a040dd80b601640e9824d02c211f4237871d00a60ef43848003006603740b2805900b60174386804f01721c4413185670aba0c0c047870b046a0992035c52b00d50926066805b00b2005c03f807b00fa1c3c371870704920b4c115424d83a6093402d8059154e05841238253111a1c2a129c05b03a601641268a9d0e22017438682150be909361aa816103a6091c02d80090006044c0168885049a21342f081d300b6094c135ca9d10c1094e0e9805b00ba2a4c42d424d8a3e016c02e885b0032002c4468855042e075c54e886101c6098c126849d067e133c1c783ab09561e0c104859501250936071805b00ba216c10b80cb017a0724129815d04b21e0a123c05b051e0d5c43b420388960ffa0fdc16b014d074e00489b706aa000c0e981db026a01643b088270e69076e56285ee83a7000c09985ef03a611a412641d3800604cc2f5841b000604cc2f74193882e0b220c3c42f02a9049e23b81fa822b01f403d807f019a032c02c8015002e045437286e905a608ac1758152822b01f404080bd00b2002c052854507321c9a07dc30908da16ec2d340098006044c00487eb00b20d5402d80fb0e26209c51f40fb80b20024001813502261fac1aa88270ea5002602c80090ea6016402d80090e2603ec2bc828d0e5e064c558846908de0fcc3aa40fb86aa209c02c80090006016c38980fb0e5e064c4d64067819e02f42cd40098012019c2ef405f8032002c1d482468013017c02e811500122ad4483894b138a223447a4009800604540b08357019a017400489050ad227cc4914009800600b408a8051001202e44468a96817303344f9400986aa033c05e8019001600244a38393017100260b081150006017448485691252271447b805b10de03ec016805106aa013c04083b9061e049c2ba8827119e17040c980090406268a093c05d1212033405e804f03b6246c1208288822b15442b985530006016c0938187068e21ac07d811508e609ac4a441158006016c43580fb0ae200b408a815d03a50d1e093828d030f061c001805b0aa215cc465886b032603ec4d6418786aa033c05e87e107ba155c2c4800300b611a423d847708de14bc0c3884710da065c0e2816502be1df40528836830f000c2a8857301f6) (q (ReplayFast.packedGroup 6 0x254a2ecc3e908ba10422eac515057116fe1738a1488db0ec4114846c876313ec50b40538066014a191c0a30645091e280824683db13a40f640df89fa28c2004c2e7001100d606f803484ff14fc13f41458886051214dc4ff0b7d050614d8140875f0ec429483ae84ff09fc29b45d1807601ca2e7c04906790dce1b984328b9b00fc03a44e1810a020c27045cb810602241da43ad868627dc1d645c9825a0ae22e2c59104c906e60428083017603140dc45c38a2e0ada2e0c487065a128a160c4430581116e09c81330e210b06160843908b606c406b43d7877e0f5a0a4c4e3089a052401345bf891207d4252424d818209322dcc1a5132516de3e6872f153e1bea2dac32d07ca0ffa2d8c085010e0b8a2d7c9110f52239a270c0bb018a13821e6c089079905160a581448b5b09b413984ee8b371214252859b0096128a084c1ad021204c22cfc1af13251606010859e879b0c4c013421d843a19e218fc31f070903f613d820e812703f44f3858101250b7e1e683528287050c0c481a70221051e0a384348293045c0a482de8b57164428c444988921cdc54a88e0843b19fc10e86a88b4310044bc459b890a13cc4dd84a48b230a5c2c84599880a14622c2c3e9058111262c284488b2b0f141eb45918532009a2c5c92b0eb60864485458784fa083a1b5c36b09bd161610d82150e7515fe3ab8929043224222abc3ed05321462287c0a314d90ad628b82b4889323fc54a874280af0a7c18a400180ae0002214c049023d0b4e22482d287b704142e7436b83560622191c44f14110b062218432840b0fac19141b983a206120cbc12f037105161f88434827704bc208401985d6121427d822909de00640a68443032e14d417040198afe121427d822909de13cc1e58557070a0c7c18984a30852129c0118019004a25b4044836b0a060bac2858507028a146410680bf012e096c14083db01ea161c292844d058208141b5850305d614442e485b302760b8429a8268840b147c33e866d040a1a72160c2c10b0a143c2c4ca450309143e09d850f0b69161e297818f0a7e135420a8a448b0b19d435586c5040b0814483457f89f615f617585488aaf121427d822909e6022427782eb0146113c1238a7306f2097413981f5052202f407a80270292062a2a4c44913ad10a611482eb08ed04ee09d82d70a9210a20a2c50b01ae0bec0a282e0872f0e5c297454180be0bdc2a0448185f2120416e405f80be155c352430f8aaa0c3a26ec4dd0b7210a22bdc51900d71234035457986520ffa2b9c453143915c602589b48adf145425f455b8b5e156a2b4c4650a6d159e0e180fa8acb09e40e245638a7e07142b0c3d10a75155e02f84170d2d03be07780768a9b010408f447f84fa259a02fc1f100be11fc29f854c80bf017c2a6869907821a4c34186770d1e0a141b686df0db60f6c07c89c88323120c0c8434d87d60d34191455587920e222a9c3eb0a311546022818c8a9b017c34d454988a614ea256c011004a0cf20f8c45d03e1087e22784fd013e087a239c44f09fa004c04f8337075111c604180890176032452d443d89c60b721efc0f70879017e20b805f06720cb41f0847305d2150c307847080bf105c02f43c18712033e1e483cb0641017e256805f019e1054161c3d505861b72067c05f05d20f040678548878328cc08b841507c213f422683df076a02641ee80d308ca0f04133454989fa28c41f08473074a07e216fc2e909be0b7c2a3c1a903111516042808705c1150e05d80c503a227d2238c2e909c6009c0a4847089c70a6c14e802689c307440c5430f92fa0e24187841089bf06240c680e903a10ea61d483b489b70ed407683dc80bf0ba414a82f705ba017c116848908d1017e17b829505ba017c13c8409059912b622e8194890309e429c405f852a0bdc02f82bc88ff13f40cc447d92f207e2067c513019d11e614a82f705bd11de14a82f705b911ce14d84890a310c8629f8536819f112c19983ff09fa033c28a8489064211c41c6810301a60efc239815480bf017c16e43b7866a0eda239c44b01120e940138313076e05bc1ff447185c60b7c13b822c88db145416e4469852a29e222cc049067d115e21f83e308ab012c02383fe888f0a5428c4249849208b2172c29505c910f6227899084931224124442d85f614ea20fc4a9094a0cdc513419d88860ba40ce43f5864212521f9c3bf070d0f6614a8a40878f0c641e3838687730efc1ee43ab838206f432443a9871a0efc1db42098412196a1d3c02307190e96225833514490dc629f853a86df000c30d43558006184a1a3cabd09510c3e0698130861309b411943058042008c11980d507190b2e06880d305950c0e0118013023d033e00c80ce85a7150c29740cf819e0e32168c32107190b3617b853c83db0f2c13c82ca83bf07b40ef84a4859708cc012838c854706b40848154852703dc1ee428f87960a36540838c84d7147c3974269863e008c2088a81052a04c2133c131082109961f6851884b304242084253825a0fb40884251802607f2126c0d103a109260ef84a6848f0cdc11fc1f7094d087e19b83b6842309b41484209837e18fa0f3c1e504ea08ca072c0df043d014e0728052812709a4166400989f6002201ac0350125065621f8194827f079c09f41878362061a100c44f155d07c62218a2083af) (ReplayFast.packedGroup 6 0x1bc39343ef80f602043c7431f88560f2418f435f85ce0b721adc5530b8903761f883ef004d01be01e806f0182294c1af81dd01ba12d425d860a81bb03741ad859c81bb00f403780c114a6077406e81fc8b3b00f403780c114a60d7c0ee84bd0c15149e4f980d50279039e0738673094d0f2e38983cb0761132e02181fc89730ff408e44b7826e04e43e1442789f6124c11384ee81bb132c06e438787960e1a1adc35b0e0612dc01286f10182083a183c1af05ae1bda177c0bf01a60f720acc131034e232a09ec0f907b903ee09e84170d0604f420b852d02b219ac1678695037a03ea167c4170c6d0566175864f05d614b432b87730c45055e0ac81570546043c01180d306a6104209ec52d09720bac17382cf0cb21a2435181c1027a16f4235413d8cfe196434f813d0b66109a167c52d08a6149c25c869f0d4614ec17782eb0cb21a240e0830705ce19fc1758659027a167416747758362055a3b9c1c301f70a1c07d47718622184c1a947598a0e0bca39ec591004e124c53c444383822402090c02300260482063c0c70b22267422146d583521a3a296c41308361a6a25cc2eb05ce1cf41f4852d0a4e117436a81150a761d6417e84330796282c27284b908211cf6173852d0a4e117439e8114897312e4286473d8a7606bc39e475987d2117408a853b0a3206bc37b474994ea1ce62048a0b143d1cde28b80e28c27119452545d1856214e22c2c749087113d624584f480bf1d6402f416385ce058a23ac1ab08e915e607c876c8983112c2bc4463891613021b1c3bf0b090bd60bc873685830d8c2e8416982d21ce2134c4f713d906b603d861282b706b40ad426181da0bd20f2c3e90581066e18c8268828307940a040938336024a072c26101c910b6231842c83f70c4418d83fe81d303a40fd427b808e263a109c04506260e7419f419984f6084a02fc05f0a020662105c8df0a3e232a0f7c20b03dd1d2e24180de8dd31ba43a5476f888213f41bb832b07691db61e283dc87030b041c080d7028f117c0a344f58a0e0bcc27a84fb03451dae245848f04651da61fe87468ecf03d40e8476580920ff44c1811e8ebb10241b8475b856e0ae413d863e8eb313e40cc470d89ee1c323a7c45d0e9b0fa4515474982a605640d884328e8f012418183408117022c11c85ae8e8b03044f54741847a08e4474473d934e14ea39dc3bf07090eee1dd8a46839f02ec06281ce8e73040c0d281548e6f03a4053c041014d08ae279825d07962a0a027c025045608c413c804e8e630b6405c4727807a01d219ac4fb04520b9c12e4203866a080a392c0230026046a38fc86b102e04d43a9471d8362264a38dc48b090a133a38cc4910aa51c5e07c89708e2b13fc253471389f608a427943e7804e0f9c19486768e230ba44ff450f8a02143a1f9c11d0b6d0e661cc8a3b00260fca387c0450799019e1ac80668b1f0904145455983e6163c2ac46f180e62664378470d890a129a385c13105521662384c4fb04bd08b61198a7f04591c1e25d851889cf139c28c42cd8a6e0b342928527031e054a071c1eb0465014607180508e0b12f428c470386b612dc4cc83528e030c5452146ff85d6025c0c746c587c21b120afc15f0ed91bf620185188ca30b9c32844438b220ada0a3c443028d1bc600983528ce70124090465385920ada10bc8f71212085c3ab465192f606bc16e46498f6619243784631950e1cd2310c6210c62070c0df86508c6319cc0de86528c4318c431681c10c411be640787050432201a37bc10d02a5174607985d08deb03c403b46f389fa112c19985ca8ddf020c04383168ddb14044b446eb8112021c54446e9918a04dc43246e583fa0952371c4fd08e20cbc2e545b1852a16c2172c087010a0bdc17244bf891612fa20fc4fd083d1b861a189f707651b7e0128023053d1b6e27e84a284eb120c13a403188960ccc01880de8b83026c173850104ba097c11280f9076e009a23dc0870112278211fc4ff067208fa004c22905ce0024168c25d01d6029a0cac4ff14360b9c19980a304020c8c1df847b032a0ea416883e50b820d841ee80f701f2062c12d82db0a310656199820101460b9c0ca814d031610544b946d588ba14da17ac3a305e91b3e07a825e89bb0db426e46c58822105454546ab8916141c27746a985d627fa13ac275098d1a762598536897f141c25f46998022276a349c4ff094906460c883208b8b1714013468f88ce14ea260c507098117e634785f90e711a3e3478219042e23c2347c8e50436240a28ec51d0591061e19089a503890596294852d04b5058e27d822905c20b7428a810d030e13ca0afc16502c6057a33ec4fd095119de22683fe82cb05940af45618ac2143233ac2790465057e3cb815f0f15058e0b1888a8c9308643d34051805e014231fc1e9041d186e1ed811a8c3307ac115460f83d62622028c21b00a1179e007860e88b7179c22d86f88c2701fc03e87888c1f008c19f4057804a008c02b460d81e627f2305c03d03fa07e427f84a28c0b120c26484a484eb079413a820c8313137c0d381888c0300ec08f45df89ee177a2fec27d042517de21f81148beb12341a784c28bdf0f241c245eb80960f322c2c3991479060622e858482ff06040bf45e7827204dc3e545df890a13ba057c43f015d177624583b0870f13a41c345db86ae)))) (q (q (ReplayFast.packedGroup 6 0x9141da406d85ee01b21bac51706b50dce11382e886c30de4013435d87c611841b94349874e264a16ec35d06c20802128c02504a1026e27c82e704520cd4050809b0512020c271843d05ba0d2434c837509e10b5607d82ec814f029c06f4195803206520f7c48f03dd0a2624883ae82c7112c1c0415585aa0a2207ac1630a7500261148009086203d4007801300160f2c28a8155145d0f2e38983cb0709119e14384668d6f04b43ad40a78082029a35ac47b0e1a19fc33a46af825e1a622edc5130bb619da33ac339065a199a02dc44d001e046402d40e787b6039a2ffc32d0ce907be14b81ee87d70fac0138517069e10422a4c2eb0a9103c6078825e8aa713fc12f44318012011419a41d3890a154c259896d03a5029e0df80a7018208ca207c5ff14fd0da626183690bd50af64f984310a1d08ae113822a856b0ad420782bc8c8f299c15e46438c8e0db4321465186862a2c27841558ca20552356c6ad0d6a0db435746b392f2280234cc50b0a12035a133c18108ba099a332c1eb04ed198631088ce866304a4386833109a9119e1428664832f035c23382ff032d197613f850c8c97144c248833f07fd190627984ed0a1629321e3c6e909e5099e1e382668bc3178454c45398d320c5424a422f92c608bc29c443b89de13c42488384881f0fb420789b10a7503d600480410669013e07a804f004d045621d81148bbb10fc20a85dc837b06f432081c30cc1190632081bd0cb90056399801511a50b8e35f86b706da1aea16ec2dd035e0b8a2c2c343136613b21dcc64b0c510df60848409015d0b461dc83b484af1cbc3a288c6809f013c1d741bf85a2095a0cfc3e5087e1cfc2c2837d033d06f60df81bd0d65192e32581c10c811d161ab88c88e7f008c21f83830b0915a62848568875f0de44f743598a2e0d6420840c98106022405d80c9075d1cf627c847101e91c3e267894a861f0c3c011838a8e1310943af4305873a096c275830487d709941f5802687a7122c53c435186a20f4a381c02306811c061ea894a8def012c19f46f180920d021ebc39507ad038606d80e10f2d00b6016802b0d911ac649f8ab30ea519f607e82b88ce30d5c459426b84d61cd2333c5b30ce901ae520806b0b55197e1b782e90cb709b40714115885204541bb814b004d195e043808314c9152627f85488c4f021c041825c845b0304116430989fa2af433e405986de016417440df84ba0c2412f40318062037c2edc119022e16ca2cdc03101be046408b86f30b65164610083cd0a1d119e23385da886f0d5c3ab43ab8e8a0ec2104c627075608243584195889a065220fc6131491017621b805c87ef130420f410787ee041a23ac0f708e9130624386f087df01f41f743e587ca13020bec17d07f60472115c22b09dd0e0605d859085030fa41c0408b8502022a004c4fb0011151627b859a887b151421e46278cb6189c0e1865e8753004c05080490751117e52c8700875f0f741d7434985f60be41a441b58cce0a1433841b3836a06cc29d42678cae0fa40a2826684c3098412f443987c210fc21984390c9e117c37b470187d215ea378c32b0db51ba62848384841f295c10746bd8ac214e413e82bc8d73117421f8a748d130ccc36d442988ba2832083c107085109be24d835a841f083c13782568cff12142ab46758ade29e2254c7270b9a12a2339c3e10821195e1f481468c9f0f8c28c42fd85fa035a31bc0fb04b918c643581370ea5132e12b84cb04b512f628984bd0821188e2b7835a88db0b9c23643eb87d615ea30ac2eb0c17028c227818a846307ac11845ff85460af22b0c5610a7117ee27c89e88bd71ae420b86bc8bbb11743a441c98a0e14f2061c0c301a607222edc46501ad151e3db8945072224da02dc05b0319015e02b833e85d30bac17441898212062206ec1af0a8d000e00180dc86b7000c1ad45c580061cf213dc00304f5031e00180c68703000c1c0406b800601aa2bdc0030af51706001870e8b7b000c38045b9800617aa1f3c00307cd16ae00185aa8b67000c5114591800617020c3c003030d10f6001843c83cb000c0f24149800605221e6c003079915be001859089c7000c271441f8006107a052c003014913d60018a4e88b7000c4cd434980060d221d8c0031425035e00180d6804f000c013435581ea0ec213bc2330cea09dc29c42e98a02028c12e42d3897e118c4b684f48513145429a84ee842316b44dc41db85d22a6a0cec51901eb000c4d440cd8a0e1772065c45d06e102f627d852e80bb000c0ce8a29044a037202dc5b9031d016607a8210802f13ec277401586ae2362001c015136e000a005c43f1469000e00b800b00b6000c02e8059017a033414481f90bf1016e02e80590006033405e829103b600541aa805b050e16cc16480cb0c6215bc22d40cb819602f40e882d3039116ce001805d00b2033405e8291151e17e220cc4ff0d51000e00185fb083a17fa1b7c2eb0146140412f42d385d613fc169401583b60dbc00a800b0b66047c20c8aaa8b6710541b742f185e21ba21b7cac506dd16761fe84288adf105c548435586aa107430a45538a0e131a2a8c0490aa1130e3b085db12ad11fe28a8517098611fc2b7427989da13cc13c86188323141c0c841dd8912077425241e784aa03ec38481e6885708dc3cf43f186820cf427e873e80df) (q (ReplayFast.packedGroup 6 0x1ce42ec405b801a13ec07d86a9013a016c22b827d04ba0a0209dc36b0276137a0abc299052a1c7409d8992803b007435a8153882e1a92063c759018d03c62bc8260818f133c46f4073807203c4039401d807e145400e8415018d007623d801c818f00fc28a82970532031c0ab829509f60f84013838102c6054c1ff8525082e06340ce84a2833f16dc167419d89aa067c28385d0831b0a5c0fe4153807e0a5c14c815282af13ec07d83e1089a19dc0c683cd048a13ca0a9c67503f9050e17f868e818f00fc14c8297052a14541f08085004e031c0d8812f02760fac20a8311001619dc0ab40c7807e0a5c14c8085004e0a540a9844d0b6a07f201fc3a7082e10542098a79090a0f4c01f844d039a0b242698209119d00fe01f841504ae104c53c849307a613ec1f083ff0096074c3a780c702ae094c39e40c787c20ffc20980fb014606e42f183e7028626ac3b3822b076500fe20b83d309f603ec1f08627007e0d540ce403f882e105412b841314f20f4c27d80fb07c2080c01f8677006e1cbc34681bd09f61244063865107aa0052063c485018d00fe07d84fb0c4e105c20a8413090a0fe4022803f017a0cd412e863709d6031c07d827d03ca016a12bca7907a6095c20a8413082e11d62488485092613ec07d8473008e00ec02081190c6e031e0e684d3018d11ce01385430235095e1e9841706a9031e1648a57042e198200dc415082e003c00d8075082607341aa82c908e606f412b85ea803704b414c8023001e006c01080fb097211d41298623082e0b241aa80c7056e0b643b544758042179c28084ca877329841aac12d053200841aa8652837b06f41dc447387da0a6438284f084df0cdc13744638d621a320c0c59f0302054a12dc73704b5051e0d581468843047452286ed0b01103e06089c084cb042c13243a187420f52138c27304e10f663a289aa834b07340d24215917622f410a88c2834b188446f40f781ee18f20b5c4c104a1030e0d2816b01850cbe31784170c6506960d2832e84bb13ec12e43978352123a1c0c50107010d76069899e82c70f8c0b1430589061a4a173c1af072d08ae2808304844313ec11541d3890a192a0abc77502ad067e0e9846282c7008c0cf4115888204520a8c1351109053e1f1844b06ba0b9c23c847707b205440a7822102c6035a1d7c53f075d0fde35184170d290f7e34c85de87a31b141ddc6df0e310d661ac84d4806f00dc0e64283850618aa1d5c51f102d0de6282867a86ab0b2433e432f82d60eaa16ec8db11aa0d5c39a41dd8d320d5209fc9850a7e161c09f819905560abc0ee84f70d790ad629f844705ee0a5415a42cf859e18ea16dc6430c990b2e02389f0857b0a5420742b9890e129a123c409140d07fe34483330de6176a0b7c041020605bc08d401d803a021c006808903fe13ec279422d8b320ae210fc41d082a1a6a0cac0fb0aa5031606281b10222009a0a6c4230719052e211896a828f0f4406b4037806e1082080c1010b3902ee05f80c10176138c2b7830081ef19140e0862481c714fc02f40598d760a6c26684ac8007000c2f182eb0c16040c04280a300b20ba453981f513861dbc4c981951489016600185e305d6182c08180f7010a028c02c81f506561dbc1918a8105b60b2c2d140598006178c175860b020603dc042836f01c611cc2d987150656009c112805881c70dbc13682eb0006182c2f1810301ee053415e80e280b3270c4c940038006016407b8145890a0f6a07bc0f7090a091c23d81f506e6009a07bc32b06f101662a482dd05d6113c051818d000611ec24283bb021e2632001c4ff0afa028c22782eb0dc62a1407b85bf05ba0e34197821f00b20a6c1fb8003029605140a3818d0a661d9c0e88105045a29ca02cc201093e0162197c44f0dc611d40a283ba85bb028c22784ff004a008c00984c1065616441ef82dd05a103de28780f7065d0eee0fa8058865f143c191832f07b909f6292852305d6025c36786fe81b712d413e8a52805700ac06d83ba87230c341c883bb8776156c04841118a26145408844198a7e10621e5c25107950bb60bd82ec88ff145c35882a9082107d60fb81f5004d098e13e863f0e0e12d4153847e840f098c10a8206831f063c0c581030c011a1e35081c30d0d1d4620e807700ea02fc00781308d27132434945b18096011406f406b8b6201aa391c7510eaa10943914749945e14543894635818202fc180439785ae168a1cac395072d0a0e14182870c691d160d481ab06e10976111825c849f093c14540d581aa271a2e4c18f0b920632381c00f0e051cfe54083848e5f274407880768bfb2a14149427184e207120ccc1990bfa0712374c7f10e6604d442641878af2061a316ca5504b5148626485208c5718ac142862c8cbb1974190458781fa161c0e243f78536009c0fb83f68d6f15bc35b80268d7f13fc0fb8339068d1aee27f848903ea129a2ffc979037d17260d287668aa3125c2a845c38a7e1bb2129c29904a50c261998308894b08ec489435b89461294025835a8b7f113c4ea433786560cdc2b74551867217fa23cc2e708f10b4616883d489e30a642e4448f825e06ac2e1841089032a041c54431889a04642a8867686f30de419143af852a0e9c173848105ee15820dfc1eb037d0e9e14a82f70b7d01ae14a806a8703112c144832906f2) (ReplayFast.packedGroup 6 0x105c00a800b07c229e400e80390052104c025804708ae00f402182030cee120416481cd0baa1024151815f09ae00dc49d403987c202dc4ef801a803b0f8400a8a41003602dc00e844b0dee0f8400580b70036005453c84b1003a112c222806b00de03a201bc7570f7225344a388ad01c20e4200ec01b07c225e405b845503f9006e20a80c3082e007420983e1003614a41ff83a10129006e0618417003a104c1f0801b0cee00dc0de82c9119d006e1fc80fb0c4e00fc00a80b707c200e412f80451482029419f836f003500e607d8627018e14bc01f824303de02dc109804501d600e40618015003a104c20b83e114f22904052833f025a0e8c05180af025e029c062840713961312053c01514f212f4053412f88ca0d42057c4bb015d031e06184170c6e09b4164829101f2252a053c4c50816029a01fc0b7082e134c01f40af8592085c0d2403f807e140400e80a907ca0f8400a80b7082e002c53c849503d618dc1d18094807f104c05b83d50bd6007405b8015001603ec1f08a790a7219dc1ff80af0a5227ec01f40af802a29e400e80b7001603ec1f0867707fe130c2948073002600fa00ec0c7003a140405b83e1002a290420983d508b202bc20b8a7709ae0da2063c0af003a140405b8417099e104c1ea8a7707fa0da2057c015003a29e4291841e80d727ec0f487050929007600e80fb016e105c00a800b07c229e403580af03d2125425e83fb0a5e14cc32940af803a005453c85d501f60fec28e852e80d7005453c801d01f60fec297806b014f14742ea406b81f6005453c848d004a083a00ec0fb0c4e02dc00a83e1025a00740248315067e009c0f582e909710076035812d001603ec1f080af003a112c39c80c70235007600e80a6815f01ac0618413025e04b407d8627082e02bc08d804104be072c091c1bd119d02be00a8a79025a02dc00583e1055e26c415e835f087e091c0f5840b15020fd4262814f070d01ae0618413016e04642058409015e01ac07d832300e603a61ea836880d70054005806b01461202035c12d016e002c07d83e10c6e097c32d846900d608941fa40af82321134097812d016e005400583e10c9e017422f8433015e0fd409181eb0c6d031e22583a8818702dc20b84d6816f064c20a80fb002a0f845308a790912121c27f84170d7e195c35b40a188520b6c4a240678a7e14ba01fc4950d66007600881be802b105c20a8515007e007427f84a3047e0054209829901f601d41ea84d50592195c333834f08c5007620b841500ce005601f8299052e0a54005801d0029019e20980a0803b112c28085cb003a02a4013811b06320c8a00ac03f002a0a6414b82950a2a002c1f0844b0a02172c00e80a9004e046c102861506ee055a01fc417007e0a5c14c80670106009c33a8413064e0ca4050c2c907aa135c4a54067852e0a6401f829501f6105c005806701421a9432b867481430a5c535406781be13fc352403f8a2a08fc0a94015852e0a5400580fb002a104c01f804b008a16c429182770daa1d9c12a403f802a104c01f8119039900fe20b8415082600da00ec0fb07c214040508203008e037a00ac413049a007400a8a8500160f8401f8299052e145429b853b0a1a0acc1f5403f807e13fc14b829500161cdc00a8a8503560ec427a86e4807f007435481cc802b03ec2098014803b104c07d801d002a15ba00ec297003e064c2918299052a145400580fb039a00740338179007e034409781ab03521cdc15d83eb0c59019e29281cd0326148c14a800b01f60f841f281fb02760e5c074803f83a21d9c060825a803b149414b81cd0a460a5400580fb07c2037c32f82f5018607ec09d40158a86073a005c03f0a2a0a5c14c800b002a00740338089079a009c209831906fe105420b80b700e2171c1648462816f00fc28a84fb016e0f840338015052e0a64044802706320e0c0ab800b023603ec226818b048a13bc04b86af007e145427d80b707c2019c00a82970532022401383190706055c005811b01f611340c5824509de1aa42988410816f0f8400a803f0532002c14b80670112009c18c811b082e13ec226838302ae0dfc2098515003a031c2778223059203ec0a380b704bd051e07d824303160e5c3b340c7811213ec07d84e90bae18dc2d680b785ea025c0cb406780160ff400a803f052e0a6427d851509e6021c0138205069e0d34209800b003a105c203840b07aa019c26780958592252a033c51509f60d64251401d89f600742798087004e1c941948322803b02241b04015882e00fc00584fb0a2a29f4352400b807e0a6414b82950a2a13ec1f0801d0026080c02d801500ce10e400584570b82101c31b80af14a20e1c29e4067802a13ec01f851507c20074101896d09da0f3c14a8013082a019c1698352802b00fc00e8515047e0f841018413002a012c01e84150bd60f5435889dd0985005627d803f0a2a007400983e10406058c0788223082e0a5402d800d0826031c04a80b7008a1054346818d09da165435882a90822051c0de8014831b17bc39d847e81e30f1c27740c7803a13ec07d825f018e0fe420a86f50099031e00e803f052a016c20981cd003a0f841ff8413040600fc14a805b082e058c20a8515047e004c27d80fb037a063427680f1018d06362f7873b024a0aa44654163807e0a5400e805b087e))) (q (q (ReplayFast.packedGroup 6 0x9600c8017003614d400e81ad019e14fc03c845d000e13bc21d8493089e174c04f804f03061024088401d819e14fc03e807b034608bc27584e9038a06dc307845b063e02643c38795081a131c0eb878c8037006429f8017003608bc2748321038a1cc4307401b803a01ec03f86ca803314fc00b80190036020403e88a900fa020428f88b6803b14fc00dc17502ee00aa00cc53f010201ec03f87ad07de08bc00c8371038a02e44b281c704f1006603d808100fe1eb41f78989035e00840c04017810201ec03f8017004a006400d801d0f5a0fbc1b8832104fe167c1738021021e139c119401d819e006c00c8025002e007401b82eb035a00e401e8a73138600fa01ec03d035900fe4c98023020625bc2f18384807303441398317069100de00d8320803b006c00c802503da0c8200dc01705d601f403d801b017e06c40d583ef031610741eb87908037009400c801700fa01ec03f85c3003615542f7802315020eec38e87890f1607b415281c48037020403d807f0f5a0fbc4c985a30172008428c853f04ee1214304401981c6009400b801b019e0f0439f822900320b5c0d64019866a00642368a7b0795006e00b807b00361b24012808100fe1eb41f782d904520fbc175807d010201ec29f8371038a114c28180070a5e05b43ce801d0bd2179426e85ec803b020403d813308121e0200dc01b002e0fbc0b982eb000e019a00dc025002e007406983c900720cd400c837f008e006a00ec389066a007400c856c804b0bac29f8024802f0bac29f80250c1200fc29f8037012e028c03e8081083213fc02c817f0086005c122870d025213341ea8a391169005e02c8043090a13fc03c89e101e2005c54080cf0a16065c36f40438a7e01f4040807f078209dc44e403f8a7e00dc04b809d01460bac03c807d010200fc02183c10da1010e04b809d05d610b40ed805d0496118417082f901ad00fe5178229053a0b8417d81dc806f14fc01b403d82b625b409284110e7e034c02a403983360e2a01bc17705d600ae003852e804f104c30e4025800e2a6a00ac06300c219a2008c5e10dd1002620a800b01f6104c01584fb00120eec008844d004a005408480270b92016c051824303a61aac35c80f0804f005407d80110826113401584fb09c2002c00483bb07c2046408b816f08e609ec1138636802b03ec0088413089a00ac270800b00120eec1f084310bee009c08b847304f60dcc00a4027889a104c01c402581f60044209844d00561384005800907760f8401b8025086217dc00e8027022e00e60c484df06d603740e483d10a79009601584fb0022002c00483bb082603ec1f08025007219da012c119022e05bc0128472807300dc07d80110826113401584e1001600241dd841500b6074c02b8a79021a0a7c0fa82270bad00de00883e106de000c1d289de8023002c01580090776105c27d841501f6004401c86ef006e141c1e982f3084e009c08681050bee00f44b680a9005600dc1e980110016105420b8009077603ec01c86ef0916141c213802704ca04342fb803d09f60bcc082896d080e072405d8413039a0b1c1ce825f0ad6067a01ec4fb0d56141c25f827509ad00de00485dd01f600ac01c86ef0022002c1dd84170826105416381cd006e29e430d803d004e042c03a819e807b002c0158009077603ec1f08015007e02a201cc00b001200ac20b84fb0826105407d83e1007a00e42ee803f058e0fe4297803714f20a7c20b802b09f6104c20a8a790b0a042c09285310e2e13bc3878241066100fe4bc8493044100e6008800b005600241dd841709f6104c20a80fb0a0e1aac375848b084e0904013826507b60b1c0e68038807b0044005800900560eec20b84fb0826105407d803714f200f428386ab0dd6109c1208243004e01cc132810d07b60b1c0e685b702be18a201ec00b082a104c015841700120eec01b8a79002213ec07d83e10bba0b1c0e6861b015217fc078829f0482042c01cc073033d00de38d82c7039a048a008c009082e00ac209841500160f84008800f053e14641e9803708ea080a01bc4150826002c004802b07aa105c1f08011001e0a7c28c871b0016105c01b4009805608a406684fb0826105400580fb07c2002422585fb0e9e026c144897908aa10f43288471029214cc01c8672801300ac004841508260f5420b80cd0032133c0058037858e252a004c02b082e104c20a800b07c2002416383d5006e00f428c871b129500f61f089790056145414e897f060e1c4c2dc83ff0a4a03d201bc0fb001600ac20a80cd006e00e411484fb145e1d24170896d02aa19ca01cc229054628bc170829d05f604c201bc37d0d7100ae20b800b07c200e4015826703e20e9432f8979022900ae01c844d02ba104c20a800b01f60f841638037150a17f401e830f01422514171803f0cee24dc0b482f500e20c3445587b70a8e1d4c358802b080e252201fc3fd089a06244ba871e807b14040518a6d04020ca41c640378072104c20a803707aa000c35240378072002c163844d082610541f0803d061e00dc05089450d5a070c36386c306da1b0201ec5e307fa080201cc00b08260b1c0e681bd0da500de1ea88ca804b26fc12f401d804a005627d84930029006e27d81fd03c6005611380f0801710541f0800b002a02dc00d801d04a21aca00ec01b016e) (ReplayFast.packedGroup 6 0x33e0c8801880a3014400c40cd860a0062065c7510031031e2e18018818b197400c40c38332006205fc521003102f63ae8018817709fc00c40b9819e006205bc321003102d61b880188167261400c40a9838a0062053c53f0031026e2648018812b146c00c40778b0e0062032c019075620c2029c0b30ca9002600482ce802b0d4c00383028013006400488cb043e0054029871f02fa001c20d807706062a140bd894b0a3614bc0328055080e1a741a94065893a1da200ac0190012232c0d3841b049a2a141d887b70ece001c03b815d00a61d4c10f801500ca01a4202840b00aa252c28d809506760e3c02f86ed012215c430c855f11ea02a448c858d03b207ca04ac019043e014c20580550ea6252c00488cb034e106c1268a8507621d9c493800700d2127c0ca81b48013087c0298753027218c440b8101001101de0298753039a04744658139102d014e00c841d003227443db8095119629dc2e6872700ee1bd440b893711ea0304493809b00a61d4420584090abe0a8449f8949080a26842c9830b077a0d2c10384ab0c7e1b5a04ac0ef06ce252a046c019011a147c04a826b014e231a059c66b00321a0c143853f08361a540e084430b4a169c2a785bb0a2215cc23540af81f602f2055c01906ba158a04fc49701cd01f604f804080f3028c1f6825880e7042c035c1b30261012602483f080b7006410586310a3e1d8409b888480b3012c23e4047830e0062022c66f04120852020c4db07a900ee4ab80a70ec100a6014806a806f086419740358afe149c4a540178d06005c07b40298e46029c014403180fa01ca014c941114e109449e4027815e204200ec48508f60d6a00cc69b000f105c00386a4801722e44af842512b9001e20b800b058a001c20a8019082628cc3804007882e002c1628019000e0b3c1f083ff092e0ce420a841314660f540058075102e1c7c3a985990272042c0ac4007882e105400c841314660f540058007093e260416782c50e3e00262058054800f007420b8415003211342098a3307aa0024003401d882e1054294834700321134519800914e1006620b84150016007427e833300320b1401382c11295006600c802912fe105c20a83e114c21352014c01d082e0064023841507c2002408b80b4803b105c20a841307aa0f8400e811700120064023819300b2252a00ec05b0033105420b83090826006420a841700160f5416381cd037a232a00cc59b082e10540058413058500461ea86dc8017105c0a9800b0062104c008803b008e010408c821f037a073419c870d0052004c059838f089613f403c874b0dc20ed416886a7077e030407c82490a1a006401b801d064a029c2d4872d0dce1cac2af8034803b230446b87990e820de200cc8dd003a0de2008c03102a60ce420983e10cee07340de801105921834465401182a600c419c83e1082619dc0de81cd1466105416783d511a61ccc00880a7003100c60a983e10062104c0558677037201141dc86748157054c0188a330826087c00580ab01670f54003403182a60f84018810514c20d54018c21f02a6002c1f0811b01661bcc01880b580b207fa059c153001602cc23d86b5132a1712059c11b00161504209800b043e0f841ea821d04621b6203fc99500fd02c64168833084a1f8a057c6fb014e204a056c7630e121ca2054c7b7124e08f447a409b90d604cc4654073813601ca04fc509013e14da021c0970116010a01bc345006d029e1ab803680cb019401b406980d200da052c42308a1028e2118992808710d402140a186f6010a04fc461008502762178042813710fc021409787d2010a000c3bd000102060d78180805f086c0174063810e018a01cc3650071014620d80e2800f001c366401d810200743d582370f61007600e84a4805f00bc028823703b2156204ac51f1191023616e803681171174021408191d61e8411c88ee80ff13f419582b880fb0f8c021407b8e9a010a03cc44b076d01ce219804280e3224c45182190e5101be258851880d724e449a84251149019e37881450b39018e06b845b0ac90186289837480bb11ec52f4027806e128c4a58027090e120c4fb405b80120b2a02cca6903f213540f0857a80af110402140558d6200da021c68500860fdc33682870ace0b3a022c32d067215ba021c41b0d3d00fe134839b0a8900f6079846f078500e6079876c806f1a04334868b059e1dcc20983f680030684000401b8b5e006c21587ae805705443b040018002152a013c93b086e250a012c5210a46181200ec239047a23aa00dc5af011608ec47640198816236200bc1c30d29001e3488659011a19e2000c001082e181a000c0010be6185c0038167004e187a003c61700f601fc2c185971432001c301400180021842003c0090c39000620d80010a7e001c38886068003005c29f801900360004190801d035a01f403f8363113d0076274822e800300940e2801b002e006400e81ad019e14fc03c807d00fe032c3478417000e05fc444800100560a3c36f897680571a641dd80990709000603f807d035a033c0658a83113207144e88721000213941088557112a153414181390fb1000603f807d112e06b405680b5016202cc147839912fa25dc154889b0ce20c0c25b8000804b006c00b8019003a06b40678079036e009422e83c1051a25dc04c82fd0dbd)) (q (ReplayFast.packedGroup 6 0x1d400786f514ee03bc4e88013136e14b400b8019016a1004223800d002900660028017043e002c0048727002201d400786f514ee03bc4e88013136e14b417b82ab002b028c0c280448017001410f80a7080e107c37e82a50169000600280030002004410f8007136e14b401e83d507ba03b436d816b09fa120c062808b029a0ed4227805280070044009821f0a5a029c24d84a10aae167400b800b0146000c07083d507460e7c0c282d50a5d002e2ab801305ca0a5417b80d1028216f2001c0050022126c2ab8013002e028c000804b002a1674385800b043e1c9c4db80030802221405a80b1015a0aac09a890f006e24c2001c0050022126c2ab8013002e028c2ce870b0942012c000800b043e1c9c00389b70a5a029c150897900b2146433280fb054a0a9c32b8aa304de000c052858b0df201c40ae80931241005e002808b012e008a00ac08901720c4c0a680970b550006002800b043e00443938013000e26dc05382a109b209a4067805d090a13dc33f877101ae1c2c068859d002a075414d85a103be12b4320807b00f20f7c1c7803f029628e406c85d305aa05744428017005a0004451879301ca2282000c0ff025615d42ae80910f661e8c3df80010f81005e00289b70ec1005600280cf043e26dc06b848501a209a433f859d00261c2c008804b014e1dc42b484f700ba002c39380070a5a0a840fc801d0b7209bc11a80af024a27841ea808b137a006405180a501b2057400186490df201c4019808f0abe15dc09588848007001410f852d07aa26dc197802b0005002e0028011043e001c4db828b14c6038c2c7824f03ee0a6c030800b002e0054134848509e609bc51b40178bea120c2d54015800a26dc145829b002207dc531821f0a5a011c07180d50e4e001c05380c50ac2101c152800904de27e2008c005136e04a4008828b01c6273407d80cd09fe0a6c06e80de802300144db8007043e005405a8407080200340084015800a26dc10f80070556004602485f900a603bc00884a88027029c0a1401193a214a4295818e8017001431f800b001b001415582630151002600289b70029001610f80130166001400680170aa2029c05f801100ee12b40f48a57092e10040048393007a27bc06240118a5a004400280130166003400b8497066e08b200bc0070d2d0036009800d003e005c0038340802f005c0418087010a004c059852d0dc61bcc27e849f14c6113c0b2809f0036073c0af85f0802f007c0068013000e0cf2009c0070a5a001400981130076008401c805503760f54207803d027a0f7407680c9002e009417b80270a5a00f41ee80ed05de0f540538401012e01e40c2802905aa0e52013c0050a5a004c089803b004201541ea840f007a04f41ee80ed0192005c01282b1016607a403780fc804b02cc00280b50152102420084b501b60adc0f4850d009a0a6414a81e7009d005e0028017017a0aea00bc52d000a13c403680250076008402a803d07ba03b401c81bb0026044c0138081030a005a013c52d007a0f7407682ef07aa02cc0538005072a0b540c280a3013a0b340178411018a12bc15940218076004c089840b001203840cf40138a5a02cc00980310011004e29680a7000a0084013841f0c26100c2038013088e155c40c80bb016a02dc1a783190012143440a808107aa1f6c03d40218a5a02cc053811d0606004c02a805107aa00f4010844f0b7e108402081710e1a053402140138166004c2598407016d01462968035007100f623283c5016d00d62968062804b001420281268043127427e83d500a90016012803d000e087c20580210166025400280550e0601aa002c03d00420094202840b043e14b400382ef081e149c09889670e06001401c84490d0e0cba010c025043e14b402882ef026200842078007007a083402b80350cd5015e012821f0a5a01441778131021600f42cc8527081e00841068007093211243354051804a102c10f803d1296015404a849700e6166201ec0cb004900e602a85fd011900c601e8039016d00be1ea8057014e13e4050807c804b14b41fb802f0a5a014410f8031050e0024293840f0c1a00943a180690c71009604d802502c215fa018c52d043e002420782ef0a4e00440288031065e18342fe81c3117e0a14059809500be1bb4180846705e2198a028c0070d0500be10f852d002200c4227852d007602cc01780c3018e03a4145807f009211242c0849f00a20eb402a405180a2029c22782ef01560a4c1ee80410182026431a85610142028c00385888093001c335403b8c1a0022018c0070a5a0734004860d07e60b3a017c4d10165004e16f80128007001c00180a70012087c03289b70092087c00489b7014e019453b8015080e100c15f841f004702d41528518802b00ec4a9400b854e1c12001c52d014e0024032821f136e000c203800b00272a2c05b400b8686008c009831d06360afc08f8015088e00c406980a30015000e00489b714ee00ec4a983fd0606002453b89b70076254c00489b714ee1d841fe85cf0e8e12e4080810700ce108402f80030b7e039c11882ed0516248402d802f1261012618187650842012204fc121013e1bc2074c4fd09a1039e00489b711f9018e34386388033018c00c40e384e20062012c025003103861ec801881bb0ebc00c40d7827e0062068c2b50031) (ReplayFast.packedGroup 2 0xa0afc003800100061a5a000c00b043e002430680e1011a000401a4009800a002c009821f136e14b4053800913a203bc53b86f500ea1c9c0078011002e144c28a800d0c8e0bdc1568411002a022a00bc005043e002c00487270022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16019 : (runProg 6 (evenMask 217) (s16019,get4 s16019 0) p16019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h52 h54 h56 h58 h61 h64 h76 h84 h90 h96 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2931
  have u121 := Z2932
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s16019 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z7100,(R u1 Z4 1),(R u1 Z4 1)⟩,Z919,(R u108 (R u107 Z2216 107) 108),(R (R Z4191 u26 26) u90 90)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7278 u40 40),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1182,Z2504,(R (R (R Z5340 u26 26) u90 90) u96 96)⟩,⟨⟨(R u65 Z415 65),Z7581,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1600 u96 96),(R u126 Z2818 126),(R Z6743 u40 40)⟩,⟨Z693,Z1911,Z3447,Z6911⟩⟩,⟨⟨⟨(R u65 Z31 65),Z7149,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,(R u108 (R Z2294 u76 76) 108),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z292,(R Z7341 u52 52),Z292,Z292⟩,Z1341,Z2605,(R (R (R Z5397 u26 26) u50 50) u90 90)⟩,⟨⟨(R Z491 u90 90),(R (R Z7680 u40 40) u52 52),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u65 Z1704 65),(R (R Z3119 u122 122) u123 123),Z6767⟩,⟨(R u7 Z723 7),Z1962,Z3613,Z6952⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7188,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1103,(R u126 Z2382 126),(R (R (R Z4836 u60 60) u76 76) u96 96)⟩,⟨⟨(R u71 Z321 71),Z7436,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z2661 u123 123),(R Z5736 u60 60)⟩,⟨⟨Z621,(R Z7751 u28 28),Z621,Z621⟩,Z1762,(R u127 (R u126 Z3293 126) 127),(R Z6819 u28 28)⟩,⟨Z774,(R u71 Z2010 71),Z3763,(R Z7034 u52 52)⟩⟩,⟨⟨⟨Z155,(R Z7243 u40 40),Z155,Z155⟩,(R u7 Z1132 7),(R u127 Z2441 127),(R Z5040 u60 60)⟩,⟨⟨(R u7 Z339 7),(R Z7491 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1497 u125 125),Z2748,Z6713⟩,⟨Z654,(R u108 Z1861 108),Z3378,(R (R Z6876 u40 40) u52 52)⟩,⟨(R u65 Z845 65),(R u121 (R u107 Z2112 107) 121),(R (R Z3998 u76 76) u96 96),Z7065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7121,(R u1 Z18 1),(R u1 Z18 1)⟩,Z940,(R u108 (R u107 Z2222 107) 108),(R (R (R Z4291 u26 26) u50 50) u90 90)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z7295,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1229 u84 84) u96 96),(R u121 Z2542 121),(R (R (R (R Z5350 u26 26) u60 60) u90 90) u96 96)⟩,⟨⟨(R u65 Z424 65),(R (R Z7595 u28 28) u52 52),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u127 Z2865 127),Z6749⟩,⟨Z701,Z1921,Z3472,Z6920⟩⟩,⟨⟨⟨Z35,(R Z7156 u52 52),Z35,Z35⟩,Z1058,(R (R Z2319 u46 46) u61 61),(R (R Z4749 u60 60) u76 76)⟩,⟨⟨Z296,(R Z7356 u28 28),Z296,Z296⟩,Z1370,(R Z2612 u122 122),(R (R (R Z5413 u26 26) u60 60) u90 90)⟩,⟨⟨(R Z518 u43 43),(R (R Z7695 u28 28) u52 52),(R Z518 u43 43),(R Z518 u43 43)⟩,Z1743,(R u126 Z3207 126),(R Z6777 u52 52)⟩,⟨(R u71 Z739 71),Z1968,Z3635,(R Z6972 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7193,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1110,(R u126 Z2390 126),(R (R Z4883 u50 50) u76 76)⟩,⟨⟨(R u71 Z326 71),(R Z7446 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z2694,(R u58 Z6029 58)⟩,⟨⟨Z631,(R (R Z7760 u28 28) u40 40),Z631,Z631⟩,(R Z1787 u43 43),Z3321,(R Z6837 u52 52)⟩,⟨(R (R Z805 u76 76) u96 96),(R u71 Z2018 71),Z3827,Z7040⟩⟩,⟨⟨⟨Z161,(R Z7250 u28 28),Z161,Z161⟩,(R u7 Z1143 7),Z2454,(R (R (R Z5076 u26 26) u84 84) u90 90)⟩,⟨⟨(R u71 Z362 71),Z7504,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u126 Z1536 126),Z2761,Z6719⟩,⟨Z679,Z1867,Z3385,Z6888⟩,⟨(R u65 Z853 65),(R u121 (R u107 Z2121 107) 121),(R Z4019 u76 76),Z7071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7129 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z967 u84 84),(R (R u107 Z2241 107) u123 123),(R (R (R Z4307 u26 26) u60 60) u90 90)⟩,⟨⟨Z269,Z7325,Z269,Z269⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),(R u121 Z2550 121),(R (R (R Z5371 u26 26) u60 60) u90 90)⟩,⟨⟨Z436,(R Z7633 u28 28),Z436,Z436⟩,(R u65 Z1689 65),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z6753⟩,⟨(R u7 Z707 7),Z1931,Z3498,(R Z6927 u40 40)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7165 u40 40) u52 52),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1074,Z2339,(R (R Z4761 u76 76) u84 84)⟩,⟨⟨(R u7 Z308 7),Z7377,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1378,Z2643,(R (R Z5632 u50 50) u96 96)⟩,⟨⟨(R Z540 u76 76),(R (R Z7725 u40 40) u52 52),(R Z540 u76 76),(R Z540 u76 76)⟩,Z1752,(R u127 Z3245 127),Z6786⟩,⟨(R u71 Z746 71),Z1973,Z3666,Z6985⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7200 u52 52),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1116,Z2396,(R (R Z4908 u84 84) u96 96)⟩,⟨⟨(R u71 Z330 71),Z7461,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1476,(R (R Z2715 u84 84) u120 120),(R u58 Z6269 58)⟩,⟨⟨Z644,(R Z7801 u52 52),Z644,Z644⟩,(R u107 Z1808 107),Z3351,(R Z6842 u28 28)⟩,⟨(R (R Z809 u76 76) u96 96),(R u71 Z2023 71),Z3866,Z7046⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z7260 u40 40),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u71 Z1163 71),(R u108 Z2486 108),(R (R (R Z5117 u42 42) u84 84) u96 96)⟩,⟨⟨(R u71 Z366 71),(R Z7520 u52 52),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1554,(R Z2769 u125 125),(R Z6729 u52 52)⟩,⟨Z684,Z1894,Z3413,Z6895⟩,⟨(R Z885 u26 26),(R u121 Z2128 121),Z4056,(R Z7077 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7134 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,Z976,(R u108 (R u107 Z2273 107) 108),Z4486⟩,⟨⟨Z288,Z7335,Z288,Z288⟩,(R u121 Z1277 121),Z2590,(R (R (R Z5378 u26 26) u42 42) u90 90)⟩,⟨⟨Z484,(R (R Z7647 u28 28) u40 40),Z484,Z484⟩,(R u65 Z1698 65),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6758⟩,⟨(R u7 Z716 7),Z1954,Z3527,Z6938⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7180,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1079,(R Z2346 u125 125),(R (R (R (R Z4793 u26 26) u50 50) u76 76) u90 90)⟩,⟨⟨(R u7 Z317 7),(R (R Z7390 u40 40) u52 52),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1391 u123 123),Z2651,(R (R Z5666 u42 42) u50 50)⟩,⟨⟨Z557,(R Z7745 u28 28),Z557,Z557⟩,Z1758,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z6804 u52 52)⟩,⟨Z754,(R u7 Z1990 7),Z3756,(R (R Z6999 u28 28) u52 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7219,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1125,(R u127 (R u107 Z2433 107) 127),(R (R (R Z4950 u26 26) u60 60) u90 90)⟩,⟨⟨Z334,(R Z7469 u40 40),Z334,Z334⟩,Z1487,Z2719,(R u58 (R Z6473 u40 40) 58)⟩,⟨⟨Z650,(R Z7826 u40 40),Z650,Z650⟩,(R u108 Z1852 108),Z3357,Z6849⟩,⟨(R u1 Z817 1),(R Z2079 u120 120),(R Z3895 u76 76),Z7056⟩⟩,⟨⟨⟨Z194,Z7269,Z194,Z194⟩,(R u71 Z1171 71),(R u108 Z2493 108),(R (R (R Z5206 u26 26) u60 60) u90 90)⟩,⟨⟨(R u71 Z370 71),(R Z7547 u40 40),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u127 Z1594 127),(R u126 Z2806 126),Z6737⟩,⟨Z689,Z1903,Z3430,Z6904⟩,⟨(R (R Z911 u84 84) u90 90),(R u108 Z2173 108),(R (R Z4138 u84 84) u96 96),Z7084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7102 u40 40),(R u1 Z5 1),(R u1 Z5 1)⟩,Z922,(R u108 (R u107 Z2217 107) 108),(R Z4247 u60 60)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7284 u40 40),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u56 Z1195 56),(R u121 Z2535 121),(R (R (R (R Z5342 u26 26) u42 42) u90 90) u96 96)⟩,⟨⟨(R u65 Z418 65),(R Z7586 u52 52),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1614,Z2825,Z6745⟩,⟨Z695,Z1914,Z3455,(R Z6912 u40 40)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z7152,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1053,Z2295,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨Z293,(R Z7351 u52 52),Z293,Z293⟩,Z1358,(R Z2607 u122 122),(R (R (R Z5401 u26 26) u60 60) u90 90)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7689 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1706,(R u126 Z3201 126),(R Z6769 u28 28)⟩,⟨(R u7 Z725 7),Z1963,Z3615,Z6959⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7189,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1105,(R u126 Z2384 126),(R (R Z4857 u60 60) u76 76)⟩,⟨⟨(R u71 Z322 71),(R Z7442 u52 52),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z2663 u123 123),(R Z5821 u60 60)⟩,⟨⟨Z626,(R (R Z7752 u28 28) u52 52),Z626,Z626⟩,Z1764,(R u126 Z3302 126),(R Z6829 u28 28)⟩,⟨Z777,(R u71 Z2012 71),Z3801,Z7037⟩⟩,⟨⟨⟨Z156,Z7245,Z156,Z156⟩,(R u7 Z1135 7),(R u127 Z2443 127),(R Z5058 u84 84)⟩,⟨⟨(R u7 Z340 7),Z7494,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1498 u125 125),Z2749,Z6714⟩,⟨Z657,(R u108 Z1862 108),Z3380,(R Z6881 u52 52)⟩,⟨(R u65 Z847 65),(R u121 Z2115 121),(R Z4002 u76 76),(R Z7066 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7122,(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,(R u108 (R u107 Z2224 107) 108),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z247,(R Z7297 u28 28),Z247,Z247⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),(R u121 Z2544 121),(R (R (R Z5353 u26 26) u42 42) u90 90)⟩,⟨⟨(R u65 Z427 65),(R Z7603 u52 52),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u1 Z1663 1),(R u127 Z2866 127),Z6750⟩,⟨Z702,Z1922,Z3489,(R Z6922 u28 28)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7160,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1070,Z2332,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z298,(R (R Z7357 u28 28) u40 40),Z298,Z298⟩,Z1372,Z2613,(R Z5486 u60 60)⟩,⟨⟨(R Z519 u43 43),(R Z7703 u52 52),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1744,(R u126 Z3208 126),Z6779⟩,⟨(R u71 Z740 71),Z1969,Z3642,Z6975⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7194,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1112,(R u126 Z2391 126),(R (R Z4887 u60 60) u76 76)⟩,⟨⟨(R u71 Z327 71),(R (R Z7448 u28 28) u40 40),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1447,Z2695,(R u58 Z6053 58)⟩,⟨⟨Z632,(R (R (R Z7761 u28 28) u40 40) u52 52),Z632,Z632⟩,(R Z1791 u43 43),Z3322,(R Z6839 u28 28)⟩,⟨(R Z806 u76 76),(R u71 Z2019 71),Z3829,Z7042⟩⟩,⟨⟨⟨Z162,(R (R Z7252 u28 28) u40 40),Z162,Z162⟩,(R u7 Z1146 7),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R (R Z5078 u26 26) u42 42) u84 84) u90 90)⟩,⟨⟨(R u71 Z363 71),Z7505,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 Z1546 126),Z2764,(R Z6721 u28 28)⟩,⟨Z680,Z1871,Z3386,Z6890⟩,⟨(R u65 Z854 65),(R u121 (R u107 Z2123 107) 121),(R Z4022 u76 76),(R Z7072 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7130 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z968 u84 84),(R u108 (R u107 Z2269 107) 108),(R Z4422 u96 96)⟩,⟨⟨Z270,(R Z7330 u52 52),Z270,Z270⟩,(R (R (R Z1234 u84 84) u96 96) u120 120),(R u121 Z2551 121),(R (R (R Z5374 u26 26) u42 42) u90 90)⟩,⟨⟨Z440,Z7636,Z440,Z440⟩,(R u65 Z1692 65),(R u121 Z2961 121),(R Z6754 u28 28)⟩,⟨(R u7 Z710 7),Z1951,Z3501,(R Z6930 u52 52)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7170 u52 52),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1075,(R Z2342 u125 125),(R (R (R Z4766 u60 60) u76 76) u84 84)⟩,⟨⟨(R u7 Z309 7),(R Z7378 u40 40),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1379,Z2645,(R (R Z5636 u60 60) u96 96)⟩,⟨⟨Z547,(R Z7741 u28 28),Z547,Z547⟩,Z1755,(R u127 Z3247 127),(R Z6788 u40 40)⟩,⟨(R u71 Z748 71),Z1974,Z3735,(R Z6990 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7202,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1119,Z2401,(R Z4914 u84 84)⟩,⟨⟨(R u71 Z331 71),(R Z7463 u40 40),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1481,(R Z2716 u84 84),(R u58 (R Z6309 u28 28) 58)⟩,⟨⟨Z646,(R (R Z7810 u40 40) u52 52),Z646,Z646⟩,Z1814,Z3352,(R (R Z6843 u28 28) u40 40)⟩,⟨(R (R Z810 u76 76) u96 96),Z2024,Z3868,(R Z7048 u40 40)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z7262,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u71 Z1165 71),(R u108 Z2487 108),(R (R Z5120 u84 84) u96 96)⟩,⟨⟨(R u71 Z367 71),(R Z7524 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1574,(R Z2770 u125 125),Z6731⟩,⟨Z685,Z1899,Z3422,(R Z6896 u40 40)⟩,⟨(R Z887 u50 50),(R u108 Z2164 108),(R Z4115 u60 60),Z7079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7138,(R u65 Z28 65),(R u65 Z28 65)⟩,Z982,(R u108 (R u107 Z2274 107) 108),(R Z4506 u60 60)⟩,⟨⟨Z289,Z7336,Z289,Z289⟩,(R u121 Z1279 121),Z2596,(R (R (R (R Z5380 u26 26) u42 42) u60 60) u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z7650 u28 28) u52 52),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u65 Z1700 65),(R u108 Z3114 108),(R Z6759 u40 40)⟩,⟨(R u7 Z719 7),Z1955,Z3531,Z6939⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7181,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1082,(R Z2347 u125 125),(R (R (R (R Z4797 u26 26) u60 60) u76 76) u90 90)⟩,⟨⟨(R u71 Z318 71),(R Z7409 u52 52),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1392 u123 123),Z2652,(R Z5685 u60 60)⟩,⟨⟨Z599,(R (R Z7746 u28 28) u52 52),Z599,Z599⟩,Z1759,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z6808 u28 28)⟩,⟨Z758,(R u7 Z1992 7),Z3757,Z7002⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7222 u40 40),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1126,(R u107 Z2438 107),(R (R Z4985 u50 50) u96 96)⟩,⟨⟨(R u7 Z335 7),(R Z7472 u52 52),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1490,Z2735,(R u58 Z6509 58)⟩,⟨⟨Z651,(R Z7834 u40 40),Z651,Z651⟩,Z1854,Z3372,(R Z6854 u52 52)⟩,⟨(R u1 Z823 1),(R Z2080 u120 120),(R Z3903 u84 84),(R Z7058 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7273 u40 40),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z1172 71),(R u108 Z2497 108),(R Z5308 u60 60)⟩,⟨⟨(R u1 Z389 1),(R Z7550 u52 52),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u127 Z1595 127),(R u126 Z2807 126),(R Z6738 u28 28)⟩,⟨Z690,Z1905,Z3441,Z6906⟩,⟨(R Z913 u84 84),(R u108 Z2175 108),(R Z4142 u84 84),(R Z7090 u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7104,(R u1 Z7 1),(R u1 Z7 1)⟩,Z926,(R u108 (R u107 Z2219 107) 108),(R (R (R Z4263 u26 26) u90 90) u96 96)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z7285 u40 40) u52 52),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u56 Z1197 56),(R u121 Z2538 121),(R (R (R Z5344 u26 26) u90 90) u96 96)⟩,⟨⟨(R u65 Z421 65),(R Z7589 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2826 56),(R Z6746 u52 52)⟩,⟨Z699,Z1919,Z3470,Z6914⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7153 u40 40),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1054,Z2310,(R (R Z4741 u42 42) u76 76)⟩,⟨⟨Z294,(R Z7354 u28 28),Z294,Z294⟩,Z1368,(R Z2608 u122 122),(R (R (R (R Z5406 u26 26) u50 50) u60 60) u90 90)⟩,⟨⟨Z514,(R Z7690 u28 28),Z514,Z514⟩,(R (R Z1737 u42 42) u50 50),(R u126 Z3202 126),Z6772⟩,⟨(R u71 Z733 71),Z1965,Z3617,Z6964⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7191,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1108,(R u126 Z2386 126),(R (R Z4861 u42 42) u76 76)⟩,⟨⟨(R u71 Z324 71),(R Z7444 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z2664 u123 123),(R Z5830 u60 60)⟩,⟨⟨Z628,(R (R Z7754 u28 28) u40 40),Z628,Z628⟩,Z1768,Z3317,Z6832⟩,⟨Z780,(R u71 Z2013 71),Z3806,Z7038⟩⟩,⟨⟨⟨Z159,(R Z7248 u28 28),Z159,Z159⟩,(R u7 Z1137 7),(R u127 (R u107 Z2444 107) 127),(R Z5059 u84 84)⟩,⟨⟨(R u7 Z342 7),(R Z7499 u52 52),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1499 u125 125),Z2757,Z6715⟩,⟨Z663,Z1863,Z3382,Z6884⟩,⟨(R u65 Z849 65),(R u121 Z2117 121),(R Z4007 u76 76),Z7068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7123 u40 40),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z964 u84 84),(R u107 Z2226 107),(R (R Z4299 u26 26) u90 90)⟩,⟨⟨Z267,Z7300,Z267,Z267⟩,(R (R Z1231 u84 84) u120 120),(R u121 Z2547 121),(R (R (R Z5361 u26 26) u60 60) u90 90)⟩,⟨⟨(R u65 Z430 65),(R Z7613 u40 40),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u1 Z1666 1),(R Z2874 u120 120),Z6751⟩,⟨Z703,Z1923,Z3491,Z6925⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7161 u52 52),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1072,Z2334,(R (R (R Z4755 u76 76) u84 84) u96 96)⟩,⟨⟨(R u7 Z302 7),(R (R Z7360 u28 28) u52 52),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1373,Z2632,(R (R Z5606 u60 60) u96 96)⟩,⟨⟨(R u107 Z535 107),(R Z7713 u40 40),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1746,(R u126 Z3209 126),Z6782⟩,⟨(R u71 Z742 71),Z1971,Z3645,Z6976⟩⟩,⟨⟨⟨Z87,(R Z7197 u40 40),Z87,Z87⟩,Z1113,(R u126 Z2393 126),(R (R Z4899 u60 60) u76 76)⟩,⟨⟨(R u71 Z328 71),(R Z7450 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1461,Z2706,(R u58 (R Z6081 u40 40) 58)⟩,⟨⟨Z635,(R (R Z7766 u28 28) u52 52),Z635,Z635⟩,(R u107 Z1793 107),Z3326,(R Z6840 u28 28)⟩,⟨(R (R Z807 u76 76) u96 96),(R u71 Z2021 71),Z3830,(R Z7043 u28 28)⟩⟩,⟨⟨⟨Z163,(R Z7254 u28 28),Z163,Z163⟩,(R u71 Z1158 71),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R Z5080 u26 26) u84 84) u90 90)⟩,⟨⟨(R u71 Z364 71),(R Z7512 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1547 u90 90) u96 96),(R Z2766 u125 125),Z6724⟩,⟨Z682,Z1879,Z3388,(R Z6891 u28 28)⟩,⟨(R u65 Z856 65),(R u121 (R u107 Z2125 107) 121),(R Z4035 u76 76),Z7074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7131 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,(R u108 (R u107 Z2270 107) 108),(R (R Z4462 u60 60) u96 96)⟩,⟨⟨Z285,Z7332,Z285,Z285⟩,(R u121 Z1274 121),Z2556,(R (R (R Z5375 u26 26) u42 42) u90 90)⟩,⟨⟨(R Z462 u42 42),Z7637,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u65 Z1694 65),(R u121 Z2962 121),Z6756⟩,⟨(R u7 Z713 7),Z1952,Z3505,Z6931⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7173,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1076,(R Z2344 u125 125),(R (R Z4771 u76 76) u96 96)⟩,⟨⟨(R u7 Z310 7),(R Z7383 u40 40),(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1389 u123 123),Z2646,(R (R Z5648 u60 60) u96 96)⟩,⟨⟨Z548,(R Z7742 u28 28),Z548,Z548⟩,Z1756,(R u127 Z3257 127),(R Z6791 u52 52)⟩,⟨(R u71 Z749 71),Z1975,Z3738,(R Z6994 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7210 u40 40),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1123,(R (R Z2426 u43 43) u63 63),(R (R (R Z4942 u26 26) u42 42) u90 90)⟩,⟨⟨(R u71 Z332 71),(R Z7466 u52 52),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1484,(R (R Z2717 u84 84) u120 120),(R u58 Z6321 58)⟩,⟨⟨Z647,(R Z7818 u40 40),Z647,Z647⟩,Z1818,Z3353,(R Z6845 u28 28)⟩,⟨Z811,(R Z2077 u120 120),Z3875,Z7050⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z7265,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u71 Z1167 71),Z2489,(R (R Z5170 u60 60) u84 84)⟩,⟨⟨(R u71 Z368 71),(R (R Z7526 u28 28) u40 40),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1579 u63 63),(R Z2771 u125 125),Z6733⟩,⟨Z686,Z1900,Z3424,(R Z6899 u52 52)⟩,⟨Z897,(R u108 Z2166 108),(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7080 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7143 u52 52),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1032,(R u108 (R u107 Z2276 107) 108),(R (R Z4583 u42 42) u60 60)⟩,⟨⟨Z290,Z7337,Z290,Z290⟩,(R u121 Z1280 121),Z2598,(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7668 u40 40),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u65 Z1701 65),(R u108 Z3116 108),Z6761⟩,⟨(R u7 Z720 7),Z1957,Z3591,Z6940⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7183 u40 40),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1088,(R u126 Z2377 126),(R (R (R Z4828 u42 42) u76 76) u96 96)⟩,⟨⟨(R u71 Z319 71),(R Z7421 u52 52),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1393 u123 123),Z2655,(R (R Z5696 u50 50) u60 60)⟩,⟨⟨Z609,(R Z7748 u28 28),Z609,Z609⟩,Z1760,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6811⟩,⟨Z770,(R u7 Z1995 7),Z3759,(R Z7017 u40 40)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7224,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1127,(R u127 (R u107 Z2439 107) 127),(R (R Z4989 u60 60) u96 96)⟩,⟨⟨(R u7 Z336 7),Z7473,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1495 u125 125),(R (R (R Z2740 u49 49) u54 54) u61 61),(R u58 (R (R Z6549 u28 28) u40 40) 58)⟩,⟨⟨Z652,(R (R Z7835 u40 40) u52 52),Z652,Z652⟩,(R u108 Z1858 108),Z3373,(R Z6864 u40 40)⟩,⟨(R u65 Z840 65),(R Z2081 u120 120),(R Z3974 u76 76),Z7061⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7275,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z1174 71),(R u108 Z2498 108),(R (R Z5319 u26 26) u90 90)⟩,⟨⟨(R u1 Z392 1),(R (R Z7559 u40 40) u52 52),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u127 Z1597 127),(R u126 Z2815 126),Z6741⟩,⟨Z691,Z1908,Z3443,(R Z6907 u28 28)⟩,⟨(R (R Z914 u84 84) u90 90),(R u108 Z2177 108),(R Z4162 u84 84),Z7092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z7105 u52 52),(R u1 Z14 1),(R u1 Z14 1)⟩,Z938,(R u108 (R u107 Z2220 107) 108),(R (R (R Z4275 u26 26) u42 42) u90 90)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7290 u52 52),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u56 Z1200 56),(R u121 Z2541 121),(R (R (R (R Z5346 u26 26) u50 50) u90 90) u96 96)⟩,⟨⟨(R u65 Z422 65),(R (R Z7592 u28 28) u40 40),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u127 Z2862 127),Z6748⟩,⟨Z700,Z1920,Z3471,Z6919⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7155,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1056,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R Z4745 u50 50) u76 76)⟩,⟨⟨Z295,(R Z7355 u28 28),Z295,Z295⟩,Z1369,(R Z2611 u122 122),(R (R (R Z5410 u26 26) u60 60) u90 90)⟩,⟨⟨(R Z515 u43 43),(R (R Z7692 u28 28) u40 40),(R Z515 u43 43),(R Z515 u43 43)⟩,Z1740,(R u126 Z3203 126),Z6773⟩,⟨(R u71 Z736 71),Z1966,Z3618,(R Z6969 u52 52)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7192 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1109,(R u126 Z2388 126),(R (R Z4881 u60 60) u76 76)⟩,⟨⟨(R u71 Z325 71),(R Z7445 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z2665 u123 123),(R Z5848 u60 60)⟩,⟨⟨Z629,(R (R Z7757 u28 28) u52 52),Z629,Z629⟩,Z1771,Z3319,(R Z6834 u40 40)⟩,⟨Z783,(R u71 Z2016 71),Z3823,Z7039⟩⟩,⟨⟨⟨Z160,(R Z7249 u28 28),Z160,Z160⟩,(R u7 Z1141 7),(R u127 (R u107 Z2446 107) 127),(R (R Z5063 u42 42) u84 84)⟩,⟨⟨(R u71 Z361 71),(R Z7502 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u126 Z1535 126),Z2758,Z6716⟩,⟨(R (R Z676 u30 30) u46 46),(R u108 Z1864 108),Z3384,Z6886⟩,⟨(R u65 Z851 65),(R u121 Z2119 121),(R Z4018 u76 76),Z7069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7126 u52 52),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z966 u84 84),(R u107 Z2228 107),(R (R (R Z4306 u26 26) u60 60) u90 90)⟩,⟨⟨Z268,Z7313,Z268,Z268⟩,(R (R Z1232 u96 96) u120 120),(R u121 Z2548 121),(R (R (R Z5363 u26 26) u42 42) u90 90)⟩,⟨⟨(R u65 Z431 65),(R (R Z7625 u40 40) u52 52),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u1 Z1672 1),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6752⟩,⟨Z704,Z1924,Z3495,Z6926⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7164 u40 40),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1073,Z2336,(R (R (R Z4758 u42 42) u76 76) u84 84)⟩,⟨⟨(R u7 Z304 7),Z7370,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1375,Z2640,(R (R Z5630 u60 60) u96 96)⟩,⟨⟨(R u107 Z538 107),(R Z7716 u52 52),(R u107 Z538 107),(R u107 Z538 107)⟩,Z1750,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R Z6783 u28 28)⟩,⟨(R u71 Z745 71),Z1972,Z3661,(R Z6982 u28 28)⟩⟩,⟨⟨⟨Z88,Z7199,Z88,Z88⟩,Z1115,(R u126 Z2394 126),(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨(R u71 Z329 71),(R (R Z7451 u28 28) u52 52),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z2713 u120 120),(R u58 (R Z6149 u40 40) 58)⟩,⟨⟨Z641,(R Z7798 u40 40),Z641,Z641⟩,(R u107 Z1805 107),Z3335,(R Z6841 u28 28)⟩,⟨(R Z808 u96 96),(R u71 Z2022 71),Z3854,Z7045⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z7255 u28 28) u52 52),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u71 Z1161 71),(R u108 Z2485 108),(R (R (R (R Z5082 u26 26) u50 50) u84 84) u90 90)⟩,⟨⟨(R u71 Z365 71),Z7515,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1553,(R Z2767 u125 125),(R Z6726 u40 40)⟩,⟨Z683,Z1893,Z3390,Z6894⟩,⟨Z859,(R u121 Z2126 121),(R (R Z4042 u60 60) u76 76),Z7075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7132 u28 28) u40 40),(R u65 Z26 65),(R u65 Z26 65)⟩,Z973,(R u108 (R u107 Z2271 107) 108),(R (R Z4463 u60 60) u96 96)⟩,⟨⟨Z287,(R Z7333 u28 28),Z287,Z287⟩,(R u121 Z1276 121),Z2589,(R (R (R (R Z5376 u26 26) u42 42) u50 50) u90 90)⟩,⟨⟨Z473,(R Z7645 u28 28),Z473,Z473⟩,(R u65 Z1695 65),(R u121 Z2963 121),Z6757⟩,⟨(R u7 Z714 7),Z1953,Z3524,(R Z6936 u28 28)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7178 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1077,(R Z2345 u125 125),(R (R (R (R Z4789 u26 26) u42 42) u76 76) u90 90)⟩,⟨⟨(R u7 Z314 7),(R Z7386 u52 52),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1390 u123 123),Z2649,(R Z5661 u60 60)⟩,⟨⟨Z551,(R (R Z7743 u28 28) u40 40),Z551,Z551⟩,Z1757,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z6796 u28 28)⟩,⟨(R u71 Z751 71),Z1976,Z3754,(R (R Z6996 u28 28) u40 40)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7212,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1124,(R u107 Z2428 107),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u71 Z333 71),Z7467,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1485,(R (R Z2718 u84 84) u120 120),(R u58 (R Z6409 u28 28) 58)⟩,⟨⟨Z649,(R (R Z7825 u40 40) u52 52),Z649,Z649⟩,Z1822,Z3355,(R (R Z6846 u28 28) u52 52)⟩,⟨(R u1 Z814 1),Z2078,Z3881,(R Z7051 u52 52)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z7267 u40 40),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u71 Z1169 71),(R u108 Z2491 108),(R (R (R Z5198 u26 26) u42 42) u90 90)⟩,⟨⟨(R u71 Z369 71),(R (R Z7529 u28 28) u52 52),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u127 Z1592 127),(R u126 Z2803 126),Z6735⟩,⟨Z687,Z1902,Z3425,Z6902⟩,⟨Z909,Z2171,(R (R (R Z4127 u26 26) u84 84) u90 90),Z7082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7147 u40 40),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1046,(R u108 Z2280 108),(R Z4667 u60 60)⟩,⟨⟨Z291,(R Z7338 u40 40),Z291,Z291⟩,(R Z1282 u90 90),Z2602,(R (R (R Z5395 u26 26) u60 60) u90 90)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7671 u52 52),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u65 Z1703 65),(R u108 Z3117 108),(R Z6762 u52 52)⟩,⟨(R u7 Z722 7),Z1961,Z3611,(R Z6949 u28 28)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7185,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1100 u30 30) u54 54),(R u126 Z2380 126),(R (R (R Z4832 u50 50) u76 76) u96 96)⟩,⟨⟨(R u71 Z320 71),(R Z7434 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z2660 u123 123),(R Z5703 u60 60)⟩,⟨⟨Z620,(R (R Z7749 u28 28) u40 40),Z620,Z620⟩,Z1761,(R u127 (R u126 Z3291 126) 127),(R Z6816 u52 52)⟩,⟨Z771,(R u71 Z2007 71),Z3762,(R Z7020 u52 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7240,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1128,(R u107 Z2440 107),(R Z5036 u50 50)⟩,⟨⟨(R u7 Z337 7),(R (R Z7481 u40 40) u52 52),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1496 u125 125),(R (R Z2743 u54 54) u61 61),(R u58 (R Z6653 u40 40) 58)⟩,⟨⟨Z653,(R (R Z7846 u40 40) u52 52),Z653,Z653⟩,(R u108 Z1859 108),Z3375,(R Z6872 u52 52)⟩,⟨(R u65 Z843 65),(R Z2082 u120 120),(R (R Z3978 u76 76) u84 84),(R Z7063 u40 40)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7276 u52 52),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u71 Z1175 71),(R u108 Z2499 108),(R (R (R Z5338 u26 26) u60 60) u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z7578 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u127 Z1598 127),(R u126 Z2816 126),Z6742⟩,⟨Z692,Z1909,Z3446,Z6909⟩,⟨(R Z915 u90 90),(R Z2187 u122 122),(R (R Z4182 u60 60) u84 84),Z7096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16019 ok16019)
