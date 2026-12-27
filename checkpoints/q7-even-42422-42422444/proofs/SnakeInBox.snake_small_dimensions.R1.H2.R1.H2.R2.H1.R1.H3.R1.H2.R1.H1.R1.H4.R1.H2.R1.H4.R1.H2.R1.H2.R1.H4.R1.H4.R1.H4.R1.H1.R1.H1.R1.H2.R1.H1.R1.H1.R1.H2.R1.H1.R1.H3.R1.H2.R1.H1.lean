import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s40056 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 107762072190996) (lf 90117)) (node (lf 1035927981061849222) (lf 125351037157400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 12482953274) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261412394) (lf 1130496974890811412) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1155211) (lf 900814492534374444) (lf 828755801064947750) (lf 1155211)) (node (lf 4362477613) (lf 109961632350236) (lf 4362477613) (lf 4362477613)) (node (lf 7449862223) (lf 918844282260521032) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 1130507971886301232) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 112157300195339) (lf 7305793463174249873470) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 8412616112101741101100) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 131955086458956) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 8191029983444245594120) (lf 3350935) (lf 3350935))) (node (node (lf 10537312397) (lf 918820090991050776) (lf 10537312397) (lf 10537312397)) (node (lf 4765294659) (lf 900819986804178998) (lf 4765294659) (lf 4765294659)) (node (lf 123160269275294) (lf 16643981402) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277119) (lf 7010456379322219577356) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335431) (lf 3473779) (lf 828759098526138390) (lf 1335431)) (node (lf 783720904639398026) (lf 125351439925272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 972888033719779464) (lf 131953878499386) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177901) (lf 1130507970141470742) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046280383705464964) (lf 954863185621057590) (lf 882806693443436586) (lf 7527046280383705464964)) (node (lf 1080961229026328720) (lf 1116978477548617756) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553310987325458780586000) (lf 1008916274136957000) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 2056376) (lf 16712130791) (lf 16712130791))) (node (node (lf 47830433718291) (lf 126452897726550) (lf 7969885260326791331908) (lf 47830433718291)) (node (lf 105015911211163) (lf 954857686116761644) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 9150593983432754987092) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244303) (lf 96766150443016) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 94565113888792) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 100061598629942) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821465) (lf 1080990361923174502) (lf 17248821465) (lf 17248821465)) (node (lf 3408201) (lf 765688907835981836) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 7453367393773962166294) (lf 9463472261)) (node (lf 97318390292621) (lf 7527046286976412385308) (lf 97318390292621) (lf 97318390292621)) (node (lf 113263322349706) (lf 954868681233039424) (lf 113263322349706) (lf 113263322349706)) (node (lf 131957436039342) (lf 1130522264061280282) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433735) (lf 102263641817146) (lf 104465416306736) (lf 1433735)) (node (lf 1466517) (lf 9150666010240467468316) (lf 1466517) (lf 1466517)) (node (lf 102762974726248130400632900) (lf 136352864600136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140754200232120) (lf 16845946950) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1261056275853262856) (lf 123154631311456) (lf 999917870841004112) (lf 1261056275853262856)) (node (lf 96111964126363120197550110) (lf 8412724198492798189612) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 50033349713947) (lf 7114276950) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 7453367386077380771848) (lf 3277083) (lf 3277083))) (node (node (lf 123158188507280) (lf 1026926274868150296) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111478853765) (lf 1035927976967716918) (lf 117111478853765) (lf 117111478853765)) (node (lf 1603345245797105732) (lf 1130485978969063432) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3424597) (lf 909804095912099852) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 819740903148535836) (lf 8191120065332397817882) (lf 1237127)) (node (lf 7449468971) (lf 102265050841116) (lf 7449468971) (lf 7449468971)) (node (lf 1062970472097464516) (lf 123158187999296) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140753663525040) (lf 1130534359494672422) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1187977) (lf 109960223178824) (lf 13154844740) (lf 1187977)) (node (lf 105015777091751) (lf 9150422824656682041388) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 1080976068271882316) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105581) (lf 5682227753418909384712) (lf 2105581) (lf 2105581))) (node (node (lf 837755303000948874) (lf 131950455947370) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 860289795624386718) (lf 131952938975276) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305045) (lf 868438) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 8781650052977196253192) (lf 3309867) (lf 3309867))) (node (node (lf 15369347235) (lf 112156226453528) (lf 15369347235) (lf 15369347235)) (node (lf 98531217785703672605851654) (lf 8486403096093294919738) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 1130488178260787212) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277151) (lf 82473304375316) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 9932767252) (lf 155659)) (node (lf 19864535048) (lf 136347495612440) (lf 19864535048) (lf 19864535048)) (node (lf 48933703852041) (lf 12482986042) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584194667) (lf 1130507970007253012) (lf 7584194667) (lf 7584194667))) (node (node (lf 1155085) (lf 94565113888779) (lf 828759099599880230) (lf 1155085)) (node (lf 7583834161) (lf 112160655638556) (lf 7583834161) (lf 7583834161)) (node (lf 14966972615) (lf 954873078205808712) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 96764875636784) (lf 1728691) (lf 1728691))) (node (node (lf 10182981046450943836164) (lf 13690830859) (lf 891817185193279550) (lf 10182981046450943836164)) (node (lf 1531963) (lf 109962706092076) (lf 1531963) (lf 1531963)) (node (lf 53332287348761) (lf 1026937269984608340) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 7453178234893030866952) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1026906483658555416) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 918834385582129206) (lf 13356277955) (lf 13356277955)) (node (lf 14966964382) (lf 1080987063388291168) (lf 14966964382) (lf 14966964382)) (node (lf 3408193) (lf 7969687071156861091852) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3408249) (lf 855785094336987158) (lf 1597579)) (node (lf 1417261) (lf 1117019159478976536) (lf 1417261) (lf 1417261)) (node (lf 50032947060803) (lf 8412616123096857378880) (lf 50032947060803) (lf 50032947060803)) (node (lf 1080994217999302828) (lf 1130525562327777302) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 253963) (lf 100064886997046) (lf 12349423658) (lf 253963)) (node (lf 1466419) (lf 85769021243420) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8855446071655795523656) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1130514569895690302) (lf 2039929) (lf 2039929))) (node (node (lf 84023517438318590189256710) (lf 1106006) (lf 118760409858116) (lf 84023517438318590189256710)) (node (lf 1126002723126591642) (lf 94564040491052) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136904298930389) (lf 125358553464916) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195157) (lf 909828288926007304) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 954863182198259736) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 1080963973643943990) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 1117024657037197418) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 7453277316283856453644) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 100059182202891) (lf 8191264178321450680342) (lf 10000375941)) (node (lf 130303739125901) (lf 9150359765465805717532) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 1008911876090413120) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946257) (lf 1130534358689366042) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1695919) (lf 102263910383674) (lf 11811815472) (lf 1695919)) (node (lf 34638307680295) (lf 7084369473998944649260) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400518164) (lf 8412670172889455689804) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007675) (lf 16845979722) (lf 1007675) (lf 1007675))) (node (node (lf 50031738724379) (lf 15033524320) (lf 122060286967896) (lf 50031738724379)) (node (lf 106115691405495) (lf 123156845821996) (lf 106115691405495) (lf 106115691405495)) (node (lf 104576584816600607743361050) (lf 1026943867054456918) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391773) (lf 891787498379329544) (lf 3391773) (lf 3391773))) (node (node (lf 3422904355) (lf 954873077803057176) (lf 3422904355) (lf 3422904355)) (node (lf 125907840311429) (lf 12214681654) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 1130500272620437512) (lf 15906676933) (lf 15906676933)) (node (lf 3359063) (lf 8781559983183671934988) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1677795333) (lf 85771235803164) (lf 101165405175834) (lf 1677795333)) (node (lf 11879702699) (lf 864776896402423836) (lf 11879702699) (lf 11879702699)) (node (lf 8707854107422429315212) (lf 9150620994035402981440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 1130511270018580522) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 1026930672914726923) (lf 13289062470) (lf 1543675923)) (node (lf 135802102669479) (lf 7822284272944942678060) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 9150593979034708475980) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018097) (lf 7453115184498247565320) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537051025429) (lf 868363) (lf 33537051025429) (lf 33537051025429)) (node (lf 175926223028272) (lf 837769592020877366) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832803997) (lf 1026943867054456922) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 7453151215494289850380) (lf 3522861) (lf 3522861))) (node (node (lf 15369347205) (lf 1080976068271767576) (lf 15369347205) (lf 15369347205)) (node (lf 127007486189767) (lf 8412634134196832010298) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720846502) (lf 1130500272888872972) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408225) (lf 91269397528596) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 8191048005539336503318) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 7114276888) (lf 58827831894059) (lf 58827831894059)) (node (lf 12101460473106039078920) (lf 1026922976736215098) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7584194661) (lf 1130525562193559572) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017446539126980612) (lf 11543830572) (lf 999900283486847014) (lf 81000834017446539126980612)) (node (lf 132503030849709) (lf 8412670146501176623132) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434573) (lf 9150539933640156676168) (lf 62127843434573) (lf 62127843434573)) (node (lf 958549) (lf 16845766704) (lf 958549) (lf 958549))) (node (node (lf 14295408787) (lf 1026937272333533268) (lf 12751339582) (lf 14295408787)) (node (lf 34638576115755) (lf 8412634126500250615852) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332287332425) (lf 1117009263874195540) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 828753600028393480) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 864785690750451736) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 112162400469046) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517712) (lf 1035953265735155812) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178821) (lf 7453232280287582666764) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 999900282413105174) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 868376) (lf 33538393350157) (lf 33538393350157)) (node (lf 99739700883462732043010058) (lf 109964048269376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503521126143666798638) (lf 1130496975293464602) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1187975) (lf 1080963975187660854) (lf 11409162282) (lf 1187975)) (node (lf 1466531) (lf 1008892085552283676) (lf 1466531) (lf 1466531)) (node (lf 5704933395) (lf 9150611991234194735176) (lf 5704933395) (lf 5704933395)) (node (lf 206716307144792) (lf 16845881406) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 100066162565254) (lf 9329000538) (lf 13288210502) (lf 100066162565254)) (node (lf 4362575917) (lf 1116987273641639980) (lf 4362575917) (lf 4362575917)) (node (lf 136354476007636) (lf 1080980466318524500) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227927) (lf 1071957875511640072) (lf 3227927) (lf 3227927))) (node (node (lf 12953297041) (lf 1116992771199516696) (lf 12953297041) (lf 12953297041)) (node (lf 125907571876035) (lf 12214550582) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 137999045009434) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 909828289194442764) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 9328836632) (lf 8781650060673777647638) (lf 13221666949)) (node (lf 1062946280693907596) (lf 8412535038512355262492) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344237589254090412032012) (lf 1008911876090445888) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657386792527724592) (lf 1130507971215212582) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 3288473613) (lf 12482723851) (lf 130853695766576) (lf 3288473613)) (node (lf 65425170161687) (lf 8412535047308448284716) (lf 65425170161687) (lf 65425170161687)) (node (lf 117112149942421) (lf 116561923440716) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007677) (lf 138004682096720) (lf 1007677) (lf 1007677))) (node (node (lf 85232590957989897477251082) (lf 1080989263955099748) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691372703) (lf 125355869110316) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869901) (lf 1080989262411497558) (lf 6241869901) (lf 6241869901)) (node (lf 3162407) (lf 909801896888844296) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 1026930672914726936) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 7379562422871689527354) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65428391780423) (lf 1130514566271811592) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342681) (lf 122055186694156) (lf 3342681) (lf 3342681)))) (node (node (node (lf 79174032212100) (lf 1080949681804935196) (lf 7453340374375221149722) (lf 79174032212100)) (node (lf 11745452199) (lf 9150449837458353291292) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 9150666030031676768320) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 1130522265135022122) (lf 1007699) (lf 1007699))) (node (node (lf 10403094675) (lf 1117002667811340360) (lf 13557497930) (lf 10403094675)) (node (lf 135801968320663) (lf 864785693569187884) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 9150611993433217990732) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952513) (lf 6493920521460625080328) (lf 17248952513) (lf 17248952513))) (node (node (lf 10478164998020038606860) (lf 16107044875) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 141300197744825) (lf 8855274924974350483510) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690034775) (lf 15301640282) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408183) (lf 828744804203675660) (lf 3408183) (lf 3408183))) (node (node (lf 3691307043) (lf 1008922871206674456) (lf 3691307043) (lf 3691307043)) (node (lf 1035941177416278150) (lf 8412670162993851039802) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870067985174806694) (lf 1130514566540247052) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539297) (lf 972878684514615316) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 91269531746326) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 1080987063388209176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119310502109321) (lf 8855473085556978401338) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693613) (lf 1130494776001740822) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552835717) (lf 864791188308672523) (lf 118758396592166) (lf 112711552835717)) (node (lf 132503030833297) (lf 85767947468828) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192781) (lf 109958277021768) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 138002266783818) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 1117009264881107028) (lf 8781623061066245931070) (lf 14295408773)) (node (lf 94905178124558541550665770) (lf 112161729380396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48933972287513) (lf 116555346821204) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293453) (lf 7010528434717234380808) (lf 3293453) (lf 3293453))) (node (node (lf 1302679) (lf 94563771711512) (lf 1302679) (lf 1302679)) (node (lf 15235375299) (lf 8486457137089800208438) (lf 15235375299) (lf 15235375299)) (node (lf 15101321437) (lf 15301689444) (lf 15101321437) (lf 15101321437)) (node (lf 3211591) (lf 828755799320117260) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 7969849206241004863510) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 6715389547731715719196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 927853687049044106) (lf 9150503900445091135552) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192058031) (lf 1130511268944838682) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302667) (lf 12214919222) (lf 999900284157935664) (lf 1302667)) (node (lf 12282388627) (lf 1035913683316555804) (lf 12282388627) (lf 12282388627)) (node (lf 116562394103954) (lf 1117002666804592712) (lf 116562394103954) (lf 116562394103954)) (node (lf 140754200477912) (lf 1130534361507938372) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 48929945346057) (lf 737287) (lf 130855172161606) (lf 48929945346057)) (node (lf 1564735) (lf 94565114265644) (lf 1564735) (lf 1564735)) (node (lf 52233044189211) (lf 136353669906516) (lf 52233044189211) (lf 52233044189211)) (node (lf 3490073) (lf 7969849198544423469064) (lf 3490073) (lf 3490073))) (node (node (lf 105563720745104) (lf 12482723864) (lf 105563720745104) (lf 105563720745104)) (node (lf 117111747322053) (lf 123157516910646) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 138001460928574) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 7453340366678639755276) (lf 3244369) (lf 3244369)))) (node (node (node (lf 188423) (lf 131950455947288) (lf 7010528444612839030810) (lf 188423)) (node (lf 4228259887) (lf 7379535384781250838556) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 8412724209487914467392) (lf 130305886871749) (lf 130305886871749)) (node (lf 1153054011731837104) (lf 137999850012710) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5436219409) (lf 12885426187) (lf 12752191550) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 100067101294636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510330671253) (lf 13690912844) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020074998952721350716) (lf 16846094424) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 102814874558611) (lf 126453166194790) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299327662) (lf 1080958476085968940) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510321693) (lf 1117019159478976598) (lf 6510321693) (lf 6510321693)) (node (lf 3424553) (lf 9127460872) (lf 3424553) (lf 3424553))) (node (node (lf 15235080355) (lf 1117002666804314136) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 105565599039546) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 16845438984) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473755) (lf 6493929535256949604372) (lf 3473755) (lf 3473755)))) (node (node (node (lf 106507) (lf 10470121500) (lf 891797393983979546) (lf 106507)) (node (lf 16040452263) (lf 900805693153017884) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 918844280918343752) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 101166881873968) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 112159514902604) (lf 14497022040) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 7822320301741961707564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 1080976068272013388) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 6493929528659879837704) (lf 3195139) (lf 3195139))) (node (node (lf 14832345243) (lf 16644137080) (lf 14832345243) (lf 14832345243)) (node (lf 17248559289) (lf 864791189785149494) (lf 17248559289) (lf 17248559289)) (node (lf 105784551419033653416149022) (lf 136347495776346) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 6125012663782550487052) (lf 3391803) (lf 3391803))) (node (node (lf 127005875298467) (lf 1117009263874179096) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 1008908577555529786) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801067) (lf 1130534357749841932) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457381) (lf 104463537258516) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 7969885233938512265236) (lf 155653)) (node (lf 1035927981531652230) (lf 126450683002904) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852101) (lf 1035930175722438714) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288167125515646877738) (lf 792714906532446228) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1269899) (lf 954857688062918700) (lf 7010528451209908797478) (lf 1269899)) (node (lf 7583703085) (lf 8265060165114212745244) (lf 7583703085) (lf 7583703085)) (node (lf 13893198023) (lf 9150503904843137646664) (lf 13893198023) (lf 13893198023)) (node (lf 2056371) (lf 1130511270421233712) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 112159515033676) (lf 7969876249829001691198) (lf 1220629)) (node (lf 136902151184567) (lf 900814490588217388) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106603545) (lf 136353133035596) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 82472499068936) (lf 3449251) (lf 3449251))) (node (node (lf 14832345237) (lf 954848888546885656) (lf 14832345237) (lf 14832345237)) (node (lf 5033730115) (lf 9150485880549023481910) (lf 5033730115) (lf 5033730115)) (node (lf 15034212510) (lf 8855464099248444571744) (lf 15034212510) (lf 15034212510)) (node (lf 3309887) (lf 7231817308207136849932) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3506547) (lf 7969786155846221561878) (lf 1597575)) (node (lf 837765199746654346) (lf 1080989262411497496) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 118760746303624) (lf 136351925076026) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906676941) (lf 1130512368188047382) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980976582794) (lf 954863185889493046) (lf 891813892698193962) (lf 7527046286980976582794)) (node (lf 8855301943827497320592) (lf 10469687324) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553901283135817486237712) (lf 109958277054536) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 138004682702958) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238650343447) (lf 126450683002891) (lf 108864805060676) (lf 30238650343447)) (node (lf 1126004372998078634) (lf 8855392013067104190508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526426767385) (lf 123159530176596) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260687) (lf 8781442887394336833544) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 1080958476085461016) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 1008906378532274230) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564942040) (lf 15435907174) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424585) (lf 7969759128750899150860) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 882787995705966614) (lf 10000343173)) (node (lf 130304007577771) (lf 774704903586414620) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 8855392024062220468288) (lf 1679437) (lf 1679437)) (node (lf 1080995317645164718) (lf 999883787524096026) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 102263910252602) (lf 8781505959779352690736) (lf 1695879)) (node (lf 1515669) (lf 131951865233436) (lf 1515669) (lf 1515669)) (node (lf 102762974726248130400632852) (lf 954875276960628812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 1130534361642156102) (lf 2056315) (lf 2056315))) (node (node (lf 1261056275853246472) (lf 15033171975) (lf 14496235600) (lf 1261056275853246472)) (node (lf 11732417495893935505438) (lf 1008900881645305900) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584825608357357961290) (lf 131948912263254) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293467) (lf 882780299124572168) (lf 3293467) (lf 3293467))) (node (node (lf 123158188490896) (lf 1080969471201902616) (lf 123158188490896) (lf 123158188490896)) (node (lf 125907571875973) (lf 8855473083357955145782) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603345246266892356) (lf 1130488177992351752) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3473749) (lf 7969903243938975268876) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 819740903416971292) (lf 93468823470106) (lf 1368199)) (node (lf 4228243495) (lf 7379562406379015110684) (lf 4228243495) (lf 4228243495)) (node (lf 990904631520952460) (lf 8855464081656258527296) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958563) (lf 1130500274902138922) (lf 958563) (lf 958563))) (node (node (lf 11879456905) (lf 109960491614280) (lf 1071964475802632260) (lf 11879456905)) (node (lf 105015777091735) (lf 102266124582956) (lf 105015777091735) (lf 105015777091735)) (node (lf 990910679573102740) (lf 13690945612) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2105565) (lf 6124949611188743929864) (lf 2105565) (lf 2105565))) (node (node (lf 837756402512576650) (lf 131948912394251) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581121) (lf 136350985551916) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 1117024657037197398) (lf 15101305037) (lf 15101305037)) (node (lf 3391789) (lf 130851011411976) (lf 3391789) (lf 3391789))) (node (node (lf 1876131) (lf 1008918473160097816) (lf 1876131) (lf 1876131)) (node (lf 98531217821735768226848774) (lf 9150485882748046737466) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 1130494775330652172) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 6272586620770541846548) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3506539) (lf 118757188632596) (lf 286739)) (node (lf 19864616968) (lf 704536) (lf 19864616968) (lf 19864616968)) (node (lf 12101460473106039095364) (lf 8412724206189379584058) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7315742821) (lf 1130512368053829652) (lf 7315742821) (lf 7315742821))) (node (node (lf 42334217805837) (lf 1080958476085461003) (lf 96768163708966) (lf 42334217805837)) (node (lf 7583703057) (lf 954848888681562140) (lf 7583703057) (lf 7583703057)) (node (lf 16040714439) (lf 8265096218100487585864) (lf 16040714439) (lf 16040714439)) (node (lf 1126035161941164210) (lf 138000521101360) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10182981046451145187332) (lf 13691347020) (lf 7969885257028256448574) (lf 10182981046451145187332)) (node (lf 34638710399019) (lf 7822338316140471222316) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426882121) (lf 1035944469373567060) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 84671522357256) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 85769020735512) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 8265060179407863906358) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 15033253984) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 8191048000041778364428) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3424633) (lf 891813891356016662) (lf 1335443)) (node (lf 33538393350187) (lf 15435874328) (lf 33538393350187) (lf 33538393350187)) (node (lf 58829979623499) (lf 8486403099391829803072) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 16845553686) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 1008906381418037302) (lf 1071957877793341482) (lf 647179)) (node (lf 3959873587) (lf 1116978477548650524) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 9150593976835685220424) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583256) (lf 138001460625470) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84023517546408279781031942) (lf 704523) (lf 122058944790596) (lf 84023517546408279781031942)) (node (lf 4362575931) (lf 1008900880974135340) (lf 4362575931) (lf 4362575931)) (node (lf 136903762026697) (lf 1035944469642133588) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227925) (lf 972878683709308936) (lf 3227925) (lf 3227925))) (node (node (lf 12953313437) (lf 100061329932312) (lf 12953313437) (lf 12953313437)) (node (lf 97926681079912863791333380) (lf 1116992771199778870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 16107044970) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 792710505600253964) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155205) (lf 109960491499544) (lf 10066984982) (lf 1155205)) (node (lf 11879686285) (lf 94568469331996) (lf 11879686285) (lf 11879686285)) (node (lf 59928820162629) (lf 1026926274868330560) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856716849) (lf 1130496976098770982) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600842271574581133446) (lf 1080966172666970123) (lf 118759067680816) (lf 7600842271574581133446)) (node (lf 34638307680279) (lf 7379517379178834346028) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307530437) (lf 954875278302806092) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056379) (lf 1130534361910591562) (lf 2056379) (lf 2056379))) (node (node (lf 50031738740763) (lf 125351439925255) (lf 8781650096957661364312) (lf 50031738740763)) (node (lf 106115691405487) (lf 1026915280154820652) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810525) (lf 1117015860944044118) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 7969885227341442498568) (lf 3440925) (lf 3440925))) (node (node (lf 6644129827) (lf 109956934729752) (lf 6644129827) (lf 6644129827)) (node (lf 125908377182341) (lf 9150666024534118629430) (lf 125908377182341) (lf 125908377182341)) (node (lf 129757741859012) (lf 138001058430984) (lf 129757741859012) (lf 129757741859012)) (node (lf 3408215) (lf 9395896332) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1677860873) (lf 85771235835932) (lf 972878684917268506) (lf 1677860873)) (node (lf 11879702695) (lf 8265006121918684200988) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097415308) (lf 126456722931776) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974931) (lf 1130512369530224682) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 109960223342664) (lf 1071965575314260038) (lf 1812111379)) (node (lf 135802102669463) (lf 864785692227010604) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641470535) (lf 123158993305676) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018081) (lf 630578719991365640) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237069837) (lf 1138794) (lf 51129237069837) (lf 51129237069837)) (node (lf 175926223011888) (lf 837769592289312822) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832738461) (lf 1117015860944044122) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 666609716033650700) (lf 3178801) (lf 3178801))) (node (node (lf 1876101) (lf 13690830872) (lf 1876101) (lf 1876101)) (node (lf 927851487757353094) (lf 918836585679126586) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071983720075411622) (lf 138001058463756) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440993) (lf 6494019607249497178132) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 828753600967917590) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 136347495645208) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 8855464078357723643962) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584194637) (lf 1130534358286712852) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017453136398098442) (lf 11543085067) (lf 12349390886) (lf 81000834017453136398098442)) (node (lf 132504104607919) (lf 954848890023739420) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750395977) (lf 116561655005256) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 1130534360165761072) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 1035944471588290644) (lf 1071961172301447230) (lf 10537312389)) (node (lf 34638576115739) (lf 918828889097732140) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769429) (lf 14227783764) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 91268592222216) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 900814488306286616) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 954863182332723254) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457348696) (lf 126459138850916) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195205) (lf 7969741114352389636108) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3539321) (lf 12349259798) (lf 1089541)) (node (lf 11068316686594672508940) (lf 1117024657037197336) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 99740291179273090748661770) (lf 8265060184905422045248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521126143398363182) (lf 1130500273828397082) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302673) (lf 1080963973643681803) (lf 118758665027626) (lf 1302673)) (node (lf 1466515) (lf 9150593952646429409308) (lf 1466515) (lf 1466515)) (node (lf 6107619411) (lf 125357748158536) (lf 6107619411) (lf 6107619411)) (node (lf 141303956299961) (lf 1130534361105285182) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 819742003734659206) (lf 131950724382810) (lf 8191327255104513048646) (lf 819742003734659206)) (node (lf 4362575901) (lf 11543429164) (lf 4362575901) (lf 4362575901)) (node (lf 136354006204616) (lf 14227947604) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277079) (lf 7231979435594699227144) (lf 3277079) (lf 3277079))) (node (node (lf 15100780689) (lf 12214255640) (lf 15100780689) (lf 15100780689)) (node (lf 117111747289283) (lf 8412724203990356328502) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 137999850315814) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 101164465651724) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1613957) (lf 123154631229464) (lf 6272640667264605274138) (lf 1613957)) (node (lf 1433647) (lf 9150404801462079504412) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 1026926274868363328) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192107185) (lf 1130511269750145062) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5435957261) (lf 12483387450) (lf 891817192172601406) (lf 5435957261)) (node (lf 11437260579116744491030) (lf 819749697295401004) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510599237829) (lf 1008918473160179788) (lf 121510599237829) (lf 121510599237829)) (node (lf 893021) (lf 1130525566756962392) (lf 893021) (lf 893021))) (node (node (lf 85232590957989897410068490) (lf 15301640199) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 1035922479409578028) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241869853) (lf 1117018059967332438) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 111059801817096) (lf 3227943) (lf 3227943))) (node (node (lf 1859747) (lf 1035937872303685656) (lf 1859747) (lf 1859747)) (node (lf 8412670170696942895236) (lf 8412580091001303466042) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 137997836746760) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 5682272796012252938260) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900799099506311300) (lf 1116978478555529244) (lf 7969849208440028119066) (lf 900799099506311300)) (node (lf 12819226795) (lf 105563585773596) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 131954281152576) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 1130525563669954602) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 13422878792) (lf 118759604551760) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 9150449846254446313516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907479) (lf 125358016593996) (lf 65427317907479) (lf 65427317907479)) (node (lf 17248821441) (lf 828743704423596040) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663780156267462668) (lf 16643981319) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575601) (lf 9150422830154240180278) (lf 12953575601) (lf 12953575601)) (node (lf 53332690034719) (lf 126450951569498) (lf 53332690034719) (lf 53332690034719)) (node (lf 3424567) (lf 7231799293808627335180) (lf 3424567) (lf 3424567))) (node (node (lf 3691372583) (lf 1026937269984591896) (lf 3691372583) (lf 3691372583)) (node (lf 1035941177349128326) (lf 954865382698156090) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030211084363) (lf 137998105182220) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375461) (lf 999900282278887444) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 828755799991205910) (lf 1597573)) (node (lf 102816082665643) (lf 1117015860944044056) (lf 102816082665643) (lf 102816082665643)) (node (lf 118760746303684) (lf 126456320278586) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315497005) (lf 1130496975025029142) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552966797) (lf 918834388602028086) (lf 122056931524646) (lf 112711552966797)) (node (lf 132504104607889) (lf 1008892084881113116) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843418129) (lf 1080973869248593992) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798679) (lf 16845832272) (lf 7986798679) (lf 7986798679))) (node (node (lf 954848892909928580) (lf 14228185172) (lf 122058542137406) (lf 954848892909928580)) (node (lf 94905178124558541550665754) (lf 954857684774584364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865689) (lf 14227816532) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326221) (lf 93467615510536) (lf 3326221) (lf 3326221))) (node (node (lf 1564831) (lf 94564040146968) (lf 1564831) (lf 1564831)) (node (lf 8338874188302428700867) (lf 954863183674900534) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321433) (lf 9150666049822886068324) (lf 15101321433) (lf 15101321433)) (node (lf 3227975) (lf 7231889365801174908940) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 8191210135125922136086) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 6862963500321660567580) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 927853687049044106) (lf 112163071557696) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436235982) (lf 1130512368456482842) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1433739) (lf 12214255627) (lf 12349472816) (lf 1433739)) (node (lf 12550824099) (lf 126454307012636) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 13422641224) (lf 1744981) (lf 1744981)) (node (lf 140754200477880) (lf 1130514570432561222) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 48929945329673) (lf 1106010) (lf 972888576092667978) (lf 48929945329673)) (node (lf 35738356244535) (lf 1080958476085837868) (lf 35738356244535) (lf 35738356244535)) (node (lf 51133398212635) (lf 123151745499222) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522841) (lf 104462731952136) (lf 3522841) (lf 3522841))) (node (node (lf 123155906789520) (lf 900825483422728216) (lf 123155906789520) (lf 123155906789520)) (node (lf 125907840344261) (lf 1026920777712959542) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930162520133) (lf 138002266234954) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342673) (lf 7969849200743446724620) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 136348502523928) (lf 7231889373497756303386) (lf 319495)) (node (lf 7449485359) (lf 8412553052910864777244) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 8486511185782886891584) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990128) (lf 1130525563401519142) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 9731940489) (lf 918844284206678088) (lf 909834889216999492) (lf 9731940489)) (node (lf 11437512784544503480342) (lf 7084387488397454164012) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 990910679573217476) (lf 1008918473160212556) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2105595) (lf 16846143582) (lf 2105595) (lf 2105595))) (node (node (lf 6862900449933387776138) (lf 1080990363735162982) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144299327646) (lf 1116987273641803820) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241820749) (lf 15435874390) (lf 6241820749) (lf 6241820749)) (node (lf 3457321) (lf 8191327221019652587528) (lf 3457321) (lf 3457321))) (node (node (lf 12013887651) (lf 13422362648) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 7527172404258653405242) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 1130534357481406472) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 828744804740546580) (lf 3490139) (lf 3490139)))) (node (node (node (lf 221195) (lf 819749699241558060) (lf 7969903251635556663322) (lf 221195)) (node (lf 16040583343) (lf 900805693421453340) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 918844281186779208) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 101166881923120) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1008918476045942860) (lf 14899675230) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 900814489246040108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1117004865827848268) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 828744803935240200) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 774704900767711256) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248559281) (lf 8265006136212335362102) (lf 17248559281) (lf 17248559281)) (node (lf 12913153249393756454942) (lf 868442) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473723) (lf 6272586616372495335436) (lf 3473723) (lf 3473723))) (node (node (lf 127005875364007) (lf 14227767320) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 1026922976333447226) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 1130485979774369812) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506533) (lf 8781505944386189901844) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 108861583835156) (lf 286725)) (node (lf 3288653833) (lf 7114244120) (lf 3288653833) (lf 3288653833)) (node (lf 44535120437257) (lf 102261695660090) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176132714901618730) (lf 1130500273425743892) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1400971) (lf 94564040146955) (lf 7453250308979743342630) (lf 1400971)) (node (lf 62126769446957) (lf 8412634117704157593628) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 112163608428616) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 1130512369932877872) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 1117004867103031372) (lf 107764890763326) (lf 46731190542357)) (node (lf 16711688377) (lf 8855337969871575646252) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348809) (lf 116554273046612) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 6272586614173472079880) (lf 3482023) (lf 3482023))) (node (node (lf 14832345229) (lf 85767678558232) (lf 14832345229) (lf 14832345229)) (node (lf 5033746499) (lf 109963377180726) (lf 5033746499) (lf 5033746499)) (node (lf 123160269275294) (lf 125359358771296) (lf 123160269275294) (lf 123160269275294)) (node (lf 3350935) (lf 7305604284502109274124) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3252619) (lf 8191147084731138834454) (lf 1204363)) (node (lf 837764100167843978) (lf 1117018059967332376) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 118760746287240) (lf 7822320312737077985344) (lf 118760746287240) (lf 118760746287240)) (node (lf 15906676909) (lf 1130514567211335702) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980775231620) (lf 100064618528822) (lf 972878685991010346) (lf 7527046286980775231620)) (node (lf 1080969475564880016) (lf 1008892084881145884) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 101553901350691461298487312) (lf 1080973869248626760) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781943) (lf 1130511271360757822) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447000599) (lf 131950455947350) (lf 972885277557784644) (lf 47832447000599)) (node (lf 1126004372998078618) (lf 9150539918246993887276) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 103972048137830297449857048) (lf 1026937270387376212) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293455) (lf 855785093397463048) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 1116987273641295896) (lf 12819095703) (lf 12819095703)) (node (lf 42336097181701) (lf 1026920777310191670) (lf 42336097181701) (lf 42336097181701)) (node (lf 1859683) (lf 131956831289446) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 8191120057635816423436) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122437) (lf 3539325) (lf 107762206408726) (lf 1122437)) (node (lf 11611234445) (lf 8412490002516081475612) (lf 11611234445) (lf 11611234445)) (node (lf 44535388921925) (lf 116561118134336) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 1130525562596212762) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 1026922978950807610) (lf 107763951239216) (lf 1433759)) (node (lf 12349489300) (lf 136349911810076) (lf 12349489300) (lf 12349489300)) (node (lf 102762974708232082422267924) (lf 954875277229064268) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007723) (lf 138002265931850) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 15033491552) (lf 14898937936) (lf 1269787)) (node (lf 11732417495893667069982) (lf 8855446056262632734764) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 104576584825608357357961242) (lf 136347495645270) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326235) (lf 7969876220142187741192) (lf 3326235) (lf 3326235))) (node (node (lf 1335331) (lf 12885426200) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 126456051843126) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676963) (lf 1130494775062216712) (lf 15906676963) (lf 15906676963)) (node (lf 3490133) (lf 8191264172823892541452) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 918820095219302428) (lf 882806692369694746) (lf 1630343)) (node (lf 7449468967) (lf 7527136358968959959068) (lf 7449468967) (lf 7449468967)) (node (lf 1062962225558880396) (lf 125357211287616) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958547) (lf 138001058709546) (lf 958547) (lf 958547))) (node (node (lf 1450129) (lf 109960223211592) (lf 108863999836230) (lf 1450129)) (node (lf 135802505339063) (lf 7379562415175108132908) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232775721031) (lf 1008918473831350348) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941725) (lf 6272523563778688778248) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 136348770959466) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702576) (lf 7084387493895012302902) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101304989) (lf 16107044950) (lf 15101304989) (lf 15101304989)) (node (lf 3440941) (lf 5682263784414951669772) (lf 3440941) (lf 3440941))) (node (node (lf 1417349) (lf 1026932871938015256) (lf 1417349) (lf 1417349)) (node (lf 113812943986883) (lf 109963645616186) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805189808295) (lf 1130496974353940492) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342687) (lf 7453178241490100633620) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 8781650059574266019860) (lf 548883)) (node (lf 1400875) (lf 123151745499160) (lf 1400875) (lf 1400875)) (node (lf 12101460469257547055112) (lf 1008908578226700346) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315742797) (lf 1130514567077117972) (lf 7315742797) (lf 7315742797))) (node (node (lf 80999653353768227677749252) (lf 1116987274916986924) (lf 891813892429758502) (lf 80999653353768227677749252)) (node (lf 91882494649641645491191824) (lf 954848888949997596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16040845519) (lf 8412670170690432434248) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 1130525564072607792) (lf 991349) (lf 991349))) (node (node (lf 10537312403) (lf 116557292945492) (lf 8191246185913173721150) (lf 10537312403)) (node (lf 34638710399003) (lf 918828888023990316) (lf 34638710399003) (lf 34638710399003)) (node (lf 48934106505241) (lf 116555346788436) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 6272640657369000624136) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 1116978477548142616) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 8412634131997808754742) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051153) (lf 131956428636256) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522881) (lf 6272640659568023879692) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3449251) (lf 101165136740374) (lf 1597587)) (node (lf 26941055131661) (lf 131948912394264) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979639883) (lf 8855337980866691924032) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929895) (lf 1130534358420930582) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81605370723245044590002182) (lf 1026920779927552054) (lf 7453340383171314171946) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 10469720092) (lf 1499315) (lf 1499315)) (node (lf 6107603027) (lf 123158724870216) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 1130525565012131902) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 819742003734659206) (lf 1138774) (lf 972886377069412422) (lf 819742003734659206)) (node (lf 4094124077) (lf 1026915279752052780) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930377) (lf 9150621005030519259220) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326229) (lf 999900281473581064) (lf 3326229) (lf 3326229))) (node (node (lf 15100797085) (lf 1026920777309929496) (lf 15100797085) (lf 15100797085)) (node (lf 112713432342723) (lf 12214517814) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 16643981418) (lf 15504023779) (lf 15504023779)) (node (lf 3391821) (lf 96766418878476) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221601413) (lf 112159514787864) (lf 118757322850326) (lf 13221601413)) (node (lf 15906250925) (lf 6863008536317934354460) (lf 15906250925) (lf 15906250925)) (node (lf 44535388872717) (lf 1080969471202082880) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792662171728) (lf 1130500274633703462) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187857) (lf 1116994971498381370) (lf 8781623053369664536624) (lf 1187857)) (node (lf 34638307581975) (lf 7527091331768779194412) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530389) (lf 8855392030659290234956) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007725) (lf 138003608223824) (lf 1007725) (lf 1007725))) (node (node (lf 85231410240267290920763402) (lf 125351439925259) (lf 130856380121176) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 8855464070661142249516) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321755) (lf 15033172054) (lf 6510321755) (lf 6510321755)) (node (lf 3490077) (lf 8191246156226359771144) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 109957203165208) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 131953610063926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1130507969201946632) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 118756651761676) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4899151881) (lf 1026906486276390940) (lf 999900282681540634) (lf 4899151881)) (node (lf 12819243183) (lf 8412580074508629049372) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 1116998268758081600) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 1130514568553513002) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 109960491778120) (lf 111063023091786) (lf 1812127763)) (node (lf 105015642841255) (lf 8265006130714777223212) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641470487) (lf 1026932872340865100) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018049) (lf 76974940848136) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537050976269) (lf 1117024658043895920) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115691389105) (lf 8486340043499488362550) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008927826794610844) (lf 15033172058) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3309873) (lf 81373255860236) (lf 3309873) (lf 3309873))) (node (node (lf 125355869618308) (lf 116554004594712) (lf 125355869618308) (lf 125355869618308)) (node (lf 8486430125394151096454) (lf 112162668904506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108012517094375590) (lf 1130507969470382092) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490145) (lf 96766955749396) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 7969741119849947774998) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 737304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 125356808634426) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194605) (lf 1130488178931875862) (lf 7584194605) (lf 7584194605))) (node (node (lf 112710479126669) (lf 11543863340) (lf 104464745218086) (lf 112710479126669)) (node (lf 106114751766673) (lf 9150539909450900865052) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 1008916274136924232) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 138001461477438) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 116555346771979) (lf 8191327250706466537534) (lf 117108525670533)) (node (lf 34638576050203) (lf 8855355984270085161004) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 1008922871206723668) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 6494019600652427411464) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 918828887084204056) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 8265096208204882935862) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315920) (lf 1080989262411546724) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227973) (lf 91268860657676) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 3187075) (lf 1071957876451164182) (lf 872488965)) (node (lf 11068532865974057410602) (lf 16107044888) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 99740291233317385788735498) (lf 8412634137495366893632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 138001058578458) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 1080963975456096310) (lf 855785096081817648) (lf 1433745)) (node (lf 12550856883) (lf 123155772080156) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 126457259802696) (lf 14295916739) (lf 14295916739)) (node (lf 136905775325369) (lf 1130512371275055172) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13745439023113) (lf 136348502523994) (lf 118760544075846) (lf 13745439023113)) (node (lf 4094009373) (lf 1008900880974168108) (lf 4094009373) (lf 4094009373)) (node (lf 136354476007624) (lf 9150666041026793046100) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326231) (lf 7305766411889671651336) (lf 3326231) (lf 3326231))) (node (node (lf 15101075613) (lf 102260621656088) (lf 15101075613) (lf 15101075613)) (node (lf 125907840311491) (lf 8486511180285328752694) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 138000118751274) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 999900281742016524) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 125353386082328) (lf 6494019610548032061466) (lf 1105927)) (node (lf 3288719403) (lf 100066027552796) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939107644646129676) (lf 1116998268757950528) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419363505) (lf 1130512369261789222) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288473609) (lf 900825487919087680) (lf 972881985465417790) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 8855256905078282829868) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510599237781) (lf 1026932871938097228) (lf 121510599237781) (lf 121510599237781)) (node (lf 892989) (lf 14496473176) (lf 892989) (lf 892989))) (node (node (lf 87421711769747) (lf 15301640203) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309471) (lf 8855473077860397006892) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 15301640278) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 972852292208951304) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 109958276907032) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 864793390150582330) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219110) (lf 1130522262853320712) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391835) (lf 6124994653782087483412) (lf 3391835) (lf 3391835)))) (node (node (node (lf 900799099506311300) (lf 1116978478823964700) (lf 8191210137324945391642) (lf 900799099506311300)) (node (lf 16040452267) (lf 7527172387765978988572) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 136352327729216) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 16845717546) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 954875280517398604) (lf 122058139484240) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 105564659515436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1035940071595622476) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1157561459784024256) (lf 7010429355525432049672) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10537361557) (lf 16644104312) (lf 10537361557) (lf 10537361557)) (node (lf 12953526449) (lf 102266795671606) (lf 12953526449) (lf 12953526449)) (node (lf 52232909938767) (lf 15435874394) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522871) (lf 7453160222693544607756) (lf 3522871) (lf 3522871))) (node (node (lf 6912663591) (lf 1035944469373550616) (lf 6912663591) (lf 6912663591)) (node (lf 1646665) (lf 116560715481146) (lf 1646665) (lf 1646665)) (node (lf 61030211084331) (lf 1130525561656688652) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391845) (lf 12349243412) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 7453250300183650320406) (lf 1138823)) (node (lf 102815948431523) (lf 15033171992) (lf 102815948431523) (lf 102815948431523)) (node (lf 972888033719779464) (lf 1080966172667363386) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177957) (lf 1130500273559961622) (lf 16175177957) (lf 16175177957))) (node (node (lf 6346382602072256233604) (lf 918834384642424843) (lf 7010555475006696325162) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 1026906483659030556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62128917192777) (lf 1117002666804428872) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 138003206307928) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 14227767307) (lf 130854635290686) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 8265096202707324796972) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769417) (lf 1008922871877861460) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 7010555456314998652936) (lf 3162383) (lf 3162383))) (node (node (lf 1826975) (lf 1008900880973791256) (lf 1826975) (lf 1826975)) (node (lf 1613893) (lf 9150539923744552026166) (lf 1613893) (lf 1613893)) (node (lf 17248821471) (lf 131956697071716) (lf 17248821471) (lf 17248821471)) (node (lf 3260743) (lf 7305676342096147333132) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 104463671476246) (lf 4630618117)) (node (lf 11068532865974057410572) (lf 7084324429206577840156) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 113263389532298) (lf 8265096213702441074752) (lf 113263389532298) (lf 113263389532298)) (node (lf 131957436235950) (lf 1130514567479771162) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695883) (lf 12214951990) (lf 1071957878195994672) (lf 1695883)) (node (lf 12550824083) (lf 1080949679992946716) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 9150666034429723279432) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315055288) (lf 138001997496390) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1261056275853262868) (lf 737291) (lf 118760812511306) (lf 1261056275853262868)) (node (lf 35738356211759) (lf 1116987273641672748) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909905947) (lf 125351037190230) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 8781505937789120135176) (lf 3195163) (lf 3195163))) (node (node (lf 123158188507292) (lf 105559156588568) (lf 123158188507292) (lf 123158188507292)) (node (lf 112713432342661) (lf 9150611981338590085174) (lf 112713432342661) (lf 112713432342661)) (node (lf 13134604257418382426180) (lf 1130480481410842632) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375445) (lf 7453367388276404027404) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 1105944) (lf 765696604417376282) (lf 581639)) (node (lf 3154468903) (lf 837755299711893532) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 1008911876761583680) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153054011731837104) (lf 11141079078) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187981) (lf 918844280247222283) (lf 107764488208452) (lf 1187981)) (node (lf 101717107957927) (lf 8412553061706957799468) (lf 101717107957927) (lf 101717107957927)) (node (lf 990910679573217428) (lf 1026932871938129996) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056429) (lf 1130534363252768862) (lf 2056429) (lf 2056429))) (node (node (lf 711654513434574986) (lf 15436144742) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144299262110) (lf 11543593004) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6241820701) (lf 131948912394326) (lf 6241820701) (lf 6241820701)) (node (lf 3522857) (lf 118756383326216) (lf 3522857) (lf 3522857))) (node (node (lf 15235113123) (lf 954875276826345496) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 7822320309438543102010) (lf 56630687883331) (lf 56630687883331)) (node (lf 127008828350631) (lf 1130484879725854732) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539291) (lf 7010438369321756573716) (lf 3539291) (lf 3539291)))) (node (node (node (lf 352267) (lf 819749699509993516) (lf 10335420442) (lf 352267)) (node (lf 1450033) (lf 8412616103305648078876) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 8412634141893413404744) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 138001058758704) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1026932874555457612) (lf 1071978769453793374) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 900814489514475564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 13691076684) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 7305586267904576503816) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230805) (lf 864776894657298456) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231119024) (lf 105565330604086) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12913148743045081579550) (lf 1117024657037197402) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309885) (lf 6493947545257412608012) (lf 3309885) (lf 3309885))) (node (node (lf 819750800901554310) (lf 6040502296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 1080966172667199546) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609034) (lf 1130488178797658132) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539301) (lf 7453367392674450538516) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 909808493958610964) (lf 548869)) (node (lf 19864616998) (lf 131948912230424) (lf 19864616998) (lf 19864616998)) (node (lf 48933166948361) (lf 1080966172667232314) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 138001058529300) (lf 1941613) (lf 1941613))) (node (node (lf 1663115) (lf 94565113888775) (lf 93469628776486) (lf 1663115)) (node (lf 4362477585) (lf 918820093004709916) (lf 4362477585) (lf 4362477585)) (node (lf 16040714443) (lf 954873077937373256) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 1130514568956166192) (lf 1859763) (lf 1859763))) (node (node (lf 83418980732527781374738436) (lf 13691314252) (lf 8781532989073698357310) (lf 83418980732527781374738436)) (node (lf 136352328261814) (lf 9150485875051465343020) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769431) (lf 1008922871206690900) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 828747002958528520) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 85767946993688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644359235) (lf 7822338321638029361206) (lf 6644359235) (lf 6644359235)) (node (lf 123160269275294) (lf 126458870415456) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375425) (lf 7453178237092054122508) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3375481) (lf 96767089967126) (lf 1335435)) (node (lf 837765199679471754) (lf 15301640216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1663051) (lf 900825484362317888) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 137998776270870) (lf 15906480301) (lf 15906480301))) (node (node (lf 139275) (lf 100064618561590) (lf 999900283755282474) (lf 139275)) (node (lf 1080969475564863632) (lf 1026906483659063324) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 101553901350691461298454544) (lf 13422510152) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136356019617974) (lf 1130512370872401982) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 84022336846697872777953286) (lf 136348502523990) (lf 13153992772) (lf 84022336846697872777953286)) (node (lf 1126004372998013082) (lf 116559775957036) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709622493385) (lf 9150611997831264501844) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326223) (lf 891813890416492552) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 11543085080) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 100062672371766) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 136354877866086) (lf 6913040483) (lf 6913040483)) (node (lf 3490121) (lf 93467883945996) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 909809593470238742) (lf 13221568645)) (node (lf 15906218155) (lf 774704904928591900) (lf 15906218155) (lf 15906218155)) (node (lf 44535388921869) (lf 105559156768832) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 16845586458) (lf 1974385) (lf 1974385))) (node (node (lf 1695903) (lf 1035930177937129530) (lf 108863462883376) (lf 1695903)) (node (lf 1499191) (lf 6863008545114027376684) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 8265096220299510841420) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007707) (lf 1130525565817438282) (lf 1007707) (lf 1007707))) (node (node (lf 50029725442067) (lf 15033171979) (lf 15972810832) (lf 50029725442067)) (node (lf 11732412989545260630046) (lf 9150593961442522431532) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 104576584825608357357895706) (lf 737366) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375389) (lf 107761266884616) (lf 3375389) (lf 3375389))) (node (node (lf 2886000675) (lf 918844280247222296) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 1080963973644107830) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789637) (lf 1130496974085505032) (lf 15369789637) (lf 15369789637)) (node (lf 3539285) (lf 111060070252556) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 85770967367708) (lf 909828290133966874) (lf 1122313)) (node (lf 7449600047) (lf 864776896133988380) (lf 7449600047) (lf 7449600047)) (node (lf 1062970472097464460) (lf 1035933474525855808) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1007735) (lf 1130507971483648042) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 1008916276754251848) (lf 972886383511928902) (lf 1204243)) (node (lf 101717107859607) (lf 7527136367765052981292) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 8855446073854818779212) (lf 52232775720983) (lf 52232775720983)) (node (lf 140754267504860) (lf 7231754255613330292744) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 15944730714125) (lf 1106026) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028284) (lf 7527109351664846848054) (lf 175926223028284) (lf 175926223028284)) (node (lf 14832804045) (lf 16643981398) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 7231790286609372577804) (lf 3457325) (lf 3457325))) (node (node (lf 1876141) (lf 112157300195352) (lf 1876141) (lf 1876141)) (node (lf 127007083520195) (lf 918836584605384762) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720846534) (lf 792710508485935116) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375457) (lf 6272640663966070390804) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 7010456384819777716246) (lf 548899)) (node (lf 58827831877675) (lf 125351037190168) (lf 58827831877675) (lf 58827831877675)) (node (lf 12101460473106039095304) (lf 123157785346106) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7315742765) (lf 137998642053140) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000833945388945089052676) (lf 11543085063) (lf 972878685722574886) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 8265096193911231774748) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978770998051014) (lf 954873079279550536) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 958565) (lf 11812167728) (lf 958565) (lf 958565))) (node (node (lf 117108525670547) (lf 1008922874092453972) (lf 972881979022901310) (lf 117108525670547)) (node (lf 33539064422427) (lf 8265060173910305767468) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426882073) (lf 1080980466318360660) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227913) (lf 6494001586253917896712) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 10469212184) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 9150503894947532996662) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 136354475212896) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 7231871351402665394188) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3473785) (lf 972878684648833046) (lf 1597603)) (node (lf 33538124898317) (lf 136347495776280) (lf 33538124898317) (lf 33538124898317)) (node (lf 58829979607107) (lf 9150485886046581620800) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929839) (lf 1130494776270176282) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187979) (lf 100064887128118) (lf 111062083518506) (lf 1187979)) (node (lf 1532083) (lf 8412724189696705167388) (lf 1532083) (lf 1532083)) (node (lf 5704933443) (lf 1026930673317609544) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583256) (lf 12751691838) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 86871553228934) (lf 123154631229530) (lf 999907975236288582) (lf 86871553228934)) (node (lf 4094124061) (lf 1080958476085805100) (lf 4094124061) (lf 4094124061)) (node (lf 123159866671304) (lf 126458065109076) (lf 123159866671304) (lf 123159866671304)) (node (lf 3162391) (lf 12349145096) (lf 3162391) (lf 3162391))) (node (node (lf 15101075615) (lf 1080963973643681816) (lf 15101075615) (lf 15101075615)) (node (lf 117111478853827) (lf 1026920777310224438) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 136355548954736) (lf 15369789635) (lf 15369789635)) (node (lf 3440973) (lf 882806691430170636) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1220741) (lf 116557561364504) (lf 8781623039076013375510) (lf 1220741)) (node (lf 15906218125) (lf 819740899860201500) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114947140) (lf 12885606464) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1657386792662171696) (lf 138001058676774) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1140957193) (lf 12483354682) (lf 122057602613296) (lf 1140957193)) (node (lf 65425170161703) (lf 8264961094718503436332) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330785989) (lf 9150539935839179931724) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007709) (lf 2056272) (lf 1007709) (lf 1007709))) (node (node (lf 85232590831888008332066826) (lf 125353654567012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372719) (lf 9150611975841031946284) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241869909) (lf 125351439925334) (lf 6241869909) (lf 6241869909)) (node (lf 3522845) (lf 108860778528776) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 1008916274136809496) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 136351656640566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808365639) (lf 1130512367248523272) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490135) (lf 8781623033578455236620) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760533807327459983364) (lf 85771235967004) (lf 12349292570) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 864776897476165660) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 12885770304) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 138000118448170) (lf 1007715) (lf 1007715))) (node (node (lf 10134659219) (lf 1080973870792310856) (lf 999910180299456586) (lf 10134659219)) (node (lf 105015642742935) (lf 8412580083304722071596) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907527) (lf 8855464088253328293964) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248952545) (lf 5534689829625983565832) (lf 17248952545) (lf 17248952545))) (node (node (lf 10478164998020038606868) (lf 16107044871) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575609) (lf 837769593363054646) (lf 12953575609) (lf 12953575609)) (node (lf 1826911) (lf 125351439925338) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 5682272791614206427148) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 116554273030168) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 8265096210403906191418) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1108016365720617126) (lf 1130512367516958732) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3514795) (lf 855785094202769428) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 8191102048734865047574) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 1026943867054456856) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119310502125705) (lf 1035930175990972474) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693645) (lf 747680009770287126) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479093893) (lf 837769595577647158) (lf 108862791794726) (lf 112710479093893)) (node (lf 132504104607917) (lf 116558702215196) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535388905489) (lf 1026930672914841672) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147479) (lf 138001998348358) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474325) (lf 116557561544788) (lf 118760007204926) (lf 14295474325)) (node (lf 32439015923739) (lf 9150503889449974857772) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865737) (lf 1026937269984641108) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 828755799051681800) (lf 3260685) (lf 3260685))) (node (node (lf 1302683) (lf 954857684640038936) (lf 1302683) (lf 1302683)) (node (lf 14161633475) (lf 8412670160794827784246) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401323098192) (lf 1117018059967381604) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162439) (lf 6494019602851450667020) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 7305766419586253045782) (lf 1409359877)) (node (lf 11068532859376786292748) (lf 16643981336) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 113813212455107) (lf 918839884214009920) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192058063) (lf 1130507970409906202) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695889) (lf 1116992772206690358) (lf 891813893100847152) (lf 1695889)) (node (lf 12282388643) (lf 125354795368476) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 1080973869248757832) (lf 14295916691) (lf 14295916691)) (node (lf 141303956054201) (lf 1130522266879852612) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48929945346069) (lf 136348770959450) (lf 122059079008326) (lf 48929945346069)) (node (lf 11658630518499585654812) (lf 1026915279752085548) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1117015867454554312) (lf 131955623329876) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375385) (lf 855758701360300040) (lf 3375385) (lf 3375385))) (node (node (lf 15101075601) (lf 1026922976333217816) (lf 15101075601) (lf 15101075601)) (node (lf 125908377182403) (lf 9150593966940080570422) (lf 125908377182403) (lf 125908377182403)) (node (lf 1035953273856082082) (lf 138000521404464) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211601) (lf 12349177868) (lf 3211601) (lf 3211601)))) (node (node (node (lf 73735) (lf 9329000472) (lf 828755800259641370) (lf 73735)) (node (lf 3288719399) (lf 7084387479601361141788) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114897932) (lf 12885639232) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753663541484) (lf 1130514568285077542) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5435957257) (lf 12886007872) (lf 999903583229689918) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 9150404810258172526636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307415701) (lf 1117004865827684428) (lf 119311307415701) (lf 119311307415701)) (node (lf 761917) (lf 14496522328) (lf 761917) (lf 761917))) (node (node (lf 102815008792731) (lf 15301959780) (lf 102815008792731) (lf 102815008792731)) (node (lf 7084410014100092207262) (lf 126455380754476) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510321741) (lf 126450951569494) (lf 6510321741) (lf 6510321741)) (node (lf 3408169) (lf 999873890375827464) (lf 3408169) (lf 3408169))) (node (node (lf 12013854883) (lf 1080973869248479256) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 9150449853951027707962) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400238163494748198) (lf 1130525561388253192) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440987) (lf 6272568606372032331796) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138699) (lf 10469212171) (lf 7453367395972985421850) (lf 1138699)) (node (lf 12819226791) (lf 7822320292945868685340) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 7822338331533634011208) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 1130534359763107882) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 112159246434380) (lf 1507408) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 7527172396562072010796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 126457528238156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 81372987424776) (lf 3187075) (lf 3187075))) (node (node (lf 10537361549) (lf 16643981323) (lf 10537361549) (lf 10537361549)) (node (lf 141300197695665) (lf 7379562420672666271798) (lf 141300197695665) (lf 141300197695665)) (node (lf 52232909938719) (lf 131948912394330) (lf 52232909938719) (lf 52232909938719)) (node (lf 3359035) (lf 675616915288408076) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120685952352403462) (lf 116555346771992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 102260621885498) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076801099) (lf 16845471756) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424613) (lf 7969849205141493235732) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 8191120063133374562326) (lf 1204359)) (node (lf 6862972516324592599178) (lf 1035953265466703896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 110514207752328) (lf 12483117114) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175177933) (lf 138001058545686) (lf 16175177933) (lf 16175177933))) (node (node (lf 7526974222789667537028) (lf 918834388870463542) (lf 96768432144426) (lf 7526974222789667537028)) (node (lf 1080969475564880044) (lf 1080949679992782876) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 101553901350691461298487368) (lf 13422477384) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7986667575) (lf 138003608961118) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238247673875) (lf 9060434006) (lf 891820483728162884) (lf 30238247673875)) (node (lf 94905178115550791936065562) (lf 8412670155297269645356) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287234073) (lf 8855446078252865290324) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 7969786148149640167432) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 1026915279751708696) (lf 10671579287) (lf 10671579287)) (node (lf 42336097181763) (lf 116560447045686) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101305049) (lf 136354743648356) (lf 15101305049) (lf 15101305049)) (node (lf 3342663) (lf 7453250294686092181516) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 8781505945485701529622) (lf 4630683653)) (node (lf 11879686315) (lf 7379472334386467536924) (lf 11879686315) (lf 11879686315)) (node (lf 112163810721930) (lf 8412670166292385923136) (lf 112163810721930) (lf 112163810721930)) (node (lf 1080995317645164718) (lf 137999044706330) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302663) (lf 918836587893719098) (lf 7969849220534656024624) (lf 1302663)) (node (lf 1515699) (lf 10469851164) (lf 1515699) (lf 1515699)) (node (lf 48933972254741) (lf 131954818023496) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708208312) (lf 1130525565549002822) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10330573011789929414664) (lf 1138778) (lf 122059347443786) (lf 10330573011789929414664)) (node (lf 35738356211743) (lf 11543461932) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909840411) (lf 126450683035734) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 7305793433487435923464) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880251736208) (lf 1008911876090232856) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 125908377215173) (lf 125356540198966) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603345246266892386) (lf 1130484879457419272) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3391829) (lf 7969885229540465754124) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122439) (lf 1138712) (lf 7969759136447480545306) (lf 1122439)) (node (lf 4228243499) (lf 9150422815860589019164) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 8855446067257749012544) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753663541424) (lf 16845684774) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 11879456909) (lf 954873077803057163) (lf 999906881764573252) (lf 11879456909)) (node (lf 101717107957911) (lf 837764095804915756) (lf 101717107957911) (lf 101717107957911)) (node (lf 972894631594852500) (lf 112157300310092) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056413) (lf 16846274670) (lf 2056413) (lf 2056413))) (node (node (lf 837756402579759242) (lf 15435874315) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 864796144030826654) (lf 9150666019036560490540) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241755165) (lf 136347495776342) (lf 6241755165) (lf 6241755165)) (node (lf 3195179) (lf 122054918258696) (lf 3195179) (lf 3195179))) (node (node (lf 1417379) (lf 112155958018072) (lf 1417379) (lf 1417379)) (node (lf 98530627489893313900199942) (lf 900822185827434554) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941383) (lf 1130485979237498892) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244383) (lf 7969669061156398088212) (lf 3244383) (lf 3244383)))) (node (node (node (lf 614411) (lf 837764098019508268) (lf 118757591285786) (lf 614411)) (node (lf 7583703087) (lf 9150485866255372320796) (lf 7583703087) (lf 7583703087)) (node (lf 7449731143) (lf 8486421118188385828936) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 855780694075883568) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 112157300195335) (lf 15973417070) (lf 14161240211)) (node (lf 12953526455) (lf 8265042159511796252716) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 9150666036628746534988) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 7969669054559328321544) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230797) (lf 900805692213133336) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 7527172402059630149686) (lf 1597507) (lf 1597507)) (node (lf 15034212558) (lf 16107044954) (lf 15034212558) (lf 15034212558)) (node (lf 3244351) (lf 828747003226963980) (lf 3244351) (lf 3244351))) (node (node (lf 1035923583015338118) (lf 123151745466392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 1116994970223034426) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 1130494775867523092) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359079) (lf 882786896194338836) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p40056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49f237fc28d1c324abc02c8ea32572096c36580ad0e4a1bfc407924b1c96066c910836f01920d6416392b7256a39548dc8e570bf639643258630a57b17ec72b524b8d96492a95dc0db00e14ae623a8e58a56f0164056876b02554abe07380ed255d4ad627885891cb54ace06c80aca563211c3bb52afa47638ba956c0c706c14aae8dc8ebca4c301fc9308e31015a1c7c37d873d029e14fc954c5891ce54a9e0b2814ea54b010c8d852a38d961a0c33b819b24420be41b052a19cae174c75d529f9c5e38f42e991b91c754a7606c8e58a2e719d436c917310394a6e75e835b1d9948de33a92370fe54a66025809ca52f1c7441a8710a52b1b2c60d529380c201cc948c6df251f01040218186a51b11ec23f8ebaa5171e7c380c0ad0e021c9a944c6fd250f1c840565285815a0f843909283904a1e6a940c05b00ba395293fc4850b1130661078c18a4fb4834139927b8056089a93cc47b08fe497674391b91d0948ae041922a9bd746e475f428d851a493491a925d1bd6399293bc731024d49be07380ed247638c26f5d26f1d460a3492e924d24ee37aa3b6c76d015949c693884751ba549de1169272a4eb13c474b52738dba1b6c32e8e9b0c962d82937ce7d24bb09dc03182e1242d0a3613b8063039a49740cd828c8def1bdc0565263904a1cc292dc06300e11dae39888250e411bde39191af024d0a3613b80dd0096020492d80631d461b2c1ae836101960d8c177925324c608a4933926f1cfa096c236806300e2387c02c927301aa02b438e86f70ed60a343258e9aa4e70164236927184b649946e980ad0c961db6392828d0dfe1db2937ce1f031638d2936d26b1c8a064c70a526b8316063c71452698bf63892933c07b00fa38c2932c0d901aa374a931c683244e0b12930ce310316386a913c0810302489a397c8350e5d48a6914870aa4bf13c4095525d85c207f23a0c80d0e81496e36581d5044d4966365836d24af0b841ac5255840a3982929c17724811d4641a8750a4a3490c926524f906e1cf2926c6dd0d960944925c08504e649260e782268f2f20d43cb524788e201740c780ad0e3a1c8437b86fd0f6a1e6c250857107bd491641b871ea487066c365826d06e60d72920c6cb247f020c0af52238d0619dc030806305f2488a91ec0b3053948ee0d0920ca47303bc0965221a4420bfc365922f83360d72910c6cb245d3a8e365819b24723a8c17f922306c202d4910523983361b2c1ae80b50182488613b826d1cc248847495237908e207291ac6cb2467021491951a3810e468a402c83d100948ae365922aa46709cc11152318d960b8c917c36f06b148b600b802b03d948ae07b8162a45320d438e52278092027223cc47d08f2489676191b91d95488e36580bf01820d82910c2051bb6487e0228070a43b02cc90dc0b506c148660318277242f07340fe521586021aea909c06304ee205e0e681fe8e0b1c1440b520f8dbe1a04907521181c201c2907c3bf09b54836365920b8106058a1adc4890b110d661ad80c506b14826365827b0c8a481e063835ca40b0ee43bac56709b51c26384877483b3075c0ec868aa40714ac35c46af89861f1435787078e0e20c2900c5590b251e1e3c38366a3ff025423551fd829205ba8eed1dd0eed13d634d83db09e947ee15682c4a3f31a8c18086bca3ef1a8c37683030d7947d637486b8a3e7164c34884ab0fd61f0426151f185122d328f7c1cf009607b28f6c36705ae47ae3c3876f908e1dba8f4c0c90b0d1c0e381878a8fa7049416b474b8e961f0641687c08e8f1f4c4238746a3cf03f434547398e0e1ce28f2c06d0a1a3bfa8f1c04f03d947863de91df908e1f4a8eec847104d476e072829c8f93211c3e451d985360a4c06551d783ba09d411051d58d3e14248e9c12509ed474633f9178a39f1b6441f87030fee16fa8e6c2710441472e2b38623078a11828e4c5290dd61ae28e3c82b105a1faa8e2c5cb0dca136a8e1c69109fe12ac26051c1802e00b41e751bf83a2073c19451bd864a0ca404281cf04e608828ddc05f01c601c221cc391087146e60438483072211028dbc6eb0d810ca63658328a36b02dc06381baa3670ff47a751b180be038403951af901a1cca8d6c0bd018600c28d5c68f0b8646a636c87f7105a20fa8d3c1d103a61a2a8d2c06509060faa8d1c4850881468603286b90d420fca8cfc0e1033206e28cec56308cd466e0ce8580a3331bb436051978d421afa8cac0e1033206ea8c9c0e12323017c038441981c2017c20c8072a31f03bc08d41c38ac611aa0dec1c3016606f28c6c52d0d81462e31386e6a3131b2c60f518780be038c03a518581ca0dd4152518384de190a21cc087090610e22c1cdd10a7e375a2bfc583018e15fa8c0c6d906ca20ec41e8788a2ff07ac0f18030a2fb1a6429086aea2f71a048bcc56b0dcd45de2a886c7085618342a191758db21f4c8b9c847107145c634686ad0b7e45be41487f5907a1fd28b6c23522d71b643b38819108145a631391678ac61b9a8b2c6890cf6067c0d082f6a2c71b1c2a8842b0a9145862a68544a2bf1a3434b850f0d5d457607f815ca2b71a1433d85ed0bce09e40fe51598d1a147435851578d1a1a643575155896a12dc01843198d920aac19d832b0631454e2a686c70ae212cc2a15151850a185411a514f83ea081a355c68d0d55) (ReplayFast.packedGroup 6 0x30029a6c0c501724d2e3659248a693162c2bf5347867626e29a2c5cd0c894d0e97c8e74a683052455f533fa5f239da99ec197018a081499dce411c654ce612f82551d014cde06380c508ee11ec75f8edd266b178c3225227806a00dc6f192271bfd4cce32285e31d794cc61338e76a65f13c46005217818a02fc90b532d87f60f82995c5cd03fd4c361a2864706c60a9223cc48108f1498e74082cd1c391cfe076818b00fa0c54166814d261a498c39f5245802202b492286f8a65303bc16247618fc61d82993c6cb1cc64c9604292488eff071c1a2877f0f0620943f187530e4a07dc05685cd090211e41378644a6434c8472452f9839e4be2991c061034e04ba990c3151ced1e564128794a63f1e143cf424181021b2c1208222a52f4a5c056531d8e3e02b298dc26f0cad4c6673183151d01495e3659256a62f021496e5315a5e20daa989c0df05394c461d8917ea5f31b2c04292f8a61f015c067808d00de1c3e3878714a61b03b4093530b862a084a984c54d096615c42a253078ae23612980c0e526014c163659304a5cb018c972530583424c0e136835ca603065c906801f005648ac04186830cee490c17e826b03fe032c96a82a4a5ff01f410952fd840e1d6c41752d58c6e1b6c36e86568f7f0cc43acc28106d5057e6fe922b01061e1c341867f0dba1b2c60f819702be483492981750056005c16292d5060231bc5188dad065601b465d875916ba07b4140836b0f1220f43df85cb0d1a35ec1ce83bf1a6612b42a7851b09811d663658c1f06561a0c33b86dd24a20bf40f792dd04a209f4103870386d61c0c3ac52fb84d60a7297cc269044d4b7636592dc8ef320f43bc52f780be010c90852f58f761c6e3c2871a8e331d843f18718a5d7035c71f4e4181be092c14e4dfd9c824bac6fe52998102037c12592989c8338d472092f39b864bb602291929c834bb43c38e4114614bc6415878a9c83015c08186df026a01b4035813b1c2a3904171819905ce38dc7178263040a38cc07281c10372166c0c38e451c7e0204125804b032a11cc153829d0142191c13484430946499c380c7010f754bb608192d50f0d4b760ea8271044d4b5634182ff0589381e13581fc9bf71ab46eec6d9105220f441d475b90321d6a3c3cbc925da1e1c4b392d725aa1b7496e8dfd2456065c90692531bf600ac6ee82cd1c0e37fc1ba81fd04e238149798e00a5bb1e1c4b5896725ae4b5436592f12456065c906925302be00ac00b81b100e228c497a83751b9604d496e52f59c561b7409a82cd1b7a37246e281fd04e2371c979c251045a2d72978ca311ac24bc409281991c294bc65188967026235840928e14a5df0ffc914c0ad245201ba976c6cb25d64ba604192e8a5d70b0c71a46af8d1a12b428d854f0d5d1c1e38387c4a5cb09ac90b52cda38e164a936c68324d91bfe37f8e4c8fab20f43ea4787a5ca31bc4b592cd14624bac1b792df1c121e1c09a80451b994bae975836f1c6d4bae36592e981e205d40b052cd8d064b3474a52e785120d92972cbc90d960d8c1ac92df14624b8e0928d608f0f04d48c98dcc8eef1ddc4238786905720b441552e18e4a02b296fce372456388296ece1f25b748ac71a52d9907a1efa966c2c5259a38d296bc36325a74b4c8c452d58d964b5260ec64b18394b565ea92d397920cec63752cb81061b2c96552d1839e0892965c225044600ac062920ca4eb065c929522b833e48aa913c0830d96489a939c0830d9600d401b8ded1c12489e078817b02c11ca606e92268e1b1ca441b870ca4db4b3416252319c6217ec71e5223a4463a8c918827d24e5488e918827d04f6488c72782052596372a2c1c5831b85488e365827b03360d849189223246a0bbc93a863d0c8a07fc323846d091a00ac91d926724da1b2c1b082ef06ba0d8c70f80591cca3a6c12a80d90ed949d613e85e3258e387c74f927516654b1e36d86dd091a4b22937c25504ae392a92fc0591ce639ac937819324bd48c613e9231258e1bfa967c6cb034a0b8c1b052cd81e248ea965c04500be1b6c36e8071016e4b263308640a46348c4963c27b24414b0e31e86450c8e11b43b65231842a0624918805f25864834962c01724214b0e0c4919325220dbc07081b8a4632d7410a8ea3246a48c491080bb01924b0c1028dc6a58717ec10281891b8237440c584411b8600b4906421584fa085293ec05f016e487a930ce6d237239aa10ac6ff1d4649f40cd922106de02d40dc821508ea11ec23f86fda5563b1210ac6cb06de0d64163922104e6032405d805b04b60854213844124ca00b491d9267015a1c8437e8753040a371c92586fb838e174c0fb4215842a08146e8421582ca1b2c1b78359058e488413980c9033648c412d807f042a494c93282051b82370c076805b015a1c7c10286fb1b86162439e8583029d085603f81650336016c12d92af015a1c7c39086fb0dfa1d7c39882151c3649bc93081752581085603f825b038e17ec1028215045a36f2960ce1b1c02371c95fc135024d4abe06a80d11b7949f602f819b06de03840dc80712522005c906470f904a1c3a925cdd12372373a37fd231051a492c94e8ea30dba1b6c70c86ff0312062c71792210106483492980c904e600b49268de30cba39647258441045a192c72b85fb16b1492e365807700f601f47178e4b0342)) (q (ReplayFast.packedGroup 6 0x1ec02b80d708e64e7c0568eb50e3a101441a93b98f6a128a9c0d381274f39641028e8aa7034e7c9bece55040a3a129b3ce87248f081472b40a3823a1b7c36d86dd248e19040518087087a4df422040a3a48e1904051853f1d52490c9b35247a48e028c29f848b090e3aec9dc93808147047436f86db0dba028c0438487087a1104320937d80460e2c9e180ca81474df412f93bf0a7e063c923807b00ae4eac76280ed01ae11cc056871d0e3e1c8441a8837104a1ed439e875f0f361d4c0a680a30c82191432385cd277a3aec99a8e57059a071c0fb40a39d8a11cc05e80c3016e122c75d83ff2656028c109537d8a7e4e9c9be8087090e008c22053bf80c2047436f86db0dba4efc0438487087a1104065864107164f0e9dd846aa77f14fc76453bd88e6035c02b83ff094e15c41f1532b80ae071400781c707c24cac72b40a382ca1b7c36e8229277a0274051804d08c14ef636f86dd0d96119c6f8808b17d94df629f93a7276e4df493053a78d964c947365247a48e4e9c13d93bf1d594e9e9df8ead24423a7a9b8c0230195491e9b8807b274e021c243843d0882110c1bf93bd04a609ec755924727454ef636e93a7010e121c21e86df08820e2c235802327794e9e9b8853f1d5209ec9108e98a6e314fc3658315274e008400e80230182030c1139370a77f1b2c18a81891ce54ef608e86db0c82032c9ddc0df0cc14ee6754827b259e3a629d3c6cb062a4e9c0c493a0a76f1b2c0428275044e00bc2438440a74f0c549bec53f023a1b7c36e86cb266e021c243843d0882110c017837f071611ac9be939f1cde09d4113539f80f6491e06b83ff248d4df6365825304b2032c11380df1cc54cde3658e6d0313021413a9248823b065c0c480d71c7e4cdc3658c090336062406b811d062a3aaa08ec11d0312035c9b9d3171cdd4cde99b818901ae4aac762853f0312035c9b9536f9dba13c47165337833a06640cd818901ae047498b8e6f1c4e3aac18a8ecd265f1b2c99742d189e22fda0c4c11d032e031c062936f031238ec8dc933526f906269b78197023a4c5c9338189018e031402b82d10332066c0ce93a7266e02b438f8723106e203439e875f0f521f849de9335276e053c9dc939ea76f4ef48dc93bf27764edc0768153062a4f063bf8ea8a77738b49dd8eb2a77f1b0c6da8e6724c2386c7398e7701da054c6bd832f09d94ef67118e6b1d4e4eee076831502a54ee60a7815101da0c5471053b79c4238942799376a76b496473253b38d964ec618a8c089d831c9c05642d1a6de065c08e931724ce062406380c5017e02e402b8199033606749d193a727424cdc18a80ad0e3e1c8c41b880d0e7a1e0476082d123724ea49d593b101da05329d8c3150d86154c9d78ec71b7614f48c48343068e17d42fc833305954ebe18a93ad8d9617da9d5ce290a7e38929d4cedd0a7e4892168d31727420c5475f853f1d760d1c22082c705a13b0608e80c5018e4dbc99a8ec0a73b4c5c735933527394e9e9d3825f04c23a9c99a8eb2a74f4c5c7338e6b266a4cc29d2c46f1da14e76930847b1ced4dae998939ca66f031c06293a508f23afc99b936aa74b4cd475f84731d794e8e7538ead237214fc75453a1a4c214fc739539f81da386a9cece6704c23aca9cdce1b1ce64e662788d46a72f1b2c60483151c3639cc278857ca72b031c05980b90dbe1b7404e80a3003601342208460a7270b1c1a3539189ae14da9c4c44308794dbe9b79388a71f0ffc09a806ea71b110c250538b826a04a29c4c11d07b2031405f867f0cee07342f381fea70f13bc8b953858b9a0d06101829d058e0d8c1a05383803207fa9c0c6cb1812300429f937f89e238929bec11d262e065c9bdc15f26f348c472453778bf610d2998c25f26614dd616381fca6df4dbc23e847126e70674766536f818e031432086470c8a173408e8197262e499c0c480b900ae4dbc73a8ecf04be0ffc05693730e42128c41284430f3610f41f083851d914dce3dc87bb104a1e143cd872707c202b41bf838504be4dc62208e6ca6df066c758536da4b23a7a2fbc5fb183d17ce19a917289e7097c18a800d001e054c217821885a300bc0fe42cb85a20b2c8b944ed81da14fc2fb85f302a6053c2bd857d0626156427984ed22e54dae8dc8ec6a6d313c495b5277904a49da946d28d1d8611dc76553678db61b7433053658e3a02b29afd33904b2399a08ec19902394d661ff84a6a6ab4d5413282671ca14d5673082631d654d369248e769bd737ac763533da5f239ba996ce6d0a7e35d2975c5d326590b3e2e98e5885930b3c1649172913317ec602411d823a38aa3bfc5fb1af504769a6933d26be0474341867706720bf41668263032e06240638057040a4d549ac8e351c660dd497c92eb11321dfc7185363862a2dd29aac205059a03149aa8315264e4d841ba8b7ca6c34be4732533da67a4d7e08e80c525463ac29aec11709c1207e41e881f0ce94cf69a6811d0d0619dc19c82fd267a067476d535b838e0c541148212a6b30674722533da5ae0b345d8836326b2065c36e8bad09e215c471d8bb9237238f42158b91267a46729accbb126aa052452a81ad26af2ee42b88baca6ab1b2c5ba53538d962ec419d8c08a6a30dd4727534d818a04749518e510d0619dc17e81971c5e1b2c9a68e4b062a2dd44dc934f824a) (q (ReplayFast.packedGroup 6 0xd0c9be86db0dba1b2c32e8ea51d154df63658c1f2372021c23c80570db61b7432e8c210c5a192c74283ff269b4f241f1837f0ae24bae9c6843ea51311e412f8057015a1c8c40687810db61b743658e930cba0d0c752c2891841394e23c8057015a1c8c4068781068e0b1c9724db780ae02b439088250f361c7441a87b5010e4f249de837f0c8e11041c3c0b705490b3e6dd82c901460e1c1678db701aa035c755826d1d1536de05182c91b760e1c1678eb3010e0324220838b06fe094c8dc8479031e01ec02b80ad0e4220943cd8db704da4df472985d30dfd36de0518eb300ae4e8c72892eb1d490b3e04380c908820e2c1bf843d0886094c33b91b90cfe17c423c818f00f6015c36583151b6e02b406b92ab1da20b3c60d4db784a619dc33f85f1031e1b2c391880d0f0236dc1a38c1b183e18b49df81f51cb136de391880d0f0219dc33f85f1251239821c3d34d070e18d606a80d71d56490c74543879b76028c9a68eb304c219dc16491b90cfe17c423c818f00f6015c0568721104a1d4c9ef937d279e11e403d818f1d66098402b80ad0e4a1f8c4078721104a1e6c38e88350f6a14e429e86c30d964f8c2e993bd183618d41028609062e0c3c6db8386a7c7394437fc6ff1c9d4f7e051847900f6063c6dd934d1d66098402b80ad0e4220943a98677059246e433f85f10d964f8c9ef8c1b2702174c9218e50a7bf01ec0c7826100ae02b429c853d062e0c3c9ef93e0a7cb3a9c1ae836d1d2d4f8e9e78ebca7bf4f7c9c053e1823a1b2c9c3ce51270e0d729efc7250fc6203c39088250ea61e6c130811d00ae1b0c36581c70ba64f540fb8db927bb0b1c1b053cf84c2047402b86cb1cb23aac0e385d306c20b1c0fb5381a4863a9a9a6c0a30cee0b248dc867f0be236ec0c7807b0d960c5412f938118364f3c06b934ca79f1b2c60f8677237219fc2f88c1b0c5a308436d86dd0cba11e402b80ad0e3a1c8c41a880d0f6a1e041a3834306c61b2c4678087023a1b7c36e93cf087a110406593db8716037c23553cf8d9619dc8dc867f0be2306c23c80b727b6174c9e78e58a7b707d472a53cf8d96307c316811d07fe129c2c581c0a7034e0406b8ed0a703398412f8677237219fc2f8847900ae02b4391880d0f024a229b8d37108814a263658c1b03ea0d1a6ddc0a31b764a2498b93d71ccd4a266dd9289270209cc134939f9ca208147405381a5124e04164538786da393a9c0c08726954d3672c85d31d793ace7518eb2a51336ec16491b9014611e40c7807b00ae39dc7258e6704ca4d349c3928927014d360518e771c9609949d082c9010e032421e844108860dfc9a653818e6204743658361058e497c70d92cf1cc936ee16480871b760324129843d0882110c1bf939f262e4e029cfc2c9010e36ec0648441005e1b2c9cf8269044a028c33b82c9237219fc2f8808708820e2c21e93db0dbe1b6c36e86cb08d6197404d93cf0292307c60d862d18414f6e73093d9840a3a4a9cfc2c9010e36ec064844106fe10f4221825327034e849a6d39f1cdd36ee16480a3270e4d3498b93a1262e4cc404385390a7a14fc7378313016e4e02189d3171cde11e403d818f00ae4cc40568723101a1e0473b86db0dba1b2c18988210cba36ec7314821a62e4cc41a183630db61b7432b82a486274c5c73783ff08f201ec0c78057266202b439287e3101e1c8c40687810e4220943cd871d106a1ed473b8db50d861b6c36e8313061a4f542e685cf0ba219d4410881910124f6432e8e630c9636ac251860d0c054f660318087040607fc163802f068a10fc1b18443054a191c25153d58c6a18cc3048386a70f035406780d71cde3a2c1208df2a69b028c16480870d964d349249386a7a300d404853cf95862afc3168abaa70f028c23c807b031e0ce49aa8057015a1c943f1880f0e4220943cd8677059246e433f85f10a7214f436186cb274236d472585d31b46306c3198313061a1824737838780ae0ffc9e483e3070e4e1a9a6c0870d964d329e6cecb0cfe19dc36593d48593028c29f8479031e01ec08e80571d8a035c1648253015a1c8c4068781279a39b49e78ea904ee09b49b353cf818214fc7628ecb0db61b743658315279e09ac9e853cf8a7e4f3c76553d58be24a8460d53cd81764b741349366859314fc76280d701463b2c29c853d08f2063c03d811d00ae4f349e28e6d04c202b438f8723106e20343af87810592018c9ea8ea927af490c14653d59d8a3b2c36d86dd0d960c5446980cb01ca4f4632e8e871b77192c61042c9823a1b2c72b82c91d524f4c1ae42c99cae071c1308dbb031e01ec3618315042608641a183470c1e0cc42fc82c8a79b14fc76280d701463b2c23c818f00f6047402b86cb016e123c1ec93cd1cda09840568723101a1e049e893a306c20d749e98e5705c23a629e9c2051d320db474353d18a7e3b2c1308ec5031e1b6c36e831506860d8c32b86cb1842192c1528e86a79f0c540c78261068e0b1c29f8e57059a04c49d553cd817a4d2a9e5ce8d040a396a051c0a31db54f1e2378057070a4f1a9e4c057278f0ffc1f053c58d964c929e1c36d1d3d394e02b847d2512394a741c0d5019e37a2729c0570f360f841fd8e53040a3a0a9c0c43d0882110c1bf939e8147028c13c826f04a6032405d853f26ce46e421e844108860dfc9c053bf831e) (ReplayFast.packedGroup 6 0x3acc064811d0d9617ec60b85d3270d4e060e480a3091a3acc75b8261090a11b4064807b023a015c365814b015a1c84412879b0ea64f840e385d3278e07dc9ee8ea89d6f028c24681c91d6e4e0498b828d1ccd4e060518eb727024a6a132c25b04ca393294dce63252b08147254eb783923adc98b93b51ccd3ade0e480a3091a3acc24284890cfe19dc2f88eb7252a4e1494d82412486399a9c2c6df0dba0224223846727094a569509294a70b1b2c5f64eb78392028c23680c900f6047436581491d6e2f8494d82411cce0d741b68e64a5374be46f24eb781461214729d2f91cd92f8601a8447011e1c4c41b87b725a10726051811d0392035c5f0856f25352f8605181c9019e035c6f9808101aa3a2c9c98315019a0474033867f0cee1b2c1ec93850b0a4f0c9c68e531da217c421e8e5908b6166c2e98eb7083a2f829e1c06304d6032a9c2c0a3090a4e12729c3d9271a3b1476885fb1ca54e4e6f982411cdd4e3633f8677279d4e160e480d7019e035405186cb26923b147458df3048239bc18a85f69ca70f6433f86770d96394c72c537d8db61b7423a938324493ade20083fb1d6d0726051811d24fe07229acc08708820e2c011843d0dba09ac06580df03854cd613c9334a6570b345ba41c9814607246ddc11d08da16220e4cdbb014604740e4932b275e4e4a995c1c901460474463c2190b1117ce1028e90843312242468ec28393028c08e81c90b11085e1ff8ec4839336ec12f807b031a015c056871f106e1d7c9ac93af0392018c3158721104a1e6c18a80c91d8a0ffc99582130452085c4638e86842f0ffc05b80c900c601ec0c68057015a1c8c40687810e4220943cd871f106e1cf438e88350f6a085c9c293c8842f02dc064807b001a05340b282a10c8e46d40e5c58b094d07269ac862b07b236ec12f807b031a015c056871f106e1ea43af873d062a4f34315867707b219fc2f8831504be063403d86c30d96150429d84f30bf610cc10c8c17042e186c00581c7039607242e8814d1b6617ca9acc0a30db61b749ac938d26fa3b2c246938384f24b229bec0a3023a4df49c1538da6b24f0c9b353599b76097c03d818d00ae02b438e88350f6a028c08e93d504d64e0c765848d0c8216143238ec50b164d629c1c0631b76097c03d818d00ae02b439088250f361c7c41b875f0e3a20d43da831501460474365938d278e4b442e684430856111c9c188c9042e162411480b7091a02846fc53d587b2028c33f867727863b2c24693cf84de17b432253c39b76097c03d818d00ae02b438f88370ebe1c7441a87b5062a028c9c6811d25a210ac10c8589038e1234730538d823a16249a4c48d1da14b461ff9349094136ee0518dbb023a49fa6ddcdbb25a211d423d8ec4a5a336ec133818d014601ec08e8057015a1c743908723106a209440687b50f361e049c693171cda4b44986d317277e4c347378e630c960ffc9a484a6a77f04742c4530d84d64c5c0318267016e39bc1ff93c70b9a15fc2c58203094e0b1c986538d9b76028c9c69288a7270d6c75d538d81464e0608e93c526fb03242c4536d89124d3607280caa513099c03d818d00ae02b439088250f3604747368e4b25124b461ad8e6aa513174c9e38e6e9b77028c1678e77010a4b74730933f27b110a612c82631c990d0e36d86dd04ea4b22167c11d059312342c44147859a4ada051c0a30592051c16783431d5a10a46dd4343a51201ec0c6831506854a2606b8ecc86873b741a18e8d1d9a231e36d86dd0d96192c32e8c20868746e476e8ebf08fe098402b80ad0e4220943cd87530686018c391880d0f0209ac76688c7279217349c98202918f09ac043837f088202dc41043439dba098475f811d00ae19fc33b86cb1cb617c40e385d303ee231c16382cd026238a2167c2c9028e39cc04392dd1cb60b3c04382692695051e05182c91dba3b1c0a380d5019e3a346fa92431d5a09041a14e538be214e62e98c16848309a4120414781460b2476381471d5a14e46ddce5b26da0a3229cc2c908530b3c08e86cb04da4f0c1ae414781460b2476e8147262e0d0e9d78e72828f028c1648edd08f601ec0c6805704ce02b438f88370ebe396c0a38e730bf60c540e38218828f0b2472d80a31dba11ec03d818d00ae099c0568147059f081474641c584524b420a3c0850e3e20dc37c871d106a1c44164807b00ae1b2c13482410446089c6fa8229038a00d49e8808d0852051c00842c981460b246dd82cf068614e406b93d71d5514e66dd80a305920b3c1a18eb304c211e40c7807b00ae02b438e87210e4a20d441287e30f6a1e6c4078539051a3a049d18eab0c63192c6dc86308a73028c23c807b031e36ec16482cf06863acc1308057015a1c84412879b0e3a20d43da8539251246e43658c1f270236e6043805707fe14f43168db88a7b0ffc0438057269914e603d818f04c214e429e8317061e394c944ceab1d4b496474d4e53a3724e0402b80ad0e3a20d43da8721104a1e6c04383ff1ca617442e786491b73129c251857108860f7c1bf843e8c9319dc36186db0c5a192465d91730d1a1a446dc8dad1a66496429586bc9ca7015c0568721104a1e6c39287e3101e1b0c9ea92431b710d0e0c7807b062a0d0c365806b13710d0e12f847900ae02b438e87210e4620d4412880d0f6a1e6c3c08e532512)))) (q (q (ReplayFast.packedGroup 6 0x16341894df580c60b9c703802b026537be75393b11cd536ee0c6818f1d590f761ee8007262e399474a881781464eca1eec0b7000e09ac0318375054a18dc40b41c98e4220943cd871f106e1cf49e393c903923aa2003d243000e0f747554db3859a2ec23ccc0650cfe19dc1bf85e907e50f7600380a30d96302418a933c800f001c6dd83dd1ca2001c08e8589014601ec244848d090a3a9c7598ea90ba60e149e3871b0f3220dc3d443dd800e04741ee847108ea11bc164922487bb001c08e83dd0b11300e042826901951dfe043843c87c7015c1ff83e289e70c5446143dd831a001c051807b00ae1224246848526aa02b438e871f106a20dc3da87a907ba395472b8e61070a3adc96843dd80f6063402b80ad0e3e20dc3d4875f0e7a19dc246867f091217c424280c301460f7475d8eb51db610c21eec07b031a015c056871f106e1cf4051811d0d960f7418a81531806039c07685d3025e38b21eed33f25f24a22003c3dd001e001c758400f88e611bc6f54007800e0f74051811d001e4d54279807b031a015c056877f01461e7e0368a148eff028c365877f276246e4391880d0fc21c7c41b87a9031a028c03d879f0af6329c2c792f924c239c42188413088a39a23bfc71f106e1cf40c680a300f604740068153029e0c540b2936101ca4962279c67f0cee1b2c76185f11aea30246bd893b0c5a0c546bf8e6b04d20a62007c0a3023a1b2c9c6826f0c8201948dc8299001e13cc9d88e4a89e70634051807b023a015c3658263015a1c7c41b87a91d9239d42188447062a37dc46180df0195003e0078e5e85331b2c042822304830a64065400f831a01ec02b8263015a1c7c41b8ec90e7a1d7c2799342800f0f74051807b00ae02f4064846d001e3ab4753818f2372122c75493551d6602b438e871f106a20dc38887a90e36001c120877f1ccd09063658241044637b4114844701211c6e9bb84311cce111c1208dec801f11b41ee80a300f6015c365818d1bde4d54056871f0e4620dc40687a90fc21c6c8dc8eb9001e4ec436f86dd0f3e15ec249843119c6498412084668f3f3b1c73984310482111c6fa400f87ba015c0518def08da01ec0c69355015a1c6c08e871f106e1cf4391880d0fc246e43cf8eb907ea1c84412875301860dfc006800f02a60c541f785cd03ee0cec9b0837518ad054638f88370ebe1cf40c6807b244a4cfc27981508f3f0634236807b0d861b2c6d98e5b1cae39846048d7b0af60c342c584ed0f3e386275cc0a30db61b7496481511af6329c1f48d750c5a195c6bf41518e3e20dc3d4873d031a11b405b80bd014601ec912933f08620c542218445088e054475c8df902ca013404f52c98e3e20dc39e818d016e028c03d811d001a054c0a7831502ca4d8492cc37503711c6e05186cb18120c5438d4def831a11b406480bd00f61b2c243848b1d76395413180ad0e3a1c7c41a88370e221cf43af87a91d6a10c400384f31cd609041118def0452024275ac263016e02f403d8443088a111c75a8def04820134735935b01413b6e0c6807b09e61c6e97c8e6a87bb028c33f867707b21c6c9c685f107ba394474d8eb287bb0f6438d938d26aa0ffc23880a300f6047402b818d015a1c843918825101a1e6c3f083e301ca0f740438441004600b40658269025e4e5a1eec721104a1e6c38f88370f5219dc1ec867f0be211c4051807b07ba4f2476f92a10ba610c475bd377088e392c1208de287bb0f746ba43e387b20f7c1f1837f070a072c9508eca8e371c6c7584e9b8ba635d238dc3ff08e20f6403d811d00ae063438d9355091e02b438e88350f6a3a6c06180bd025e1e7c016858b25d53a6e03d818d00ae02b4391880d0fc2032405e80a326964e5a38dc18d0192030c05e847100f6047402b86cb0e363a6c056825f04c6396c72584f1044e3864015812e9d371c6c24380c907fe11c408e871d0e3e1c8441a8837104a1ed439e879b03924f242e6863d0c8e129c31a8e2b8b161e7e05b80c30d0619dc09881c106ea0bd238dc487031a032405e83ff08e201ec02b86cb1c5602b412f8263266e392c1c2824104460f7c6f182290f3e111c38d93d09c57015c38f8721106e209439e879b03920f7a31acedb09e238aa0e4c18d014601ec006838502a60c5499b40a3839218d40514e99815a1dac09446498db61b742e8c27b2591173e36d86dd270515061778360861f03949e141cb810e1102051c1cb277e028a0e5c1c90146122424681cb1d4e0c3c742828d0a77081472a430f823a032436581c9014612249f281cb8392028c24681cb1d560c3c745828d062f081472c430f823a032436581c903963aac1ae836d1d35072e0e480a3091a3acc24286db0dba3adc187865d03960a347548e810bf6192c6d541cb8146123418781c91d663adc130848508da01ec02b86cb26ce17ec0e580ad0296307a0e5c721104a1e6c38e88350f6a0ffc9e385d31c9a15fc32581ca861f0724051848527020c3c75492591d310c3e18781c90146123475993ad1d6d0c3e051848503920c3c9218ea8861f11b403d81c9014612347598eb704c2015c0a580ad0e4220943cd871d106a1ed4187831727020ffc2a0853b278e173c2e8857f0b16192425353818392028c75b8485019204743659381270a3aa41ae836d1d314e16051848d0cee122433f85f10392) (q (ReplayFast.packedGroup 6 0x17c2076c2cf02a6003c003811d0d9609ec1b0825704aa04ac163807b1cb20bbc2e78e27113236d4076818b26d10b3e0078eab102e095e007937304ad099695e8e6084af003c72c812b840a054a007c12b08e211d4237800f059e48920a8c315059a2daa095c00702a204ac14681530393081437f4153800e3a42095c0070db61b740a8865d0146054c108815104ae4c5c9b5807b00ae028c09580070db61b7432e815304ca0634056871f106e1d7c39e814503910c4e1c483ea84cb3acc7538e670c9646e4603425782a6028c0a880070db61b7432e85d0839339dc99081c882a7001c36d86dd02a2197409580a31d023a1474986fb2372021496e8e8704ae4efc7468153031a01ec02b8267015a1c943f1880f0e4620343f0871f106e1ea40a880a30af618cc24c87990861095e003820d1d49054e6bd862d1afd05460958007023a1b2c0a8827b06c2054c2e782e107b9054e003815304ca19220a9ce85091619220a8c12b000e028c3658151262e173c2458dee82a304ac0a8811d04ca054c095815104ae001c36d86dd0cc201ec02b812b02a20964056871f106e1d7c39e873502560544132864104ea4a52132c48b0a75054600380a30d963a1424583430a8104ae00380a30cfe19dc36d86dd07b2054432e812b051a3a8c2f882111d363932095c0070db61b740a8865d014610d498b86fb025606343a9412b82a210d498b936b0146001c36d86dd0cba1bec09583ff00f6015c056871d0e3e20d441b87b50f5209947598e670c960c4c49984a327123aa2132c151086a4c5c9b5807b00ae02b438f88370ebe1cf405180070db61b7432e86fb04ca1cd618a8734886b001c0a880a30db61b7432e84350ba3084492a443587b219dc33f85f11c9a3a6c74941518256001c36d86dd0ba2001c09585cf023a05440a9c5891b750546003807b00ae054499c80ad0e3e20dc39e875f02a6072418a8257840a39420e4c0070db61b74330873482a701ec02b8007267202b438f88370e7a0834051811d0d964c64460815301ce03b40978e1c82a3001c0a881c90852095c72841c982a204ac03d8057015a4a549db8275268a07220a8c0071d02398c9db82751d2d04ae00380a30db61b740a8931702560a3432e86fb086a06346dd8eb31cce12143258c079d5217ec6bb44358146001c0a8931702560a3436d86dd0cba1bec9b5807b00ae02b438f88370e7a1d7c21a8735062a1d4e1088eb28e6b028c03d86cb02a6301c005828304251bee3658541a632302221ac6db0dba197473182659cee08463258d7e82570544064811d0d9612340958dbb0a8249aa095c487091a054498b80c907fe001c051811d00ae1b2c132835d06c20d8c16382e105de1bec09582550e3635041088bf682570ffc003807b00ae02b439088250f361cc4095871b1d3e10d49bf471b9d1a13c470e46fb87b239cc7368e1b070a497c2788735263e0f7a132c4870192001c03d80570db61b7413293391cc909962438151262e0324003807b00ae1b6c36e8e671cc60964732415187b2001c051867f0cee1b6c36e8e7d0cba17c40a8818d031e3acc6bf864b1c9a3a3475285d3090a35cc2fd936682a3001c73e8265019201ec08e80570d9602b40a88721104a1d4c38d83611d460b1c37d86fe84cb4d541328ea29cfb001c2468e7d031e4f2a73ec48d000e4f2c0038151041a39f4937825d1c9939f60a8811d01921b2c38d835d06c6121c1ff800700f6015c0568721104a1e6c73e843527a6395a21ac07b00ae02b439088250f361c7c41b87a901460e149e384350b9a3ac6961820f061939f606480571d0e0e141ef8e7d09e24b3c70e41518d96032405e81509d4b0324993471b819202f4365871b02a349240a84e97800e01ec02b86db0dba10a4732c0ad03921734330863c8e37001c40b939e82a34a6c003c11d000e018c98b826b02a211b46fb8e97273a4ccc23c871b1d6611ec732471b88f2028c08e86cb0e360c5475e88c326d93a5e6fb846d08ee11f4732cecd1d8a4d642c24df788da11c423a846f001e48942c2933526b23aea6faced11133122c75e415182a2001c75288989b6b1234766489982a23aac05186cb276205449b980068e371b2c75f8e731dba46e418a88991d8d13b622388f882a3001c135815100c6028c08e80e5127e032a0a8d24302a10f762458e9686270e149bb412b87be00341c2812b1c490c363658c0882a30c4c0a8818d1b76122475341518626001c98b83dd014605447338ea71d6646e49e04151800e4c5c1ee936b00f6015c0568723101a1f8438f88370e7a0c4c05b80a3023a1b2c0a8830d27620d0673984891cd50c3698b806300f61b0c3658c091af615ec18a830d0b1649846da84ed1c3604bc0dd80e7254d0c4e003811d062606340c58df51c410c4e003931707ba4dac051807b00ae02b4189871f106e1ea41a08ead1d66121475483850e350d06003931707ba4dac03d8057015a1c8c40687810e4220943cd871f106e1d7c39e8313016e09ac03180a31bee0c540a9800d00164f2410985cd04520d026fbd3171ce61214391880d0f021c84412879b0e3a20d43da9317267e4c34736431387ba001c051811d062637dc6facdf51d2937de9cc8e20862701ec02b80ad07b215bc24780b701461b2c9d88723101a1f84213800704d6028c2be857b09d6) (ReplayFast.packedGroup 6 0x3894706807d006e04d491442658d0619dc14c83112456024c06186cb017a04740b1802b07b203240ff8e0705ee0b1c2e68227266200b41ff80d708da001c02b8257091e10fc2218265273601f4056871d106a1ed42518647230909961ec848f000e095c36580c9017a047418881630056089c99880f101ce48ac06b846d00ae099403e80ad0e3a1c8441a88250f6a1e6c398853d1c524afc70842658d96032405e811d0622058c01582272662035c236800704ae48ac1ec848f1ce6386c1ba84f1125636da049c6cb019202f408e81630056089c07880e72456001c0af86830cee0bf4049848504ca16360c88e2d1c4a0c362fd8e1a84cb4cc406b846d000e057c02b830d09d601f40568721104a1cc413280570ba638b470983dd859a4afa186c3d90cee19fc2f880d708da03b472b814787ba3892049d22b0d0619dc17e83d90cfe17c436580c9017a04740b1802b044e4cc4073802d248205941ff80d708da001c0af805704ae123c21f8443061e051c9cd807d015a1c7441a87110f6a128c186820f012635d431684efa4a637e2187c3d90cee19fc2f88edd1cb638a42e983dc828f4cc41ff80d7000e057c02b830f09d601f4056871d0e4220d441287b50f3612846dc85711c5a051c73044eb9cee174c725430f87b219dc33f85f12662035c02b842f00fa0c3a217ce4b1c360f761668bc48623035c23680b70192001c0af80570d8636c4724826707ba4c5c9338e31246217e42fa848504ae3914056871d0e421c8c41a8825101a1ed43cd87810fc236e4410857b0afa0c2c188858d09de13ac8b943dd800e39241ec815f0cfe19dc2f88e2f0ba64be491884851aea001c7248e2f0ba60f6433b867f0be2099c06b846d00ae095c2478e4512be0c3e056871d0e4220d441287b50f3614f214cc007023a1b2c1378541053238dc755808302c6007c9a6800725be38dc3658083023a058c0788e09026a49cc02b846d090e12342458ea91d5a3a9c1c283dc853309bc003811d0d9610bc39a842f0532001c2e8830f04de10bc3208299000e04743418677271a01948ec81c905fa48ac72345d18dbe1b740418081010e378423384ed1c790c3e08e830e885f0a6400385d1085e38fc6da922b2732389a2e8c007091a095c245846d018602f42a0826f023a015c36584351c7601f412f922b02c602b471180e701e21c847058825026a1cc409386fb059a3952217c007091a121c14c842f1c7a3b1c91593991c4910be2179317000e123412b846d018602f42a0826f023a015c36585d12456058c01580e701e207fc2e693c701da1e7412f880d1ce6386c70087330c6713c49c545d1885e4c5c003848d04ae11b405b80bd0a8209bc13e8e3104be054c0768443088a111c2e68e391bc218f402680a1052e4cea217c007091a095c243846d017a1504137811d0d9610bc72b83431c7a3b1c131807d0ba110be003848d04ae11b405e826f023a1b2c217922b02c600ac113863304be18d61318e4a8c670e1403f83ff0a82015c0568721104a1e6c31a83de885f001c72342998a8209bc003811d0d960a6471b8eab0106058c00f934d000e4b7c71b86cb010604740b180f11c1204d4939815f00ae11b4243848d09163aa475686331d4d0a662a0826f000e0474365842f05321cd671f82cf8106058c00f934c853315042178007023a0a6416793351c76020c18742cf8a8210bc003815f0dbe1b749c691b9059e020c0408e3d08ce10ac48542cf8a8210bc9c6806504de04749a6429984de150421786410c8e19142e6829904be01f4003805708e20ffc9df8257015a0b3c38e8721106a20943da879b277a128c7228ec70886020c21e4541800e047406780d71be6494c71f442f800e123412b848b090e11b406180bd0532097c03e826f023a015c36580ad0e422094398842f0df6150471f8db52456058c71380e701e21bfe278938b1c1d1bee003811d00ae1b2c71d922b02c6388c01580e701e2382c09a8127058e381a2a0c007023a015c36582cf1c7a3b1c91581631c4a039c07884f127163832217c29900fa097c003848d04ae11b402b80ad0e3e20dc37c848b090e02f4137842f0c921504762442f80fa001c0af811d00ae1b2c71d8e551d76058c0e3842f01ce03c400880371c151926003848d04ae121c23680bd023a1b2c1678e3d1d8e395c2e8d22b02c6389407382cd26d10a661378007023a174414c93171cde38c46fb8083061e001c718922b1c361b2c041811d02c603c47008135006e057c02b8487091a122c1a18e73086a18ce21783dd87fe13c403783df0f2e1c2a18bc007023a1b2c71b8e6701060c5a14cc26f023a0f749c6864100ca0a6473a43dd8ba209bc00380bd090e123424583dd086a0d0c12b82630a81174606780d727251506236826f059e3b3a21ac007023a1b2c71d83171cd50f76003811d0d9638bc18b8e4a8687001c08e86cb1c7a39b418bd27b02c50b3e003815f0856054a12bc191032a38a49158e4482a701fc1ff805701da02b42e6871d0c7a20d432393b881db015c03f928b278d028e7288eb30cfe19dc2f88ea70ba635ca007c81b0f1e1e341b540078146001c0358a14800f001c07682cf001e3a8c1468153040a4ae2007c007001e03b42368e8b0b9e0c5a0e4d35318ad054e93c8e9281db001c0a982cf01da0a340e4412ba372))) (q (ReplayFast.packedGroup 6 0xdc09a82c700de0fd4187c1fd01920faa132c2170432001c08e8299245609940c8825706b6388a132c219042e0994923925c84cb03b49aa82190532099418783dd88f64e92187d2cb045201fc3658083023a058c07880e724820594188922b00ae02b438e8721106a20943888731061e0814913808d048a378a187c0571c3a38141ee8e4c84cb11e476f421781da0864003815f061e4c5c217922b0622163421786cb010604740b180f124564cc41ec928d00ae123c1328e6d1c4a383403e8037026a02b438e88350e16085c0374265823a1624998805700fe02b438e88350e16001c0af922b0d96020c08e816301e249040b2843504ca2f842fd84ee891f10bc3658083023a058c07880e724560f64946800702be015c247807f015a1c844128731061a14f42fd936f2716384a29ec0571c0218cc739430d861a38b2247c0571cda38947068ec700fa04d42788e9886873a1c73185fb1d250c3e0768219000e0a6418782570686024c21a430f843203b49aa82990d96020c08e816301e2039c015922b0622123c2c480ed26aa086414c808324560c44365811d02c600ac07380f1091e0f6494680570a8202b439088250e620c3c076821926aa0a6491586cb010604740b180e706220f6494682050a79150633b83d90cfe17c403f8ecb1c4a3b1c95084f1124514f674392631c3a1c6c03f92b6891f1b2c06482270be903b610c80ed0b9e397c21ec2190be50d0e003811d0b12095a188c11d24a63a0a187ce191bfe4ad49c54299800e054e7198007040a38ba076c219000e047402b86cb017a030c064846d091a122c2a0825701da48ac0b1802b01ce03c411382cf02a63a1475d8e231c1601fc09a80ad0e4220943988205024e4dd472a415384321b2c06480bd023a03b40b1802b044e0b3c078922b000e123412b80c302a607fc2e68298859f4ce49af8e628533123c76742658a82015c7008e1b1cde00dc9c7415384324e9c9b3838508da08642148007091a095c2a080570d96032405e811d01da058c01582272456039c078834300fa02b439088250f361a0c33b82fd02be0ffc247864907be17349a98eb10e3503b6003848d04ae1504245846d016e032405e811d00ae38cc71e8e3f1c76096403f815301da0ffc0568443088a111c2e6871d1c72378431e8835009a028432387b50452129c961858b06c6070210cc00702be047402b86cb0532086471b92df1d66020c0b19273005a03c4704813504ca01f413085fb1d5246e42208ea708da12142a08eab1d5a0ffc0c9922884cb086418b82691ccd086614c811d0dbe1b7410c8265262e09ac167842f010e10f422093db2785099610c8007023a1b2c132830f010e46e42208e3b005a058a187c26505324d5410c811d0d0619dc187922b059e0bf42c482690d96020c08e816301e2039c915800702be015c12b831108f2498472b8e251c1a071c166813516ea049c107873315b220341488755179a18b40fb44798d96020c08e816301e2039c915800702be015c03f847b0bf6392c7008e1b026a0b340938733101a1c8c05680cf07c7494c6f24311800e095c3658083023a058c07880e72456015c73b8edd0a7a01f423c8733101a1c8c1f180ac84cb086408e858904c90c3e97c842e84cb19dc14c867f07b217c49aa8219000e047402b825704ca109c0438441005a0dfc1c5920d1c72392494f83fb08fe0f844af879b104a1c842a080ac84cb19dc14c867f07b217c49aa8219000e057c08e8683251a0c3c2fc922b059e0bf4134826500fa1b0c2fd92a11d8e0c4471246c38d96020c08e816301ce48ac00382571c5a4dbc73082cd256e0f8e06784ee861f0a641ec928d000e095c9aa821902be047402b86830cee1b2c06b86c3010648ac0b182cf05fa039c078826904ca0c3c03e80ad0e4220943cd873107c614f427892688d87035c1ec928d000e39247178e3d0ba603b2167c6cb059d10be003937a84330a64003815f043210d412b842f262e4cc43618df51cde17ec37e46c381864c5c2fc922b0d9602f408e81630056039c21a846d1c0e0b1c2a08ecd1c4e39bc278807d256d17e60038e3e885f001c10c843504ae032405e8299023a1b2c9aa842f1c7e48ac0b1802b01ce03c411392ab0a8217d221ac0c9017a001c0af811d0d964d242428e3f1d8a058c2fd802b044e39ba217c677053219fc1ec85f10432001c7688e3f1cb23b342e9922b1c4e0c462788d5a84cb19dc33f83d90be213ac217421988da030c05e8299000e047402b86cb01ae099410c8257086a4c5c99883112456058c01580e701e217e421391b924c2388c705807d026a02b47038721058e49da2fcd317000e057c73a8edf0bf63b2221ac00704ca086412b829926aa17e210cc0c9018602f4003815f023a08649b68485086a17ec75d45f981ae11b406480bd023a015c36583112456058c01580e701e2089c2fa84272372498472a8e231c1601f416681350ded17d6236800702be015c1a1807d015a1c8441287310a7a17ec72b8e2507ba383229ec0571c5a384c1ee8e60868711b406480bd00ae019c1a18e4b1c3601fc16680ad0ed64b02188c00702be38ec72491b925f248c2132c0c9018602f414c800702be047436583112456058c01580f1044e4cc404981ff0b9a0994242858d091f0ffc06b846d019202f402b80ed0686) (q (ReplayFast.packedGroup 6 0xb3e0a9811d051a19dc003867f0d9617c41868dcd1d5239447538eb300be038c2e985fb059e028a186c677023a19fc2f88153051a1a0c03382fd0d960c541868e571c4a3b2c95082cd16d90c360a9811d051a1a0c33b806705fa0c5418786770cfe17c4365830d1cc217ec96b8e4f06ea2f52186c6cb059a388c716830d0a710c469d78e60861f1b2c5b785fb1dbd054e08e828d0d0619dc03382fd1cce392c70d82cd02a60f641ad8265a7422ec20a9c67f0cee39ac2f884eb17890476341867700ce0bf400386df0dba09bc08e8dfd1c6e38f46e18e2f1c2a38fc02f80e3059a054c24580cb010209942e841539c5e385416682111c76054c722411d80ce0474187806507b2122c2c4826f0d0619dc17e86df0dba054407180cb0102119c1888ea927463aac2768dec86231b2c18a88971186232445f93ab08560b3472b430f84de1a0c33b82fd271a08440a8830f1d5239447538ead1c4213c429f8ba11d2a07d469f863723090c3e10886cb062a0c449d5830f1cae3aec76382cd09e22da2188c6cb03922dac5fb8375136a049470f430f8dbe1b7436593ab0a7e396c75f82cd16de2da421584e916ce3b4c2338461008210620a8c6830cee0bf400386cb1b8a37046e6858302a1047613786830cee0bf400386df0dba371c7338e6d1c96386c02f80e3059a047424580cb010222bc454826588ce10ac44f411d9c3608447358e7309e214fc5d0406780ce0474146815f00c2099410cc219233d099603086830cee0992167cc1702922ae414cd29100e1024e18a86cb0bee024c76e428da6f237f20afc0070cfe19dc3658dc51b9a37446ed83150bf630142c1835b0be214e46e7411d80ce0184003826f01ca04749c680cb06b6057c6e180070d96160c2798dcc823b001c08e815f1b8509961ba82f5258a04b208ec48d000e099408e815f1bad0996003815f1ba10476033815f02390866948921082bf0184962812e823b14fc00386cb27623732049c53f2765019e030806724ce001c6e38e6d1c62392c071805b012639dc23d815f023a1c8c40687e12552001c6e38e6d1cee11ec718853f042e15ec2be8a150b1614248ca8e71082e4a4a0afc0071b8e39b473b847b1c96016c030806702be0476056811d1cdd085e33f86771cd617c4275932c82bf001c6e38e7708f6392c02d80e300c21c843918825101a1e6c3f0815f06820e1427583e107ea01cc00b812e82bf11ec29f8e2b0af5024e0038dc701c6018413780930196009409740939cda39bc2378e4b00b6001c6e3806724ce12342458093015a04760698de501db010495d40939cda39ac1c28e311ce614fc23780071b8e499c38f88370f5210c422284471cd2379402392ba80cf019c12f825d1ca1019e31a8e66800f019c92180070126057c033400780ce024c08e86cb04ee0d84170926d000d024e033811d0d96024c04380ed2456058c016844101924a8a108c48d2719057e10b828c800f019c049811d0d9609dc1b082e1000e38d2049c00702be024c03380ed042209cc13d83431d464a6c2fd9246842348ac951806681db0a64049c067000e047434186770d9609b41ae836106da4b6c17c4067800e047402b86cb0432019c71b8e8125be020c9158163062200ac01680e701e2024c75491b9088210fc75380c908da121c2428443062e089c9b58eb31d5a01f40c984350159024e003806725be38dc3658083023a058c0788e09026a039c00f802b04320c440af807f087a394498b8e67059e17ec759827901da024c0c98ead091a173a049c057012602b2076c46d08ee4cd4753409380ae1c84412873126ea049a033c219000e0474033809300c64c5c167821701da46e40438427000e047402b86db0dba1b2c132922524ba38ec93080d502c601f40168441087e11b42428443015a3af432e8deb0e3a192c10888351aca1ed42b884a484cb021c08e80570d960c3c132924102c60c4401680e701e2110421f846d090a110c1ee842f086a02b403e807907c510d602b871d0e4220d441287b50e6210d471386ff1d9910d61ff864b094510be02b8e771c5a384c768807d006e04d497743dd82ca001c0af8e8d1c3a1c6c7028e631d164cbc01b813500fa0ffc107930f1666026c6f44265800e047402b8e331c2a499c72480d508fe02b438e87210e4a20d441287e30f6a1e6c407826503960dfc1c58e3907f60f7c27885891c890c3e003811d00ae48ac71992671c92035423f80ad0e3a1c843928835104a1f8c3da879b101e09940e5802d025d09960038e4908fe38cc06a86db0dba121471f865d1c8a18c41084217890e173a076d27f04ad024e10c80672372109c049853b24b9024e10c806701da021c08e86830cee1b2c14c922b02c60bf40168441012612147138e591d9a0b340a9c4f1175903b6003811d090e072c016920d02a5019e003815f01da099498b842f245616340768265262e10bc3658083023a058c07880e7005a00ac10c831124564cc410b805700ce3aec7128e0d1cda00dc09a807d061e02b4236937d1d890c3e03180570e3a1c8441a88250e161cc4037812707ea0b1c187406781da099498b842f0d96020c08e816301e2039c016802b04320c449159331042e015c03f806707ba02b2033c00702be4c5c186806300ae019c38e8721106a209438587311dbe17ec7358e012582) (ReplayFast.packedGroup 6 0x17c03a43278d960c9a191c6cb064511ee041915c82bb020c0ae415b8106056a0b0c08302c10fbe03283ee87e301941f843eb80ca0faa23cc42700e1095e0c682568883001c925443d8d4247d221ac391234910c602291868833011c20c442f800e376a214c0071bad0fce0038dd487c7001c6e943dd800e37421a2c0071b9d0d0e0038dc88683001c6e34317800e3702189c0071b7d0c460038dbc861f001c6e1430d800e3732168c0071bb10b3e0cc806124710a6640c8766851b1bbc330421986f21b9c31181ec842f0374040809f013a06ec10881b884271bcc8b3412d80c2066409642118de645a20e4c14b068d058e2cf815f8b421b9a0a9c19d0b3606ea0a8c06507e5053e0ce858882971f8c3c140ad9af64d048c44071a486019e03880670106001c365819702c6007c00b92111ba2373403f8197248205d40b292532456001c6e48dc1255e36f46df825900b2064401d80ad011a1c4c41b871f0296374a056c007045208b49658dc680e301c403180672456020c34186770d96065c0b1802b1c0e0bdc1ba930080e31b2c0338083032e058c00b801f01ca48ac341867705fa001c05680711b9902b63658083032e058c00b801f248205d492981450f0e48ac34180ad058903b60038dca815b03941ba80710392001c36f86dd1b8a37446e082cd0856119c5c84067815a019c003815f1b8502b605692ed02a60c540a88067262e001c0a780ed1b95053e0038dc91ba21b6c36e8ddb0cba053a076c1cd000e03b46e7827900c61b2c0fe82e7258e37042c182d11bad0546033815102a6057c0038dd1275e376a0a9c067000e4c5c0af8dc682a3019c003815102be37420a8c06702a2057c0a941c58332032a0afc063008a48420a9c31502a609ac720800706ea372a0a9c0071ba6039436f86dd0d9636f42338447117e2f9c2c1819d091a4f0a0a8c067262e001c6e38045000e4c5c6e380e524b504760e681ec81db122c99a406780ce001c979406780ce02b600392ed1b99024e13a864480e7017c022807480cf0474033809301da06740a8815f042e11ec36d86dd0cba10a40c6807b000e02b46e2929d1cb2017c070864b03720704948858b00e60fd425387bb0f0a1c9c4b7814a815b01ec0c680670852024c07686db0dba19740a8819d02be085c0a9805b08f6001c9328dd3015a192c39088250f36071406e80071ba6016c23d819d06b6373c0e083850ba60f842cd83fd1ba907160038dd30dbe1b746de8467088e34020a9c0e100be0a620a8c18d00f60d8c0af8151042e4bb404280070d96371402d81c524e1054636d815f0dba197410992ed029f001c3658dc71ba60c542fd8c1c81db03b408ec007023903b6076809300ce001c0af821702a2053c9768dd6829f11ec214818d0d0619dc29f81c912760bf40cc821900f6001c0a980dd037207040b281810b1636fc2bd80eb0fca053c3c2874482a724e49e292af016a02b40e087230b1620343f0857a81db001c076811da5da3742076c6db00ce0df41b18093000e05440af811d1b8a396c02f853f127203b4108411d82be0d8c02d8211028e047417f81530332019404286cb025a00ac1228224842311ec10b8429031a01ec9e280c1018a4bb410842659af618b46ba4211a55e02b4391880d0f020d14163813102a5057e00392ed1bb505460af819902a1057e049821125da057a10bc00725da3722109c6cb06864c6460f40938126021413a934a82a3084497681508423001c9768dc68127019c00380931ba239b418a81471cda3a1c36e86cb04a237c41168ae28127019c9768092829711bc95941478082017c95d40938852063403d80071b8a374c6e38dc900b603642378315038e02b438f88370e7a1d7c1098229045a36f4040804b0e5203746df809d01d605940a6406780ce001c0718dc280cf019c04980071b9a02cc05f921e81c701148dd40938d0619dc0498e57028e038a049c067033a024a051c05b0e7d024e3418677028e0bf4051809307b24be40a54153800e37146e085831b65052e0a98315062e052a0a9ce4b1c360b34132414b8d962dbc5b585fb2751028e03386830cee028c72b819901c70bf47128e53059a1b2c9b140a3a5f2019c0ce86830cee051c17e809307b2019c06380bf000e1b7c36e80e3029607242c193a1061e0c540518461082a0c4a0a5c0c7018a19040d582972729038e36f86dd01c6119c0a5831501460c3c1668152829739bc7258de52742111c1668b88828f066403340a38d962dbc5b5842b16cd024e03380c7271a024c7548eb3014617ec97c8e668147031c9c680a30a7e067475640938cee019c063938d0cfe17c434180931cae3b2c950819905fa051a049c067033a019c063938d01264be40a54153a6a207220a5c2171ce5047633b867f0be2001c6e28ddb1b9e160c74d4067a5f2019a071c6dd0dbe119c9d58e271bbe111c6714091a52e0242033c67f0cee1b2c03380e3051a06346dd8ea91ca2399c759835b0bf617c475380a30ba6052c60b40e3823a38dc0718256823b36ec071c35b0421019e0038067023a0a340a982cf00ca0c346e68e9501c60dd414cc29903710c36341867705fa1b2c18a830d1cae4cac712430d8d0619dc17e83d9061a0c4416693af1c590c5e9d9830f8a7e4eac1668e5a861b0c543658b6b16de14fc2fd88c71db9))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac28184c29c9f083c21590ad203a0b348424e4d8856180a725c08101060b0c0c34e478c42094271fc6330bfd38e61288e35817638d271bc5a90b7d38d605782a49263052449842d78d320b5a719cff702ce3eea384c7790ee10b5e16b86ab0e1220ca716c32b0d320aac19d91ec8e0f1c1c2614e2b804a02e40994e29817602bc1504e278e0a14f255ccab90a7536c66d884c09c4b1a3435588291c471fd42bd866f0b7d13be13881d503fd133e0728e21039a13bc352826b03da0a74150861d0b5a172c1b982ad0fc21a2c16282f7099e060c8c74e2184d638620eec04d0141076e0ed81dd0d15387e8a985071c3b15c470dc7d50fd2164a70cc1cd03fd385607283750539384e0cd80ca9c23158c22c86e69c1f0394706c19d0195382e24583f09c1309a41104e0784d208fc1114e05805a377c8aa811a9c0318446e94dff8b8637f68b786ac9bf30cc41b34df78b5216f26fac0530f3537ce22384451ecd37be3469157066237726f6c331050a4602336c64f05b71c1441742d385a619b416d4719845a023438c92fe9bd709b414e4de984da0d7a6f1c6f90af91c3604282730195041e20384bf00de1c340834de180a600c26efc5b31bb71a943454dd9833e03dc09942a781be028214fc2a7016a0a7a6ebc349056a0c8a6eac6d709fa47ca6e9c5a70b7d374625584fd0985373e37686e69b9b15843734dcb8ac220b26e4c56109b5371e37486ba82b703c40ad4dc58772138a6e1c6770dcd370626d8dbf8d0a172a6dec27306bd36ee39388069b731ba437343d78c3a19821e6c3cd00360f5a6dbc53d0e0a19426dac04d08b636ce1c583ce9b631b0c2be4d3f8dd61b9a60ec6790d71305e2a68592907f182c41f4c07a5b21fd42de8673098130161df84e297ef1bcc2d14be78f8213025f0c53d0c66180a5c4c6ef0dcd2dae31a857c96d31fa42c84b67877e471255cc7c109851ede139835c8b1b0eac2c687b6936b1bc4373496f8fd21fac96c89399056130c33586aa88a71264309845292670f149ae4923822a1382485c5b10b5e00c2463c51309820e74235424185220902412c54f1049230e9788366918306cc0d680ca917f20ac8ab4239850a08e2454c6070dcd22666ee86aa908f18c43ec4845855e0c8a421c52b23e921060e78220907f01fc03e8834907b20ac403483b866605c241cc4ed0fae20de41586aa906b16a4301482d8de61b9a412c4ad0a91208e04080dd01952086026809e903b1dfc0e5838b0385206e40e818b1035207640e900f032641d240ec191031a0654808481b831e063481d48178912205c065481981ae033c06a8faa902f12240cb847b03661602407c80f1e3a099c791480f84b6096479e480d8c4e11a2404c05303da00bc08b83d4900702dc05a8640900307b415882c48fff066c0e047f98b6e1a2a3fbc081030d1fbe2b486e68fdb0e541c9868a8fcb158c23047e38e9a0f3a3f0c37b0dcd0dde1bb86e68fb712b42a1470f806a1014226806f0e1e023a3e8c1a702651f3e13782a30c3e195437347cda3d60d923e2c01523211eee137829c838b01840e247b5818a06e23d9c61f0dcd1ec62b386e68f5b0d741af87a9856a0ca23d3c34d01951e9630f91788f470e041ef479b8e9a0f4a3ccc55b0b051e4e226808e8f1f159c26e478d857e1a2a3c2c0b501660d723c1c24f0dcd1e061c483ce8efb00bc1e84773a34e07b23b5c71d27711da61c481508ecf0abc1944763808a46423afc71b0b051d7613d835c8eab46a42de475387120f423a7c5830e360d9a3a6c38f071a1a2a17dc0432321085e0248181042d0bce179867d05f5024603c80908e9301f498547458d9646f239fc409236501be02b806e8c0b1b1430246018d8a1802301c6c50c0517fe36285fe8bfb1b142fe45478d8e151a2a1c6c70a85170634785c0829b01ec0a643e180ba0f82046c079011910ce03f843287bf01741ef41f780b607da094c0590251049e02c8126811f01e404744c58d221312264c6910991131e34884c689871a4426146ad8d1a1ab22a4c6c70a91151636385448e7b1b1c8b0431f8d920c7a18ec6c906390c6e364831a8d631a3435844c18d22130239dc33122a1170e34785c28b7b1a3c2de45bf8d1e16fa39ac82d10011cce41687cc8e6320b43d1472b905a1dca393c82d0fed15ee41e857a8e4b20f43d64723907a1d8a390c83d0e911c7e412872a8e3b20d49b2471b8f1e1e32389c78f0ed11bfe3c7875c8dfb1e3c3a746fb8f1e1cea37cc7ef0fd91bde3f787da8db31fbc3e746c38fde1f1233ac7ef0f6519263f787a68c6b1fbc3a6463390322022318c8190f6117e640c87a48bef20643fc44f3908e13ca2fac847100517ce42387fe8ba31e143e845cf8f0a1eea19bc7e3066d004641b80108b1b20dc3c94583908a1b622bec8430db115ee41d86d88a8320e436c453d90821b6229dc83f0db114e6411867489e7207433a43378efa0cda008c6f9002113be0318e0689db1b1c98444eb8d42480a253c08523ad123e04291cc814b020405240a1810202820fec06303f910ee043843a887f021c21f420180c608020ffc06303fd080e0318202844f0214113421f810a087a110c0850441088e0428222844b021411243258d960c921f6c06507d904c6030813082670184099409f8102027a04ec081013904be030812e80eb) (q (ReplayFast.packedGroup 6 0x46742b581ba9f57008c00983cf1d8a119a6f1cde30b2d3e5e008931c9f1b12e43454f778c4645e27b3c67b0d120bf2769ced302bd3c8e87e90ef0bf6429a0afc06521d2057c7914f65817e02c400981b90376027c2cf845f1059057e0af806500c63d4684b8205218d3cc6142834586620daa0afc15f06ea0fd403283451d6f448c2029130868b0304058802300263adc15186270c4a0f420afc0651d860dd4746859f06ea019402f834502be3a32793c1631d19004603e81c700213c8e02f80651e9d3c767a383f71eb13c668bd856b09c13be641786b08e033ac416190091df2017c1ff8ef6894b1c042524ef980ca40141618eb09de3083c18c4ec98ae224a2758d0f71d920ffc7584ec980ca439402f80651d923c9a772c6970d553b7e06180c10046072c91080669da7017c7688ed307fa3d6276ed123080e44d276dc3fb080244a2768c4011da13b4e02f8f5c9da30ffc8a14ecf8c421b9a23cc47907b93b367a884491dd53b2e2a78e549d930194763c3ff21d13b16011801307a6188c1e74ec3a262102489a4ebf8b52182c2df4ebd8b4e16f275dc3fb224d17be3788e608bd717bc33c85ea9d73189c04d846a9d6f008c009861f0c3a0f4275ac61f08753ace0fa90129d63017c7974ead8aaa164a743c0bf1d0e3a2a755c06100be3c0a754c61d0b953a9e30c85c2823f048c08f92449d0f0c1474390fa9d4b1a8c18188c49d470ffc7af4e9f860a231274dc4ab09813a6635183011cf93a5e144836a9d273be409b8ef09d1b02fc745c0b10381248649081f511493a1e06180bf0b0d3a16102909a9d0708fc14e4e8183ce0a8273ec06300c20ab417c4e7780ca018c73ac5ad0bd939ce032805f1e4e081485b4e718f921f9a736d1eb06cd1eae0cf812e8ec3010473647498f2a1eaa3a1c48b07d91d0606380b703811c5e05b80b50c89095622d800b871610ea002c1d903f9000e18a822d000a0534001800b04a900163a187410ec21c5c3a4800501191c6604e917901410d1e0ca8267068d095612a87189cdf0dbc191465f87321a2a0fbc25d03ed196e32d86e10cbd39b606d80749cd7230c3584e69890e0e6421d4e678c661f62732c12f05f9398e41487f50b7905c63a381709cc31b2c3734e5f8d2a1aaa72dc4b507a1394e1d38df68e1b066c3864e4b874e301a723c5ad0b9519d633a87fa9b67172c0298db29c5718b42d585fc9bf7189c04d82509bbb0ec41e1803092b718644acc331116b0a0411e48afa1c63cc41fd90ea90af1ff437f82068c7f02ec01381fd06c2215c3e2863f116a228c4ad463f86c2215c3e280bd0176021c04288af215243c431f89590bf643fa457c0bb06c2215c3e280bd0c7e02ec01381fd114622bc87f48d38e4e2052457c62d115d228e0fa9092912b1a844624879a1523edc11690ba86c3234c1b08895036a21e43e2893f0292228c042808320ad2f9e2ae81051ca10d861b0892c9293125432648fd8b4e1a3c8b9436191fa0d82498c9311eee11147b94931888e11248214361917a1f1471580bd017602e41b085871261250635086ba92630214041906d21ae0c5442f8125203d23f647e894892070e745f348fd8ae224fa462c6ed0d7522b634482c4913f378c2c945398a72225e36184c090df187437348638856454a429c56b08cd1f1618289790f8a214c44a83750102021412886070dca189c312886290db149c26d48638d921a34725886d0cd21a6444f88ad10c616fc197855f235121b636486ad10521fd44378e3711fa225c436486f8d9221bc4818897865e24e2435c69922e1214e1828979112e1a6442988290d59214e3e2887f010202143fa885306ea094242bc081010a0a5c72348538c0e18944648e371189213e37282508f8b1f14469484d8102020c2b48117030d1f1618289791c5621344298857010a02ec01381fd017202bc04082c30f8a0dd41b781bb1bba158c427893110d6022c72d8ee5040a3e32435c087010a218c727886a8f8b02bc3e24871802a07b242bc8531c560c144bc884d041e213c05c80af0102020c161886f10ae06ec2b08563122e240c082808b1ec9214e715830512f2213419686c90452214c00a8375232621c44a08ddd8176009c0fe80850106414c82a82051e0921c64268ddd06f21b9c00a919306de0dd405d802703fa08a40408085058607b410c861d1bf621c47d380850106059c0458e531fce0b3444f4e5b810202147cb81671fd521c604288710506427a6fdc085213a420c1028f189bbb0cb436482291283083c457886f0d320de43738607002a009c10c89031273157c455493190ca052447c490f8dce18740f648f5810e020423348ab8d1a37ea451c20f12d5214e05d80b9010e0d84033484f926221ba426c1b5109e21342b58e4a909f02ec01381fd065a1b24346861b11ea214c2b4884f06de228c289853b10561aac34c88bc9147021c04288ab125e393c4a0485391ea186c19686c90d1a020404181870206045c42788a310a622ac28d88bf0a75228e34685130afa14ec3618938909f1a3442788a3121e37748be48f58102020c2a5855b0aae061c08b890e909b0cb4364868d0102020c426889f11f645f44158e5b0a76152c2aa8187022e23d272dc60f1205396621585429caf145472ac4ad0985394e729836f1fb9394e7eb83151fa51f4e34f87d29ca3) (ReplayFast.packedGroup 6 0x4d042a68553151d4d0668a855915194cfe769865aa67b0d7c1914dfd8c1637f46fb4d578d2a1a5c6ab533b8c3215ea99ccdf7112f225c3fd4aa58aba2a928ffc56b23fd4cde2a7855b19b94cd61d483a719014cce955877ea65f185c1d48db0954b153c2aa8aa4a65b1b2c8bc532b8a9e156c671532780a60f4a990c4ad1b614c7e1d48c06a63707bc2f65319866215f266dc54f0ab6155466d531595b22ccc09289a6a61f037404e530d890e195a985c5630b454c2614c8633047a17f413e862b0cb520d61068834a5474a8c3fd4303856a375c1a486a30606123c17a53018ab614f297fc6e50dc2489297cc29d0cb54bce2f98826a5e3169c34a9170a5df4c6c33052eb8d0e1d1296fc6a505f14b7638d87bea5b703943da829c9b631a446d852d78f8e1bec0a152d186720c8a967c12525931f1c37d813ca58f18ac32b52c58a5a47d2961c04b01494aee95d853aa58310ec32fc3970cbd4afe3748656a57b17ac32d8ed125c94ace30592b2a557032405b92aaa5771c9c80752b984fa198295bc2b506920c9295ad2b50c32185c58952b59696186c67652b38c1e183458852ab853a4a72954c04b013d4a9e306860b19e14a8e36184c8a5431a5c627529f86720d9294ec4870cb94a6e20d804708454a5e2438644a52b182c2bd529398ae454c6275291864606840ae528d8d8a16a430591cea51709ec32e5289872e03fc8d681ca945f28bc2868cb8a4f702dc0e55279818e0d7a491c567078e248a93bc01111e549ce00888f0a2f71a5c8bd5271805600b411380c90395498606280c724c149be13981a106b92da63ea8b68a4db184492a48c78a26231c358526b893a1932934d3150d5520d63058834a2bb051441243998732072a463c56b10524b6446346658d861fea331d15d0cc619943018e670a9145762a08be123be4572933c03b0121498e1cc838b0b954986113802f039520f634a883d1c55497e1dd8e46a4bb0e742e5525b85ee067e0cf80f702b949662438640a4ab15ec929c8290d61492e2d692498d42179a8c6c5152319491e283851d190d4786256882523c21302920cc07105148e63718660a46316543f3d1df0fcd48ae08286aea45303140e051c7a38e1ac2913c62d1a5d489629685a2a44320c48ac521f80a611aa908c3bd08d5480e4619156a3fb065c06551f3852e3c6a1e4c3c908d52f863628be0a3db18442c151eb9b7616fa8ebc6091b3547362888513197147161d38dfea37b20a435551b384ea196a8d2c74b02dd467e0ea8271044d4656288851309fa32728c6c51109fa272a8c3c50713d946166d486111b2d45f613a8640a2f7141c44c400384b2000a38cc6cb0e31438e2908e6a902f019440b504381c201ca10bc6dd042d403e30590429e4f1a5c8074edd865e3c9a76dcedb1db9395e2a78e569ca7182c729479381a61e4a436c61f0cc11c3e069870e85bb158443641d783ae0b7275cc1a31dbd39262b58eb89c7b06640974e3b8c1637da3d5c0f70f5538ae3048e2a9ba315546e84e318dd64632717c07b00fe38f48dc8e3b00fa38c498b8e2f276e392433f867721c545ce3658161005a48fc06381cb0342019a8b0c0c100c2008c06181cb00c64a8c03350e58d1a45f2124c45d04924394050801900360884064843aa2bb19cc2a451518dca1b8485650e5816a02dc110802f0875438e2e985f112bd42de24c8590a15b149c2d150a790561ab2474c1cd03f9237e296852911d20ea446f509f8c32374a84ec26b0405425e1048dd30eaf1fd43ab42dd85ba0802842c1cd0401420e30885bc907b20f435550758ca20b6c358507386ea3b120fbc2af0649071e0e381f6a0ab2a8c1978c00a0a743c487f85fb2151410e1d48df6a03f407480f86130c2233b280fd01d1b2a185c67c501d8c1218343058ceea01f140425584f89c6738cc83950058ac213727f5c6a507dd3ade1ff8eb69fcf32d43168cba9da31a942d685e69d870ca411f87448e7f3b0c7ac873f1eb93b0e7688ec29faf18442e18fd391a6193a7ddc1cf03d93d960368a369e4f154c8fe4f1d8b6a00c278dc6f10cb9123e0ea848e9dbf12142c24ed3853a18841524ec581ca06e40e0829d054a18f62b286ef1d9d18ee31d80c90c793ac628185090a1e3482755c073236202dc00d83ea9cc7185c2de44518d2a169c73186ac84bb155c228415f8c2e45c2008c0111d56057c008806107fe412a008c15f04ba0fec1ff8011224d23de2b384e084bb057c008825c8e0305dc04f425d80be3c7202ac54f095a1302008c0110e02217409a8054832716847dd405580be3d62008c15f07fe0fd47698eb10022015405f80b100be008c0098edf1d1a06ec7dd8193079e0f4426986e70c4a028477641939dbe004c010856b1fa61b9a02ac01102be0ffc7698eb100be3b7c02a8eed1eca117c0da8f2680ab3b4c75883f502be0ffc02f802300260f447768edf0162004c7b280a1036a1894793401182be3b4c38080e91d6200ec7628fab1fae166c00883ff00be3d4c751844709e223da008c59b01a6022403c847107fe0304031805f00aa00848ce862704423c4c7a98f1b1d460e1412e801103264c727ebc4d307ea008c00980211dbe3a347dd86e70b920f447e9c62704313eee1bc8e8c9f57008c06181ca9d8b008c061808903960fd4762802300260f3c05f80b11f56))) (q (ReplayFast.packedGroup 6 0x4f7245ac555116a144c9f293a4a2bb01541ce84610e8a109c8ae53e580224f7615786230e8a05640f593d3277e172c1da917ea74b1a44a08853b264220dc1ce869526aa32d245ac5550d22188c2b58c7519822d8c28883312642160c1ce871308d6022445a53a1873a11826dbc8db1b6e348c6db93df11ca363c5a48c6106624e8292ec1450e8936de46d8cc511ca4e2c6db93e319a234e45938c93188a124c3468331274a27ea6dbc69111b633149c58db7161a338c62b8ca7167e124c19893a5142936de46d82af03d61d146db861d028a33149e9938b27524f74288940f18762c644838331277e49749904db7a6f61a441578745028a33149c593e519c6315c6538b3f1afe124c6db53e5a6f61a449ee940f1876340458c849d1b6f0a141988db6a7bb1a44a0893e51909328618091fa98bb0abc3a248e5a80631742b583c90c4623d447283b527ba0abc422832903420564a0d4c5d98ba32846755407a3be1512650c8db18ba334462e8ce32716500c62e88db198a3214288869127522c6461d8cd9066215c444f4c5da806236c1578745028a502c691844327be236c662938b18ba328459a8c510742504c198940698bb110c9ef84ad195a0e84a0991e11b6210ac62e83311685504e27f851913fd502e22188db055e1d140a28cc52816504c6498493282d506e8bf802128333a649e55417a82a2da468954158a0a147c4f65413a816236c2219403055e1d140a28cc52716503ca09860d0c362c0aa09d38b2806236c2218cc5055e1d140a2940b281e1a449f2941198620cc458453cb855e4f4c01893cb01820d7c42253e5a7ca15048ef8d14a81f12b434884430742144426091e10d864ea4215857d281b31bc1988b5ca817236c68d8ca708862c3446d9403198a0e8428894072813315c1988b3ea80f4e2c6d894058956351aa01c8db28031bb418286c18a5e1b029ffc7d70f8201529f2d3e519754ff69f093fb809a061a9fcc4b30ae247529fbcddd0b9523961e4856b0c4623949df85caa7eb13b466c8d151a254fce6688d1b1a5e34dc2158e2aa7e3066c6dec3291b7a0c92408c5f31021339e2ad8ce6a7df07342f653ed99d634546b650bd8c7642f29f5c48508750af630e874525d60aec15e8ddc99b7073c7044cc599b633129f4c4ad085614441d084930982113c31887c2a7cf0a141b553e58a220e8499053e3a7c6186c3068b20a7c7332c3078b0a8e7b12b439e53e1830e037405053db904a340c2158dac9a2b12b48b14cc7803200bc1e74cc5998e155c2a68cc4998f331c2a88d149bb716b46ed538b8d8a4e2a9d0ccdb195a35b49ed851726412c369d0860d0c1e2c329efd3df0c1a183c58753df99ca186c5a153db99d60e8465653bf8b6216bc9df53d7866214ea9e8c51327ad0f262b58623012e0f229e7c2e127b5491e6d6860f16c50076041801d064d46569e89195248e4f3a8f0c54f23c14f760e793caa7b7018c24793d9a76a0c8a9e8d3d927ae4f429e5d3cb277d4f666838d210a16322a9ebc5010a2e32529eac3eb0bd54f4e041802726c94f4665584ff1a954f3e688850519214f2634c8695178923c695b834902ae23ae09782f291cb3eac23048db8ad24f241db83cb11b60abc08b82c50fee0c140f18745277e055c74548dba7920f2c1df83b7078a15a408b87f703c64efc00888db11d6239c47888e50aae10ac70f88e0a79b124c9d34b6989da15c45b447e78a9a16443f38546a79315a49e482af022e0b1427087f7060a12d425b8e8d22fd4f2608b93c8a797030411053c98ad2138c29a84e1096e12d43fb917f278f017c032841ea78b4ec40cd8324864f0c94193808527694f0e0418085064d284e50985091a894f0629085070a3a272a9dfd3b500624ef60ac9364a7734ee4287852319294ee64e7850b13fd4ed615d82bd00611fde04187f6a767032405b82a0a763061c06e81c09af31b1c3628d78a75f15c48bb53ad850a0d92253c323094e1a2a9d5c3c500154ea69d4860d0c1e2c629d4cb5d0c3633f29c2d3850c1e18245b053a78ae22da48a9537ba6f61834307860916294e9628f8de29b5336a4307860916bd4e8e87790df08923ed29d0cb390c36337a9cfc61d1b714bae97585caa73b17b42f4939b89160faa9ccc62324bd4e5e311932ca72b05142a453938d460ad4732c323064a123c0ab81591cc94e3e3c5836a8ecb0a143b2878b271b1cec106929f06454e2e3638d7aa71336641d48cfca6431b1c99053878af61e241b54da99b5218545ad53859b5618545ae53838aaa153468c537ba6f633e430d8b58a70315642ab8a86a6ff1f5c39991d4a6fb0e2c21f537b8c26185458953798e661f5a9bad3750c2a18445a553778d322f229bacd950c322d629b9cb5d0c3236629b7c6211cc14db62ac816ea6d712cc2a14d6b8d4a16d43454aab955635ac2a98ab2955715342ac8aaaa6cf159c9b353698662378a9b3c097078e11aa9b2c329064a09cc1104a6b94d615342ab8ce2a6c7187c2b385ee94d733ac2a88d6c94d329a42a68a6aa6c31a3444c535fa59a1aaa9aec39d09c14d6e8b786aaa6b31a640af53558c3a391a9a9c69519ed4d4615a835306454d36243865aa6974d2c675855f15694d2e2ab855915114d2630e92bea68b346c2a88cd0a68718343058cc8a6831b2c15a86a30d1547ce31091f2951f) (q (ReplayFast.packedGroup 6 0x1b2c2b594030f822da48ba85550a9a346c6bf93af050a003c65351758af615043c491df27ce35fc2768d6496d3315c627854d22ea13b23e0c6d70662315c4e28c4f18e613b42b884b30a121f5c5b487c10e6612748ea941116fa4ebc1808c45058a040c728400f893a003aa01c61f1b7117fe2d485fea7ff4fd471b4df78d8a46a46fb53f58e261ff29f8d3f103ed003e0078650a7e7049403681410b2e1fc637d87f08eaf1d5c1054ca395fa328c9f4c76527bf1c9c71b53dd91a619429edc125204d4efe1d393209c7f14f42d48e3ea75f15ac29581171b894eb61448b58a74f16ac34e862d0bab07d42ea537fa6f213da9b4c4870cbe072a98cce670bf94c469ff873c8e071c0c10552eb8ff6192420851e18662227a41ac42b075201548f087c3028a18cc41a8328a56715a408b84e300a649ae3a683d084ff12cc13f525f87524c82923d2b3256948865cb89f3024a34228e6c4b3239945663659365065200ac8ac51cd8ae24dfc27651778cc2038c20f515d8fda05428acc02f0972076a83ac68f25193eae33285c29d130ea499c4e5584f20012253c6cb094d321ea0a8c870a12272264ad413192a140c4e74b0d8d8a183c98c4967893a41d2483c6910aaa495241cc6971071236e19882810b064604389833906070c0c11a48b5851241d240ac0fb0259164634888e487930ce4181c20d10890af61448ae485174de48a9427f86624eba0bec27f057a15ac1dd86231d120af4311827f24be0a2c0be88db1b164e145a48d231b1a361c50e86950c5a0a0c28d8302857b236c145817d055e362c6918a1d0a361ac441487d524ba4fb2145c28b04fe0eec15e4303906e205432742bd8c4615ac2308fab27b90a2e0be827f05160c0c9bd8b5d19fa36ac1e48a308517236c0be82af04fe0af41458745028a24ec483891b0856144c68a91e10fae0e7441b93550d2a257215ec17d26f60af46bf8b3f19c60f2450a42bda6f6236c0be82bd19a22c9c69b89fb079314849f242bd855e236c28986b110521f543a2814527e905f60be8d8b02fa09fc15e83bb272e0f2431185911b590af60be8d7b04fe0af4181c96705150af646d9383055e34cc67e8dab1462126428a8d610e8a05145b4417d82fa35b40be827f057a0eec9cb83c90c4616446c042bd82fa360413f88db198a0af449d828a857b0abc586938b1a362cfc6718a151afe1a4424c851526d2315c1818305176222d46a3417d84fe05f415e83c91b1e188c9cb83bb0b231bb42c842bd82fa363c46d8d23055e09fc9ef88db198a4e2c4a28b4919d628741458d8d05060af46308303060a2ee46a688b58e8a04946ec9032857b1a4419885412302477c19c88b51a2905f613f88db057a05f49cb86ed1a720abc9cb86ed0de236a4311925f16c628dc6d38daf050616ac316864f10264b644028e570bfe040c10682c506e221120bec8db02fa34e40be827f1a0625d451b85151caa0a2c6d74e558856153424c93a71acd05f615e88db0dda153436582af060a1aec16291990d421d1408184fb028a05f49cf93f50fae1f643e086331caa4fca15ec27f057a15ac1dd93970792188c2c886f51d1311847d5828a8b234bac2e5808302b2055c2d7941a857b153413f938b11b64ea42c8897918ea25d45b18d3906621a442a0858323be1c6c9ed814503ee0af419c93ad1b5d16469d4854d04fe4e2c46d859119a23114593891b06620a2c69b829f09320a143df87891d1215ea2c8c27f03d616441458021003e008c05f94188b234e2c2a693a90d2245742c89158a2bb30ec4728b188b234e2c9d485910ae21a442a6849922ba1454505515da7522ccc9c59369189d1646348854d0b2230ec58c89eb0662145444f4591895a1a442a6842b093245dc2a187d50fd2164428a89c50662269a8accc7316c2239619892dd0b05224618086be85170abc9e981eb277e0af41458ea8866f12143bf428b82b24c4213fc28b1af60cdc14588e511224e2c46d8d8b1a6632ec13f91cd19fa0e8402a86c324410cde14588e51b590a2e44888db05160cdc6538b3f1ada14743079159272e1bc4a018d7ea2b3329c8ac88310df2346c2aa851d19c622fe2498596911f0a0c3274337851623946c0428b91ca22449c588db248e22fc9cb86f1270a09fc5a48cad1a46363414185170d6241d4414882f25b21d6c02a8405041509fe9cb86f1270a188c1b188db02ca0c248ae828b04fe34da145c4ad11b6188c9cb915d0a9a4fa213fc49d0a3a153434686b120ea20a4417883104fe0a0c145857b0e0a1be4449888f066e49ac2c884810ae64b829f4c51d055e1ac441492d90986040c1bc82c4a2bb15ac1578c930a261ac441492d90faa457245fc8e51122491c46d88bf19d632b4691842b0742145c02a91e10d86051441892b722ae2ee245fd3a911b633144728891248e0abc36588bf27d21bc430e86e702f21d129f4c51d28164fa459393e51a6d502e28e8b191a02500e24e93a4917f4ea415786cb19262c24642851327ca32fc378861d0dce1d140be8145058a345417f87d7117e2e129f2c499274b0a0c83a524791b6363c66089751a72491c2a693e927ba340a6dbc42708c122464488db727ca32b2448c8911b6e236c9f28c92912336dc44893e5197522d60a281f6912323946db93970dea4e2c44893e5194d224645a860f1122) (ReplayFast.packedGroup 6 0x285e2b484dc84ff285c2878d4882fb399c8b1400f82fa09fc6c2817d04fe3664157827f02fa50a490a800f04fe05f44788745028a3804a13c507284d38065df8d551ae23804513521584fe05f4a149214a84f14845005215801e1b1413f817d284e1a3490a857b105235548af8a26a85315346b854278c1e2d428bdc68d22f5003e13f800f02fa367a13fc2af04fd3c762d98f1ca84b187c1dc8460a6e735ac01849078a1e287213fc27f1b164dcc48394250ad216a430584fb04fe045c26e84e30e8a12a41ce81450b7a1fcc8ef942722c633ac6a683b90a1632b2a13c5a90c1634ec34b9170a84b4dcc483827f13fe348a9b9c27f26e6362aa10c3b309c14dce483827f1a9a1a5ca044ef980a60f445b4c02f03d9241e13f800f1b1d21ae2d4860b22e120e677c85be84ff09fc0be8117058a1d140a2890716d20bfc435883926e62eb450594211ac121ae9b98d7b10d62ec2a04c60b283521ae2d4886a96d31d140a28907281220e42a686c70d1e05f49b9942516d120e62838838a84b2394627540982fa4dcc59f8c57281235ec1408aeca39b141c29089fc8a8f38ec21587f323be151a483c1170e8a0514162800f120e0bfc6c08bcf146e47346b34e0189663802483c00f120e15346c0541d80a61dca92ecc5506622cf2483c00f1af22d6c3478c7511ca2d8a13fc17d26e65074483925d04fd4dce3059372a4bb23c428994251af64ddc41b87d724ba3582a0ec90704fe507469988f113f62e7ca10c521281b1a64a0d490784fe05f4a10941527161a34a06890716ba31bc9b988e4920f144c9c5860b120d5036a0694210daa509628993a0a8470d7c13d82770bd55086622868d283a4e2ca0a88e5164d09fe0be800f1b3e003c13f8d8ea83f187c23551eb8e461e22478c2af159e23c213fd41f2842003c0be827e9caf0a0c1054b7b87524a8c807427f855e15546d68d81146e12b48f58d030ad62dec660874504fe21140e78221019207b400d8097077a072c231427f855e28dc8f58d0304fe0dbc162427f828a15ac0bd8e570f861ef42fb91df1c7609fc4125421a83e003c5b1800f16b61a3c2aa8d7911ca31d25adc6190c162d6a72bc1031cae28da478cdd705fe123c478541f801e34e292ec2af24ba13b2a0cc61927fd128697a84a0a82f1a3c8c053ffa7fe1cea946c66500a93be62fb8ef884571864347928d0456505c40953a1a8321ac2988c57127424c4295dc68f0d8a4aeaa0ec6190c162c824ffc51b0a0227faa0dc6ab283320a4a0bc7f51c6d503e30f932ca7db1a3c3eb86f70e4e15f41988e3716b5380634f81251c014f7e18382c4a77b1a7c9de4e018ae238029edc69f1a994ef60928e00a72714ac653537f8362032a7e9c665201d38069bf8544998b199471d4ca9908e113a4dfc301282d003e007817d1b0a26fc0078d8a987b0c048cb4b7b8c160e9c28c9338966b182c1448fd31c6d26fe59a89bf001e0abc18282c5022e466427d8d6d19d620d46914b358d9615aca0189bf001e0abc18282c50206045c9d78d4d1b1a28746918e510f8617dc70088951b0d2b3e01593bc937f1a3c00782af159e2dec2a58569137e2cd458686f7055e497461e4b7b959e003c5bd9419022e05146308b491ada29ac198860b0d8a1a3c586853d0dee17dc71d839d09c212a48b18cea96f72b3c157800f02fa2cd49c98ca8966b2cd45878b7b163932a600782af159e26fc662868f161a1bdc61e814527e130f69f68d22937f26fc61e4acf855e003c2b58ca92832045c0ac8157058a04bc1808ace9953003c6548b48a7271a8c9c9830106aa45641628159009e503a654c00f0ad61b2ca018c611952211410693af0662182c362868f0a7a0a6439d8d8c99530ce465493af9ada153c6914ca98c161b143478c5e96f72cac4ce8503106926fe624941b0a0626fa576d3df271d2b3e3659403275e0a7c5bd8aed159e2cac5a2899d024a0a248134b7b96f60cc49ed8a1919520a040368702a7b70cc430593e898bf0cc4140918096f72dec6248c5f137e0a0c9ed541b98a220d461954198ad20abc08b93c4a6e3021c9b852b58c0e4cb495a54158aaa153468d53e78c921fea949c4451cc531762b59402801f003c157830527ce317213fc39d084e118a007c17d001e09fc6b88cf31b323554513842b10c715c4431521598ca0cc45a8427f82fa003c923938b252609fca0a51e18dd2386e351921490c715342848e1b22a509fe34791e110c628c44d3827f1415218e2a6868f283215c4284889f0b260cc43f48b5d0faa218aa0cc54d0d1e23945995417822e0b128f0c54d19b22c644f5857123c15056949868f02fa003c9239414a3c314248f05415a71629ac4728b3ea527315c0079292a81f04bc08e82f8a5270abc61d8c4f18de2714a07842b096615c408b9293058a1f5c180873323aa2df2a09c4991bc5503e61d8c5718de271462291eb8a2a20d2115c5a90c9e08ac8f585fea817109c14283310d1e160c389823d011214f42fb8e3b073a118a007c56b02fa1b2ca0187dd001d1cf670d873ca7cf05d41625375866245d62bd878927cd1f769ba86090c1e182c5a6400f98ba0514365856b280605f40078c651b3a2d446aa8d71066213b43ee871b27cd38761ce85bc801f31740a2938b001e2da65998b3f134e1f06284854d1c3a13b2007c2af0d1e)))) (q (q (ReplayFast.packedGroup 6 0x1bbca0782af022e0b1459d90050cf64acc42183068ecb0abc115811727a6003c2b287dd160e4e2c567829f0eca4014271867b073a014c7328451023a07b41a98021274230e41dc8c5518ce0fa44604c678d0a19ec2f64c5599ea35cc5a98c671aae154419888aa987346c459ed099219608147ae4765855e08ac08b82c5159e2c1c3ee800f0aca149c3588839105220ac2d285a90b4e1fd42e1839d09c219ec25a8e6505c24e746338da116a60cc43b24acf959e08aa583ccb9001e08ac15781170e8a2b3c4df81450aca36b45838d49200a138c254839d1c761fcc3fe872723be1c6c59e9163162e1efc61c4b3d98aa497459e87651af935262d0800e98d32d8c63a83311a912c1e007822b159e0abc4df8117058a4f4c2b28c69200a138c33d8685096a0e7402983b9279e38ec8d8939d0ffa0fbc38d873f185e1efc5834cb9855e08ac08b8acf001e26fc3ee874502ae05142b286cb0dce18a4827856f0b121224866900509c60ee4976873f1d1232e2866d04f0b36003a744cd791b023a24254854527da31d2827c6cb001e159437386290b460abc1158acf137e36b4634c22b159e0abc08b874502ee0b1400789bf1af21f740a285651b02413c49183c7095219ec34284631cca109c8dc833905c217b4634504f855e003c1158acf137e045c3a28d8102ee0b142938d790fba05142b286cb023a07b401781cf03a60c8c19c82e50d164e7425484cb08c6109c634cc691d131b5c6a4cb631b5e4fa463a4c6998d215249f68af2959f003c56786eb19f30abc670c11727bd2b3e15781170e8a055c567800f0aca1b2c373862919c2401427185a3096a0f1c2c493cb0192073c99e4ce1855e045c162800f167714a4183422b994608aa151c125205d08ae15782a3045634cc00786ef281e4ad45ae8c6f06624cac6bd9389264108ae151822b1676003c377940f19c2433430586c50d1e0cc467c8d490a9e14ec41b8d778d2e33626a4c33119c633e6305855b2575338600786ef281e182c6278c3b0956156c7444b3ba27608aa586c6a50bd120d63628d3285471f7411582a3161a4cac8279159106a33e45ac8d491aed20d659d88351a012cee6708b3b06624aea8acd38b22b24b44866cb3f106a2c62827cc5718de20d461d4b0da7160a8c9a2925e854749b458693a105452c3697f904f1b564bfc8278b6125fe413c347800f161a0cc437b8d7f219a4c82827d04f22b32d749c59158a09f4e2c00792d1167e12b499c839d0d6220a43ea904ea5ff4e8463751d38956474a968c33128320a1410692d1282d49b69d08d32a4bf2c9c6228d3722b30cc4347926ca277344c34b886a84570abc1154e0187523802866c39d209f1d142b28145104a109c0bb8462998b331402a47a58dde503a115c22b0f4a413c6d68d81106a340a827c22b1a721e9665187a49a930cc492f47a58f4a1d140ab800f0aca1b2c69f8629159e352409783cd219a34cc99a8d6114622f2409290449a934bfc2c481b30192123499f47a5a19a1e946a48d13106a33626a4c745028a003c2b286cb1a7e18a492384b31a924cac41a89eb209e2e42866c00f1c371bac70d504f896605149de856f25fe50b46424d498b5231145938cd1066210ac8b187d70fb21c9c71d839d0746324c984852d089a106c8dc913a8f4b338c6a38d1b075212ac9958fd3098108ae1158ca30f493296a038540994706d400747a58f4a36b2576c00f12071bbc57647a5801e1b2c6b38d390956240c37787a495db1594730490396c631d41988d7916b61a3c00785651b5e0a146c0854f161a15ec37b87891a920514a02422b801e06d411542a39af6153c699422b84561b2c007856528061f74151854f1a66153c36b86cb001e1594a018d37188a2c9c1428aed18890a8e11586d7001e159436594031af62cfc68d8c571afe0a141518ca71ca61c9c9c742a39afe2cfc62b82850dd615942969225033a06cc2c480c9091a0a8c866862d1aea0b2e350942a8457003c0da8ca30d96003c2b294030fba08ac0078d3305961a8c4818c6f16ba413c65d42cb801e15946999159028a12b436386eb0d1e31bc5ae83310a824c848ef83a70a8a329465d422b8d96003c2b294030fba328ca14822b26ea1a4c35182ca920712b43758565244a15bc0ce8dbd0b1205140bb84850a8a118c48187d6859712b42d486c70dd61a3c2b28c731aca2d8498a8bcd06622c34912857b0db215bc3c484f7059637e29bac6cb001e1594a0187dd194608aca14942b262b31cc5b08cbf209f0cc49df422ba85212b4363800f0d961594a018acf285a502c35086a30c761bac2b2822b16122d5c29692250c5a06740979315209d08ae347822b26ea31aaa05d429001e15948ac8145285612b4a168b09095a50b4a15940aa85b0e9c99c540b895a1b1c3478c3128162c32a15c6eb0a5a1ae2a14c6cb001e1594a018d3728521a84593822b1a5d50a6007856522b20514363868f164e31146898b0d0966502e37b9405a8161522651c00f036a328a90ac0b70b11328e365800f0aca500c65186a11af62cfc6ba822b1afd328e00785650d96500c3ee8d1b18ae501400786cb0aca500c6518b3e994b15bc9124ca3a7160cc46d883a7001e1bac35c852d19463292700c3a71905352694f832498db12b42598d1098d31a3c62f8c7118da31a4115c62d0455) (q (ReplayFast.packedGroup 6 0x18740c285370dce4c4e8ca83f2a5f71c5c78d427384e6089a97cc1cb00cd495617c82f5034a04ba90ac2c301d9393e059921495ff09dc0ff464584f619120eec15525f102560f38e4f012a15ac0258aff03ba020430e927725fe49542e552f98332040292ac6790cfe11841cc936901924be257ecafd16c54816611833b179d393e02581e703ba4d5499f80a09b6b1a3492a4aff83ba18742d785ca8e871d0c32d425da53a1dfa0eec1dd0d9618745c4825583ce003a0eec61d03ba1bbc0f3931283bb0134040825d0452393c6da92771c9e1d84040804d04aa097411481dd079e46541f985ad012a0e748bf92ff268a12a433d939d15fe4bec32d4aff8bc61cfc9ba8afe9fef48147fb4affa7164c446498aff19754d1608682c51bb60c1a0eec25d04520ed406e81dc9c9f097411482550b5a1874026808109f614dc2b483c5076e135c26581dd016202d405980b701be1e1432d86610db6088c9d593e126e200c497f80f70d16376c34985e1268a2f3c6118dad1a06393c6c053458d1a1aac414938b04524ea4535857b0e4b0cb41988bd884bb0134040825d03ce1c946dac3c5076e077405881e324b91f3e8bf92ff26891c966da825d03ce09540268761271e0f3c04a93890ad601c472087cf01921c929c4c25d03ce09543b0938f0cb618dc1f59388a71f0e249c4c73f16111c961f592bc84bb09542d6861d009a0e74040808909f614dc1e283b70996079c0ee80b101be198436d92ff0d161a4c5b186ab10521c945a48b5d16322cfc215825ca6e300ac90543ed8d4a4aec34542558c3a095411483ed0dde4c4e33092ef26254d1608682c487db0954114804d268a14dc3b0938901be0a7405080c9076a0fb49b8538984aa08a402693450a6e1d8432d871701420ed43a193718e7e46549b85375865a0cc45e853718452324ca088cbb196a32b466085550d8a183c34a9360a68b0f140ee933f81be4cf638b865aa6730cec60f53218c3608f298ac38925fd2f769e093b88a3b14745ee5311a82a4eba901c2f91d4703ec3454aff8c1e36c257ecdad041e308a12ac04d0ec218740f3825501be028414e845b018a11e45c481c095f344dc751914484ab196c57c848704a92be630e81e70cc21bbc371865b009a1d840408c390e2e02841e283b522fe1d0c08685350a2e480c39f814515fe2bec57c931115f94c260868030a5ff0ac4159803091331a349e48898a5770adc95d45178a2e1442968cb49167e15c459952bb857200c295ac6450cb54ace8608f3b040a425294fcf0309e23d3a863d02709e2431a901d3b10e82480a904d20900cd4a6e8599117062a41fa901c0c50c8909762ab920304b922fe2ab88bea4db33ac2158d6ca4071154249860d19753b2619d832b240524ee4a28ec91275497e79790bb040a424a92ec56922aa00c408784dc971315945c44511998234e42888d8ea40b40e409a8f38990f46346435175942a45662b88a0aa2a31a9c3455089830a1b9a810c09b10a534fe2b28d3e81e703cc07a868a9c6f408416690889ae70ae417a4d5f8ad62032651cbcd06763082634c61326c12c6e35687a78d2e1a546ad434b86961e9a517c565105927f650a8519194d27be9959344932727bc280851b13f91f76009802300be01941ea84208f4b328c00787a5045613ec0078b1b18aa1f745178993045528be11584fb1ae61f7458d800f18aa0ad44df8a2f1abd1f766b98b1b18d2003c11584fb18aa1f7415a93d30aca045c162900509c619ec34284b5073a0f1c9e784511bfa4e7434b8d5a98d32c6c3ee8d73056a26fc6344b1b84562c6c7329150963735cc3ee822b22a22c6c71b851b27160ad451a851b138a4b442a78a149c6f34dc6228285066238dc9ff87fd041a1c6c94f8844a2a335cc3ee915104553416244842293df27bc2878d04a2a313ec007915122b22d8a21bc4372339456627d800f22a235e43478c751b5e34e41988d810a9e45d28a8c6eb23f143362338437903a10dc8d149939976148c5184517a19a145c28d8992a19b2be42918996a09f413c28b851b13a9413e647852313ed3996699851b146127b6732904f0a2e148c4f6504f9cca324c28d89ca9ccb14042858c9296372c6c280851b13312c6e58d850f132d35f6732904f1af932668668a310a32140c64c50cd9a1a27dc2868c8e9d133a2482789db09fe282a827c5190a06327a744cc931a2614344fd4e659a2227e42868c909afb276427f8a089ae708ac27d82af001e15940d68dbd02ee35cc06485890b461b8440e84669ae70d7c6abc841108935266138b77024a26ea65cc42325364642633c6971ac9317e34c8bcc98ab15941dc920509c612d462a86e1030211aa62ac5650b4606048d184629873004444044a58c96129259dd2f708392c1e05a80b306bd2b3e1c483ee8ecb121c9b8422b801e06d4157822b022e1d140ab800f0aca1b2c3b286ef281e1b9c9768c390456045c00787650dde503c5838acf248e15942938b3b055e19ec73283390d6220e441985a90e3631bc6fc8b5c960f08ac00787650dde503c36585650dce0abc08b874502ae4bb45838c39a00a19ec959915106b6108a583c22b022e1d94567800f0dde503c92385650a4e2c1c59dcef909c12c1e00782af0dde503c4df867b1cca0ce49c58c750d1e36045b18d030aa2317a567c6cb001e) (ReplayFast.packedGroup 6 0xbe40d29203025d08d61968234a8a7301c8de5451843a0ca23bec0190ef9513e1988364a89b00bc0fe544b892a19429f1c567078a136a707c48d1c1d4f769ee85c285ab07d416a474980ae1d2277ec28916451d2602c805d1df910ce2b493e281b70e0c21987490755010602080daa8934be41c58066a88f014426d5445896639626acc6990d5934b62b484e09453356451485031a59418e03e807b20c5510e13a8226a7731a740fa93b8a883159c271543f8746398aa1ec6910aba15ea9ddd3bb0ca150ee1028f94a873081480a543784f61902a1ac02907a1151e2a8854688ef098c38e4385870a11dc1f05433806a01baa17c017285d0c6e155831a834f069c098543180fa01ec7bd542f805a0f42869d08d059a434a138c6250b9507560ea827103f950a60cc93b0a84b03840e05419826204b4059801700e9120e241839102a1505e08e9415855a0bfc02782c4a7d70e2c9f5541184f2080aa05c1a50261501e1a5884518060df2a02c51b0aba4d829ffc571182d11be23784a2a7db156444f52b98ac21bbc8564e258602371a5a3c6110d1e38943348667239d2c9608b91fa963b1f1c38d92b906d5265e58e899d0a26265a4d2cb25168e14544d24b1d8a42146c58e49bf855a26fa9f4c56708d54f8e8aa84daa7a70bfc8fd53d1865e15ea9e7c0530a3938fe3478e3e864f0cbc6f140f780c20c9c07b8030a797174c87442e99b2e185c67d421b8436003a0ebc61f0c4e0a7a083c1d702a2457401782e9040100de01b81068f434b643d053c1877e189472350e7a1ce13c481750b78aae42da9dfc14909d90b5615582d4a77b0efc75451a9a352398a9afc5550a264d7a9ddc2db0d591c1e38386aaa7730aac19d82d4a76f049480c53af8d4a39f29d5c61d271f0efc723536d86664db2912c5632449387e2a68e1e9abf026c6af45ff8c1617fa552c56728492a3e5528a8ea7131ba4436537581de38f29a6d1b900cd38160178e04823f016408f446585760c8a231c4650dca118a99dc68f2675388e3478e22a667154429d52ab80a2470408d52818fea170a939c2892301482615982c49187230c356474b8aa612b408284c30e963b72707c26f1c1d48167f88f2b026a40ba8bdc0c5018e1902866c081010e11a276dcedb1eb9413e6b08d8b0ae235ea3d6c67b0cfa040200ec083010a02e405d87ad0039036e06d80a08007034400148e38a1e148c47145e18bc21a2a78ac6a50bd902560f380949cef155c8bd4deb887e019a473c0f5030d238605a92288f9f065c90547438572482a288d20518e90a4e3bf806683d300c40ac8326814707ac3e740959bd61d0c27d81e926aa014c04a81e3022e13743fb867b1cee455204ac1e90e8613ec6f580a3012a4aac9aa861d00a616b4481829317120f3c6d9916125aa019c014838911820d6413d8ed087bb0ab46ef41e98e8613ec6f5861d03d2045c26e868117124a04939801111ce141c47041e98e8613ec6f580950c3a07a495582938dde43342d141e98e86028c04a861d07ba14443778903171207ac99991b100ce0c440f4829306850f763a180a3012a187495586ef12062e2400381eb2666413c8d8920900ce0f741888bef085e07a42fd82931e294aae8ca8742a33b0bac3454235841e08d23a1c61d0e861bbc0518095269a070c8ce83b52556072a9a6c61d0e86240c37780a3012a2e2499980670f0a07a4039834305260c42989c3db1acd4abe1e2846a9d171b1c3648c088e871d0c0518deb012a045c0c381971d164a066f581170fee4a0485283cb03c614d492e5281a14a138491ac4b722fd42961db84b509c124ce041808506511d0e6f580950c3a24cc852923508ce1d0a91ac2c30a6f14dc87c4743812a24cc0f591b1001e187429b928126aa172c2d792351eba1d0c76d8b08a50302546f58187032e003c8e0920aa14b1874940934d21494a066d985af087d493605780b903811476043851ca47b05640868186a46b432c7e6822d17de42ca911c5550b2d47ce05780bb0539435607281c0a14b072c2d783b50b9541ae21a85ea830b03240c2421f84d2087a6f5c6e307ae1594499c0a301ca0d040e04793808e46c23b2c2c321f1145e140820a8683031491e425d86562b8a0f4c7851bd506c638b87ba830b02dc14e40a3836a1bc41b180950c3a191c05185691cc21b9c0c28229052e493412881e903c2019c98b8227276e49c48d884272372498494e928104a610bc9058343061a11042c2847f1c5e4abc12b876c830b1bc430e85690dce1a040d881ab00e60c440c283430526019c499825c852748d4911822d06810616378861d0526490c03387650cad00f601e879281471bc404a861d0146398437381e70a6e061497683f306860c4428b822d06822fbe0e78224830b10c498940a3812a18749ba80a3052e0784128822704ea47ca051c0a302671874378866081474dd429b92ed02f2060c0d5856b0a960594703837506e64e2c09982c523f60acc05141338a2e14449e88bef0309028e97281331e5641ac84790a51fe24354817813501454dd60bc8183268a4dc615782c4a68b0dbc0fb4bef865a1a3413e904f27c6083c8b64185830a2fba99fc1a1241514761c58030830b144c28e4095812a1bc499f81b503094cfe30e8569022e1b9c34084e103d60f140f393bb0141061604a86f10ec2))) (q (ReplayFast.packedGroup 6 0x1b4206840f0bae0e7c1d284971f2d13d625994450fae1f5439987e909ea361c24985948f5f13ec50a9175145612cca22937909e9113e70f93cd09a6159c2b0854b0dca113c50e84931c8e28548ba8a27074632a2227c60d09f6391c8a9926d1b0a0e8c3d7844f08aa12540458d8d169248c6a7381bc8f5f16a43d78727287d454e24991531ae216a41d1806d08224f9c7315153885615c491891529c3f35dc9e685670ac213ec6c58cfd1af636b42958cbb146235842498571096616543f487eb0faa1ccc27691d5028a05245e48c1f1bc74adc0de4d778ac235dc6c58d7b1462378c3f5882b22be35826f1c4fb27fe35826bbd3cd2716159c6f18e1f1aee13ec35585610ace49b49c58e1f19c613ec41886f927fe336270fc42b142a10ac30685610ace49b426a84fb1c3e2ec49e98c57066639dc6a34e1f8856152c30685610ace49b434c90e526c220a441894fb0fea1be46b885970b524a4a6f1c5610ace4f34a7e860d2716152c27d8de31a9a1a5c9b08561066a2d240f3941b1b09378e9c593cd1bc6285470f8a0a9bc715842b394fd0c1a13542a586e30dca13eca7f8d471bc60ccc19a8c4f16664f4c0f38bad281a35526f1c68d0a7a378c9b0863329ea19a42fe92c71ac954062b08534a9ff183434b8e1f29fe506c6b854ffa9f639daa7ecce319d6387c66c54fb866a53e60f38b3ea79b2afc2b093cd158a159c5448aad08562ad470f8aa2a79b159c5448aad0856158455a854b09f614ac54093cd15451e363c686baa9ef4bfc97c868aa9eb12644318cd8a96719dca59535ba6b6170a8e2c611238953ce0178224a9e3144c9b054ef89321932a01c567280553b630f86ef22cd38fe3058e3e91870cec46154eb8d5a0a2497e54e98eb6081aa73c6f10c420a5c33054e58752398aa71c3c711ed53863379170a9bf1b8c23554dd86ce1c6c2af8582a9b71ac409e87391061536630c85bf29af4b743fe54d58ff619242064315a1b242a418a906ea9a71a5c6a354d180da3cba267c2ad05fe4f4c1be82f5009e133aa67c38b03953ac62ae8eb0a40b0a14a274fdb8aba29ea758c105157138367588fdb0a3614846834485810e121470651878dc20df27edceb11a963ac428a8d109df715c46b249ff93fe286c4fc84fd14111d0e15a87429de748147798fdb02763bea779c139026e3bca4ffd18713fe27c28c3c513230d161e8da8586a147083c1ed90a2a0a341447b081352019533606281fea9970a5c1be4f4b9e8a10147a54ca98aa218342158ca9288952e603194b8a8830ee4a2054c9877e137c3428ea8a98f0e742e154c589560ea42ad84c0a9870cc499d54c1802e04349f04a95952a15742ac8d20a97f00c48aa83b31a5952f6313800ea043189c8104e418d0e19e417a471d88e6065438e4e1384f6384a06fc0df0096028494c856b1c8226d415054bb847e0a7aa5cc1cd1bc152de1c483eaa96b0afc6f054b38c4e20b2a55c269295507660ec81fe868f0dcc1af4047808e464207ec0fd01fe17920a5c14b068d52c619282268bcb17742f2868a8bc3176c2f0528788ea099c943519d857203ec8ce54af8dca1982a56c56109c152ae11f82a0a953122c0a854a781ca0712751c0f91d45529603e825f250d37863a68de0a8af02d405b8642a52f066c762427584ea4a5a741c2691d053d5624294569e8b3d547a283ff22493d561fb83fb1ea9528e8fd94a1809e046aa4fc9e5150a3374664874b17d1527630c86171631526e6358c1b06762f129a3cbbf18ca0cec60a500795ea2b6419d8ae29fff26cc9a389c4934b455c5df4997932e26927b5c56b08c137ce6f98ffe9ed33da480384491ed53da622684451ed1036e22280daa933014c1ea446f888a11ba97ad2f5094550ee19481a106453bb67d6943b1dd93bde7f68ef7040a3fa2a4bcb9f17ea0cec622549598022eb419d8c4ea92730c4199832b14b12bde30b8af6947f0cc41998a3ea9230ffc1fb8f469b6736cc1e6548f8856022c7e154138aae504aa46c4990b2d522e2558501098524be311892e8c6b15f431a816ea3bb12b408284c28633455c8ee83189193021c04080850106022c7cf8f7b085605244644dcd8dde3732497c567078a433247dc5610a4e301247cc92f11f6153447c492f8aa2155c49753198a4e40122a1c42b0c1a4c642a15489810e02041dd8462a90f187c32b5485860a2252a41c0af038152063139178a8e719f434385e69bdb18546f64fef826a3fba712c6a3017602bc04080851c4a0c0415294730d7551fe05781b8a8fb02e405781c10aca1fda0dfc0b9015e06faa3bc0bb017251daa3dc4b30a891ea604280830f5151e6a38863ea8ef51c41ae4ed39da6195aa3ac4d707a551ce3708250a8e3021404187669b8b14ac6e24e1d895219cc70e8d2ca8df188c2e5546d8c4236e2a35c6c50c1a157c2bd4a95952a15545594c51955a15646b64a6994d215642a98c50a8d31b143049360a8cf0cd42ac857aa8cb168c3728656a7eb1844327516f8c3208f49fa85bc9bff45bc2e046758c2237fa22bc61708ae19d42e15237a46e16f2a31c6110c2633526fbc60b1bed230e34c88c29c1f383c32b54618a3628028bad1751439517e35282fc8bab1a742ea4659a822427432c545da4c610eaa2dd09320660b3486c545986761b241959180a8af0e5c0e5545585ea) (q (ReplayFast.packedGroup 6 0x2fc05892771c62070281bd0d3206d42b62b090acaa3715842d1464d8c1218b43264e878a5a3a1a81cc4e720714fee02893faa8e71a5c34c88a49d770cb41978a489d6f3adc7ac8ebb22613956343867d0d061a242f68e5528e5524602988009d6f3adca488f4e949b2b1c19a8a4caa330eeca374dc1877e14ac35c86e10dc63702a8bc65903ea3c4a408d3a71022193aa8ac56909c52d9e33c867b0a562d9a4a4c613129147f604191fcaa27158425c55118e2608d289ad129226a0fdc8a14f8780f201fc7c347438e86543e191920aa2cb45941d2550d96c20a046394b5f85020a245af550b8d1e1a44693547d8d2e51f2a84c07d00f201fc7cf55078c420a32a7fc527250b15842715115a2aa1382886c38108fd411e09084e093ff38344ff44e7a08e13c4273910aa08f4434274911488ff017423f928487bb0e5c1ee49318d0a53fa3dac9310f6a3dd42269046a9f7189c0e154f5833a168aa67c5510b5618b42a154358c2e46aa9e5c6c918454a7e790864b1eb13fbe94f8f5e86e30dc43c24f259fde3c929b6d4f514c142c62b88c9e9757157c2ad8a76972743fc9e5909293632e4c5d589b10a0226aa5d5c5030a362eaa5c9c9a91726143c5ce4fcba1623f2c11690c8a3870d649da8dbc9f3b4dc48fd83589b2f01f403c8f9c96d74db42ac8b6a96b7156c1d492a329c918d6199863489cb13942739036969f19f434385e8962f2c5c678861b169d2c5e30c8617162d13fe5ad8b4f0c1e365a205c4ff23861e8420548fd8c2e23f29fbc48700151cc634786110e611c26a7d8709277137de3478df6a517184496346518932194200ac015286917562d585d49fbb121ca674ef59dea04e47ee435d86ba09b4945416783c24fda001c167000553d6a7a8a72aa0b15643a7550386761d3aa7fc1011e3953f66d7828918e953ee19d831aa9eb0cec52a42b98d0e0ae49fb54b38076034404854438c1633f2840d0811446182c51650818c221824510425f84c6097c84041db8d0e19f4341868903b6467ca2185e8a8fb1a645d654458ace1ecaa19c69f179d4c7e30b931ea3bb153c8ee41218ad20482a18c30528f908d63078234a85b1544a2247a58b721e92115c5b9045531562938c549077156441d4003831a000a0d1c083034550862b194b2a3df09148f753e58ace50826e2c5671b891f9630f87e4a74b033ca1952bf890e45f200ec02900394af630f92bea44b1bac91240498302012204fc175013d480e03c94309c0b00a47024c698d2a31a229cc6910a71198e3638662a39b0ae490151218c1650b288fc61b27c93d2e35085e896f7156c5bd4a138c2a4e9240bd1cd1425068e0d18816803b005400e4d7d93da35f2229c55708a535ae15b8d6a9e930e241c984e09e8b10d4233482181ba2082380c0dd0e01037e12580de88b701341c5845b07a13d0e31b83e925793cfe79f8f4508020ff41fc8f429e7f3d2c79f840708063d2279fd11f08123cfa7a5cf4b224153be2b085290dd6168aa6dc115021e3c72a6bc62307761182985c6ef261509de13b8202a8a7155c1d4851328a5532e29091c72401490692086b0a91b155ca4647ef8c421fbaa1fc33b0fa54cb6007862726594ac609294da8d3b1504958831a85ab1a7416a52cd8de20a6c1eb4ee5a59a3b92975d43f07464baaa3ac6a1249639d413c88e8a6bf1a5c9af541b884a1da42114587833a161aa06d4d7213d4f9e30994ee9d5b145475647d385561f4a55cc69115714f462a98149194919b633686aca63f156c98f4eb18d223ac29e6c1250a063f7a9c9c1050e0d4de63138e60a6e70cd430a853aa62b143c1515273866649ca963c3330a754a4e1e29354a25b0e749aa4f4b9e9644b28b5c6f12995383e6bf81491585341e6d38daf0c5a36b211ec3350116157c8b5823c991b1a3c3488c8c992b0eec7544c8b9a26146c5054c879c1e19824f8cc87192a322c4f8850d1a0d49b6028947485b3049416c41d985ee0be413b81d8a46b0754422832904ee454e0d0835ea16b0d6485a50418a5246da7cbc289217517f625a923482fb10ac0be85fc903f1b24155881e9e8339042f44e1f8a0e3b926f1c4fd298935de6608cad0a0e327a52bc2ad0d1528f625586970e0d195632a86530dcd28ee52b8a3d065628ea52bc331065a295a654c335065e2b824a1c06526291fae7a184471e811ed649890408f5f1fb41f54767803200ac08d4735816a1ed2399c113021a3c72398c6c927a11a6e0e584628baf1bcc7304595867630c2085c4bf021515de02785758096061a27ac6c70aa618442074497855a0f749b9444f8c2e18346cc440f865e2dac76e43a581e2057204fc0f1032e0572024c0dd0092027a090cd770242359c26a8561037a1b8c182839f858a19f435d41219aee13542b3856109f604846718d0319d612cc2b889eb19422e448ea87330fd64ffa090c5611c3e35dc090839f08560e946c78863146d0e962958cad10c6276a1cfd3931b01048670f93cd09aa15842a584fb07ea113c3d78535024235b42498ca1176204941cf830503790e7e162902d056604b2090c60d085612cc27a85710aee15d46c385ab07b61a6c0908549028a05246078de31772049427c87cb100a180c106876684c31fb41f741218d360f6c2d58947128618343eb87d90e621ccc39a863309f217f4301812104c2) (ReplayFast.packedGroup 6 0x4c7c8de4861873a39223eec51b0fb9217604d8d5f030e109c9ca485b8a9e3f6a39ec51b1d6105a62b88dd502d21cf2406c80d1d7d16ee40f85bb00a9216634c88aa901b54443fe47eba64a09423eed31f24a505ce04581728e3f1b1465d4715993e143c4ed4675992238046584579a9ca1994a62447d843a15ac04d847d071a0e5c406447d802207a4018832111cd0dde31181c285b7187c0e14193832e05d40dc410987661dd2061c321247d03061b99296817f00440899308816307e458640638d560b6c4a4406181de04ba011cea3025d004e3f58ee68023008c0098305002223cc0098e9900c2004c05880630a5a24ec74340638046004c44a80631242423a030c0bf00c2217205fc0131d3222e2030c1250026008c44a895d00c6018475940b18182008c27d801301861bb435e867d058a251405f80b110ba145428481bb022e2432061c013060a008a060c02300260c1427d91b7002501962ac8b4680bf143c958403b8cce19c438340218c46084a00fc617119d004e93b885d007624a400f89450042141c009805f00ca14c44538061024a40bc23e819280cb02fc05885690375017e70f88310df2209c3e485070ae212cc90091d526be21842b488a0807724a4010801f128a008c06180bf00c6018402f885b116e049449a85810ae23c048189017040a0dd48124021925225d401182ff275e4f4c009801f128a141c081895d1cbe20a496c8dd11236135426c8064802700ec01180c122c2018c02f80130042497c0f6824d0fc10306011916110e600ec0f380c080cb019402f841c80771f7400f802322c202fc058806300c2017c009802110f60bfc1bb82c31dee22040f6886704524f1c1ce86750af206ec1bc81650f063bb401d80d1011a1c5438f810901d23c0c42ac205203119d642d885510b251cc33a4881877e4f1a439c6f110dd0dde011916100ca017c009802106ee220420f486780461bc48b0801300423b3c0f647dd90ba246c00f89750fba25142aa8521004622e4433859312de040c9e9486780460194030853112520bfc87347dd803e25144ba852122ae20a496c89450aaa019402f8531125210741ce83568247187c4da401f803e048ca7380228247048c2cf887a8247007c01186f322c2004c010890e803f008c09182ff00461bcc8b0806300be030400f86e7053b093492f401f8046048c00f80130ac2159408d93d28183030405882a10539048e09188b8895f146c0828b5a853b018c02f925e82472174091856f10f613ec29389750d32455c41387c91252474c48d41238246008c37984af0fba0a74493419380c2017c0c98efe8fbb008c030805f1252143c0928eff06ea064a257c12309f6149c257915710524b643ee890d004606d443391dd123d1f76092802300ca018c030805f20323fbc1028375204d12be0918927024a149c48c802300c6018400f80130fba12bc0da8873023622960828fd48fbb149c48c802300c2017c00f8013036a21cc08d81051ddd12be293891900460184102847d05863f640da810510e511f61ba80228247018443d885d0b36048c23e8926824713ec8ab852707ea0184091847d824a40ca091c8310e7220a496c858b00ca018448684af0fba048c23e902b059a2292091c12302791f760118105036a219a23ec58b0046007c009847d0fba3fca452c023206e0dcc73944af80ca018c030805f202642347889091024604d423ec47d095d22061df824d03d91f7e25591208a7312ac29c47dd836a046a1abc5031d350a7601181b510e6018400f8013215a246442d811b020a4f320c9c06300c250e4811402390ba0d5c06080b100c6017c011829d05863bdc2bc81930046004446b828110f622020c9c7dd06ae008c02f8021002607b4746916100ca167c0c9841f0b921b9a3eec05f01620304011829d00c60d5c1618ef710ba235c61c82810af11e8e8e485290cf64012011c0c10046458405f8ec48047008c310828d1d19008e1ab801122c202fc058806500be008c3d188ef1d1a06e42b2842303261b9a3d1c8d70512018c02f80c101620a9442e8357058615e477b402380c6017c06080b1054a21741ab88d70dc21b94312862705863bdc0118951051215e2011c3570586217400888d70f460a2447789611d7e17dc417802312da457c4924023804619ec35a84dd0fb91e8e02f80c101620a940318ef710ba15e6030805f1e4204d481340238046004c35c852b114913161578dbc821314c425d8108895f3b2c2bc87df25061e8c1ef84af0989244e08b951492231a54304862d0cd9233e363933289cf139c81d48b18c4a34fa452c3d5278d226e30b94529107185c2d391a890f7019402f842286af2174869897510f60b1c05f80b103720d5c0ba88d701820d7c0fb88cf024a24a243dc0bf016206e41ab818102060704a9090d311ae018c030887b05e639f49d783390d26220c28d850f1219220e355882910664b6438d83671bf21b5436b88830d5e522c48f48839226220c97881e7122121ee8b09473114a22844d886ab095620a441992d90e36522c262855b073a226ca7d94ed10f63cc44584357a6e247ec45c88d721a602fc060835712ea017c4678f25024a5252467ce2d119d548693b80bf0162018402f81c10372149c08b8ef2aa3f045c4568d2ca06f01940318061206d547635086bca1a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c5f4517fa87245fa9bacb971a4a2c7c7788c3e99eb183c67a4e598d0e0ac41598d0b926a3aa266ec4ad1cb12ed66858cdd14d92e665da851317313b961578ee4972b012c9ba4645a36a19125c5c33515c52e1e08b951f058a0f041d7894896cb30ec19d8bec95932b245c5855b17292b262ab8555170d1c9605f894905890976392825d15e92b1e564833106562b1a564cb65065a2b228abc33322ad0a36377828d25de476a8abc3311495454e3058b5c9777455c419871b10523a2c1b294292986401a569cbbb15a2182c5694bbb8c1e18645dd4d579aae454c3a255018c1e3662a7bc2c5245a52829f7d3ef123553769c08ab0a9b70ea461d54bf8d8a2afaa5acc350abe29b25a9c61b0c1a2d4a312c569022e429431284dca95f20a438f8cad1502519c58447b18c4e1ec2707ce0f18414f662d693d8a90f03c46de5473954e15445424cdd866a2bba582c55319b92c0e5818cb70c1e2c12581c6090c2a2c0a1a6c0c5069a355aa37c5330e7d51861e7945387121cfaa23c6ef10d950e6195833115b950a66328d9916a2305418cc20f0631504e2a78baea80f2d1c2f453e389be540400853338b8e4cca1dac3b528dd4f7e079811aa79f0e249ce4da1a79e36829dac3b727694f661e2946ea79f182430a8b52a79b28b430789a29a3f1b146d14ce799ce347c2ab8ccc99cf15546734625896e24820b3c62502cd16c606280b30541076633c86870cfe1a140ec80ef025e03140d285b0a78f03941504da19b42183c5aa53b58b5a0f2c8ec53af83f619029cad03b09c14e4e9768424a367088413491b29c8352a432b45b18b6207fc720537f8d922fd231cc6a50c7207ec2f45375813a4a6499e535f8906118a999c4cb0d151d760d0875ca5534aa4128532982222482986c22104d219826dfc3c51b7e4f8a34dc69b261a118a984c5711b0d4aee09782f692331b2c48c5037a06e51846844d0b86620ccc52249f5a576342c28789f4a5ff1b2ca7652bb8a3614045014421a5da10828bfcaef065a2f4a56dc3af12a128ee51d917f065e0cd456d52b1805e006c0f6529796ae0cb460d5277a6ea0bca92ed1b705f10a6e14d8660a4b71a94873c2ff282a505c87381eca4a707e48ec521ba08e137a8fed1b9083d476648f83eca3ab0f04212804309c5474e976841e889f113c67951c3847e0c8a1aad2ed08450d4e1a983550195249e00d8926a37b1eac0fb51b7855a0b8c994812ea3531a142d9903b09b92f7e287852317bd40ee08c903aa34b15a43428c3909b944962b086850b6644941e88dc891e70ad44798324a2ff0ccc51d51618e8210ea8adc6ef290d455619991a4a24b511c26e5121a95e168a88ac523193d322e64585010a1e27ea483c9071a9a148450549078a0e241a873c02b056e405e17a901705f143760788160a1a7120c20f508f856a0d2492d92b6a11b0bfc5924faf8d923eba11ec61b047940ee08880309d6312ac75850378a1e14044f94f418d4a09b41378f40a04b07e478a501786a204ba7f9c61328253ace3628d9898f703bc17c4bab866650f253dc0f10235258663d8eb314f5226e44d8bab18ed0d2e1a589609fb7146c9c94fd98752170a7eac19b243606ea7d9c335267516ee25685ba9f5f0cb499d4f1d89f6377608b8ddd200932266608bd1970a1a6465989db193e32ec287940896ef377426e485d8ad6217242dc85b14ee15742a98c888b2b3c445bb8f110b2a2f42788cbe506762e12780c4d50589399e733942c9dff50bc0084cb199622462777c7ef001d3b9e029891e9dcb37543a248d78a0e235a0b8c1710a911f363e6943e9d9b247c26e4c7b8aa6157c63d4eb38aa229d2751c10129c600c274cc4e11d1b12dc25a81e51d0f077c0184e7da85e2b92739c199026139b605b80c70371398e2b484dd096e1f3a72fce5f1cc6111c2228fae9cc7436c2268fb08027004c7668445089a3ba272fcfb321da112486e47cf8f9e061a72dc5352a2925be2b4809b030e05643fb81e503be25ba658c4fb022e545480280531cb5325e65889d10a1e325a716c11726e1387e2878c788fa70cec73687d29c2707e49ce4e0583364ec2700c7ab285137866ec94289bbb045c34493de9bab48b40ae4d5fa13e0a043fe86ff229d00460089114995700448fe4931802224c2643c0112385059e00881668573004415c45fd802217f261cc01129b5300e0088c86890b00442424b4780223c72399c0110e652bde00894f6892f004424b4ae58022378251fc011296926d600893ce92eb0044709496f802252fa4b6c01126fd0fb600883ec921700444854433802210ca4b0c01127b12576008940683d300440f4451d80221472051c01101450d2e008834a92a3004492e494980224bfa4a2c011257524ee00893b4926b00446ee470d80221c32494c0111805249e0088e048483004412048238022208a460c0111181249600891d8924300448bf40cb8022032a018c0110061247e0089154923700448ad49198c7a08aa487c289121b0ccc1b548f38f560bda477c33329b9239e183937091af15c47724873997a320c33a8873195520de34b8501106d22e651f8a63066a2b9245bd3790f49229e1d48a7486af1fec36183569143186457b489b8aba156c53a489785c6502a440c2ad0f5d21ee2ad83a9113619a433588971cc521ce24c912490cf) (ReplayFast.packedGroup 6 0x1b4a0c8f2e877b06f41de8be9144d14de42681172a3e52440f29371058a3afc4db89431caa4ee450f43bd8d520c1c68485372afa1a6435588290fea30d435481731a1255f41838be91826493472483ad077a077c3924c138d521b14183901d182622d467984991b09304e34c86ab10621ce441492d919ce36d41958c132a524dc2684c3070ad2045c31290431bc2321e7979033026a3fd261acebf1de12ed62b5809b166f079491e8e492042077c28e4aa797a201b48218f2e94f718743658dcd051b078c157937114f64d920b9c17303ce18741468aa7037929ee0f58a7a963f0edc4a44aa782e61aa404a81730c3a1aa41838aa715bb3a845c44aa78d520c1c312853121f123be1da948901451c8608a810f12150c660ac819b190d05ce34c86a9060e2fa435588330e360c644778d0902e631944618adc82e72ed434c86ab10521c84157937125fe1d140278103028a3eec42283391cd62ed45368aef296a05cc61a48ef86321a643548be90d5620a496c86c5060e188459b8d090dde2c7c4778bd3154e152c2b188590c1a527a553c6210dce0d649a38e9491df1a349b892ff03ca040c08d80f103ee0ce44778ecb154e2a461998e6a91df1b14548934311de3322684c3190379314e90c81d510892cde31086990d521aac41492d9060e29b44e081bd163e30fc8ee8c52963f15846e695772af63a7218cc6990d522fa435588290ef21b14183957d1a1252447788b1f1d4245fc3628b8929da181c42c8bf106324dd42ad8b10963f524434c86ab10524b649b88aed25fe040c3038d171bde2c7c7658b369de31a6435588330e3620a43bc800f2a4a3bc4ab78add8f7e2b72684cbe90d5255f445f8d09060e0d649a390d89a131aa418381e526e2077c0868d092443392428e90209a131aa4183862112061a6435588310e7220a496c9371021a040c3548531025a40bc9108b8d2916342245fc6990d521aac419871b10621be441487f5060e213408b8ce12a3e18940f293710d0625241ce83b317a24d1c31e88bf06cd524608b94912a3d55f65f48c64aaf7106407655798ab236d2abbcdcd0d0203b427082dd254955d6516810515794e0e34c86ab10661c6c6d58f3116b900ee082855d007650f266fd38319bd21ee43d8c10aae7154c2a88a88aae318249635529820654a2ab7c3190676438c5a04ef1933e3bc44db4d919b220f6c657556d824a55a2ab5c735104555a6739904caa170ccc1988a3897f72cb47788bfaa9c7183ca334fb38d8a2bac5338c4b1f66154c62354658d12538a7a0c26b1e813bbe3658eee92df045c4b747d386561f4a384c32b0e1122de2b588b6a8671a5ca194b878cce51922fec84d0bf918964268b868343213431240b18b6a02c2061c1a1018553c63088ebc876b16bc1da4f8780f63e1aa70c68d2a154f9625a93e4918f155446353d18d924f42207c6c9081d230e19588c29c4b1554a78495d9d4a38920bed47112b9042e306817c807f00fc0854e3f8d8a38faa32c6cd29c1150e2a8854294531bbca3249f593ea28a201bc13b006d03de9e180f6aacf0b3c6f05563859e40caa04c6ef26dd482687090e907ee43da605c2cf241204b252ecc0b066a0cb452e4c0d865e28e2605cadf065e291a5f4c699281122fe1958c0d1c76302c45f8be8981b0cac60688bf2ab92b9e57395630a1e55964be83351321558e575833514cd21ee19586d70daa3034620887b180e21845f54d09940234245d2556186620cac56f4ae786620ccc4bd850f14852996ab08a65066a2b9aab0c331066629028abd15714e60cd457a555faabe2bc419a8a6eaabf0cc41998a46aabb30dc1958bea98832fcc1958c4097ab55645ea832f14dd556e632832b18295566199832b14b9555e3108dccaaab2adc1998c64aaa70eb40e1555181320144235554f979231bc4618c1eaa9b27fc87c554b9d1636d2935c1e524d55526a9882dc971b48842ad8b8d19aa04944f255479722157c52a5545a98e547aaa1c2c30021550609a904caa7f2adc2a98d709a3b34742ac8a92aa7b34a42ae8ab6a6bb0b0c9ae85c2a7074e0c6c54c5198a215342a98ab4aa77154c45555398a9a156455355378d124f94a71553594a2154c5d754e3856240eca718948aa674ce41b254dd9a1a04944fb4cdf9d162162543ccdf155215445434cdf8aa6157c66f5381a70253742af8ce4aa630f041d7903b123e4c62a97d47d115554b626d84e3096a40eaa95c32d16c1509e19a8ac296b324a4191476b8a4e1dac98a485d873a217252dcabd066a2d62522ca4514b60cd456e4a45865a0cbc5224bd3a84e296c1998bd2aa53342451155279896522c61f4d09827a04946848ecb1a794c6e2d283d926355496007917ea84f0cac1978a6c84ff509c13f4cc393e615744c449dd93ba143c6615523896a24822fec1170bfa34b2a90c527036a3772153c24b054d544607f891b124151ce1f3841e923700bc1c9891aa873079c9bd476b825a0b3c25b9004850f0a1c3b54b05a8e6157c5824dbf8c4636fa5d4cba91526156c5434ba98aba157c66549ad974a143c4d649af9752143c4d754298ac206f2120c2af04812d3e344867d000a2d3a1afc84528760d7aa09c63d060e3a5299bc1590061086e0fb884502ae086c0654241848208fca1d4d17a66e33242a88d16972f504c5cb4bf197e2)) (q (ReplayFast.packedGroup 6 0x51ac7988cd525fe3542258c6a900d213ec08f869906ca1ab441485210a1e0a1c3628069165609fc54d94c30923154c69d436580d2143c143869909f61aa43568829023e3eca19fc9830a022612143c1e7050e0c0e0b98a26850f079c034850f02e63552103c9df0a16271a0f9c9850a1625fa0f8cc8b00d105ce34c886a823f15a408b8b7680d305cc5e4817314621a6435588330e3605cc034811f2abe21f40f8833b03e61efc56f41f382e61a6435588330e3601a408f955f10fa07c419c86a9060e07cc1038a7b2705081e03481bc83e71aa41839371108a013c7dd41f195220d941408a46823f01a443e811f02e65564aa7411f90fa01a434c81730d520c1c9b881e50206047c08d80f103ee0ce45488a930d5e2aa208fc6a9060e01a40f281df03ce51c448f81bd2a922a9a034c17310fa01a408f86990d5620cc38d87bf1d922b7a08fc6a9060e01a451c811f10fa1a6435588330e3605cc00782af18a64dc43a28a6d0206376414f81f106620a1c1408e3683e32c843578b38823f01a443e86990d5620cc38d81730d520c1c51c811f03e207cc1039339050f37e49d68364840f08ac9b881030d5e35ba0f9c6a9060e05cc34c86ab105220cc38d887d00d207cc51c811f0c3e2bb41ac82071712337c3698bbb05022d72103d2d31d2907ce51c81f1023e1c8c92381f316960a046fc833906760c0c60841f384564c7c5898beb067637e20f8cd25164208ac6fc833b17e5047eab0833104562d2a034c1e702e621f43548307050e01a408f81f11a6607cc103833d8c223662103c173050e36aa0f9cd990d32026c31388ef0d5620cc38d88290fea07cc1038dab051254ca103c09b0c4e51c40f281df0e4a170caa983a717a107ce34c8d89051249a20f8c6990d5620ac346901f067a1a6435588291a664c7c67e411f8d520c1c5f4406982e621f434c86ab0d520c1c1958be900d215ac04d811f166e304208fc6a9060e05cc08f809b0c4e0cac36b86d510521fd4603839d038621ec9b88103159216fa08fc09b0ad62cdc62040698d520c1c0b986990d560a1c36a8be910fa0cac36b88330e3620bc3ad811f129a252c6768d25129e36546088289116a4dc45f8849b0922077c08180bf29d6082c383837f03e207cc03484b12489047e36b86d502e61a6435588290fea1aa4183811f263e55749b881030b7e19cc383411f82e61a6435588290daa21f4419871b104e1f24417875b0fea1aa41838915122e31046988ccb26e20a2445a81df017e2fc48a7866d040e082c24d8491092a170c2df837f03e207cc0348673023e443427c8d0c850f05cc35483070c422b2c39c82871b32185c67e809b067e362c46388bf895a35ea143c739159a1aa4183817315961884323887d0d320a1c04d833f11de362a19fc1731a650a1e34c86ab10561a3445f8287067b33b44678d6e850f1a6435588330e3620c437c8829263e339448088ff21c63ab42aa836b0b2e0cfc19e84731c960a1a45fc68d1996233c68c47398d5205cc43e884d0e7222fc563861719f92b36354830702e62b2c43e86990d5620a43fa86d50dae0cac563887b26e2040c6998ac90d5e16fc6b74acb8c4218f448192d306b23a52564c82925b205cc33984c31a652b1e34c86ab10521fd435483072a8a22fa536c61d15b928e61de949091df389433888c690fb05cc6374739822e54dc670417382e626cc0b98a6d11de30d435888330e361ce443e8281121a295243eca39121e2b5239ccc350d6220cc38d87bf02e629b44778c350d520c1c56386b110621ce4414950b0d1a28e4735946b159a21f4146900690fb21f42b383c503d6078c008903b020616bc0a193bd00da2b2a563c6b110661c6c5698ac70502304c4868a50958f4e8456848ef94da05cc3548307186a23bc14f8ac7050242ea563cf9715a923be3548ac70c1e2b4c3068acd11de0252563c6c50d522e5c1de861d15da2b1c6da809511de3a845c48ac8972f1b14a488ad90662304c5cb8db4986b05cc5be4c138c1e4e82536c1e702e629b25f4c62503ca2f448d894d094db1ac441487f51d7e2efa50fc5a90c1620e216bc125028105ce16b81730d520c1c5368a1f03ce304a50fca1f138929b650f81731469287e0b986a9060e29b45f48a1f18270a7c7cb4bf1867e0da25f4c17314da287c14f86a9060e39cc85d9033050204945974a6d82e61aa41838a1f053e29b46394b8d850642ea536ce73217640cc141812515d5287e0f382d693830cb4712476b80da3caa29bc6a9060e0ef6a8f884d076e028a16bc1730d321aac41586c50d1a0b5c5f483bd0a6e42044c489c119864b1a29bc6990d5620cc38d85370d321aac41492d914da30fc082855d2a4d0ef65f482d7077a05cc3b586990d5620cc38d85379b3a0a244868ab685af2fa4abe86990d5620cc38d8a1f05ae556c144934706c90b5e16b957d143e1a6435588330e361aa4183937118260434089828906ca0ce442281cf24423eea16bca1f0a6e2fa4abe8699186a312ca348bf105560cec5c682d698972fa4aad4c35943e14dc5f486991826345ca344c138d520c1c9b881030a6e2fa434c86ab10524b6436b8d292916355250fcbe902e6367229bd57d0d321aac413876f10521fd435483070a6e1aa418381170c4a410c7398c868ed72704354830718961dac0928bd12066) (q (ReplayFast.packedGroup 6 0x327460582a3170504fe0a1828d0a6604fc4c182ff081628dc69c89851ace18242558411024a1daa4c2c1af02611dae8f292a51fbe0414562441194a61044082802112f61b2c5b9440b8a661dac739840a9307050c14689818a6643e23efd3d329461a94079440b8fbe413420581251301102e529840b177910465298411171d2606550840b1aa51f7e4c68a09144a15743ef476b8a6627e4688956d173904fe0a1828d0a6628cc5608d631a6a04145f387c70df61dac17f813e8ed734d45198ac1020a3fc4952876a827f2f2c092813e851b0c141468981112a18ec7f390fe93030a341828ea5181622548cc88c50c7619dc33e82c52086013c08d802d07de22bc1e7802124d922be45790330c5a356c51581251789253e24a92ea882301b4208440b8aba04144a7428d997e34dc2058a9f140e1574082806d051a253c6a8428d860a078c0f3828d165e08945fe81b7041e01cc78b494f874e4a8c729440b958634dc4c18a34828727c44c082ff060a26144a78995130e102c51b81431589253e4f88c9d14fe32444ec8b8317ce0414967440b94362acc4a78be7020a102a4caca9513f234846888b9d093a4fca4c3ca091a96050c550498593e232f45198ac11ac634d44c1c06d020a4b5c5f34981930233044c189810a5e27c4879849d1b1d260e6d789818a5e46624a7ca1b024a2eda4a6cefb1afd1fc606492ac867b31bc19e87f090d30b14027918e85f3177417c485da6e20abc1d2894d1dc91d2e73893f88e630efc0f5938f0dca0b0c42e433d9b5a0c1419e84fb23310cf6182833d23ee302c8178a3125c62f2219ecdab157e0c1444a852d0a563a94605833d03ce078c14682010e96253a19ecd330dda0c1419e873106fa03940dd819703ee260c6b084ab12f6307a398cd3310d23a9419c8da313021cc44c1c105146126061828ea5055e4dc4629804f023603c4761897da5da497a398c97d1b321cc460f497d974e2dbc255897a8e631cc43b882d4929f2e6c4a794dd202525ee2ae86c9065e2ae24a7cb9b03ea34aa4a5c3fb20f11fc663787f1129636b24a6c2470651252e27d84c291c7397c64047f198de02b46d6478782921e1a208c55d092a1042056cdab060a466465d8ea5060a1bb43f888950d7619dc33e82c509aa02b4373824d20862146842925e815b0c1405686ed0d7619f43f882c509ae19dc26a86e710a2046444a81ed005e0fbc90448518c46214487b48bf899a1a2a3f8c0ad2801050e24e806d020a488c3f8814290a3127424a8ce4815b0c14056919889870c148cc40ad8a523a940568bc7145a34c455e8d5d196e55d42ae84ab024a130c205c7c70df604fe036813e815b0c142948ea5181602b42058ccb1736323ca6e84952059102e1829485015a14a45d4885108161bb40f386bb26f60a3452e867d1d160b1408188bf1571102e6768d4f195e364424a83a1081521462dc9335079a4382056c5291d4a158c4288623105a02b43c348518dda0c1435d867d284253da3a5ca31157e307c3a58d7a8f43169c5ad44118742041420887a10991212e47188510a16212a0f0c92f078a159c31190a508d6012c00881e1013a02dc0e591ca922f2a5c2a98d1a922b158c377930b0fca53d493f435b8ac2138c37792b9167653d41ad4901934e143c59948ff9aaa143c51348ef8a46142c50048c799aa143c4f248c394e615746224437886e4c2a43ecddf168e0fb243dcdfb1c9240840e7808500a60e2c4da81e924e1120e241846090d334742aa855d156121760f1801090b302140408e388b774b642dd40559d960154081885c863307a418c80308e7335a42a98aae8a6f44b474d44b1890610721b2c6c50b5248da181c6c529c50aee15d821d050f0ca4a1d83a483e70ed449041f1a9fe05ce0ef9530823f51941624069823e28c4034850f1ac2047e0b989b302e601a428d8b9f023e01a4287817303e22de429085230a1e1b1427d8a4f17022e8c19983bf1b922e843428553277a26bc304952e83e3047c034817316fa143c52781f10aa62e820f8c333135a182c362952e823f01a428d811f173e05ce0f8828700d205cc18185370e721a643568829096213ec346836503e651ac6df820686cb1a643568829105612c436284fb0d1a483c1df88690c1e21642a584db180a03d425a8365125e2482434c6990d5a20a425886c50d1a25ec4cc899b28d6141c2a98995133a2164a76860927991ce629b8173050e1a64362899112fa5594307953b137914de29b83028d5f13ec0d044b186660cc44bd430382e60c0a248cebf144d0d961b2946b0aa627821b2c987119e260208fc06909f61aa408f417380d20a1c28785230a420d9446184910d321ab4419871b10521aa4346817315f62f7c1988f1d14f251ac7988c7925fe326a0b9c069050e143c290817306ca230c24886990d5a20cc38d882b0d8a13ec34688fb077e372434280f5096a3aa42588ae70d5e183c45587390aa63cc46a1473990d22482357c6c51652290c59785532ae112c603484fb0d523772248c6990d8a2cac5fc83310c1e003c455849115350d960b980690a42148c28782870d8a13ec62486990d521a345758c27077e37243428c471d523134356882b023e299c2a9937282e712c4354806909f6047c34c83650d5a20cc38d88290a1e0a1c57381730ef21a345968bfb153a) (ReplayFast.packedGroup 6 0x35dc87c4493940235dc233c7c50afe4522208c535118a373c33e8f00854702b41518087086a10443798467052e18848b5929d036e25d478d446783ca077c043828d005a0e2c48f86f305a2372c24b824d230e04fc835827b1331104615180ad08220a5c2334411815a077c0f28087051a0e2c48f849308221b748c3819b0dca2762249c775236a1dfa146c9490519119e1478087081610d492c85e70bd61a9497242a3a9ce119c2f082a30dc202b436e81e503ce189ca1781df002a247c24b813f24bd11a6249849d13d10a8e0ef80ad05461bcc6e5837d0d064944162808110420ecc81d42a383ca077c056841105464f4c9b882c503b63954128808112850a8e168846903ca077c0f382c1104649ac1e886a507121cfc5e88d770545208e26c83b311ea40ea2f0c46703ca077c0f380ad10461b7437282470c4e461c0cd89d91102044416085e11b92449433d84b5123e260c8d680bb0c82179a2f0c0ad0dca220436e85290bc1220645684e08bc3044426682c10bc21fc464445e1930e1a9424b88810bc23adc82988ec93b307940ef81bb015e102c74c891f0582136c34586a10a69208e23381df015a208c37985611b960df42eb925101ba09cc23092a89047119c0f281df015a10444ec88230102247c3ba804890470b444ec82c1022207940ef8251010a247c43e81d524bd11a6376951c882302b429a86ed0d420df44d691b50336208c1289251082209ca233c1df015a09341479299112a0b446e5853508d2119c9e982c503fa19f434393cf1ca9119e12681e503ce1364160846724d60f44352838913f111a605688950a6a4a642348e5f190a28064f0850597ba14124ecc8ad09bd11a62b38468937b2f444ec498ba1ee43842268fb692ff25fc7ae4897912e46f241bc05127bd04ce02883d2815b410c05688371316130c4de82ff06ea196c09992b1273627e639f8c8893ef073c8d949bd906e262c4d7c4c3133b35f487c498b815a14cc2978305118a167c33b867d273e53da41bd4e70159046e122832881eb435c81882cd212102b682180f5193202b41b18ed51dae3d7487c82ff05860cf4805811b145a262c4ea8a0513ee157434b8837238a4dcc51081e71341261619a8abe92ff046c805489b94ba552a056c0f509f602b429945fb96d20f4a1e7c46b0efd04fe972921906f903d682180f4823704d4ab440f5935e078c09f86a91afa14cc7ae83f303d6079c07a85c70b92046c2fd8985004241346d992ab079e029489e900b07123f3409a91430e7e111c4e345fba8fa1aa46be8533113642cc2fd899c913726b411045fb8e7e10d489e85fb07124e6c8a647df8bf6453208dc13f0d5214cc6be83f305fe1f7c31d8acf229a1cfc2c340f5935e079c0f5813f0d5235f42998f5d07e61b1407a947d02362614010904d26f602947e689e1113643e49b082c3201604d40b6897e823704fc4d781eb01ea51f40f386a91afa14cc4f0899c81eb04fc35485331afa0fcc9e982ad023600b407a8ddb13792796016801b023526be09f86a91afa14cc4d7941500a627845e849af827e1aa46be8533135e0bfc5e889e128a60f4a4f0cf5d225210148a149af935e04fa4dec63b07de453476d8586935f1aa44c0cd7d130126b605a80c503752676581868d295e1aaa4cdc0c904de4f524ccc5b30bd649641cd4995847e336a4c6c1ed054200bc05b880327a9261e15686a505ea0d4415686a524b9260e3f691ad0f5d220615688810fda46b23e2cca7216232b228fc2ff28e21f1228ec6850cf64fba1a7c13f02860d3c2b0851f20860bfc28e897b9d6e253616184e11e9219ec34283ef07d64e7406488e88a3b410c16890430a3a0e249cd83751b5e3d9445fd29f1ec5147637985610dce172428e48af87fe451a28ec56120861bcc37382ff057e014c4579169048e077ca17851d025a1cfc2cd8e6f02c22be47b288be915f014c3798629245a3eec08e845f1c2204b473781610e7e0dd42cd8af9117e22bc8258fcb226213c459848bf9ea63fbc785853f1a8922be1ff8f508a3f410c076834f0de61dac28f87f1a1ee3cbc20290e08a3f2b3c1c483eb27360324244951b09ae0b148fd8b4e823f135c1d9811e869f0d3c282c7f10a3e141450447f1943614346a5434f8a6a410c7b28f5c82870a740a1834e8b0f3f9c65f434f853a0c1444a863b197e3f9c64f86ed060a0d3c1be91b50b0e03941f890fd037643ac0cc84f120690d3e1a78305181640d48da858721fa0fc427890ea853b14a42614143860a46641828143112a1bb4182829d06fa46d407283f100e61dae7978ec721ed0a7631d8305069e302c14e93712086135c45791b507e10a761a78fd482870a740a18d64853b1bb4182837d0b0e03940dd819703ee0a74707906c82870c1444a8142882351c41579371081622fa14ec94d1b19050e182834f0286231433b867d058a486482184d5053a373a0a1c34f060a050c15793710e8a0d341d2434f860a0ab4351834f06a2386492e4143a466302c3f883f1028628d2205c6870b6616d4146d03b0589050e1468125203640ac1ed8142851b2dc45e190a315a9050e60c8b54827f3a240a1828d0a6604fc64e8a7f197a32444ec81050c12102c17f8985170604941618fde881732444ec8a7f020a327425585331fe20a8ca5180f112f64adc5f142a393b2)))) (q (q (ReplayFast.packedGroup 6 0x28bca3082ff0586050a10cc33d079a00543be81171dce13720ecc5ad03b1047e10c8063122635f408f421980c6244c6be90f9044a018c4898d7d07e6079c0f581e304f615ac10c427b80c60b0c4898d7d13c202940da8142844b018c48982250de646544f0811f1911089603181b500c608944898d7d07e615ac8c580a513c2322492d8774844b018c0da8063122635f405289e110e62f4408fc2ff21f1029603186f1044a09ec18280a50c3a0ef446286c10cee34fa052c0a500c6089413d82b1067a0c144268117023e0b1477c868328d908962618224867b15a42b583cc844b02943788063067a02542088117044a1372208c063012a02943788d7d079a0fcc3d9433d814a018c2b4856b012a0f32052c0a500c609ec182951f056306d4297427b80c602b60da8534814b018c052951f135d029603184c3012a0bfc16195151afa27846444063a08602b403186f105620cf4269827b014a0c1419e85350562018ca738ef906a30dd4a23433d8562014c05282c300c61bc4056833d09ba1a0425a944510de0f4219ec0a5058602b418282ff0ac214144bf85050afe45d48a442b180c61bc4052830505fe02b4161833d0ac2138434084b510de0ac4644433d814a0c1420842b186ea0d42112c681096a014c104d44507a1018e052830505fe018c10481e31911082605680a500c600bc0f182c303a60734104877d0ace089426e867b05474e7424b4225815a018c0f182090efa159c05282d103be0bfc15884fb099610dc8d3860705461a4c35588290fea4d740e78eb31cde2914a9f952e8413029418282c3015a082427189e10ac21412104c0ad014a0c1417f833c80c7029418282ff00c6322405680a50a3e08940318053123e0b0c18282ff078a17241688437200a14140a1c97f2286275c4e38499139d018e05680a5044a147c0a180530586247c03184dd0ace1d4c39f40638286089402980a503da0afc18282d105fe10dc313926b0d4e02b4052851f044a014c48f84d3060a050c16884370c0e0afc0f6862724d61a4c27d82a30d5620a43fa935d105e1d6c17f83d1071214d43798783049a0b0c759806303de314c104806d160a22ac4c4832f136d018e75984fb0bd618ac7768ef7160a3674455806302da2a120a1c225015a02941db83cb0a3e40ec2e4891f078a0c1417f82d1086e4014282897f0286450a21bc0a5060a02b429a84d310590d3e825840520890b3678182cd1e250896052851f060a02b41618225002e006c1a784df09c6544c249434f814a0c14056851f058608940f582ff0a6a15844a684d4867b14d42b0897a85470d8c1a7833c844b247c9f140a5a08602920bec7ab05e5050e2348a19092a278a09fc8c5233219f426b82c4814b0a8c0be8361028602b405285610de604fc02984371046014c77c88010e52089221bc4d70bc20b14341886e827f0294379817d027e050c0568561086e372433d86810d0a12d435e886f273a0fbc26a449d869a3b9221bc143014a02b40be85290fe232242b0861d2aed0d4675b939b0cb505f60a180ad014a158437982a327a61ca40be84d7044a3be413dc2d110dd089630f843682fb02b49e98111055a050c05285610de605f443793550cee191480b417d815a02940a182a327a61ca416d94150ac2505c9588fbb130e0fbc21f8eb724be0b4432a822482870a8c056817d00a6050c1b088230546050c05680a502fa014c379813f100207b4268904105a2469c353882124bd050e0be80ad014a15840a185c905a220b20a1c0ad054602940be805304f6505c4c38acf0c761cfc0a1427b8ac2135c9e982c506c21a0c4a4811f105a0edc314417d815a02942b082a311020444394817d1b9212d413d836112420d421b0d47106c10d466e4867b0de61af42b084d904f71bcc6e4867b096a1a14340856111020b04088811928aa133c0e68351235a16242d1417d815a127405285611102133429482a30de61ca4160813f09b2078c0be82d1105a17148a8417d85460294379817d015a158426c8377110204642d685cb0dba1a2c3f886790bbe217492c826f04f60df242ec39b051a38a492f4679a0d6089682988e282fb088411280b5018a03240be44d985a220b43148463086a135675b8c88893b02b405285611102133415186f30582135426c8645093a0fc406480b70542497a322d2131c420df226cc5ad1bb61b742e544d5a562505c4c383ef093b18ec75b81438b0e43fa052c143015a1bc405285350a0a0fcca2282a3093a014c77c886f03c60edc26c828d27a64dc41b0449d814a104629a849c814b46640a188950de20a8c05688c50cee19f433c9403058a046426b84d5014a3aa49588fbb08220df4322865a882322541f78eb7118a19dca0186550afe10fc3e28f23274632020a1c4110286214687c85058a0a35da411c1e3076e0a32410c1ed023a00bc4cd898c8bc3014c26b8800892f2b3c39f44118a6a050e35480ad06c6050c19e42a3815a104415182d11b9609348c3921324bd104615181e503be02b42f08497010e0a341c5849d0a6a1044752824d10a1178614b862122d6066c97d81ba892f0a8c0f384970bc2130c24e8acf0e7e1dd66bb863b0b0e45322f0c0ad0a6a10447529187033621747ea449d8986124a208c535082219dc4624497815a0a8c12684790822130c2498acf0e7e) (q (ReplayFast.packedGroup 6 0x18c0af86f30d1e16e45ae8abf26ee2f245188619066a2e1c3c38d33245a0ee485685270fa20b74a7f8d610ade4c542548aa1157e307c5588d7a8f0f501451844af8c1618643c38b3882bf16e40af84af0daa22f2257c5b9095e20e42dc815f28852a0e54a8a8282bf057c25781bc944331ac1998aba943331841998ab490734d2c439415f895e288441c815f0cd216a43568a31143236aa41ccbb9154e362a0afc61702be20e434c8a5d8a4226ca50cc521143126164c28b5c9443539c30b84af269612745308872917b2e4434c91710b5233f2257c4af17221a644358cfc895f12bc034435b8a4e0d6a257c4af0d32018c30b815f0d5a16a441487f50b860ea45438873117a077c0f28d3312d61eca45ec49d14b912be03186172a8e21cc51081df03ca22f43d984ae944312745104adf94aa0cd456c4add87524a0256ad0371b69131e1d484c695231a343c4878b152215ea569c08b12b52b362af8872955f12cca6741a5834a2aba060d2430181042625a810895972d9c6e04ac9a5fe32c2563d3e51d452b061998b6a9573140c7584ab38aba3f6a0b8c55302e12ac619793d0848351c41204aafa36e502a23ec5b523510ae6042847c818309b406042b7856e0ae2554ce3b1d7a368a553c5a926b10a5e14b95069543027c9a24a7b94f628d2439cb8710e52a761d483a31925129612d84a495372a6c287850b13b52a6e88a8a0a93bb032490347218d0a1c84696419f9bae4adc277819e85e70ad41a48dd7091e05f20cfc19f05e5081e10385231c3d1af64ee86bd0a02277a54cc1f51a5d2a5619a8b0e891b12345fb4a93a92a16541ed949a9523199c8534a8d964e0cb45fa4a8b94122b621b6ce0906da0c8a433c36100d112be52a8b9f136612bc28d866910cd29865458b8b14c121ce43988aa95170cb41978a4a94fb457420f4a7b8a1e359253cc0b927a6520a538d22d1293290c3e7804b129129b63a687f894cf157c3be4a5f828e038c1284a538e9a5262166c2cd1e75293e199950494372d7c6388b5f143508de14182368cdb18543364a4da6ca088423d4a49855e0ca4a1d8dd48ff3469c3fc4a438aee4f82520c84d022e3a641e083af1d0d0a9e02582a6946754840314a25944a333430d8b22944b18543098b0a8ee315ec3b893b894470ef40d085fd057e4cca34ac6951b690ba695382e88d2b1a544554a21949a0cb46064a1b85062bca502ca05151612cc5464a1990621be4a4649318d0e24c2504cd5925e64e9a503c3f500c5281625684ab1531220e1d48882940307d49db428d83ca077c14648d78e722ecc5d788d7174927e60f189f39216342a384c1490e1119b6141866c914b07d409288a48e7354e439c49cf88561522026c7cf009a4ff24a5c9cf14e20cbc5eb45df9296177a4f4d1850c16475a4f0d3131981103e2a9840e922f3414a0d46758ac2245ca8d43a1874219d24ecc197247d1d5634787548cc710ac33149cf86660cac52f49bd8e9a3e324dbd4ed135d05f60be8324935f14c4aa6499f8c322902477c6a911de325a48bce4f0ee921ce334877c907b36dc41e413f922e157409f44b18962118234ac6950d322e622efcd830c2a2d02026c04d1291101e20385de900320044398af2933b4d9411083a490e72004439499b8c3e26661dc93e884430314110943a931b37646de81a50649262619589878ab64cba3dac09b075a53ea09fc54f1559004e09f8013026a1ed24bfc3af207504ce26b813292f73cec88284052221250e6b38a37024a2f3a471c94311c525367058656914f29dc4538a7c82672794099494b8c3218445a24775a9ea06e2267c1190f650fe626783f90ee9133e8808f330802440a203c4cf0c22267a1e5c3cb163d0fe620383f91e6925263e780a10166482a4a1c32d06622f5a476c0c924f1238e570832b15e521462ca858722311f7e3ef88511b3522be6078c6106762ee2450cd37244e34ca440cd370c2a2c9a439c3331491100e89a8403224e0ff4891485d914231f430d8b008807100c1fc913090a3184430b8cfe8743214469383a1074e33c2428c3a3074e333a411c88d041e2332410c68f0d2227ca400c335066229c23efc6130c2233c23d9c91f2a911df634791ce8eeb3ce41fd910a8ea7341c87e46c1a60e35c235ec51b13b919e61968c1e8c8b0cb455c442187ce1d3421045e18bc218543098611162117862f08b4d0c3633ba2f0c6170c322c522efc4cf134513666c78d810ae2359a26ac50f0a42334a267c6150c32288a24bc57119b1124e0ef81e50e4911a67929028879f1b7c36e806728920f3a21bcebb1952297a208d139115e3d8a1d9c62711e90be615693df10d20be21a7d00b2a823d72158d13d0fbe42ca151c995108909ee19a808b2641089639f8781023d000e865907f2166445c80580031f9907361a78f02828726cc0fa8a2a827f3da46f98ffc823f278408f840708063d6208fcf470812449a056c4051295029601683d280c7410c03181b500c602b418280a50a5e04fca8f40ad80c602b4052c4c300c602940da8850814b018c0da82c30a3e0bfc03180a5023e14141f981cd02860de47bb41438a0a014c2fd897f028626f20e6c56b06f2462a0a1c0530ad60ecc26e89510cf61a140e682a2814b0294031811f043206844ce40a580c6047c10c81a1014a014c6be83f30b92) (ReplayFast.packedGroup 6 0x17141e6894d1d6d0fe61fc8e6d07e11ace3f18ff68bf71c7c4e889c913a6220c4e3458799662a7464244df923232ca19ec0e900c60c1c26f85870f262b3c02982190bf607b43e281d313961cfa10cc2bf00a6077c10c86b70d6a520473e4219867a08644a894810d661e6a3e2c0630586014c8428793060e0a7c91685fb13b607b409689d503a6272a2d7cb21030d161e031830720860afc4b28e7309be03a416187c5139a018c15f9085060e16bc35b86b50a5e52042c349cd8ad23a622c3d08500c607940ef90431a7e093c12685870c763bb459b89cd13b52cde2ca8359190a441c2269112939b0c6432f89cc8b5f410c03185af13b6275459ad0d5155f031415245afa086018c69f824d0b0e27542d747c581d20b0c15f9043210a018c183829f245a276c09689d50d6a2abc3a0814f0f8a433c7428f5e955f1e8c511d2b1245a12e43fc49d58e023bda4e6c01319091c06380834e92cb047c35a896493971adc35a84cb0f1922963c9873e8b8b1bac8b440a5802e0292099c1330e7d137e26f80e900c60c1c2e283cd00a64c9c15f85fb0e9a1acc8b481bc8b8b018c18382c30f4606f226fc063060e137c35a85c520860afc1308eb7057e0b0c03183070d6a1adc73980631396276c297916920864214031859f1cda1e0c96088a486bf0c8c136835e9397410c842829f166e16541ac92b292cb098475b45c580c60c1c26f86b50a520b0c82182bf04c23adc2bf80630f8a17141ac8595223517163e2857f00c626344ed863b0b0e414226fc0e900c60c1c16184df0dd606f226fc063060e410c15f811f0796137c0de916920861714031859506b2276c428d1171ce61f8e77a8701826e04ec78142a581ca0a922e2c063131a410c8428e6d0e6a0d7c2c391ef0efe22942d7c9d113ae26ec59a89d489bf410c031922d256204b41f78f3f13b639b439a85c50c860d642ca85871ff640fc09a8f3c8797137c271867b0dc61ae2074c063060e03a437481e700c62cea074c0e900c60c1c1e585af0d6e1ad47bb8a23198e470451f45af83ce0f2c0d080e9159e1e4c03183070b9234fc00789f10e010f2e07485af00c60c1c35b86b5079614bc0f582bf13961f8a1e5c3cb266516be0f382c301d22b3c3c98063060e16bc15f8e890b8a1c0639f83590c7621422e2c063166d16be31d8acf0f260f143d1857f0e7e161c3e28f6112ca403409d914a81d3018c18382c303ce16bc2fe80e90d6e1ad429790431eee34fc2b281eb03c60afc7398a430b8a09843c692891d6e276c3808c8481d3018c1838b390b5e0b0c15f90430c76018c0f3829f0bfa0c1c08f858701d21bac4e640e9a08605940f380631ce62abc1ac8595222644647fd90c3220e3cf481f80d901d200da557c00f1aae15942d180c9029d16be16181e700c60c1c55786b70d6a410c15f85af16774d240d883d68b5f098475b81e303d62cec29785870c76018c2d783590b2a44722d7c1e713964b0c0f1908500c626346ab80c9168216bc21d88a513b52d06526878c967704840084aaf80c60c1c5578b398dd230747544aafa086047c55743f986b20fe2557c63b00c60b0c0f381eb03c6146415f8587155e2cde39a8d56955f0d645574519923e137a1fcc3f926da3ffca4d9497292a0f6c082851920052abe2ca8e892231273600789f106b2165488c49cb8c46459a4b2c9d513a6272c4e689d7155e271a380c701002522960098b7f14ea31dc63f88a518f11d4e31d857f09b21d4a411c82312c92cb6042905312c92cae14091f096171a8c5854b298c7610ba390c3bf0e42172a57fc4ef15fe0c8a590c19721a9150e2b885428d771a8c37586ba963f1854713888e962b286c14f863b16292b7e3528ade962b341c868419f833e1a948474a959d4a1a8c54a4b138d922b8a585c2ad162647ec0ef8b0a96270ab49168b11a4aa484c70c82f7018a04ba332c66517cd2c2e5858aff161f31ec92a4b0b85ee0bd4a6680609607197c21f41158ad204549fd8d2c960304541e08d2c95f712b44c34af39fa6131a441c68f0ab6220a4a8c10912a20f1c08a84e295d71e3c1e884de95cf340c1d48d3895c3159c23049e193c2369a56fd2df01de495256dc2b510f92ac6a76944708620b42553c08501020942550c803280d119610e8464952b0ab401280b928ee4aea547c10d24412a1e0fc925494bb1a5c82a443395b610ca4cbd0d31ed5261624e8068917b15ac04b921e913715ac04b921090d71bc430f83b91e31127602f81b5093920e61dc8912893b127441387c910521fd475f8d6114622f246c593f91af51e1e3fa8ebf1a65127635886ad0d321272335d259204116ee30f86f123a112be34294ac893b29745dc415f8c321df202fc05f00d10196183828c80bf51f435688290fea3afc0af80650c4e018c24e85670772433474c8103179228c402f8d60893b2afc6998d7b245628c2032c66b093a21ac032449d8cd2199c34c8ad91772295456f86190ab21df2032c66b120e12744c28abf1b1601946d5449d893a19ac0af89070de24d8ca228c5123122afc257889a893b261433585b9151e12742dd473d8c3221ca2ddc6ad10521aa43478e8b11564cec593899715b22b8c2dd8b3e8cd7018c0af86f30f0e1b1430587d110d619ac34c8a5515be2e7c39e89b28fa30ee485682dd29fe3d5439484628f0f))) (q (ReplayFast.packedGroup 6 0x464c07641c59cda1cd465581c502011c26365926124190f2630a8ded079245b2225c569022e3a6208dc2af02b2046c91e429385261b9a1c3c627113648821b0d19f27a60bfc0e7827324ed0d7e1a48dd727a60bfc2779276848314444c29346844b4e64a2e41af8dde168c11281af048210f48fc806318621594540835f170a329c65a870917c90d7e03182af070e03a41624241835e08941208cc0835f1bbc2d186e5035e1982112c6ef2a364c2c1fa822520860d7a112c3f50dde546c985904303d608921afc3f5079a047a120c6ef0b461b9433082410dde546c0d789ec86ab0abc1af41af81ca4c2c377951b06aa039437785a30aca546c0d7829706ea32e42458925004a528c1b042418dde168c2b2930b0a96546c49180e5129a09041aa837521f10d563dd81e7272652641c48354848309bc03187bb03ce0f3473680631d061c7c6558241245e524c94d8db52252450c2258bda929b0fd403190430f76079411249238dde44820b0c16120711a1e34286870201246e26583d28a8712cc2a14447888e3eda0cfc34905fe067a47ad50116a101d600d82d10d961d8403a80b7243a0f3a454d04305a1229e0318068911f18544474883937e03a471642798b5a1a849ce88e9019209e41f5924a90b70c0407447d79656318c1418aee8b1b163425b86890d0a1a0433d91c90e8206f42b487d7079610f4731818702ae070405a864129723d2a3ebc67b239206f42b48741096a1a2434286810a564e743d785e704f21f5c6dc86408faf09e433d91c90e8206f42b484b70dc2061c3e78cab1dde200a2c6c0bd029e53bc0dfc84d037d11be30e9263087d002e30e86ef0cae121c734800b1d51106603183068707111423783830b19068e37094de82572614352812a809b15a450b9515096e0132095c117025626142b485b9109a2c94156841913ee48b452189490d9608ac007832326a213ec56482e1142e11f495c81a30bd9106608b8985055a21340ef89cd03ca247c1ce8a1709f61064168868b0b4a1f5a3d4c6cb0f522b6a095c12b0d0a169442691a5187213ec47b839d0faf37fc358412b82561f5c0958a5713091f5e30f89230db60b448dd86608257187c2b486810d1212d49b388f5130a247c0fc812b154a4e72095d36902551f167948f2d0a7e3c1a360c6c11aa91eb6720841e8d67003c5f7451d8b52458c3eb87272105139e348930089cb0efc2fe44df86b2019a234c35908d1129e2939440874f012c3c181ec83a7074c1d3899088cf1d04a2b92290c850e9e14482811345086610c828905062ba210ccb230502310a0eec5090a06348a0c9c19327e1074e14182811385058627284e681d3018c18380e90d420584365867f06b2019c21a92490bda121c13c944d03950586031830701d21a8416181612862074c2d682bf0a3a119c34586e30dd6485ca8893b083a70b0c031830702c203a40ee94310d420afc1d38053043207b408e81d308cd0e9e69683cb0d0a1adc28e41dd8586018c1838161286203a435082bf03ba314c23385b50b661a14031831903ca08846ab80c90f5e508c25385ea83bb018c18380e90d420afc6fa904302c20b0c0ee852f0d72047c371956709bd07760318359060e03a435082bf1bea410c16181610dd6147434281dd0d660e9c4bd41dd825a077409846b380c6165469f87ad0bf60d64821903d1e763fe48608d49026a0a244eb45fb849a0a7a1d3cfff268e525c03683a71e8d0586031830701d21a842fd86b70a3a1a142d685b302c21acc02983d10f621dca359c2c300c60c1c07485fb0d6e147434285ad208e058228ec2bf0d421e34233851d11d203243d74161857e018c18380e90d4237d415f8063060e03a435081611cda1eba0b0c0e900c60c1c2fd86b70f8a058462985eb100645ec0dc41618fc63a2c031852f292632342ca885b0d6605823e2c52f29da1f143f1d0431d6d1f1627d8cb31976324c2c38cc5194d1ace2cf88a90e9d17ee031830701d21a8435c86eb07f1137e1ac85950d66276a0d3c1a70b45119e345891b27390e1e04f93f0867b03241c341618e3e26ec6148c2d184a298c6138611157103a603180e920861b2c1ac8067084e0c34549844081d3018c18380e902c20b0ca18416181d202e4031947e81d3018c18380e9067a1ba4161816118ba119c3f785691df248b427185291dde2522233c161057e0cf40748063060e119c35a87c50a5d119e19e8063060e058462e80e9079a410c08f85fb067a058407484df13e2119a26fce8909bd1f1631e8a228bf70cf4031830702c2317407482c30f8a17ec29747c5867a018c183816118ba03a41e69043023e0584161833d01d2018c183859506b21eb44f891168f5b31742fdc5650c7a29c21fcc063037905860b082bf067a018c736873527e232ac072933c82c30cf4031830702c2018c1fc852903790fe629786e900c639b439a859f1d9e4b6c95a416180c60c1c19e86e901d205841fc94031df250a476743f9879a53b40de41618586018c0b092850379058603181bd0586018c183833d0dd2058473986b913b21eb20b0c063067a410c16183f9292653b407487c5258604b42ca83590bf61f8c0b088828f8b04b419e94ed0586410c842806301d21f142ca949302c20d642fd87e313aa4a64441d1031c66229a3e2c33d0c42018c18386e901d2) (q (ReplayFast.packedGroup 6 0x12d4455869728fa1e9c496873124a62b7a0cec12b11fd05ce225884d02e504ae26a812b1916241c043819d153613ec103850f10be133a103c92d03e2275c08b82bb20a906763058872825716a436280871202057c09589011536322c48385610c8e26142dc83310a161bcc3e886290bae4234530412b920e16a430585230256319c8b8412b8dde261464584fb040e37f43d38a9b02564ae433a819d05920a5c32d80b114ba0ad41b682f2840f13ec1ce835b122a1c541d182068a47182c3628c8b010e37dc455839d18ce0d6c54d450b938a143c62744d59462143c6b044bd9a26156c66c445191fe0efc54d408788a21af425e8551010e13ec40b84d50a1e336226ac9e713be1a5c3578dfc88a3021c27d88170d5e13ec26a8817010e1af462a87150a46142c4c2884b12a204243698451140646943528e128d7b021c27d84d5102e1af462a81a111dd1af604384fb102e068425e8551118d1abe1ce8912897b12f4a6986ad10521fd475f8d410a1e284225ec087102e1abc69e850f141d021e4c985510d7a12f426a854b09f61aa481b8d7d0c460eec9cc8086897b399489d84bd0a9e534c6fe4817902e143c4c785530a1e285240bcaa30aa6351a396ca9f0aba343a26acc5117ba4c4439684fb102e143c69d85511072135240bd311141a154441c89e28e5b1aa42a688168ba331449c592d1209e183c6da8335156a2a8c2b88aac891b158495c8527091a053a292d023026a3c7a01fc4bf007e14942e8872c94670c04a1580e8945339e48c042bd997e0a0c15e425b865a1b2412d4a2381e205d4a504927855a47ec493828c943f14ac42d49f985120a045a249f18d920caca81475f86661d7c48649ed86563a5a421c301108603a24ecc301258a03a240ccad1093a2b5a225c84d0895034640c80d901a23baa3a5c74b02ee39b2001c083010a0204a3b91f30005275e2b095312a59274e30b8adc8c270a2430943df8c120f7a42bc28110ad1dc6195877093a3495c9a649cd822e1e8a4e5d4c71225272617f82f287db0c045854279a6aa0fb413c43658d1e0d924e3c55119b91e5e37587968e97065c3a5491b871a246a4a8c56912a1131e2ad84c69387423451949bb8ad2290211cc331047103e60d78a2880e303e403847db8a9e1f6a4d1c5b52049219e0f3886682d3153c0b4403b8a3600ea4c0c689149924a62808a3c86cb182c1b24651a372474a309c6130ca108e630a82388bb707ac4fc421ba8e2086a2d8c52d00c515f628a94e507524a32250c301059603a220cc0751bd50ef642d83bc84f3187420c935504f20edc250447f92664cdc9b24431826a412a02ad2d90faa015220cc3b504f10f163068e4c87631b1494a42f98b6204c2178c3b11c8d0bbe1e28567123e4e5212dc6150af906961dc87d10e52068a0bec1cd026a4024202900081ab409c79081351fd9030e16180c3254a0abc0319235074a497a061c17d254a0e9492f81a50832073c02792a5074a0abca3886cb15fe1734352892705ee40ec06182f927be16b42ed91ef0f3643fc85d8f2f1f6e40cc87090e9241241bc12d80d500f20e040c5847e834b045c4c0417d85de0abc0d2817c85df0bbc17888f288330abc04f8328874b0abc0318431053e2abc20c9371047e079c194835512520e9459283cd21c21fc42c34929a6e20abc19480f103be013c91082868833018c19e8aaf055e51c420c80e512512596a3886cb285e28fa494c35316b122b63b0879308d5223e84288a2907b0c0435182ad0f2603b46fa47e18dd2038e1dd939901c51e5e37688ae807b034c01e474b82ee55aa1bbc3bb06ed10a63a593fe824710a4091428b85164fe23aac111023227e232ac5a90ea91246248852b146d12462488a350caa4ef43f087970586048440846558caa289a3f0c0690de2195451393ab077e038a390c61d0e41195627d8a1f1461158e1dc85670a4e045c08e922d11ee38047b3933f1c0912462938a1d141613ec34b86ab105e1c1424886550ac613ec4f58121146228ac44783b9107a189c4d345638922158a32ac6970d5620bc38293e70ac728c43168a2a892313ec34b86ab10621be4293849122ea42da248c4fb0d2e1aac41487f50ac612445184563a73227aa258cd6b20750b7e2b19378810f070c0a384b080e30b7c096400b8c3a1bbc038859f0cc24bbc043865523b64dbc373922f0015195604386ef0c3a01c4330859f06e61f84005c00b00cd021e377861d00e2195c97786610b3e079c8ed81b50fc24a64456941e80e3187437789290b32300c3308657010e01c432a49298c3a1bbc0d78656915b490c033848728911eb65c884991799133e0f881df099d0f5e4569318872b11ac04e927b15c1038e1eb80e30c3a3aa48bb83950f5922460c283411251204634285c709c11e5e9de81d923f51e06351889080ab12b402a472f9d060d52104c209264d13a684290928943391ca3a80530f010fb6209947487bf18b41448810831b0634a52400587da0012139ca99173d04a684292b280df0c84139400d880213a4037870b0f2e1cbc1ef800d02510d1e1368346889b034c97a808e807b1134250803c929b1ba44a0492585fe26ba42bc857213d248e141880c91371bb41828dc3118916f643085bc8bdb17a42f6848b22f919ae0ce90d483130624137866a831306246fd47bb8602) (ReplayFast.packedGroup 6 0xfc01b807b00fe01e47d880ad20cd00fe468800d006e23641ac84df00f601fc03c807d0656224c45d833b063641c47dc877b02fe0a64319823912e21ba44378955107e25a201bc00d006e01e403e825d11b2224c3ac87890e4608e44fb8970806f00dc75c807b00fa2364468803f06b222ec19d9058807f01ec03e830120ad00de006803700f601f412e88d911a21ddc18e4037807e00dc05480ab008102a60bd80a8815b05ec65040ab80f201f41808f9881533284020c8d911a20cec45d403f801a2fba01bc00d0d6601ec03e9061128e01ec03e9203001a4174717858f20be037401b908908ba028400d9160806f01ec03e86b720ad003601b807f00f200342bf80411f8900360068079006e01f42bf80411f49003601f80a90f6e003401f803700f601e47c088d911a20cec45d83011efd02a601f9260814f02fc0c340419256251c2b8893c807f00dc01f80a701523b7c02040a980f601e403e80b3018e055c7bd870d03ed010601b803f014e15aca5e807b00f201f40548f7b1f16061c8dc95511f0a0ae405582cf00823dba055d3410e820e62054c03f01520c8486a8dfa815311940ac803f297a22f491040a7a97a214a01fc6cb014e00fa024c2c3092500de01b8e2f01360124053c6e90fde4c4403d807f00f224f4484891d104a1f6431880a908aa0ea405340a98c2e029e0f38954807f00fc4a34049806e251c4b8809b00921264484404980f641f201bc0370dd2251c04d803f921201ec03f807912e224f44958453108e13b201bc17f00121e0a000c6eb0aca000400487830dd60024a408565116200dc01f404189e224aa01fd5090872365c375807900fa0cdc9be8f9b1f42168c1fb852d11be237201bc009048e34fa006d26124e2482a004c07f00f201f43658e2f001237942b18df0801349d4717400180f201f40008e2f259649d46f240018aae002400086eb10b60e7a004c55700021594165800d00124ff401b817700fe01e403e81b3008e3e7c77484ef11223e441028fa8806f14b437593eb0b4500262ab82cb001a27344af852d07ea00046508d3f0aca162c0b2807900fa00240c38f6d1bb200dc01f8fa3091e09d421c8f931f9e174c7df403f80f201f401f8f9b1ee6123c09b8f8f03ea212201fc4bf123900de03f80791f7a3f0c7ba8137007d00262968165014e002403d807d008205dc02482491fc6417c82d80371e090126053800900f601fc054400d8a5a0b2c0008d3f0dd60594053800900f601fc7bb922503ae06cc4aa88b7001a01240bb845d028e02a683d8f091fca00dc83b404988c646e416091a2801b187c31d807f00f2116422f80471f863f047e48f6d1dd23ea4325813b1469000669f800d009200040c0845902ea3e1a024c00d022e044c69f86eb00fe01e403e85c9079a0f4c22c845f12aa3e7c45b94f2801b05d4006904300f601e403e80491ef63b840d9848f11223de41028f7c8093012400690431a7e01ec03f81d70c3e216c0ba80a908ba419a054c07b00f23e1c7c18ee11efa10d405682bc801b34fc2b286eb059614b497b800129ea107410b935e80031bac29691f925ee01240ba80a7000202ac054807b00f23e1c7c48ee1059e3dbc21c8139001a3e122ebc52d0dd6300c07c45b18b62130a2b1d2710e11155e4bb86ed060a5214752819d12be228c45d4523a5da0d3a287c50f1b4e0fb42878da719421a8c18082ad03c62bfc587450f8a462c6c419871b10521c8c28782ad16ae37e419c8323041a2d5c4fb873b1b49143e2ab8cf70a1e155c2af835f170e158c30b8a2112722aea2b1c66926a6288455d861714cd157e0f38d928aaf143c1af8a2103ce364c291868d0d96155c41488330e363a5c68f8da31b4a182ca768c510af5155e515915f1ab5143e5da81e71b2628ac67b86170fba34bc2258d5b0f4e0e74287935a8a470d7c6354097855e48d202fc557130a148c84686a90a46017c4c285570c3208a42b188290fea003c04b4523930a148c30c82290b724bc455d86a521ce455c628887280bf1864114855f00be4d2c4399157139229822b1c9070d61157e2dc8557022e15a4114922d001e252204bc5690b72045c91687cf0b86025c1ce89130ac6396a2abc55f093a08a42dc93d305fe5054a0b8fbb1bae0ab430c82290aae4bc456f92968abf155c114855984ba003c8ab4557a6221cf2291c16500be0cd430c82290b7221cc2ac82ad0a464f4c17f941700be4bc456f8d868a470cd430c88730aa6148ca6986ac8a4720cc38d87bf14d109ee13d86170abe148c19a8acc8a4709ec55a86170aae148a2afc27b1496185c2af8523a2ae21ca13dcb5118ca2adc14087bf23d609ea0b7c16f0e8e51ea26fc6cb09bd142e2d788e1264a37ea26ac5f50bfe36b2263c0311276514223bc93303a200c2228d2ed01d90216040808501060c5443c887e86db119400742f38b4e057a164c9e903ce36a2101d4331acd07460e881cf252246fa083c2030192041a038c81500e21a2a160c3ad005a15ac3e781470839093e1279088852f016c23b4277a3860df2103c3a91f56131a0cec277213a0df2095c57913d5021e483808709f6322c0ce85610342079c0f181eb02561374602884b123d04ae160899d14c1021e27d8c8b033a002c2b084d50d8a04ac0438451153629ec6e49285241e475430486850d12))))) (q (q (q (ReplayFast.packedGroup 6 0x10341ed8d468467427c3fe86ff1cad05ee1fa80630466079c0bd423780c6315a119ca1500da35d41fa86e90c3a08c68218231058e545a118d1e1176105c650a850d1a8d04fe09f82171b0104fe0b883631a8e47845d8813f0752338c9c48a150fa630244ca8354827f05c46a3813f046210f46ba85a7142a0d5c2e042319a8e12ac09f84fb09821f0c2fb8e3b1af506860d086b0827f085c6c084bb027e4c440b889ef127e152c30f85d70dde22b48bc80ed1b86276210bd4d303df1ab40d0c8290fea3afc6bd41719afe05c46c081a10dae534c35688330e363a5a0d0cd7f051205c46c0861103de338c0d08aad06662a4448641ef82e236041d494d31bfa35ea0d0cd7f051205c46c08611142a146c358924110660e7438d8e49068a2cfa0b8d38b1afe0a24308817103422ab20b8cd7f1af616a414481710c2212ec0f793110dd622dc604880d167e45a42de80070ead07be6bd907502e215ac6bd85a91afe0a24308832b0662302459f86cb03ca046c2e285bd0ffa1c6c1b4833906da48820d0c333287a1e24486417199c64cac6bf861102e2329c144944b102627f4725417b82a62cfa0b8cd7f0512338c1d486111fae4f7424c8d6d059609920a9cc5704520a7c6bf81530c2a0cc4140836b0f1205c40de83310502054c1b587890fea18540bd8d1b26221a440bfd38b0af505ee08b8a1f0ad2138c0d0839d0b8635c20b8ce7b1cf215ec0de8a392621054e14090bb06022ec42508d7507be35ea09ccc57129a10f42508a1f271635ec9888d1b0c1e164203ec2c700fa3604a4280cf03ea35d203ec063058e12746b881e703d62cfc0a98139210a28540b88d7f00fa002c9668ce31ada29ac72e80a10c36439429088991f2a20bc11894e882e30a0c97e8d588273054c163849d1ae21a6403193991a8e04e46048c532126285444b93b682a70b1c24e8d7103ce2cfc0f181eb0d32018c49f81f51aea4e646718d47027230240a98d6d0a0e447c6bf85db0de218749668f43005a4c341a5415380c61a64163849d1ae207d46ba939903de351c0f38b3f03c607ac49f87b30016346c4f78d7f0956140433682831ab218ac383882f104e17ac3ad87c907b2082c7938135142904e60f38b3f19c6186c0f181eb127e1b241968e771ada1ecc4f788aa819f0c14a4284e8817f432c1029098812339ec514408d9d4a225437692ed033a02341b9925e811b0234376824b06f9023600086ed112a3a94976819d212604e47978e732066016426194e704523edc01a80cf24be0a54147837321b202fc131819100c638c40488165035602344b6871108da0a5a048cfb702a646d487d8643172643fc2098481131602420b7c1f5136504e609c82951e5e1bb444a8ea5033a231433e94e71ce640cc51581351fea0dcca2d94ab04ee4ba418a8b6c82731bb444a8ea5033a497a09bcf131e9e174c7b140e3848e3eea05fd3c30c7d02ce2658532806f154c3638979015a052401b856f1b3e136434785610a4e4ae40f88daf0206184431a8bf718e900de0a4832f0aa61b1c4bc80ad016615fc72781f105f6040c187955702de3b746a98d630dfa00da059c14902ca25e40568e451c8602cc6cf81bd2aae07c46d7810309e902ce0a4906d05fe39cc4a19010815b079c27280ad28e224bc4468875126e241441188c8815b02cc0889523015902ce1df81eb03c600440908518815b04443aa81191216248405683bf07ce19441cd40ad877e0b7416187528157188472490211fba195a054c6910f3101fe1968b1e80fb1bc4071407b866a0bca03cc54f079101de1d492811026184a01fc5a103790006000896880130e742254001807e25a40008009100e20ac020c0870d610026000800900fe01e403e80410c12255430186690d5a20a4391823900ed0106054895f008225c44aa800100120d8c03486a500fe01e403e85ad0c7201ec36582b5160642bc7e38245108101ee03f807d264a11bc857404192e20004054895f00f601fc03e80ab0cd219cc35688290faa2554949800b00824c4431585490c02183c0f38884815702a44af807f00fa1814315895500830004004836300d23b4402089950cb502a603f807d0b56180c4aa860f00ef079c449404180fe01f48dc90ae8013000400486ad0012010403b83090152236203bc00900821a4c46c88d106920bfc47940418002356445d400991b2002402080ab00ee027e95b809f27a501de03b80008157000403b80a980f601e403e82ff27a60d847cc905702f6437203bc49d12a90106020897103d6078c0f3807900fa1bc430e92cd0e324c347d340419052010405488cb00c650540f393d303c601da054c82900821c8c03c807d00c650540f393d303c601dc445832d0476183c4b1407780ee27cc0788bef20c501060f387790e462344449807b00f201f4196831f047608cc155861b04fa22cc44e86f110d9002646c800900021274054400990521c8c02088d910521fd40548611100a20fc444800900ee01ec03f8079282a0bfc15693d303be374c2df895f0b4a1a9434580ab20ce3ec40bd916481571a9407983dd006102a6414872312aa079c44980418c2a01e403e8236807f3afc6dd883e8003000443b8557007e0ccc46c403f80f601fc03c893d02e212cc49540378d1e47b2006c527086500064bb855700020034007803f0602) (q (ReplayFast.packedGroup 6 0x2ee01391fb05d6478400b82ad0f261cfc3c982d10e9a029629a86ef00a6082202cc793002e1cfa013c793002e1cfc014830100c6005c16180270cee1a941728059014a1a4c3c9839d09f614cc2698535017616842cd8dc323162be430381d7162a4d6c6aa87d7218d02eea178ef909f6018c0298793073a16840b187830c0e038c31d938b108a10443e78d0726b62c146ce8cf32aaa31a46c940a5914a14cc29a8ab12aae3be202cc5c900520c040138793002e1cfc29984d30a6a16846e1402780c61e4c014802706020164052801728dd02960f185c700a60ab41db80a505fa386405d80c9123e2bda052c1e3055a51dc48f82d10d15016601388a900a61e4c00b805900df1dcc48d873e80b30ab44548df5002a077c0d08a6c804f014c3c982ad00b2009c168879a804f0164014805305860c0400b87930e920ab400a80d10452077c0d08027136a116c1c5942f02022bac2218627234614d4037945f02c60c4c97c830d06220f8c98b846d090e095c99880d324cd01be31381a100c601bc052930504a1034602989a303d9009e0148059002a014c1618017055a018c0ef802712ca50bc5728b4700ce0b843c289dd12ea17c2013c2ad0342005c0318ac7004e0b8405286cb0cfe1d742f840a586021e3c29a862702c5009e180878f0a6a189c0338162802b014c013801503da159c1d9405980520b0c1808017055a018c2e381e303ce3c542f382e100b24f649fb8067276a4ccc4bc884b0005016600b802906021e4ca3740298f26005c3b5402589ae14ca00bc029023e029400b838900b21e4c0688feb055a014c4c14017871201643c980d11fd60ab40318025002e52dc56784352736277417e82f70bba03f418091d907a635f429981e717de05ca068cfeb055a018c07689d101a20bf2052c02900b20e247f582ad00c6029407880fb296e10d434589dd00cd029633f85a50d0a00a408f805907123fac1ce83d9055a018ca5b8acf27361eac07880c913ba17942d694b1002e03bc6b980a5285e3a2c57583010ace13ec29a915b067a48b46fd812f0d6220a441787f50bf217042068bd32a7e36d40369080825f0c0451b89e91b3e4d7403694d4823f047c01440f1a96e031c09740598d960e247f582ad01e2047c02c822126ca03fc0ac868b0b8e375208fd4b709160e2405883ee81e30e240b8838928e21b2c7f582ad00c6047c19480f1058a077c51f80ff02b20712078c2ad06520e24a38805101e23a1a08fc3891fd6087402c80170712079c8f780e3014a0f442b38f4480b351c436582ad15c900a602c802f005a0ab4014839300360e440bd806710fa0fc406481ff018e23ac05b80730fda1a8c08f85330a6a1584aa1417b80b2006c03191b10fe20e440168029055a0b9417187ed0d960c5c91d84790f0a27741878343031625d410a405980b205c605b83ea80b30164031947702fa0d4c245817b02e20b841808feb07de14cc29a939d016240ec257417d80b2018c068c9dd07d50166755811f07d6031c21a806702e20c047f585330a6a01640118061095d01660008171060214d42c5853307d611b406380b7017a10d40338eab07de4e6c7f582ad00c60bf42f281f912f6247c26681a1030a196c0e680590322012c0dc816503d203440e9817d00263d642528f6283d343248628fad1e420354387417ba086047a0b9c2b12536307a0b8d0430fe1054e63294db188904fe151837c82730db40f4407d91a6184a038c17b1b0205c465380711d4a315c09c82330f0235c4295807c827305ec6c080710d460c046e3836302a62cfc0f383ec80fb04fc68d4071976201c46ba813903ea0afc2744071942a2ec403e8c5702f636040b88ca7127e0b2c35082331ada35c409f8d1b09d614ac36d86e30d7e11f46a38071024a14248264139a10a2ec450a807d18ae04e460487d31a8d04e609c8b3f176235d40fa84e9142a01f462b817b1b0205c4653893f131a07bc6b8813f1a36287c6a38125202a14246b689d703e205cc15d41efa9f204e650a8bb100fa315c0bd8d8102e2329c49f81530dd204e46ba8d4703ea049442b8d710fc22b2c30e8e5919c627bc68d86590c361f4c34888e51812263470b417ba9a605ec0f78d708343079448f417b82f635b43468171194e24fc0f381eb03c62cfc0d08d7f1cb2176c016938b1af6183c356882928ce2ab4390847f1a36270460441a183ce2cfc0bd8d6d02e2329c30a82832776126467193991aea24446bd417ba9a606846bf820b18ae0a24356882910661c8c38d817b03ce2cfc6bd944f0e7608d419c820d108a3022105c20b00fa2ec2105c2171ae207ac0b88ca7127e078c3d98d1b034235fc0f38b3f0506534c9e986ad020620bc3ad820b000e00844f789291a8d0686005817b842e35c20b8c2311ae205ec6c08171034108c60bd8d8102e21ac4417875b07ea2854036806303ce315c28b8b3e82f70fd4031817b046208ce0f38b3f0272054a118c3f510b628540368d71140e315c1188d7f027e346c144817107ea410c7958f210a522cd2118c3f5046e05ec4a686a1027e210c68d417b8f3e35d40bd823107da2ec40fa8d711afe184484b42318dd208cc6ba83f5046108ce6ba817b1ae2169c11c8233167d08e60b886210c4e35fc4a78ce2846735d40bd8d7102e2427c3fd8649046635fc30f8ce30746) (ReplayFast.packedGroup 6 0x18c00a806881b700544538cc081b31b1c2b893ec81a73bdc09a885501a902ee3638ca4817340242188f5881671b1c2a9857a8163471c2c940af94a22064a9a9372814b0ee423140a381623a9430e80b3015e0c14a3c85db113600b405180a48167018c058d1e10162079c05781b1269102c630e86e90cc102be13c843c814b002c56587e10ad9011606c847300890256375885b128102162d5810a804717a48bd80228007000c00a800505fe1cc416180af017223ec0e04003810a16b435286a9002a0ab40f381e303d6001417f82c30a6227fc80580031db210842bf8031229246748ba92ed0e01021600581e7002a001417f829f27320104414868d00523a3c74889ef010a455c9bd857a810b0ab46ed8015000a0b0c9cc85ad0d4a159452187f701fe24844de839323a501be02088290d1a05fa035c623255d0006000871c80af0004943405380023b02028c0012639011600092e0807b00043b640058b5a00f478a92ed21d20014029841e807b00142f183e90b5a00f420984171d52014201ec03d000a4e6421c90f121ee3a8435285ad0bc647348cb804502ce02042238904808b01142e684151e5e0fd400285e321260b1c2e483bf21f2465c1f48ea10b5a014400586391c1a210492f90a901be071c7db87510e164e92028d25f1e821902022d197007a00149cc843921e243dc2f183e707d216b43528ea921c210942228045120a2514a1b82f4800b00f42d686a50bd23b4405881fb21ee0f9c2d685e9273210e40288413082a0012028d0f1273216b413885cb21c2123c370844520a6250467d40058b5a17a47509197084a0f0c5968005126a03ec0798ef3146d00f601e80510b5a3c5487491d300a74bb479785c921ee014c87884870449014e06b847100ba0fd42e683850f3a4a0c8d78053056a0adc0ed82ed010642a486c818d20dd014e1df8ea10b5a1a946ed89bd1d420b1c07380fb01fe03cc819906f1fea062c09a812680a300f431585ad27320fa41f385e3212643dc04383f50b7243e420984170b9643847978607087600e406b90f107061ac44178705040a193a01ec5ad27320fd42dc86a521fe17a476892ed07d20f9c79790f708ea021c87c841304e24384247843b0072414c06d90f080535434141828915e9009e23a803c804b04345884015802a009465f9043055a018c16880510d52009c029802903ce0b1465980c30c224bc4a49887300ae3e5c46a8a63185615744938c2480af00a494c8aaf047e3edc0ad930320de0c540b58a5880a7009c0128015197e1c7c02981e71966015c540803f00b3154c0384057802a018c61840538586009c0289043002a009465f89db00c622e414f82bd1e423fb409d86b110661c6c74b8c30804f00540318c3100a21aa48218027002a009465f80630512014c8fd90bb021a030c71a833d155e4c0c475826b1181014e02886a92086009c2b28025002a0b4465f89db055a018c1618053053e17ec557824b074a079c3738187260632cc2d082a50c224bc4731826b0f56517c4fa834e80a700041618015004a32fc14480510d52410c013856505a2276c1638f2101aa3fb402b806b05c60b9c09d92b321161ac405f8263105e20cc2d0859b21921c1438d86e7219e27b4303819508e6193c0a592e080a3014402980151981014e35183010d7e1aec4df852e80a3014c00a805114fd014e00a81651982014618086bb07f100fe308868f05121d7a012d043002a1c7c03191e1004a01440f38cb3007e0b44558955712c2014c6178a7f19060e84199943480a700fc5588015190a00544ed802500a2079c659803f1562410c168955700c6014c4b087dd0c2e3094199887280a729dc3ee8a7480a3018c01280d1002a018c6598b09197616a4a6c8c30804b00548f0809500a222a48218027171218f491689f7156221742b28cb313b6018c66092f100a647cc1a08653004a0ab435294070aee0304a87405393ee1594156925f0586290c4a481572a1e246417184fb13a9014682182d123c20254156803f0c7a15944fb922d023a044c2bb81ad058a0b843a1403fa3c2410c0134029853e0af485d4027802a276c03185350a0a3d7487c82c314f20d3c17388e10e82529c05f4025802a32d200bc6a51e2a4ebc2f34015802a005c3f14015804e005c0318793002a1a94012802905ce39d2014c5ad0d4a0ab40768ddb23f60ab43a681e709a220dc051947128ee47cc0424025802a1a943c98017055a0094076874d0051009601f8015004a005c01382e71e2a19fc1c780a500b100fe00b87930e7e005400b8027055a1e4c4d186a505a21d3401482e70bd63c54171806300a2014c6fa83d101ee062401f87b080a31a14a0e4029a1d23cbc20090f924da0b12012c6a50f260ab4180883d232e03b454a84cb08161a2a00ac02907da0ab402880290f260b4401380b305d61d340128063002e014c6fa801507a2159c03781df0f623b342d086f480df014c3c982d100dd02ce8fd80258f26005c05990e91e5e100401290f88167009c014879305a2005c15682eb0e9a49b439f40298f26009c05d802905a20bac00b82ad0b8e1a2c059873e8177005c180876a80a302ec0288793004e005c15691e101a60b4407781170f360f3417589b681df1e4c00b91e10266034e00593910e7d02ee05d806323c20254068c00b0379))) (q (ReplayFast.packedGroup 6 0x1a342bd86670ce21b14a5f8835156628c207dc02301bd009e01385b9024e073c524403b919e01c2013c0411052006407d92ff004e0104419871b0032269c525803b188a0864486403b808220a496c803b17ce18445974027a5fe162c00c861910e6010441492d90fea009c3968ebf157a34c45f38a2c804f1b3c00c8619008220a40a5943d004e146c19f414b808220cc38d88290e4631149028339108a083439d40278d9e006406f83f50c320104417870510521c8c3fa943d0052230c50993f51d4e009c4ad41338a9e01ba07dc7f51d7e16e49238ba91c45006612e86cb130a010441487f5055a006436a85b9245a4ac497885bf0a1e16943528f8c80331b5c36a85b901be008c00c805f008220a43fa87d501f6045c2b48e1d00e2290c0a292d10a89006609980df0b72149c00c812682671a5c95083311665049e06f852710e2275a00cc6d50b72006435688290fea272c7dd8a49147503b630b8fd880bb149c0264051a49e014201ed2ed01da0d8c1b7830d00ce0dd4213844100ba08a41a1825924ca049c3bf833707c611b42438257007a192c21741278dbe1b2c04d8dfb24e20b0c3e741238a5a130a08cc0230187018c00a80c311cd044e0828be70a064b3a084c02b1dfd013608b8a171d1a0132078c68f2515029603180a50ad6046c0ef8386814b1b2c10880a480ab079c6cf809b0ad631d402a80af1b5e53f430880f11846079491e82af024e1ff438d836906720c8c10e922081e3079c6cf8055015e36bc3088c7513da1e246d687f50b5216f2057c07729d9015603880af18ea01541958bb5184502be04d896f0046045c29a8e6280ab363c2a68c751a7227fc02a878906d60d9c13e833910f502960388ac500c6008c69c81e71b3e28dc4ff91dd0f8617dc040409da1be436c29f90648133139406f406b8596356a011c0230a56130c03592251b8a045c0de406b8046371408b852b0986159c2bf8e4f0dd61dd2032c69f05b1008e011806501e2261404e806b00e20ee42b3947d0212044c13f873901321aac41487d5014a189c230842726d63552052d47d04fe1aac41387c9105620a46ce80a50e721a3403886c7148a02bc2bd8d55080e4fe42ef4113925e078c0f583b505dd042604e810903ce0472084c99b028e01942bf802301e2261404e8567014a026409140f180ca027403580710772159c5558a37015a13646c78d670a12359c07886070c4e10dc08c868f1b3d03c66db886280cb019437086270fa101962b383b9219a0b7434085270212008c109806502250276011952109ca159c1dc811709c212dc25484e309f6008c03580710afe026404e886b0f9e026c0788d8f0a9a080c6b38daf1b3e250c5b18c2309ee1a3c36c825a81e326144d288310df2305c6c2409d86b2027204cc09909b1038e1f2841e813b0c1c12090d681332614360406b80d602641dc94bd0ace11ac04d800e813301ac011952080d70ee40358527094e044c084862701e101ae01180990c4601ac4c2947d010e1b0404e86aa80d7026431386230c0e01c455584d91b3e1a3c035811909f6038ca2041198d8e15ec3f48d8f24022b12071c0990c460ee4313856709b61a244c082870032038a04cc56701320ee486681331d3204645244133855e02641438119a3de2662078c1190ace433481d82bb0729026604c80ac814b03c446b4099804651f44c280870d560264360809d90621be40438d8524022ada04cc567077243343658023273207843539329055e197c57040819d7e36b2035cac5066a2d8a025c33516a1008e01186271332051c1dc81330046189c4cc8099028e159c1dc90cd1d32012c74684da8097044415684cd242a21f2011c15b0ace008c03594d7039602dc02584e50139008e0a583b923fa056c01183b90ace118405286dd0dc2058c0408567074e07e43428b0c81030ee404084b111ed058e1dc815b0296044c20f8151016e031c0dd908d0381056e9f2872902960ee48fe846282970ee42b3814700d6118c93e92b10395010e15682ff15bd008e011814b0086051c8c8899b1005052e01183b9083e46e439480a480470ee42b384e127ca19ec34086850d124da455280a5028e107ca5483e90bc650dc0118f668267107c1dc8567090502561658094801b2c04006412f873a0e8c1ad807481d30054074412790c2170a08fc49500e9047630e939907760ed45ca81a30d35044e0d284a6821707d406740fd933e2a1207dc27b14c903c6163806881df02b400a40db8a220d64a0940ab836a026c31387b50926408440e80c9018e277443d833d20e601de36d80aa80eb03c403a809501b501d600a8063186203c406d86a106c603f40858cb300ee10f44a6807509f6210c65d807118ba324c2c38cc480ef03ec0858cb30d1e03f45c28cad01e2036c3508cbf05121844077945917ca1b2c157888303ca324c3cd80771c92321207dc0fd06c6036c98880fb11063c42077c10b196632fc144868f01fa0d8c06d871f16120a7c19880ef11064c441e4410b81fa0d8c06d871f01460ef40f38cbf2622324c58482bd0d220cc46f683c91e2103f61b181bc80eb137c03a92d5039503ee06d8883022e410c4ed885b1ce611a2078c0f1196903de842909481e707d47f440f18b9a00545c281f5002a036c42d84e881df00542ca83592181039e043822a81bf) (q (ReplayFast.packedGroup 6 0x66022800f00060044004861d003e15b42f7401180060114354892480070104414804500121a340f381eb03c6000c30386e50c4618742e485fb00a200a485d8e8f058615ec47c80112621000e00481e7008a000c2a580192752156403740518012079c02285588033152c0f380df008220a4346856b023a4e2c9c291570af5000e00481e701be010441486a9008a1a3400180190046047498886f51cc23a2c51d804ba70a15ea00cc0030012078c0f581e701be0114025801922ae079c9d4806e803323e400c404b8d521bd49bd8e6114764d2c0374003808a012c00481e7001e1aa402880b70f0a000c37a829280070144022924d009601a400480df0bb6043400187170cb60a9c2d74051808a493402580090132079c06f80510bb653040aa81c080a30114988800f1d160104414868d26f609742bd404b8012037c1dd91ff0ec6037c1dd9399132d0116004800b008a188c02193850096037c9cc83bb038602240da80690052010402888290e4625640558c728097010c022800901be07ac025405196ba2d844888b56808b00240f380710012002c022804100be20a45ae8b1916c220142158e2b00062d5a022c04500a1017e02880090016017c1968331016231cc4788c208163017c1988051050606d4055c00918de24440018c6a80bf002402893a900de02644f74051a75201c4028957300dd014603880090dae29848ab81e300a2067c157947d26ca1ab40a288290faa02ac19a805f164d02ae0388a051512273c55f40778c5a19b202fc9a72456292a028c00901be23ec29380870ec9012e31183bb261e070a021c1e7001300240218ab701be021c025805f00a2010c95880091d66008c9239579258601c421f8d9916a236146798527291d012e02880430012012a02fc0510086002402f804b80962ada02fc00900be01dc759800915a901de02180092a79017e028800911e901460218009156e014469480871aaa1a5c355882925b22f9c5134051808601440048957099e037a028c0091b0a2adc51394cb00121b02021c04300120104419871b00a22d443df8c6480a301dc028862710b2037c0f2856b008220cc38d800918ca367472483ad00be27b460a405180ee01044178705001201446c28cf318ca184c6ce405180e2037c0b2856501560c2408d89bb203e0104417870510521f5496c800912a636646798c651a5240dc6ce842b051222d468a8ecb0fb6193c239849b031e03ac0a6862f00a102ae06f901f008220ac0048eb30d1a017468b955b0a7501de00480ab182a01dc021c1b5008501de0558043016218f4004804110523acc346807701ce345c059857b06563192059c009089d02c6004807122fe02c447a80df004600240998d288163010441580090d1a491c07388cf02663322055c07100861bbca07800919e61594a048b5115da181c759868d0aa202ac020882b013e4f5c63240ab808601160da8068808700246c280710a9a021c00486c10161009e9168569022e008c4a4401f823a229a00cd3110eaa0efc00840098156010441487f500123afc4158043008a01c425b84b50d12009c00c868d03ca11dc5ea801e8157261402088290fea3afc0218045096a00644b5809385fe0a32004c0270082010c00c88290fea185c00485c2808b261401386170086010441487f5008a037c04985c3073a0b740de40938ad24d745924045804e185c02088290fea3afc2df85a51ba6368c01dc2ad05fe1a94228868a804f00ec0138cfc8087010441487f51d7e00ec02180ed19f9010e0208787105100ee4c280190c4e037c0118043075a01144f293d3012600ec52f81bd05a253b2049c9850086037c0118019008a27949e98b87008220a43fa8ebf105602ac0384045875a3922021c04110521fd475f89850086037c00c804110524b64022809281572afc2a98dab01e231ba049c023157e28c46998be71ac101162b5849303ca0114055805f83be046c0184045976a0bfc04d856b0586142a021c04110521fd475f896a8077189c4ca8245283e068c23186df0cba4a741ee80928033009c5ae80270032127402088290fea16e430c93d3282e374c0218da2804f010441487f51d7d006602088330e36009c01d801900520daa01dc04110521fd402240278076017c0138019016601c40998b2680bf0104419871b02961fd402f80df07ea03ec3df80fc81f7017ca768ea70886017c2c586190c8e0e7416d87e5028e109c1f1844108e20e0424f87b92506374c1f0402781f6009c0b18070804f009c073805e82c7010441580190d1a007c58c415b8ad2045c538414b9052010207ec02701be010441487f500ba31144e98ebf186d039e06f805d909a0172059c60b0c322d7201dc01901be039c011803b293a0104414868d016601c201dc0df01ce008c2dc803b0c2e03f201dc68d0032010441580e701be008c01d8a8881cf010441487f501ce052c75f8a6e8297039c525804125ba20ca073c04110661c6c07387bf02961574593414b804e2c4c020882900321a348a9857a81cf31142ae8af5008220a40138faf17b1011675f8c6e804f009c4c2804110661c6c41886f910520b1c02f80190d1a039c1d8800f0612291c4d08af1110e2d0c1b3836b0a42532c2cb8259032a072402240e7804e003c98880fb008220a43fa8ebf2701009e0738026824f) (ReplayFast.packedGroup 6 0x67e1e2808681f706b410840a7842206b43448329041a1a1433d80710d96084431e81b503ce36f40e18215014e0e3425a80fb0006063404e82e10bd903ee07d80030266067c3f9818d1551029e3448211036a0074194821d048a15940534215872e10fa0e1c68906521594313809b05724fec0e1421393760052108c1e700062ed40438211006a010c2d48071108a08341e282091cce01ba108c07104222ed4043808900d2010c215821301324adc00f81a5051601ba109c08703ce000c2d482af0652184c1068813100a0f12108c071028a2ed404382110085081e043805f031a081a108c42b032a0694034820900de14243f341b7806a07da0cac089093201a20b4c21121d9048e303819503ce2bb2018c09b0ad6189c08d81e503be00c4aa980c2810b02140434047808e018c091805f00c6048c0da81a5020a012a023c169053a040c0d2821300c653fc2939319257206dc25b9323008e3bca109c16900c612341ba865a82d3040c03183d70ac2040c031851f004623ec98c81f10d0218a44164149829205a2108d0f50a7e41a2105c1e921ed0826034857100dd02ae2a685510155081e256851c84070fd41d541fb87ea128a03ac3f700e907be1fe807483db0fec03a41e987fe01d20f0c40100e9076e202807480db01b403a41d9881201d20ebc617040d074e378829a839f149c4eb41cd853a270a056cacb0159072e2ad8af283931a0c5a741698d921a7206cc16901b1009e0138062838f005409341c58aa2198a0e0c1050349063e0c781330c7644e202cc059009506ee1d180748373106c2018074835f3c3c786822d1dc505f60348099149e012a06ec6370cad00d6a73803503360a449218ec4806b037401a819b29ce06e40cd86ef06e2070206ec03529ce05f415781af033618840e080dd04a20b0c1909239278905f60d79230806b06eca7381bd0376066ca7381c503821d0406e804303be0594a738647160e00547ce81e507ea2a3c03885850efe05f487790f51e5a3ed4216842b006a11320e2c1bb0336539ca1241bba9ce06bc377819b037318841ae41af8dde18849b785990b3e06bc32e41b1826642f2001c0031b3d029600180a480ab000c02a408180060202077c00301dd036e00180da806f000c01b40ad800602b20d2c003146d068e0018202833f000c26a419580060b220c8c0031b4d063e00189e0831b000c573418b80062c520c4c00305d10616001894a82ff000c400417d800613620bdc0030fbd05ce001894282e3000c27f416b8006238a0b3c003086d058e00193ca82ab000c50d414d800653f20a5c003162d04ce0018d06824f000c288412180062bf208ec00318d903f60018d7881f7000c4f440f1800621d2075c00312f1039e001897281bf000c5ff40b380062e3a058c00319ad02ae0018ce88133000c63a4089800636ba043c0031a0501de0018c2280df000c6b340698006363a02fc0031a71014600188cc8097000c562404580062cc2021c0031b59010600187a5272e367a00fc003179d00660018b6280230c8493740098d960ad434540038012000c00c801101be0bfc00240118022002404c804518a2007c02187a700320044001800901be0bfc9e98023008207649de401f80320d7c00140198012079c00480110132002400888a7004600649e483bf0006011400f863f26960104754875510220484a6440419d164dec53088aa803f002400888a7077e07ac0f18867055e247c4ce921a8033002400888a700460efc02293ab27824dec043801925864e2c9a585d10ca215fc6da912b1fa243ec89f91490892124454194cb10ca1cc200cc0090132004600481e70022011400c86a9010e39cc29889af0586148c518401980820064022800f0d8a037c00f804b284e2d8200fc04100324e14022800f0d8a002400f93112732021c3588db510621be402f8335156a447c54440418d8a010430480870012007c02280df2732014498886b11b6a20c419686f900bf2c64a468b4880a3303c5718bf50506144c4b3911f00ea4e645f640418d8a0104025c011008a4c440258c5f00dd012e004801f0b5a004402288a7192a4ea498880871b69010600f80452622002404386b110524b64020832d16c22c9c29b8b32808330845fa85371801007e00880452622000c004804b1d1601440208043003e3684034404180a2012c0088045000600240f393c9003e017c5ae804116c1017e74593c92622017c60f832d00df4e14455405fa7924c4430780410d2a0cb4610401f914e007c2dd8c9480a3012c7458011008a4c440018009210a0144a7392cd17de017c03780770c1e1a541968b7503d607d40509087045e3e5203bd3111d164f2460f832d275222aa037ce8b16ba4c445718b190c1a1a542d58b1b104e1dbc414880500e20f1418582d515b1017e5ab8e8b2622017c034d2970d29017e5a98cf480a33a2c988868d163620a4a1c857b03ce0144607832d1691014658d882f0e0a4f2494b8051008219e45ae40519b5654ac0288c20809700240f3804a80a328243d6864c809700440229311001e006458d88291056012c368805100be296a028c00f0da22c6c414868d00d22c6c415800f00a1012e988868d0096003c98886cd024d01a65618d8d06062d8202fcb5d0d1a4dcc55f4051a7921a340208b5726e62aea020c0771515)))) (q (q (ReplayFast.packedGroup 6 0x1144a76403f803a0224a73800b256250547dd80430062017c00183d5007e011406f80b1041e0ea4850403f808602240058003003a011c25581cb010d00d6005801d00c6539c157800929ed00c602f8089006a01a400e81a5008e00c401f80870ab601bc09285032592394201fc351003900c600e80430016000c02382ff13622dec059861f29da074c3b18030806b00740d28089006a041428a855505fe018c0d1804b003e01bc0048077007e1f2c020d3f900e100fe255869125b2207c74d85a5073a3aa400185a9008500d601a801d00c6069428a855529ce029c0258019001201c40b18077095a191201ac01d034a0bfc00f811300dd00c690a83128043018c01083772732051c0998b28803b00c4044805f003a012c04c8691003a016401880a70666070401a803f053e0554020927301220b0c7014041867207dc0a2801d00b201bc08a81a4806b029c0b18bab0f12243a00ec0a7006a010400e809900be021c348855b00aa006403c804301fa37b419c80a900ee0ad404d40a98132015400c8079008603f40548713050a08d202ac099017601dc0b1832b09ce17dc021900f0235007600e8031008200d40578055031502be00a93990006015402189230031007600e8076808300c4044401d8082007201ac03500ee00c4087403586120d64093830721b100c606880bb00ee034431080db055a048c01881490dde18f40578dc3006a019c3bf843f01920374017802d03fe38f417e4149824601c406881e7000602ec0b1809900be01544ff808706562bea091c07101a2079ca7080a700be012c0e0840e81b701c406881e729c202ec053812701b601640c2801f0292012a06dc0d103ce538406d80992622029c05d812702c60cac3a740db8176036a084c9ff0991034604c80d10212057400592ff29c20064140805f02c6029c0ab812282bb006407e80992622029c2c8805e82af153c038410982fe05ac2b5810881a3055c0bf801900960344043808b01320a0402f80a700060634569916f0e2619bc0544157814e021c04c801900be156c1408691003200c4084816302d6048e090916c82131b2c08480110dc221ba08ec6170237079c00140a7814e000c3058042814f010c30780a6810b4b0c0424119a612356a073c20b1e5d02ee038811b028a010c01f803503ce000c422820d0176039c043860b0389039e00681188177003408c803f0d9653b40f380030d1e046c0a2800d00b2010c3058035108a08342d48be1023a10b407e8e3f088608a403480590176160c37e857300960264073817d10762b049c3826729650476259806e823706dc01fc1e7001a01640018099009600fc044411980960ccc04c403f81fa00fa08ad15517cd043e00480c2816b0abc05a40e3855e1d14071822102b901ee03d800281f7010c07e865481c700ac0e8407b80b2006403d804a816b50ec0ae8328810b022c14f81551bce08f2018c0710ad2017c2568691013215942b5808700621b1c2a58085000602d40f388e5003102d630d80a783ce0062042c05f13fe261a018c6e5003a01dc1958098801301c4008801d0c3a0034a3880a711e2055414f8031015a0abc0f580410dca02140fb94c126ca0b94485802f09720022042c0b5002202b408e9471055e07ac0ac890b028a007430e80a700821b2c0428ddb0d4a005c3f684b8810b010c0c88133010902d60ac8011003a51c40f580b7232217240718920814f003400781b5055e0044006801d0c3a0a7c04b8d57016a0c1c3b1925e806300140d8401d855e042404486cb001a003c517809900e2007402f854f0d221b1c053810f0b0603ec018410f8d9600340078a2f00f200c2084c00d15d90076006801d002207ac2fe80ef015a0edc0f18063063103ee142871b0e264e3203cc331013100460088079008200c400186190d1e021c07e8071036a154446d809880f303ec0438903011200c43658a2f01320a1419880710d8e000c347811900f2017a07dc0710aa2240c04480310d9628bc04c828506621b1c001868f0791029e006812302e10106370800d0081026e1928323028a01c410681c48063003400c401d8d960074517800e8023003c006c043001a08440da809b002201c40ab8145003a079c00180311bd237ec0538207010e01bc259851d0376045c0f840a784221b2c31e80888063079c001800d02b201c40a286cb042218f40da801d0062084c1038088813700340ac809b042608440da8cf90137003403881450d96084431e81b5003a079c00182af0646010c10685a9023a00c40cf880b0dee458c043400d83ee084404d800d0b3a0b7a006c2110136029c0f38003036a010c2d4856f00e2007400686890652083410e819f123e202c02f86f7138e021a006c211014e159408d800c814f15942bb400d8d96084431e81e7036a026c0d480710006003426280430b520ad43d48329032208340cf88070112063439394f0801b08440da801d098e00bc04d81a90d9618f4006858911da12243d4818e813708440da801d0d9618f40f380a701f6045404d8109098e00bc00680c282131594015810f001a042204dc5650136061c8df810f244103ee10881b5003a1b2c31e803103ce000c0c681e700e2000c07d82b50652083402185a9033e201c3938e3a81f708440da80fb00e2079c0018dbd0552010c0d1811d06c9) (q (ReplayFast.packedGroup 6 0x5214012947900c6130c1be80e5019611b409f802f0912104c1f28417118a124c703867d05420b1432392e9030201c400180170dda018c0128e730672206ca42819d019e097c72f87c502d2016c06b80530b9e07ea017c0030056005c376833900ce0df40728063005e0a8462e8e9f0cfa4bb420f8809058900be001833900ce005c017803b8cfa2312017c003002e1bb419c837d058a09340c18dce8057000c00b86ed06720df407280a31d0100967528002802f000c19c802700561a8c15691e1002a0bd417b8025187a07e42958ca110d2013c030810d249a1c945a380c707ce005a012c00300560ab419c86a305ee000c1f68003002a0ab43518005159632840128868805700ac01740378fa63082017c02f1fea3ffc16282b3025a40cc09a92ed1e5d00ae0179495004e22bc19c8103005600c408b8fff292e140c6e887c70df600dc5ba8a23062900de092813c8063009c0de402b805e0754703802a805f0ce49b8884505460754015d2f724bd009e0018e31005600bc013801920863ffc0368f2e805700ac017c5b1000500ae01390d906b22c1c9b882af0325009e70d80028033000c42d9371254a000c42d801901ce43a2010c5b71c1217641218656803b05d40de401981d2000c1579371009e018c00a809728e2006435083f1016e01cc397925e80331b2c3f682610f5e4e6c0639487280d004600682cf102a1372006c0030ad2158426181bc801744bc8a081e11ead000e00181e70006003400580110041003600e8003015a03bc0068155053e030c183802f2169004600e8003015a00aa004d3ff00e1000e00c801d001200c400e80190022058c001800d08960e74013802300ba02641958071008606240558654804f0064008802f003200440068015004d00c600c801100ed002651c800901d100ae0748a38801348b40044019801a006405d80770056021c025803b003200c400e803d00e2555c8b98036807b0034001868f003202ec0c2805902c604742a091df00de01a49df8070807700ac00c8031001a02ec0b180030d1e047400e802f002a0d6420c955702f900c600c802b0062003405d800d030a05ec001868f00b2058c2c1871b001a05341b54031801a026200cc02b0062006400680030d1e012c0428086806300ac0a5800d02fe016400180fb010e000c00e812f004100ae01580190056010c07e80030b5200340bf805902bd00be00681c68057003405d801d00460054093802786b203a486c4021801a06f200fc0350909003600e8063004602b4001800d05fe027c5928163003e496c0a581910b4e059c02c877c803f539c00682ff003a007c25a80210c7604cc87f40218b6600ea00fc00d05fe0074592809f00c6024c038808300a200dc078400d803a018c05680030046003401094e702f6064401785f3008604cc2ea801e8043018c00e800d0d4e009c00480ad00564ac401086cb0e8a0d3423d87f8805f1fcc6e9402b803a018c0568027001a0024157816300f60642004c01d015a008c00489bb02b5009e00e800d0d4e018c056802d245a0acc25b8027007a1fe2013c01d00c6008c056922d29ce05ec001800d28f200ac0e784b7056600b4353868f034a00bc36587f8801b007403180ad001a48b401f800901c5008600e8063015a009c0b380590006010c07e8023031200843478030807f007403180230042010c00680ad004e0164001868f01fa06240b380318a82477c0378071041250b4043400d803a018c01180ad0312010c01080030d1e0694a7381df001a00bc42689bb0c4a045c2258e7303420afc080839d028a01c41048547010d00be07e805900de021c025806900ee06542848326801b01c400e81df28e206841578043004608242bf802f058a225c629800d005a10fc043842b02e64122006c01d03ca0034a388e87168e02d41d783e707364afc2f5402f803a08240068059055e0794a3881a1015a000c02185a9004604444bf903b050e2d1c1f3839b041a109c0cf880b0dee4dac0374021803a1bcc03185270ac2069c0758173099e00740e6804b00c6008c0438047258600640458f6d05863dc200ec021006200bc00c82830c8e05cc00e803f0586558a00ec05f0042007403781a50a0605cc02385312ad100fe7f682f91fc10086018802f00320a0c00e9415004200fc0018fbb1bae01dc4068042807f007417f80630062191c00281328043007417f8063005e00c432380452766008400281e306be460c10f8121215500860178031003a505402f8691003200847dd8dd702c600fa022c01d05fe00c40178b8d003100fe03f8076806b03148f44021803a00c43239311006a0084001804300c60164004802f0032248c03b403580be156c043402f80be079c001802f010e03b43fd86c30ab6063401a86c9003a029c8d5832f009606d40348de300dd00d601780870062079c0018647014e156c1d480ed0ff61b0c01a8077032a003422b804b01f605b40844035803a011c0eb84ab00dd00be017869100bd00be017804b00b200740528077065e058c053853d0bee079c0408002805f189c00e803d29020de401a8493005e00b400d9220806b0dec5534031806226bc0448031006a002c001801d29ce017c01f81b5034a0164a7b8683055253b404383a900860b1c0d181630b5201bc2818538807f007c0188089007e) (ReplayFast.packedGroup 6 0x24401c805500c203d4087811703ca464c0378a530222077c0fe8227109e037402cc0a12565004e002800b000600d404880b10072015403080f5021e045c0f2919300de294c0888ecf0c4219840c1807100b203b40cc80a10236004c88d8121892e33aa08dc02b2235045e15f80048223024421d83911caa197a087c77f024103d672494492901028623180c900260252037c003025e02c401c85ad0146024432088e90bd1002e00282c30072024404d8099025e002c0ef81fd0142043401a80c10166015405886db0dc219042f581c90bd207943f68931027205dc3f5400b807201bc048809b013200d408b80910136026403780550162466c0388035025a1b8c07a84dd02964f940888023078e0fac09c8761001503fe2a6855119d502ce04c80350dc602ca037c0ff00fe024404d8099029e028409793c7007201bc0358283219613f4040406f825e4f1c02a80b1006a01bc28a8153018e445a07fc0910136046c04c8035018203fc0509311021e2c9c19887bf0f1234a44408e22821f024404d811b013200d40a780a1025e4f1c01c9311021e0cc40aa415398a6054c10d415580aa02c401a80df134e314c10d851502a7038459e410f8122026c04c80c101fe02840a9810f0d2200a40aa410f880e14545b08611021e432a0a9c69101420a041b58789271615ec99d861502a503fe00286e30db61b8404885ad2a320bc449082c301fe290a0a9d37b273236720a7c0a10122026c04c93111a461a440a7815316920a046c6861502ab4e2c9c3415386622d220a7c09101360264031414d80fe0a0477e411b80720244050809b00e6026402a80190052432c08d90c0829703d426e93fd02ee044200fc09d011a348a00bc017003d00f601e8a9681fb03f41a340b3859e0372005c14b0016052407340558166015207fc0ff23cd00fe01f8a96829705340a581d903de3cd20a6cf3722120784887414b9e7207a48854095812a2e4208dc11b231a0312005c00b02963d340f78f5a829707640f49132829315c400a414793f20da200fc01f224d04fe244802f801a05443b484b509b50096012802e812b00945b24003812a000a051c0a3000504d67a58002826700940a9412f804a2382096c025037d049e50f8002824728cc0014121804a137a08ec0250e95046e3cb8002822b27340014111800600942c6410f804a1f5a086c0251669042e01285fa821317140014101804a119a07ec025155d03ee01293f081eb0f2c00140f1804a0d52077c025143103b601290d481d7009470040e9804a22ba073c02529290396012877481c700944c640df804a097206ec0251bc1036e3d1800281af53bc00140d18f1a000a067c025268d032e012949a819300947ff40c7804a401a062c025292d030ea3680028183009492640bb804a509205bd42b000502d601283408167009458340b1804a1d02057cd3f000502ae62e800281534af400140a7a712000a052c4eb0005028621e8002813f47d4001409d8a5a000a04dc6b9000502663758002812f1ad400140938d46000a048c6a100050236295800281171ba40014089804a30ea043c02518b502160128bd8810700945394081804a313a03fc025188901ee0128c3280f300941ac4077804a316203ac025138901ce012829e80df00944c8406d804a2df2035c02518e501a60128c6480cf00946354063804a3182030c6b70005017e294800280bb000c01291a1019202dc19e848b1da500a6012802880b30094335405780d6000a01dc02500750076012801c80ab00943ff4053804a00e404b4051804a52ea027c0030a56011a025c003000a287c006404985860012023c00310b60012022c003000a008c42d4037806e3fcc66c87d317d900de01b8d64802b009400a90430032009c4578a1d00da3cea021c0251cda053a01fc025037a00f6012800300722e7c6898c450666001407489fb05960494139803d05a61cac3c592e706d234dc13e82812a0e2c9a01ec0250006001407482cb0a5a0ce4a4b81f70e6a39b465580e1283500ee39a82a48073000c1808004806b00940de4031a69e2dd2012c003060a001200bc0171e8e01d47a7401fa26207b47ac401783b607a489140058006005c156801f23f6013c3dd810d002a1a8c5888a87000a478c976895d00922b94a39401f802e00940184017802e007c47480c112f9005e00b90d8803f007c038402780c600641ac401f8006009c00f948511c100ae8ac8a1c803f007c0158027111e0462017c9c5051228d200fc0c50192009c2c0801e8057031406480270b024d5c00fc01721ae4864849826d21724bb41028f2c802f000c01380170dda0ce4012802b06fa039400f8071005e4d5c87d402f8006009c00b86ed06720df4072802b003e01c40128e73290a067407a810b023100b667b81f5172100ae001801700c6130c013802d135a00ac295802f0ece478c001808d002d00be001801700760b12016c071000600b400b8027005e00d4376833906fa09bc13480251ce652140ce8b93023203d47918bc0805b000c00b86ed06720df40728027005e032410d803504de0a3c1299485004a51e403184c31ce6104c20b8151118a00b400d837f256219f40f980a10b720b1497480711036033c72f87c5013a05a402d80390406035c3c887950002015c87e402f8006005c37683390356))) (q (ReplayFast.packedGroup 6 0x4c4201fc00d14a500f600688208077004445b403780221962018c011290100be0088b1c804b003403f4023801a27ea00ec00d1351006e0068d2e803300345cf4017801a34a200ac00d1a25004e0068d368023022c001400f8146000e01780030072003c008801b01910046007803901fa000c00081432129003e0008003007228ac012816f2115000e00181030072003c07e8012801f000c0818011055e01c400d801900a600e4071802325da003c00a8081002207dc0a280030206006c01c82af01c6014c36580d3167a00040588101004e1f04043915d026d004600b80391ce6000c01c8011001e040c00e92ed000200bc080810d01a622fa00ec039006e00540138e730a45005e00180390206005c01b802725da214200bc02f021a0072007c003001e0a2400b810300724bb40184035813a00d2018ce7301a9004e0178039002601e402a82af01c6008a017c0010072421200ed2ed2565005e01c8003021a005c01d400f8072000c007801d005e09f40868017806e39cc0138677002d00be01c801100f200049768128803b00340018103001e00e43658019055e014c071801b0046000405892ed13aa00740138255265a294c53e4023813a4bb44ea400f8006003c0828ac2803700e4011400f801e003403f82891a6d003e006800f03ce01fc01c801b2622348c0148d37173e34a4347861113e22fd45da8d3319a201f475f4029801a00fa00dc00d000600dc0138677003600f400bc0af0366042c3b18016801f00340018073029a011c007809d00364bb400b401b801a026401c81a70aca00fa00bc103002d003e006814d00e600e40018103001e009c9768e73002f149409d8e92801f4bb4006814d00e600e40018103001e13ec09d8e930166026a007c00d029a01cc1a18017001e00d200bc00d26220534039807f0072031403c937f151a42fc73f9181003a181c512917900690056006807f0a060202001c003002e079c0348015002e0004001855f0072079c5df83df1b31000e00180530052162c00b81e5021a464c00d4029802a0004001801700720abc071805300321b2c014809d021200bc0408057175a0f7c6b0402f801a00bc5e28b9f1722140c3d0402f801a049482690190a062a62014cd87177228046a64003808e00e400a80170052000c01b81e70cee0424017800d00f200c434885030102015c07394631d5e2eb460084bd0ee100c60068079018a18ec450911c805f00a400b80370cee04240f3809d000600e403c9117001a031406580cf0f420252014c00d007200a403f869100c6145403680850d920aac0178091010212ac6e881250d3e1ef43b787c909e6019498d84f8805f00e48428039005201b403c802f01960124079402f807201b4000806703ea03da014c039002a00a460780e906562ee46a682890f9900a60148039005700346898bf50fa62e7a014c039002a14540148dd10f8e1c6c37d89ed006204f2014c00d0d224c4401c8015175a300414494590c12358200ac0150072014c976801b00470144078401b80923bda00ac03900f2004400a4017805201cc0248fec802b01247fc4011994601aa006c0710036004402d8023011a017c006800101620fc48cd80150ad2005c26b80eb265a3bbc090802b0292359408f80b88047006c2b4802300b1003602580232086023400684da8047016c33d804f013500568a28f5f03d244da008c0390022162c0278047001a244c01a4011802200540744011802200546a640118022005602f80010ac2016c2d1813f008e045400680e501c2107a008c57f00b6011c052804f0022011460786c900f20584038802f096602f40268bb901de0aac02d8015177202b4052802327b636146c38ceb01fe23f202dc01d00b606e4023801d0019016e00e8001005e0264058405980921372010c053011604d42f585b50b66196c01080f080870e2402e400d80920f041d78043001a00d4060802300b2066c09c804c80b302ec211400d8092003426e867b016d010e1d7800102a2036c0584005820e001201bc123000900ce44b8004804f025c002401d80c2001200dc0350086035a009c039004d0006002806f0016018427d8003006a04bc0098e1500021b942a585690ad601c40bc8661007201540fb80df0d8e1784019801b0af60074256878901d2051c03d898700ed00ce34786911a51007636385e10036227c2568db126ae00ac01b8132800300e4000401b80fe05349c34001800604bc47480050016000c02a80350182049c09780131c2a0594058806f00c2003c023919b1ce6028400e8197023a32ac05d83cf019a1b9c000801b0c82029c02c83e701a1006e048922d280d0006111801b00660164320862908863bb4959808f018e032438880d31eb2203c0d7805b00023d7a02cc005079e049c0538eb501a2104c02c40a1800a002c0238e73000602c402a8035025e004c70a806f01424a3c8c940a1800a018406080c30c82198436e80a7024e03441f380a081a3024472a8a53083d030e04885e90e661a1c2ba8b468143001403092f90dce049c04886410bb2187ca6084b901a1004e00180b1025e00d404880130d9600e4a388c53055e079407d8179195605640618aa0802700140058127000a002c00180350162018401c805501ea043c1278005058600140058003016204bc009810d006a) (q (ReplayFast.packedGroup 5 0x2efc51381f500222adc0018d55001200548428012802b003c6aa863d0029004e023800f00722efc51381250026027400ac04d1b09004e05f9015016a04c2008c00f00722efc513801702263552006c039001a00a4008807500da020c08980808023010c006800b0072004c51a89b3002218840fa80370029004e021800b001a00a401c801303be080400c8bcd14aa18841998bad005e2f9a00cc1f5000600560238009006a4262009c0290026357c52581131665004e014803914aa2b6484f86651759004601c89b31abe269a006c043002a00240098a350a063592004c4fb00220024006802309fa282a00ac00b0b4e00140038019002a009403580ab010215e40444019946a008c055812b1415005600280070016005402385a7000a001ca0680190156006c00f80110091006e00d863d1a9a15e4675401980262d840188d010af2359200ac5a7281a00540098b61006234042be8070802b00e4055801d002a00ac0258019024a014c0199018803b162c00d862100e200dc2bf857d092e00b484d401b966615e458c400b801e00140038039178a28ac00d8d9300ce00740218da5001602ac6ad8cf70956049434f94c50f7a1dbc3e4943f09ee306c48c811900e1007600d8a2b00722f1455d81131ab5002e27d80111ab613ec005801b09fa361a002c00509f6002c01c8021210a0072010c0210b1600e402a401d804e008401c8005001a0b344d584fd003900362c5800d0a2a0052013c0391ce5008600284fb0012000c008c0470016245c07c4009809235342818a1c800b011c0078021000a02740048d551b0a00e40268bbe8013011c0108005013a00240408063007201b409281410e6e1f240204009801200e40238021000a007c00a804d00310026023800f0d1e001404e8045004e002401c8bad0022336430b83a913e2300436582af007e3d1a008c003015218ac16380110002356a004c047000a02740108039007600f4a6287c725b21bec3f4804f00122ee2027c2d7004100f65c8804d19d500ee02380050006029c13e809d004200ec01e80010072361c5e2804d885201c201ec7571ba500ee00180a704fa1b5438140218072003c00180751416008c2558a27007618ac05489eb0c2e0ea4a6287c30bee3af451580211d1626244dc403b801e011c00280031366027450e8a0b144e0114518860b0b5200ec4f5854300e100ee00780750046289c01e80a704fa51644dc803b00e203644c740118b9a07d47b194111e25001602383f30016000c04f8093009a001459e80110849013621180468087191c00140118022010a006c00d03b9012e0068272809300346914045801a) (ReplayFast.packedGroup 0 0x4bb4000800f000a001c0058039001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40056 : (runProg 6 (evenMask 217) (s40056,get4 s40056 0) p40056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h76 h80 h82 h84 h90 h94 h104 h107 h109 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s40056 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R (R Z7150 u52 52) u116 116),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R (R Z4870 u76 76) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1827,Z1827⟩,⟨Z2743,Z6124,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4206,(R Z7568 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1193 20),(R (R Z5001 u63 63) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1997 7),(R Z5659 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),Z6500,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z436,(R Z4539 u117 117),Z7769,Z436⟩,⟨(R u90 Z1424 90),Z5252,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2245,(R (R Z5751 u63 63) u127 127),Z2245,Z2245⟩,⟨Z3328,Z6761,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z689 80),(R Z4740 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1663 1),(R Z5445 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3610,Z6923,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3839,(R Z7238 u28 28),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),(R (R Z4890 u76 76) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1868 u116 116),(R (R Z5585 u63 63) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z2813 126),Z6200,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z296,Z4330,(R Z7644 u28 28),Z296⟩,⟨(R Z1231 u84 84),(R Z5027 u107 107),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2052,(R Z5680 u109 109),Z2052,Z2052⟩,⟨(R u121 Z3046 121),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z497,(R Z4602 u107 107),Z7799,Z497⟩,⟨Z1487,(R Z5273 u117 117),Z1487,Z1487⟩,⟨Z2261,Z5772,Z2261,Z2261⟩,⟨Z3385,(R (R Z6837 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4780 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,(R (R Z5473 u107 107) u109 109),Z1723,Z1723⟩,⟨(R u80 Z2499 80),(R Z5863 u117 117),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3653,(R Z6977 u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,Z7266,(R u65 Z62 65)⟩,⟨Z1105,Z4926,Z1105,Z1105⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5613 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6280,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4390 u109 109),(R (R Z7703 u52 52) u116 116),(R u71 Z328 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5054,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2157,(R (R Z5707 u63 63) u127 127),Z2157,Z2157⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z6648 u52 52) u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4660 u117 117),(R Z7843 u104 104),(R (R Z571 u16 16) u28 28)⟩,⟨Z1574,Z5292,Z1574,Z1574⟩,⟨Z2313,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2313,Z2313⟩,⟨Z3446,Z6857,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4832 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1753,(R Z5499 u117 117),Z1753,Z1753⟩,⟨(R (R Z2584 u18 18) u52 52),Z5964,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3710,(R Z7022 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4062,Z7340,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4978 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1971 u104 104),(R (R Z5637 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6448,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4478 u107 107),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1372,Z5233,Z1372,Z1372⟩,⟨(R Z2187 u122 122),(R Z5729 u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3201 126),Z6715,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4710 u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1605 u127 127),(R (R Z5311 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2386 126),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,Z6882,Z3524,Z3524⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z4851 u76 76) u109 109),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1788,Z5527,Z1788,Z1788⟩,⟨Z2657,Z6040,Z2657,Z2657⟩,⟨Z3754,(R (R Z7051 u52 52) u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R (R (R Z7165 u52 52) u104 104) u116 116),(R u1 Z12 1)⟩,⟨(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R Z4874 u76 76) u107 107),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52)⟩,⟨Z1836,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1836,Z1836⟩,⟨(R u62 Z2774 62),Z6136,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z247,(R Z4239 u117 117),(R Z7578 u28 28),Z247⟩,⟨(R u20 Z1200 20),(R (R Z5011 u63 63) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2021 71),(R Z5664 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z6513 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4551 u63 63) u127 127),(R Z7777 u104 104),(R Z465 u26 26)⟩,⟨Z1447,(R (R Z5257 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2249,(R Z5755 u107 107),Z2249,Z2249⟩,⟨Z3339,Z6773,Z3339,Z3339⟩⟩,⟨⟨Z705,(R Z4745 u76 76),Z705,Z705⟩,⟨(R u65 Z1689 65),(R Z5456 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z5847 u117 117),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3615,Z6928,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R Z7248 u28 28),(R u65 Z30 65)⟩,⟨Z1076,(R Z4896 u76 76),Z1076,Z1076⟩,⟨Z1876,Z5592,Z1876,Z1876⟩,⟨(R Z2821 u117 117),Z6224,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4340 u109 109),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u7 Z308 7)⟩,⟨Z1235,(R (R Z5032 u109 109) u117 117),Z1235,Z1235⟩,⟨Z2083,Z5690,Z2083,Z2083⟩,⟨Z3071,Z6580,Z3071,Z3071⟩⟩,⟨⟨Z515,(R (R (R Z4618 u63 63) u107 107) u127 127),(R (R Z7813 u52 52) u116 116),Z515⟩,⟨(R Z1498 u94 94),(R (R Z5277 u107 107) u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2280,(R (R Z5778 u63 63) u127 127),Z2280,Z2280⟩,⟨Z3413,(R Z6842 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),(R Z4803 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z5478 u107 107),Z1729,Z1729⟩,⟨(R u57 Z2512 57),(R Z5869 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,Z6986,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3991 u76 76),Z7280,(R u65 Z66 65)⟩,⟨Z1112,Z4935,Z1112,Z1112⟩,⟨Z1931,(R Z5618 u107 107),Z1931,Z1931⟩,⟨Z2881,Z6292,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z332 71),(R Z4408 u117 117),(R (R (R Z7725 u52 52) u104 104) u116 116),(R u71 Z332 71)⟩,⟨Z1352,Z5209,Z1352,Z1352⟩,⟨Z2162,Z5711,Z2162,Z2162⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6668 u52 52) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z609,(R (R Z4672 u63 63) u127 127),(R (R Z7849 u52 52) u116 116),Z609⟩,⟨Z1580,(R (R Z5297 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2320,(R Z5796 u107 107),Z2320,Z2320⟩,⟨Z3452,(R Z6864 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z828 1),(R Z4839 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1757,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1757,Z1757⟩,⟨(R u82 Z2605 82),Z5988,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3716,Z7026,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4088 u107 107),(R (R Z7357 u28 28) u104 104),(R u20 Z155 20)⟩,⟨(R u71 Z1158 71),(R Z4983 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1975,Z5645,Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6464,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4491,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u1 Z389 1)⟩,⟨Z1376,Z5237,Z1376,Z1376⟩,⟨Z2198,Z5736,Z2198,Z2198⟩,⟨(R u126 Z3301 126),Z6725,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z658,(R (R (R Z4719 u63 63) u117 117) u127 127),Z658,Z658⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5422 u107 107),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2393 126),(R Z5817 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,Z6895,Z3534,Z3534⟩⟩,⟨⟨(R u82 Z909 82),(R Z4856 u76 76),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1797,Z5536,Z1797,Z1797⟩,⟨(R Z2661 u116 116),Z6060,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3759,(R (R Z7105 u52 52) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,Z7185,(R u1 Z18 1)⟩,⟨Z1038,(R (R (R Z4879 u76 76) u109 109) u117 117),Z1038,Z1038⟩,⟨(R Z1844 u52 52),(R Z5573 u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 Z2783 62),Z6160,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z270,(R (R Z4250 u63 63) u127 127),(R Z7594 u28 28),Z270⟩,⟨Z1212,Z5015,Z1212,Z1212⟩,⟨Z2033,Z5670,Z2033,Z2033⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6528 u52 52) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),Z4566,(R (R (R Z7789 u52 52) u104 104) u116 116),(R u90 Z476 90)⟩,⟨Z1458,Z5262,Z1458,Z1458⟩,⟨Z2253,(R Z5759 u107 107),Z2253,Z2253⟩,⟨Z3372,(R Z6808 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4771 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R (R Z5463 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2475 u64 64),(R Z5853 u117 117),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3632,Z6965,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R Z7254 u28 28),(R u65 Z34 65)⟩,⟨Z1090,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z1090,Z1090⟩,⟨Z1893,(R (R Z5597 u63 63) u127 127),Z1893,Z1893⟩,⟨(R Z2849 u63 63),Z6248,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4358,(R (R (R Z7680 u52 52) u104 104) u116 116),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5038 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2093 57),Z5696,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6596 u52 52) u116 116),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4636 u109 109) u117 117),(R (R (R Z7825 u52 52) u104 104) u116 116),(R (R Z544 u76 76) u107 107)⟩,⟨(R u62 Z1515 62),(R Z5283 u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5783 u117 117),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3425,(R Z6847 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z798 80),(R Z4811 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1741,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z5890,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,(R Z6995 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4016 u76 76) u107 107),Z7291,(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),Z4960,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1946,(R Z5625 u109 109),Z1946,Z1946⟩,⟨(R (R Z2904 u52 52) u64 64),Z6416,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4419 u63 63) u127 127),(R (R Z7732 u52 52) u116 116),(R u7 Z337 7)⟩,⟨Z1360,Z5216,Z1360,Z1360⟩,⟨Z2171,(R (R Z5716 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u62 Z3183 62),(R Z6688 u104 104),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z623,Z4682,Z623,Z623⟩,⟨Z1585,(R (R Z5302 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u62 Z2356 62),(R Z5804 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3498,(R Z6869 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4843 u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1761,Z5509,Z1761,Z1761⟩,⟨Z2630,Z6008,Z2630,Z2630⟩,⟨Z3732,(R (R Z7034 u52 52) u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4112,Z7364,(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),Z4989,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),Z5650,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),Z6480,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4506,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z418 65)⟩,⟨Z1387,(R Z5243 u117 117),Z1387,Z1387⟩,⟨Z2207,Z5741,Z2207,Z2207⟩,⟨(R u126 Z3305 126),Z6737,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4727 u63 63) u127 127),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1639,Z5428,Z1639,Z1639⟩,⟨Z2402,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2402,Z2402⟩,⟨Z3574,(R Z6907 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u20 Z919 20),(R Z4861 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1816 u107 107),Z5545,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2665,Z6080,Z2665,Z2665⟩,⟨Z3764,(R Z7133 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R (R Z7225 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z1049,(R Z4886 u76 76),Z1049,Z1049⟩,⟨Z1859,Z5578,Z1859,Z1859⟩,⟨(R u62 Z2790 62),Z6184,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z292,Z4319,(R (R Z7628 u52 52) u116 116),Z292⟩,⟨Z1224,(R (R Z5021 u107 107) u109 109),Z1224,Z1224⟩,⟨Z2044,(R (R Z5676 u107 107) u117 117),Z2044,Z2044⟩,⟨(R u57 Z3022 57),(R Z6548 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4582,Z7793,(R u90 Z486 90)⟩,⟨Z1469,(R (R Z5267 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2257,(R (R Z5764 u109 109) u117 117),Z2257,Z2257⟩,⟨Z3378,Z6820,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4775 u76 76) u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1704 65),Z5468,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2484 80),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3644,(R Z6972 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,Z7261,(R u1 Z39 1)⟩,⟨Z1100,Z4922,Z1100,Z1100⟩,⟨(R Z1919 u109 109),Z5606,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2858,Z6264,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4366 u63 63) u127 127),(R Z7694 u28 28),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R Z5047 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5703 u117 117),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6628,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z555,(R (R (R Z4645 u63 63) u109 109) u127 127),(R (R Z7832 u52 52) u116 116),Z555⟩,⟨Z1553,(R (R Z5288 u109 109) u117 117),Z1553,Z1553⟩,⟨Z2299,(R (R Z5788 u63 63) u127 127),Z2299,Z2299⟩,⟨Z3437,Z6852,Z3437,Z3437⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1749,(R (R Z5493 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2560,Z5918,Z2560,Z2560⟩,⟨Z3691,Z7003,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4038 u76 76),Z7334,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z4967,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,Z5632,Z1956,Z1956⟩,⟨(R Z2926 u116 116),(R Z6432 u104 104),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4467 u63 63) u127 127),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),(R (R Z5221 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2180,(R (R (R Z5724 u63 63) u107 107) u127 127),Z2180,Z2180⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z6696 u52 52) u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z631,(R Z4696 u117 117),Z631,Z631⟩,⟨(R Z1601 u127 127),(R Z5307 u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 Z2364 62),(R Z5809 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3510,(R (R (R Z6876 u52 52) u104 104) u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z853 65),(R Z4847 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R (R Z5520 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2651,(R (R Z6024 u52 52) u116 116),Z2651,Z2651⟩,⟨Z3738,Z7042,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4120 u63 63) u127 127),(R Z7378 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z4993 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),(R Z5654 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z6493 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4524 u109 109),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u65 Z427 65)⟩,⟨Z1391,Z5248,Z1391,Z1391⟩,⟨Z2213,(R Z5747 u117 117),Z2213,Z2213⟩,⟨Z3319,Z6753,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4732 u63 63) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u80 Z1651 80),(R Z5434 u107 107),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2423,(R (R Z5833 u109 109) u117 117),Z2423,Z2423⟩,⟨Z3591,Z6919,Z3591,Z3591⟩⟩,⟨⟨Z958,(R Z4866 u76 76),Z958,Z958⟩,⟨Z1820,(R Z5552 u107 107),Z1820,Z1820⟩,⟨Z2732,Z6100,Z2732,Z2732⟩,⟨Z3780,(R (R Z7143 u52 52) u116 116),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,Z7154,(R u1 Z5 1)⟩,⟨(R Z968 u84 84),(R (R Z4871 u76 76) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1829,(R Z5561 u109 109),Z1829,Z1829⟩,⟨Z2744,Z6127,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4214,Z7569,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1195 20),Z5005,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u71 Z2016 71),Z5661,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2960 121),Z6504,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z440,(R Z4540 u117 117),Z7772,Z440⟩,⟨Z1427,(R Z5254 u117 117),Z1427,Z1427⟩,⟨Z2246,(R (R Z5752 u63 63) u127 127),Z2246,Z2246⟩,⟨Z3333,(R (R Z6762 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z691 80),(R Z4741 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1666 1),Z5452,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z5840,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3611,Z6924,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,Z7244,(R u65 Z27 65)⟩,⟨(R Z1073 u117 117),(R Z4891 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5586 u63 63) u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 Z2815 126),Z6208,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z297,Z4332,(R Z7645 u28 28),Z297⟩,⟨Z1232,(R (R (R Z5028 u63 63) u107 107) u127 127),Z1232,Z1232⟩,⟨Z2053,(R (R Z5683 u109 109) u117 117),Z2053,Z2053⟩,⟨(R u121 Z3048 121),(R Z6568 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z499,(R Z4603 u107 107),(R (R Z7801 u52 52) u116 116),Z499⟩,⟨(R Z1495 u94 94),Z5274,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2262,(R (R Z5773 u63 63) u127 127),Z2262,Z2262⟩,⟨Z3386,Z6838,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R Z4781 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R Z5474 u107 107),Z1724,Z1724⟩,⟨(R Z2501 u104 104),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3654,Z6978,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R Z7267 u104 104),(R u65 Z63 65)⟩,⟨Z1106,(R Z4928 u107 107),Z1106,Z1106⟩,⟨Z1924,Z5614,Z1924,Z1924⟩,⟨(R Z2876 u127 127),Z6281,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4392 u109 109),Z7704,(R u71 Z329 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5055 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2159,(R Z5708 u107 107),Z2159,Z2159⟩,⟨Z3124,Z6652,Z3124,Z3124⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4669 u63 63) u127 127),(R (R (R Z7844 u52 52) u104 104) u116 116),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1577 u63 63),(R Z5294 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2316,(R (R Z5793 u107 107) u109 109),Z2316,Z2316⟩,⟨Z3447,(R Z6858 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4835 u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1754,Z5500,Z1754,Z1754⟩,⟨(R (R Z2586 u18 18) u52 52),Z5968,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3712,Z7023,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4064,(R (R Z7341 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z4979,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1972 u104 104),Z5640,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2935 57),Z6452,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4480 u107 107),(R Z7747 u28 28),(R u71 Z366 71)⟩,⟨Z1373,(R (R Z5234 u63 63) u127 127),Z1373,Z1373⟩,⟨(R Z2188 u122 122),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 Z3202 126),Z6718,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4711 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1606,(R (R Z5312 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u126 Z2388 126),(R Z5814 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3528,(R (R Z6883 u52 52) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z4852 u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1790,Z5530,Z1790,Z1790⟩,⟨Z2658,Z6052,Z2658,Z2658⟩,⟨Z3756,Z7056,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R (R Z7168 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,⟨(R Z1839 u52 52),Z5566,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 Z2777 62),Z6144,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z267,Z4243,(R (R Z7586 u52 52) u116 116),Z267⟩,⟨(R u20 Z1201 20),(R Z5012 u107 107),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u71 Z2022 71),Z5665,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6516 u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4552 u63 63) u127 127),Z7778,(R Z466 u26 26)⟩,⟨Z1449,Z5258,Z1449,Z1449⟩,⟨Z2250,(R Z5756 u107 107),Z2250,Z2250⟩,⟨Z3351,(R (R Z6777 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4747 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5457,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2454,Z2454⟩,⟨Z3616,Z6929,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R Z7250 u28 28),(R u65 Z31 65)⟩,⟨Z1078,(R (R (R Z4897 u63 63) u76 76) u127 127),Z1078,Z1078⟩,⟨Z1879,Z5593,Z1879,Z1879⟩,⟨Z2825,(R (R Z6228 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),Z4344,(R Z7651 u28 28),(R u7 Z310 7)⟩,⟨(R u57 Z1248 57),(R Z5034 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z5691,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6584 u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z519,(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R Z7815 u52 52) u116 116),Z519⟩,⟨(R u62 Z1504 62),(R Z5278 u107 107),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2282,(R Z5779 u117 117),Z2282,Z2282⟩,⟨Z3415,(R Z6844 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4804 u76 76) u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1735,(R Z5479 u107 107),Z1735,Z1735⟩,⟨(R u57 Z2518 57),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,(R Z6987 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4004 u76 76),(R (R (R Z7285 u52 52) u104 104) u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1114 82),(R (R Z4936 u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1936,(R Z5619 u107 107),Z1936,Z1936⟩,⟨Z2888,Z6404,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z333 71),Z4411,(R (R Z7728 u52 52) u116 116),(R u71 Z333 71)⟩,⟨Z1353,Z5210,Z1353,Z1353⟩,⟨Z2164,(R Z5713 u117 117),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6672,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z615,(R Z4677 u117 117),Z7850,Z615⟩,⟨Z1581,(R Z5299 u117 117),Z1581,Z1581⟩,⟨Z2348,(R Z5800 u107 107),Z2348,Z2348⟩,⟨Z3454,Z6865,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4840 u76 76) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1758,Z5506,Z1758,Z1758⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5992 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3718,(R (R (R Z7029 u52 52) u104 104) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4092 u109 109),(R Z7358 u28 28),(R u20 Z158 20)⟩,⟨(R u71 Z1161 71),Z4984,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1976 u104 104),(R (R Z5646 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2940 57),Z6468,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4498 u117 117),(R Z7753 u28 28),(R u1 Z392 1)⟩,⟨Z1377,(R Z5238 u107 107),Z1377,Z1377⟩,⟨Z2200,(R (R Z5737 u63 63) u127 127),Z2200,Z2200⟩,⟨(R u126 Z3302 126),(R Z6726 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z661,(R (R (R Z4720 u63 63) u117 117) u127 127),Z661,Z661⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5423 u109 109),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2394 126),(R Z5821 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,(R Z6896 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1813 u107 107),(R Z5538 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2662 u116 116),(R Z6064 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3760,Z7107,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R Z7217 u28 28),(R u65 Z19 65)⟩,⟨Z1044,(R (R Z4881 u76 76) u109 109),Z1044,Z1044⟩,⟨Z1846,Z5574,Z1846,Z1846⟩,⟨(R u62 Z2786 62),Z6168,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z271,(R (R Z4251 u63 63) u127 127),(R (R (R Z7595 u28 28) u52 52) u116 116),Z271⟩,⟨Z1217,(R Z5017 u117 117),Z1217,Z1217⟩,⟨Z2041,(R (R Z5671 u63 63) u127 127),Z2041,Z2041⟩,⟨Z3018,Z6532,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z483 90),Z4570,(R Z7790 u104 104),(R u90 Z483 90)⟩,⟨Z1459,(R Z5264 u117 117),Z1459,Z1459⟩,⟨Z2254,(R (R (R Z5760 u63 63) u107 107) u127 127),Z2254,Z2254⟩,⟨Z3373,(R (R Z6816 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z4772 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5464 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5856 u63 63) u127 127),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3633,Z6967,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3864,(R (R (R Z7255 u28 28) u52 52) u116 116),Z35⟩,⟨(R Z1097 u18 18),(R Z4901 u76 76),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z1894,Z5601,Z1894,Z1894⟩,⟨(R Z2850 u63 63),Z6252,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4359,(R (R Z7683 u52 52) u116 116),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5040,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2095 57),(R (R Z5697 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3104,Z6600,Z3104,Z3104⟩⟩,⟨⟨(R Z545 u107 107),(R Z4640 u109 109),Z7827,(R Z545 u107 107)⟩,⟨(R u62 Z1516 62),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3427,Z6848,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1743,Z5488,Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z5902,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R (R Z6996 u28 28) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4024 u76 76),Z7320,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1129,Z4964,Z1129,Z1129⟩,⟨Z1948,(R Z5626 u109 109),Z1948,Z1948⟩,⟨Z2908,Z6420,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4420 u63 63) u127 127),(R Z7734 u28 28),(R u7 Z338 7)⟩,⟨(R Z1362 u28 28),(R Z5218 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2173,(R Z5718 u107 107),Z2173,Z2173⟩,⟨(R u62 Z3191 62),Z6692,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z625,(R (R Z4689 u63 63) u127 127),Z625,Z625⟩,⟨Z1590,(R Z5303 u117 117),Z1590,Z1590⟩,⟨(R u62 Z2358 62),(R Z5805 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3501,(R (R Z6872 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4844 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1762,Z5515,Z1762,Z1762⟩,⟨Z2632,(R Z6012 u104 104),Z2632,Z2632⟩,⟨Z3733,Z7037,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4114,Z7366,(R Z189 u76 76)⟩,⟨(R u71 Z1169 71),(R (R Z4990 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z6484,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4510 u63 63) u127 127),(R (R Z7759 u28 28) u104 104),(R u65 Z421 65)⟩,⟨Z1388,Z5245,Z1388,Z1388⟩,⟨Z2208,(R (R Z5742 u63 63) u127 127),Z2208,Z2208⟩,⟨(R u126 Z3306 126),(R Z6738 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z677,(R (R Z4729 u63 63) u127 127),Z677,Z677⟩,⟨(R u80 Z1640 80),Z5429,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2405,(R (R Z5828 u109 109) u117 117),Z2405,Z2405⟩,⟨Z3575,Z6909,Z3575,Z3575⟩⟩,⟨⟨(R u20 Z922 20),(R Z4862 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1817 u107 107),(R Z5547 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2722,(R Z6084 u104 104),Z2722,Z2722⟩,⟨Z3775,(R Z7134 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R Z7228 u28 28),(R u65 Z23 65)⟩,⟨Z1051,(R Z4887 u76 76),Z1051,Z1051⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5580 u63 63) u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u62 Z2792 62),Z6188,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z293,Z4326,(R (R Z7630 u52 52) u116 116),Z293⟩,⟨Z1228,(R Z5022 u107 107),Z1228,Z1228⟩,⟨Z2046,(R Z5677 u107 107),Z2046,Z2046⟩,⟨(R u57 Z3032 57),(R (R Z6552 u28 28) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4586 u63 63) u127 127),(R (R Z7794 u52 52) u116 116),(R Z488 u76 76)⟩,⟨Z1470,(R Z5268 u107 107),Z1470,Z1470⟩,⟨Z2258,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2258,Z2258⟩,⟨Z3380,(R (R Z6827 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4776 u76 76) u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1706,(R Z5469 u117 117),Z1706,Z1706⟩,⟨(R u80 Z2487 80),Z5860,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3645,Z6974,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,Z7262,(R u1 Z40 1)⟩,⟨(R Z1101 u18 18),Z4923,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z1920 u117 117),(R (R Z5607 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6268,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4367 u63 63) u127 127),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),(R (R Z5050 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2136,Z2136⟩,⟨(R (R Z3119 u116 116) u122 122),Z6632,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z561,(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7833 u104 104),Z561⟩,⟨Z1554,(R Z5289 u109 109),Z1554,Z1554⟩,⟨Z2304,(R (R Z5789 u107 107) u109 109),Z2304,Z2304⟩,⟨Z3439,(R (R Z6854 u52 52) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4826 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1750,(R Z5495 u117 117),Z1750,Z1750⟩,⟨Z2566,Z5930,Z2566,Z2566⟩,⟨Z3696,Z7005,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4042 u76 76),Z7335,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z4973,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,Z5633,Z1957,Z1957⟩,⟨(R (R Z2927 u104 104) u116 116),Z6440,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4470,(R Z7742 u28 28),(R u71 Z361 71)⟩,⟨(R Z1366 u28 28),Z5222,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2183 u122 122),(R Z5725 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3195 126),(R (R Z6704 u52 52) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z646,Z4700,Z646,Z646⟩,⟨(R Z1602 u127 127),(R Z5308 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u62 Z2365 62),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3512,Z6878,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z5521,Z1773,Z1773⟩,⟨Z2652,Z6028,Z2652,Z2652⟩,⟨Z3739,(R Z7043 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4194,Z7384,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z4994 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),(R Z5655 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z6495 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4528,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u65 Z428 65)⟩,⟨Z1392,(R Z5249 u107 107),Z1392,Z1392⟩,⟨Z2242,(R Z5748 u117 117),Z2242,Z2242⟩,⟨Z3320,(R Z6754 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z683,(R Z4734 u76 76),Z683,Z683⟩,⟨(R u80 Z1652 80),Z5436,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2425 u63 63),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3594,Z6920,Z3594,Z3594⟩⟩,⟨⟨Z961,(R (R (R Z4867 u63 63) u76 76) u127 127),Z961,Z961⟩,⟨Z1822,(R Z5553 u107 107),Z1822,Z1822⟩,⟨Z2735,Z6104,Z2735,Z2735⟩,⟨Z3782,Z7144,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R (R Z7156 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u20 Z976 20),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1831,(R (R Z5562 u109 109) u117 117),Z1831,Z1831⟩,⟨Z2745,Z6128,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4223 u109 109),Z7572,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,Z5006,Z1197,Z1197⟩,⟨(R u71 Z2018 71),(R (R Z5662 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6508,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z453,Z4548,(R (R Z7774 u52 52) u116 116),Z453⟩,⟨(R u90 Z1433 90),Z5255,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2247,(R (R Z5753 u107 107) u109 109),Z2247,Z2247⟩,⟨Z3335,Z6767,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4742 u76 76) u107 107),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1672 1),(R (R Z5453 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5842 u63 63) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3613,Z6925,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,Z7245,(R u65 Z28 65)⟩,⟨(R Z1074 u117 117),(R Z4892 u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5588,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 Z2816 126),Z6212,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z298,(R Z4334 u107 107),(R Z7648 u28 28),Z298⟩,⟨(R Z1233 u84 84),(R Z5029 u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2054,(R Z5684 u109 109),Z2054,Z2054⟩,⟨(R u121 Z3059 121),Z6572,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z503,(R Z4610 u107 107),(R Z7808 u104 104),Z503⟩,⟨(R Z1496 u94 94),Z5275,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2268,(R Z5775 u117 117),Z2268,Z2268⟩,⟨Z3388,(R Z6839 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R Z4782 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1725,(R Z5475 u107 107),Z1725,Z1725⟩,⟨Z2507,(R (R Z5867 u63 63) u127 127),Z2507,Z2507⟩,⟨Z3656,Z6979,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3879,(R (R Z7270 u52 52) u116 116),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1108 82),Z4931,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1925,(R (R Z5616 u63 63) u127 127),Z1925,Z1925⟩,⟨(R (R Z2877 u117 117) u127 127),Z6284,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4400,(R (R Z7710 u52 52) u116 116),(R u71 Z330 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5056 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2160,(R Z5709 u109 109),Z2160,Z2160⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6656 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z599,(R (R Z4670 u63 63) u127 127),(R (R (R Z7846 u52 52) u104 104) u116 116),Z599⟩,⟨(R Z1578 u63 63),Z5295,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2318,(R (R Z5794 u107 107) u109 109),Z2318,Z2318⟩,⟨Z3449,Z6859,Z3449,Z3449⟩⟩,⟨⟨Z811,(R (R (R Z4837 u63 63) u76 76) u127 127),Z811,Z811⟩,⟨Z1755,(R (R Z5502 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u82 Z2593 82),Z5980,(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3713,Z7024,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4080,(R Z7354 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),Z4980,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1973 u104 104),(R (R Z5642 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2936 57),(R Z6456 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4482 u109 109),(R (R Z7749 u28 28) u104 104),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1374,Z5235,Z1374,Z1374⟩,⟨Z2194,(R Z5734 u117 117),Z2194,Z2194⟩,⟨(R u126 Z3207 126),Z6719,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,(R Z4716 u117 117),Z652,Z652⟩,⟨(R (R Z1628 u28 28) u64 64),Z5418,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3530,Z6885,Z3530,Z3530⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z4853 u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1792,(R (R Z5531 u63 63) u127 127),Z1792,Z1792⟩,⟨Z2659,Z6056,Z2659,Z2659⟩,⟨Z3757,Z7062,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z7171,(R u1 Z16 1)⟩,⟨Z1023,(R (R Z4876 u76 76) u109 109),Z1023,Z1023⟩,⟨(R Z1842 u52 52),(R Z5568 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u62 Z2780 62),Z6148,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z268,Z4248,(R Z7590 u28 28),Z268⟩,⟨Z1206,(R Z5013 u109 109),Z1206,Z1206⟩,⟨(R u71 Z2023 71),Z5666,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6524,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4554 u107 107),Z7779,(R u90 Z472 90)⟩,⟨Z1450,(R Z5260 u109 109),Z1450,Z1450⟩,⟨Z2251,(R (R Z5757 u107 107) u117 117),Z2251,Z2251⟩,⟨Z3352,Z6806,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),(R Z4749 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5458,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2456,(R (R Z5851 u63 63) u127 127),Z2456,Z2456⟩,⟨Z3619,Z6959,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R (R Z7252 u28 28) u104 104),(R u65 Z32 65)⟩,⟨Z1079,(R (R Z4898 u76 76) u117 117),Z1079,Z1079⟩,⟨Z1885,Z5595,Z1885,Z1885⟩,⟨Z2826,Z6232,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z317 7),Z4348,Z7654,(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2089 57),(R (R Z5692 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6592,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4620 u63 63) u107 107) u127 127),(R Z7823 u104 104),(R Z540 u76 76)⟩,⟨(R u62 Z1509 62),(R Z5279 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2285,Z5781,Z2285,Z2285⟩,⟨Z3420,(R Z6845 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u80 Z788 80),(R Z4807 u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1739,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1739,Z1739⟩,⟨(R u121 Z2535 121),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3672,(R (R Z6990 u52 52) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4008 u76 76),(R (R Z7288 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u82 Z1115 82),Z4952,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1937,(R Z5622 u107 107),Z1937,Z1937⟩,⟨(R (R Z2899 u52 52) u64 64),Z6408,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z334,Z4416,Z7729,Z334⟩,⟨Z1358,Z5211,Z1358,Z1358⟩,⟨Z2166,Z5714,Z2166,Z2166⟩,⟨(R u62 Z3181 62),(R Z6680 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z620,(R Z4679 u117 117),(R (R Z7851 u52 52) u116 116),Z620⟩,⟨Z1582,Z5300,Z1582,Z1582⟩,⟨(R u62 Z2351 62),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3456,Z6866,Z3456,Z3456⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4841 u76 76) u109 109),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1759,(R (R Z5507 u63 63) u127 127),Z1759,Z1759⟩,⟨Z2613,Z5996,Z2613,Z2613⟩,⟨Z3719,(R (R Z7032 u52 52) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4100,(R Z7359 u28 28),(R u20 Z161 20)⟩,⟨(R u71 Z1163 71),Z4985,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,(R Z5648 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6472,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4500 u117 117),(R (R Z7754 u28 28) u104 104),(R u1 Z398 1)⟩,⟨Z1378,Z5240,Z1378,Z1378⟩,⟨Z2202,(R Z5739 u117 117),Z2202,Z2202⟩,⟨(R u126 Z3303 126),(R (R Z6729 u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z669,Z4722,Z669,Z669⟩,⟨Z1637,Z5426,Z1637,Z1637⟩,⟨(R Z2396 u109 109),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3550,(R (R Z6899 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R Z4859 u76 76) u107 107),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1814,(R (R Z5541 u63 63) u127 127),Z1814,Z1814⟩,⟨(R Z2663 u116 116),Z6068,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3762,(R (R Z7126 u52 52) u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,Z7223,(R u65 Z20 65)⟩,⟨Z1046,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),Z1046,Z1046⟩,⟨Z1848,(R (R Z5576 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u62 Z2787 62),Z6172,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z288,(R (R Z4252 u63 63) u127 127),(R (R Z7603 u52 52) u116 116),Z288⟩,⟨Z1222,Z5019,Z1222,Z1222⟩,⟨Z2042,(R Z5673 u107 107),Z2042,Z2042⟩,⟨(R u57 Z3020 57),(R Z6536 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,(R Z4575 u117 117),Z7791,Z484⟩,⟨Z1461,Z5265,Z1461,Z1461⟩,⟨Z2255,(R Z5761 u109 109),Z2255,Z2255⟩,⟨Z3375,Z6818,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z4773 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z5466,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5857 u117 117),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3635,(R (R Z6969 u52 52) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R Z7256 u28 28),(R u1 Z36 1)⟩,⟨(R Z1098 u18 18),(R (R (R Z4902 u63 63) u76 76) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1897,Z5602,Z1897,Z1897⟩,⟨(R Z2851 u63 63),(R Z6256 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4360,(R Z7688 u28 28),(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),(R (R Z5041 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),(R (R Z5701 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3107,Z6604,Z3107,Z3107⟩⟩,⟨⟨Z548,(R Z4642 u109 109),(R (R Z7828 u52 52) u116 116),Z548⟩,⟨(R u62 Z1520 62),(R Z5285 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5786,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3430,Z6849,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4818 u76 76) u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1744,Z5489,Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z5906,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R Z6998 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,(R Z4026 u76 76),Z7332,Z88⟩,⟨(R u7 Z1132 7),(R (R Z4965 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1949,(R Z5630 u109 109),Z1949,Z1949⟩,⟨Z2913,Z6424,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z340 7),Z4424,(R Z7737 u28 28),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z5219,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2175,(R Z5719 u107 107),Z2175,Z2175⟩,⟨(R u62 Z3192 62),(R (R Z6693 u52 52) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z626,(R (R Z4691 u63 63) u127 127),Z626,Z626⟩,⟨Z1591,Z5304,Z1591,Z1591⟩,⟨(R u62 Z2360 62),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3503,(R Z6874 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4845 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,(R Z5517 u117 117),Z1763,Z1763⟩,⟨(R Z2635 u52 52),Z6016,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3735,Z7040,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4116,Z7367,(R Z190 u84 84)⟩,⟨(R u71 Z1171 71),Z4991,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),(R (R Z6488 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4516,(R (R Z7760 u28 28) u104 104),(R u65 Z422 65)⟩,⟨Z1389,(R (R Z5246 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2210,(R Z5743 u117 117),Z2210,Z2210⟩,⟨(R Z3315 u127 127),Z6739,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4730 u63 63) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1649 80),(R (R Z5430 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2412,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2412,Z2412⟩,⟨Z3579,Z6911,Z3579,Z3579⟩⟩,⟨⟨(R u20 Z926 20),(R Z4863 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1818,(R (R Z5550 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2723,Z6092,Z2723,Z2723⟩,⟨Z3776,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,Z7232,(R u65 Z24 65)⟩,⟨Z1054,(R (R (R Z4888 u63 63) u76 76) u127 127),Z1054,Z1054⟩,⟨(R Z1866 u104 104),(R Z5581 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2809 126),Z6192,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z294,Z4327,Z7634,Z294⟩,⟨(R Z1229 u84 84),(R Z5023 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2047,(R Z5678 u107 107),Z2047,Z2047⟩,⟨(R u57 Z3033 57),(R Z6556 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R (R Z4587 u63 63) u127 127),(R (R Z7796 u52 52) u116 116),Z493⟩,⟨Z1471,Z5270,Z1471,Z1471⟩,⟨Z2259,(R Z5770 u117 117),Z2259,Z2259⟩,⟨Z3382,Z6830,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4777 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨(R u80 Z2490 80),(R (R Z5861 u63 63) u127 127),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3647,Z6975,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R (R Z7263 u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R Z1102 u18 18),Z4924,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5610,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6272,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4368 u63 63) u127 127),(R Z7696 u28 28),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),(R Z5051 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,Z5705,Z2147,Z2147⟩,⟨(R Z3120 u122 122),(R Z6636 u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R Z7838 u52 52) u116 116),(R (R Z569 u16 16) u28 28)⟩,⟨Z1558,(R Z5290 u109 109),Z1558,Z1558⟩,⟨Z2308,(R (R Z5790 u107 107) u109 109),Z2308,Z2308⟩,⟨Z3443,Z6855,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4830 u76 76) u109 109),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1751,Z5497,Z1751,Z1751⟩,⟨(R Z2581 u52 52),Z5956,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3707,Z7010,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7338 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4975 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1960,(R Z5634 u117 117),Z1960,Z1960⟩,⟨(R Z2928 u104 104),(R (R Z6443 u52 52) u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4471,(R (R Z7743 u28 28) u104 104),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1369,Z5229,Z1369,Z1369⟩,⟨(R Z2185 u122 122),(R Z5726 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3197 126),Z6708,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4706 u63 63) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1603 u127 127),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2367 62),(R (R Z5811 u107 107) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3515,(R (R Z6879 u52 52) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z856 65),(R Z4849 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,Z5522,Z1779,Z1779⟩,⟨Z2655,Z6032,Z2655,Z2655⟩,⟨Z3741,Z7044,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4196,(R (R (R Z7390 u52 52) u104 104) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z4996,Z1182,Z1182⟩,⟨(R u7 Z1995 7),Z5657,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z6496 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4532,(R Z7767 u28 28),(R u65 Z430 65)⟩,⟨Z1393,(R Z5250 u109 109),Z1393,Z1393⟩,⟨Z2243,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2243,Z2243⟩,⟨Z3322,Z6757,Z3322,Z3322⟩⟩,⟨⟨Z685,(R Z4738 u76 76),Z685,Z685⟩,⟨(R Z1654 u94 94),(R (R Z5442 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2427 u63 63),(R Z5835 u109 109),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3603,Z6921,Z3603,Z3603⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,(R Z5556 u107 107),Z1823,Z1823⟩,⟨Z2740,Z6108,Z2740,Z2740⟩,⟨Z3783,Z7146,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,(R Z7158 u104 104),(R u1 Z7 1)⟩,⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R Z4873 u76 76) u107 107),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,⟨Z1833,(R Z5563 u109 109),Z1833,Z1833⟩,⟨Z2772,(R Z6132 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4237 u117 117),(R (R Z7576 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1199 20),(R Z5008 u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2019 71),(R Z5663 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6512,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z462,(R (R Z4550 u63 63) u127 127),Z7775,Z462⟩,⟨(R (R Z1445 u76 76) u84 84),Z5256,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2248,(R Z5754 u107 107),Z2248,Z2248⟩,⟨Z3337,(R Z6769 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4743 u76 76) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1675 1),Z5454,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5846 u63 63) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3614,Z6926,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R (R Z7246 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R Z1075 u117 117),(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1871,(R Z5589 u107 107),Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R Z6216 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4338 u109 109),(R Z7649 u28 28),(R u7 Z302 7)⟩,⟨(R Z1234 u84 84),(R Z5030 u109 109),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2055,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2055,Z2055⟩,⟨(R (R Z3069 u107 107) u127 127),Z6576,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z514,(R Z4614 u107 107),(R (R (R Z7810 u52 52) u104 104) u116 116),Z514⟩,⟨(R Z1497 u94 94),(R (R Z5276 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2279,Z5777,Z2279,Z2279⟩,⟨Z3390,(R Z6841 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R (R Z5477 u107 107) u117 117),Z1726,Z1726⟩,⟨(R u57 Z2509 57),(R (R Z5868 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3658,(R (R Z6980 u52 52) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R Z7278 u104 104),(R u65 Z65 65)⟩,⟨(R u82 Z1109 82),(R Z4933 u117 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1928,(R (R Z5617 u107 107) u109 109),Z1928,Z1928⟩,⟨Z2878,(R (R Z6288 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z331 71),Z4402,(R (R Z7716 u52 52) u116 116),(R u71 Z331 71)⟩,⟨Z1341,Z5208,Z1341,Z1341⟩,⟨Z2161,Z5710,Z2161,Z2161⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6664,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z606,(R (R Z4671 u63 63) u127 127),(R (R (R Z7848 u52 52) u104 104) u116 116),Z606⟩,⟨(R Z1579 u63 63),Z5296,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2319,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z2319,Z2319⟩,⟨Z3451,(R (R Z6861 u52 52) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z823 1),(R Z4838 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R Z5503 u117 117),Z1756,Z1756⟩,⟨(R u82 Z2596 82),Z5984,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3715,(R (R Z7025 u52 52) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,(R Z4086 u107 107),(R Z7356 u28 28),Z141⟩,⟨(R u7 Z1149 7),(R Z4982 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1974 u104 104),(R Z5643 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2938 57),Z6460,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z387,Z4486,(R Z7750 u28 28),Z387⟩,⟨Z1375,Z5236,Z1375,Z1375⟩,⟨Z2196,Z5735,Z2196,Z2196⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6723,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z657,(R (R (R Z4718 u63 63) u117 117) u127 127),Z657,Z657⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5420,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2391 126),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3531,Z6893,Z3531,Z3531⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z4855 u76 76) u117 117),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1794,(R Z5534 u109 109),Z1794,Z1794⟩,⟨(R Z2660 u116 116),Z6059,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3758,Z7095,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,Z7179,(R u1 Z17 1)⟩,⟨Z1032,(R (R Z4877 u76 76) u109 109),Z1032,Z1032⟩,⟨(R Z1843 u52 52),(R (R Z5571 u63 63) u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u62 Z2781 62),(R Z6152 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z269,(R (R Z4249 u63 63) u127 127),(R Z7593 u28 28),Z269⟩,⟨Z1210,Z5014,Z1210,Z1210⟩,⟨(R Z2024 u104 104),(R Z5668 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6527 u52 52) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z473,Z4564,(R Z7787 u104 104),Z473⟩,⟨Z1455,Z5261,Z1455,Z1455⟩,⟨Z2252,(R Z5758 u107 107),Z2252,Z2252⟩,⟨Z3353,Z6807,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5462,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,(R (R Z5852 u63 63) u127 127),Z2459,Z2459⟩,⟨Z3620,Z6963,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R Z7253 u28 28),(R u65 Z33 65)⟩,⟨Z1084,(R (R Z4899 u76 76) u117 117),Z1084,Z1084⟩,⟨Z1888,Z5596,Z1888,Z1888⟩,⟨Z2829,Z6244,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z318 71),(R Z4356 u117 117),(R (R Z7676 u52 52) u116 116),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5036,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2091 57),(R Z5694 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6595 u52 52) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4624 u109 109),(R Z7824 u104 104),(R (R Z541 u76 76) u107 107)⟩,⟨(R u62 Z1510 62),(R Z5282 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z5782 u63 63) u127 127),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3422,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z794 80),(R Z4810 u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1740,(R Z5482 u109 109),Z1740,Z1740⟩,⟨(R u121 Z2541 121),(R (R Z5872 u63 63) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3674,(R Z6993 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4012 u76 76),Z7289,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1121 82),(R Z4957 u107 107),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1945,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1945,Z1945⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6412 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4418 u63 63) u127 127),(R (R Z7730 u52 52) u116 116),(R u7 Z335 7)⟩,⟨Z1359,Z5215,Z1359,Z1359⟩,⟨Z2167,Z5715,Z2167,Z2167⟩,⟨(R u62 Z3182 62),(R (R (R Z6684 u52 52) u104 104) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z621,(R Z4680 u117 117),Z621,Z621⟩,⟨Z1584,Z5301,Z1584,Z1584⟩,⟨(R u62 Z2354 62),(R (R Z5803 u107 107) u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3458,(R (R Z6867 u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4842 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1760,(R (R Z5508 u63 63) u127 127),Z1760,Z1760⟩,⟨Z2625,Z6004,Z2625,Z2625⟩,⟨Z3722,Z7033,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z163,(R Z4108 u117 117),(R (R (R Z7360 u28 28) u52 52) u116 116),Z163⟩,⟨(R u71 Z1165 71),(R Z4987 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),(R Z6476 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4502,(R Z7756 u28 28),(R u65 Z415 65)⟩,⟨Z1384,Z5241,Z1384,Z1384⟩,⟨Z2206,Z5740,Z2206,Z2206⟩,⟨(R u126 Z3304 126),Z6731,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4725 u63 63) u127 127),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u80 Z1638 80),(R Z5427 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2401,(R (R Z5824 u109 109) u117 117),Z2401,Z2401⟩,⟨Z3572,Z6901,Z3572,Z3572⟩⟩,⟨⟨Z917,(R (R Z4860 u76 76) u109 109),Z917,Z917⟩,⟨(R Z1815 u107 107),Z5544,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2664 u116 116),Z6076,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3763,(R Z7128 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,Z7224,(R u65 Z21 65)⟩,⟨Z1047,(R Z4883 u76 76),Z1047,Z1047⟩,⟨Z1853,(R Z5577 u117 117),Z1853,Z1853⟩,⟨(R u62 Z2789 62),Z6183,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z291,Z4316,(R (R Z7616 u52 52) u116 116),Z291⟩,⟨Z1223,(R (R Z5020 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2043,(R Z5674 u107 107),Z2043,Z2043⟩,⟨(R u57 Z3021 57),(R Z6544 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4576 u117 117),(R (R Z7792 u52 52) u116 116),(R u90 Z485 90)⟩,⟨Z1464,Z5266,Z1464,Z1464⟩,⟨Z2256,(R Z5762 u109 109),Z2256,Z2256⟩,⟨Z3376,(R Z6819 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4774 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1703 65),Z5467,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5858 u117 117),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3642,Z6971,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,Z7258,(R u1 Z37 1)⟩,⟨(R Z1099 u18 18),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z1898,(R Z5604 u117 117),Z1898,Z1898⟩,⟨Z2857,Z6260,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z322 71),Z4362,(R Z7690 u28 28),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R (R Z5046 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R Z5702 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3116,Z6616,Z3116,Z3116⟩⟩,⟨⟨Z550,(R Z4644 u109 109),(R (R Z7830 u52 52) u116 116),Z550⟩,⟨(R Z1521 u26 26),(R Z5286 u109 109),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R Z2294 u76 76),(R (R Z5787 u63 63) u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3432,(R Z6851 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u80 Z804 80),(R Z4820 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1746,Z5492,Z1746,Z1746⟩,⟨(R Z2556 u117 117),Z5910,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3690,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4036 u76 76) u117 117),(R Z7333 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z4966,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1950,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1950,Z1950⟩,⟨(R (R Z2925 u104 104) u116 116),Z6428,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4466 u63 63) u127 127),(R Z7738 u28 28),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),Z5220,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2177,(R Z5723 u107 107),Z2177,Z2177⟩,⟨(R u62 Z3193 62),(R (R Z6695 u52 52) u116 116),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z628,(R (R Z4692 u63 63) u127 127),Z628,Z628⟩,⟨Z1600,(R (R Z5306 u63 63) u127 127),Z1600,Z1600⟩,⟨(R u62 Z2362 62),(R (R Z5807 u107 107) u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3509,(R Z6875 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z851 65),(R Z4846 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,Z5519,Z1764,Z1764⟩,⟨(R Z2637 u52 52),Z6020,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3737,Z7041,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4119 u63 63) u127 127),Z7371,Z194⟩,⟨(R u71 Z1172 71),Z4992,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),Z5653,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2954 121),Z6492,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4518 u107 107),(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R u65 Z424 65)⟩,⟨Z1390,Z5247,Z1390,Z1390⟩,⟨Z2212,(R (R Z5746 u63 63) u127 127),Z2212,Z2212⟩,⟨Z3318,(R (R Z6746 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4731 u63 63) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1650,Z5431,Z1650,Z1650⟩,⟨Z2414,(R (R Z5832 u109 109) u117 117),Z2414,Z2414⟩,⟨Z3589,(R Z6912 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z943,(R (R Z4864 u76 76) u117 117),Z943,Z943⟩,⟨Z1819,(R (R Z5551 u107 107) u109 109),Z1819,Z1819⟩,⟨Z2731,(R (R Z6096 u52 52) u116 116),Z2731,Z2731⟩,⟨Z3778,Z7141,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,Z7235,(R u65 Z25 65)⟩,⟨Z1070,(R Z4889 u76 76),Z1070,Z1070⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 Z2812 126),(R Z6196 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z295,Z4328,(R (R Z7641 u52 52) u116 116),Z295⟩,⟨(R Z1230 u84 84),(R Z5026 u107 107),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2051,(R (R (R Z5679 u63 63) u107 107) u127 127),Z2051,Z2051⟩,⟨(R u57 Z3034 57),(R Z6560 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z496,(R (R Z4590 u107 107) u109 109),(R Z7798 u104 104),Z496⟩,⟨Z1472,Z5271,Z1472,Z1472⟩,⟨Z2260,Z5771,Z2260,Z2260⟩,⟨Z3384,Z6835,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R Z4778 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1713,(R (R Z5472 u63 63) u127 127),Z1713,Z1713⟩,⟨(R u80 Z2493 80),(R (R Z5862 u63 63) u127 127),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3651,Z6976,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,Z7264,(R u1 Z44 1)⟩,⟨(R u82 Z1103 82),Z4925,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5611,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2874 u117 117),(R Z6276 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4380,Z7701,(R u71 Z327 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2151,(R (R Z5706 u63 63) u127 127),Z2151,Z2151⟩,⟨(R (R Z3121 u116 116) u122 122),Z6644,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4648 u63 63) u109 109) u127 127),(R (R Z7840 u52 52) u116 116),(R Z570 u28 28)⟩,⟨Z1559,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1559,Z1559⟩,⟨Z2310,(R (R Z5791 u107 107) u109 109),Z2310,Z2310⟩,⟨Z3445,Z6856,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z808 80),(R Z4831 u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1752,(R (R Z5498 u63 63) u127 127),Z1752,Z1752⟩,⟨(R (R Z2582 u18 18) u52 52),Z5960,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3708,Z7018,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4048 u63 63) u76 76) u127 127),Z7339,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),Z4977,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,Z5635,Z1969,Z1969⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z6444 u52 52) u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4475,(R Z7745 u28 28),(R u71 Z363 71)⟩,⟨Z1370,(R Z5231 u117 117),Z1370,Z1370⟩,⟨(R Z2186 u122 122),(R (R Z5728 u109 109) u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3198 126),(R (R Z6712 u52 52) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4707 u63 63) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1604 u127 127),Z5310,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2368 62),(R (R Z5812 u107 107) u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3519,(R (R Z6881 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z4850 u76 76) u107 107),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1787,(R Z5523 u107 107),Z1787,Z1787⟩,⟨Z2656,Z6036,Z2656,Z2656⟩,⟨Z3753,Z7049,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4200,(R (R Z7393 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1189 20),Z5000,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u7 Z1996 7),Z5658,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2958 121),Z6497,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4537 u117 117),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u65 Z431 65)⟩,⟨(R u90 Z1421 90),Z5251,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2244,Z5750,Z2244,Z2244⟩,⟨Z3326,Z6760,Z3326,Z3326⟩⟩,⟨⟨Z687,(R Z4739 u76 76),Z687,Z687⟩,⟨Z1659,Z5443,Z1659,Z1659⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3609,(R Z6922 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4869 u76 76) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,(R Z5557 u107 107),Z1825,Z1825⟩,⟨Z2741,Z6120,Z2741,Z2741⟩,⟨Z3784,(R Z7147 u104 104),Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40056 ok40056)
