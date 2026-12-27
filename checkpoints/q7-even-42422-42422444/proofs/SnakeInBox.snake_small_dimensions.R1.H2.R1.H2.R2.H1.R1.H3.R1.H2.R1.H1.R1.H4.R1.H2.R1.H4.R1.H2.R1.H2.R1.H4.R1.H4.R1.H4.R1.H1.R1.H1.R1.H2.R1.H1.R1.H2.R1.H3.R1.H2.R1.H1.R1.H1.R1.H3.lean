import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38746 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 1071957877524906022) (lf 90117)) (node (lf 88859811084653856798556166) (lf 100066027552808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 1026920777712959542) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164705535475786) (lf 1130507971886301232) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 112710479093893) (lf 119857237549146) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 1035940074951065676) (lf 4228259887) (lf 4228259887)) (node (lf 1513254010252525584) (lf 8043744292016778559552) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 974935) (lf 855774093314916360) (lf 974935) (lf 974935))) (node (node (lf 14295408773) (lf 981896878281670732) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 1035937872303685672) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426767385) (lf 9150566961834990714964) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260687) (lf 7453205258689818394636) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 1116987273641295896) (lf 6375612447) (lf 6375612447)) (node (lf 106115221553312) (lf 7896125292435443646508) (lf 106115221553312) (lf 106115221553312)) (node (lf 14967087321) (lf 1130494776001740822) (lf 14967087321) (lf 14967087321)) (node (lf 3350935) (lf 7453250300183650320406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3219847) (lf 855777393057972266) (lf 1335435)) (node (lf 57727112241161) (lf 918828892453175340) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455107) (lf 963880277192015930) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676909) (lf 1130534361105285182) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 116557561364520) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 1117012564825276506) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 8043699260418551283784) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693419988264583256) (lf 101166881308680) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 118209782210711) (lf 1035947767908483083) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622839) (lf 1026938369496236072) (lf 16711622839) (lf 16711622839)) (node (lf 51133398212635) (lf 1035953265735155812) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244315) (lf 5903633724897170210836) (lf 3244315) (lf 3244315))) (node (node (lf 14966841503) (lf 119852807700504) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 8486484153190006341676) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 138001058578458) (lf 15369789603) (lf 15369789603)) (node (lf 3440973) (lf 828755800259641370) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000375941) (lf 2684551179) (lf 107764488405060) (lf 10000375941)) (node (lf 95669055742090) (lf 100066027978806) (lf 95669055742090) (lf 95669055742090)) (node (lf 51132727140365) (lf 1026938369496236090) (lf 51132727140365) (lf 51132727140365)) (node (lf 1949872) (lf 765688905285599240) (lf 1949872) (lf 1949872))) (node (node (lf 2214731785) (lf 100064886734902) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 864791188308672552) (lf 12953460881) (lf 12953460881)) (node (lf 121510599237781) (lf 8486529204579442917448) (lf 121510599237781) (lf 121510599237781)) (node (lf 16779149532) (lf 107759119400968) (lf 16779149532) (lf 16779149532))) (node (node (lf 10330573015638421454868) (lf 105563585773592) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 4362575917) (lf 7822239236948668891180) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956933029609626) (lf 137999849668616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424553) (lf 6494019607249497178132) (lf 3424553) (lf 3424553))) (node (node (lf 864779649745649808) (lf 981894675969933336) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377215173) (lf 7379562420672666271798) (lf 125908377215173) (lf 125908377215173)) (node (lf 129757741858980) (lf 1130522264463933472) (lf 129757741858980) (lf 129757741858980)) (node (lf 3490135) (lf 855771897110446112) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1138699) (lf 94568470110252) (lf 118754235842640) (lf 1138699)) (node (lf 97318390292621) (lf 981890282352754752) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 8486403099391829803072) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 792716001010696200) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 1026926274868150283) (lf 12013707411) (lf 12013707411)) (node (lf 101167016476820) (lf 7114014760) (lf 101167016476820) (lf 101167016476820)) (node (lf 14564384919) (lf 981896876067078220) (lf 14564384919) (lf 14564384919)) (node (lf 3383707) (lf 7010429357724455305228) (lf 3383707) (lf 3383707))) (node (node (lf 981871590588432522) (lf 119852807553048) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 864796144030826654) (lf 7527136367765052981292) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 1130494775330652172) (lf 14832803997) (lf 14832803997)) (node (lf 3260721) (lf 5903651740395191353366) (lf 3260721) (lf 3260721))) (node (node (lf 55528088969251) (lf 1117009263874179096) (lf 55528088969251) (lf 55528088969251)) (node (lf 15503843529) (lf 8043699250522946633782) (lf 15503843529) (lf 15503843529)) (node (lf 1108016365720846502) (lf 1130507971215212582) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424613) (lf 855774096133701668) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286727) (lf 3473779) (lf 91266445082662) (lf 286727)) (node (lf 127005875298467) (lf 112160655638568) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745161) (lf 1116992771199942710) (lf 57730333745161) (lf 57730333745161)) (node (lf 13355938164155175485482) (lf 1130525564072607792) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046280383705464964) (lf 10469851147) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 981901277469032532) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 8412697187890150195264) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 101166210138120) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830433718291) (lf 1117004865827602443) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802102669463) (lf 963882476215304232) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 1117009263874359380) (lf 14564384969) (lf 14564384969)) (node (lf 3195157) (lf 828755799320117260) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 918834384642424856) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 918828889097732140) (lf 6644392003) (lf 6644392003)) (node (lf 14899970264) (lf 1130507970141470742) (lf 14899970264) (lf 14899970264)) (node (lf 3522881) (lf 972878684648833046) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3441021) (lf 93465468338218) (lf 1597603)) (node (lf 57727649128457) (lf 1026915283510263852) (lf 57727649128457) (lf 57727649128457)) (node (lf 927853687049044106) (lf 109958276907066) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833871) (lf 1130525565817438282) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302667) (lf 7113867275) (lf 1302667) (lf 1302667)) (node (lf 35737416622121) (lf 126454307045478) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076869) (lf 9150503904843137646664) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712122552) (lf 1071953475719790600) (lf 16712122552) (lf 16712122552))) (node (node (lf 117659959279767) (lf 1117018059967332363) (lf 117659959279767) (lf 117659959279767)) (node (lf 34638710399019) (lf 119853881704488) (lf 34638710399019) (lf 34638710399019)) (node (lf 50033349713947) (lf 16845283336) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178785) (lf 675621314945531924) (lf 3178785) (lf 3178785))) (node (node (lf 35736342700049) (lf 136347495383064) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042086981) (lf 1026915280154820652) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1130522264061280282) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 101165405372442) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 116557561364504) (lf 122058139566174) (lf 13221666949)) (node (lf 26941055131685) (lf 112160655638586) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 119853881704506) (lf 130305886871749) (lf 130305886871749)) (node (lf 958515) (lf 76971182751752) (lf 958515) (lf 958515))) (node (node (lf 5436088337) (lf 100064887128118) (lf 5436088337) (lf 5436088337)) (node (lf 3959840787) (lf 981884780365135912) (lf 3959840787) (lf 3959840787)) (node (lf 990910679573217428) (lf 9150620998433449492552) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 210014640652350) (lf 6979977224) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 50031738740763) (lf 117658213859352) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592315) (lf 9150404810258172526636) (lf 4362592315) (lf 4362592315)) (node (lf 6241869909) (lf 138001460477960) (lf 6241869909) (lf 6241869909)) (node (lf 3195179) (lf 792714905257377812) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 1117002666804314136) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 8043645207327418089526) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 828753601907441700) (lf 3473755) (lf 3473755)))) (node (node (node (lf 614411) (lf 10470121530) (lf 1071975465952804952) (lf 614411)) (node (lf 97318390243469) (lf 918844285615964232) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 7896125303430559924288) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 972859988789870600) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 105562445267008) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 954868679756480552) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967038103) (lf 9150611993433217990732) (lf 14967038103) (lf 14967038103)) (node (lf 3260681) (lf 7969660049559096819724) (lf 3260681) (lf 3260681))) (node (node (lf 88521223348365) (lf 136347495235608) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047702576) (lf 8412580083304722071596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6376087631) (lf 1130514566540247052) (lf 6376087631) (lf 6376087631)) (node (lf 3424567) (lf 7969714098252183502870) (lf 3424567) (lf 3424567))) (node (node (lf 125905692565667) (lf 117654858416152) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503909071) (lf 7896161326730020814902) (lf 15503909071) (lf 15503909071)) (node (lf 66527500755017) (lf 1130525563401519142) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359079) (lf 1071946878650482724) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 7010555475006696325162) (lf 548883)) (node (lf 126456052375714) (lf 125354795368488) (lf 126456052375714) (lf 126456052375714)) (node (lf 14497161412) (lf 963875879145439290) (lf 14497161412) (lf 14497161412)) (node (lf 7315742765) (lf 138003608961118) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 136349911965816) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 1117009266290393172) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 8486529200181396406336) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 91266444738568) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447049751) (lf 1035944469373550603) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322647) (lf 112157300195368) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885013) (lf 9150611998930776129622) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 765688909446594572) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 1026920777309929496) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 8486457131592242069548) (lf 15235326147) (lf 15235326147)) (node (lf 14765719712) (lf 1130525562327777302) (lf 14765719712) (lf 14765719712)) (node (lf 3457353) (lf 855766399552307222) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 855780693203468336) (lf 1409359877)) (node (lf 58827831877675) (lf 100066027585590) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 112157300195386) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 138003608223824) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695903) (lf 819749699509993516) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 94561892663336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974708232082422267924) (lf 954873079279550536) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958525) (lf 118759604551688) (lf 958525) (lf 958525))) (node (node (lf 48929945346069) (lf 1117019160754192486) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576050203) (lf 1117018059967332392) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287405265141786) (lf 138002266234954) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326241) (lf 720657311219318804) (lf 3326241) (lf 3326241))) (node (node (lf 10625612834976808763408) (lf 963875879145439256) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 97926681079912863791333380) (lf 864791188308705334) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 1130493677161185312) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391829) (lf 738678306798600224) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 7113736199) (lf 1071961172301643838) (lf 319495)) (node (lf 24741897609229) (lf 125354795368506) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 1117018059967332410) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 792714901499052040) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 119856096297018) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 105557411708968) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 8486457149184428113996) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 5534689831825006821388) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 136349911810072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341791) (lf 954857684640153644) (lf 4228341791) (lf 4228341791)) (node (lf 1810651) (lf 138003205521416) (lf 1810651) (lf 1810651)) (node (lf 3326251) (lf 855765300040679444) (lf 3326251) (lf 3326251))) (node (node (lf 15235063971) (lf 1026932871938015256) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 7527172402059630149686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400238713586335782) (lf 1130507971080994852) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3162463) (lf 828759099465662500) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1663115) (lf 109961632899144) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 1026930676673052744) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 918839884214009920) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 84667764260872) (lf 958565) (lf 958565))) (node (node (lf 1220629) (lf 918844284475113544) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1035933474257109032) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 8043744303011894837332) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 6051207673089068548108) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084564) (lf 900814488306286616) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691389105) (lf 7527172396562072010796) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070935) (lf 1130485979774369812) (lf 14967070935) (lf 14967070935)) (node (lf 3359035) (lf 6493992586751244533782) (lf 3359035) (lf 3359035))) (node (node (lf 125905692565637) (lf 1117012562409111576) (lf 125905692565637) (lf 125905692565637)) (node (lf 126458200178888) (lf 954863183674900534) (lf 126458200178888) (lf 126458200178888)) (node (lf 66527500738601) (lf 138001058709546) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359083) (lf 792724800862027814) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 909828291207708714) (lf 1204357)) (node (lf 22542605918217) (lf 819749700650844204) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979607107) (lf 105560230330426) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941733) (lf 138001460625470) (lf 1941733) (lf 1941733))) (node (node (lf 385055) (lf 105562444922920) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 1117010365802020950) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 9150620994035402981440) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 93463857414152) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279848181766) (lf 1035945568885194763) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 1026937269984591912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1026940568922259546) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 101164465651724) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 109955995090968) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 8412679162496524402732) (lf 14161633475) (lf 14161633475)) (node (lf 6778806307) (lf 1130493676758532122) (lf 6778806307) (lf 6778806307)) (node (lf 3293515) (lf 82470352060438) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 104465953325118) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 954863187030343734) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458688525) (lf 1026937269984591930) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040960177) (lf 138003608305758) (lf 16040960177) (lf 16040960177))) (node (node (lf 1140957193) (lf 1035922479140667403) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 1026915279751708712) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 963880278534307912) (lf 119311307530389) (lf 119311307530389)) (node (lf 1711431637323710524) (lf 104460584468488) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 18143619751945) (lf 10469310488) (lf 18143619751945) (lf 18143619751945)) (node (lf 11584834534455803985946) (lf 819749694074175532) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122610245066907) (lf 137998775795720) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 828753600833699860) (lf 3227943) (lf 3227943))) (node (node (lf 106113677893777) (lf 1116998268757737496) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 981884780365168694) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497681061) (lf 138001058627616) (lf 130307497681061) (lf 130307497681061)) (node (lf 3539285) (lf 972878685319921696) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79790579942186610048679940) (lf 10469310475) (lf 1071964470836330564) (lf 79790579942186610048679940)) (node (lf 90673421238059478307651596) (lf 900825489059938368) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062962225558880396) (lf 7822320312737077985344) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 999880487445102600) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 9329000506) (lf 1812111379) (lf 1812111379)) (node (lf 12013838485) (lf 117653516009512) (lf 12013838485) (lf 12013838485)) (node (lf 14564384979) (lf 963882477557563468) (lf 14564384979) (lf 14564384979)) (node (lf 3350935) (lf 6124985642184786214924) (lf 3350935) (lf 3350935))) (node (node (lf 711654513434574986) (lf 105557411561496) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 1035922479140782124) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810645) (lf 1130484879725854732) (lf 1810645) (lf 1810645)) (node (lf 3522861) (lf 909808495569223700) (lf 3522861) (lf 3522861))) (node (node (lf 12013887651) (lf 981901273039798296) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 8412616117599299239990) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16577847527) (lf 1130534359360454692) (lf 16577847527) (lf 16577847527)) (node (lf 3342687) (lf 855785095276511268) (lf 3342687) (lf 3342687)))) (node (node (node (lf 81000834017446539126980612) (lf 116558702215179) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 954875281658249292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 8412670166292385923136) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 747687700647411720) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408787) (lf 1026930672914726919) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091763) (lf 954873077803057192) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882073) (lf 9150548947436481200212) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326221) (lf 7231799293808627335180) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 981879282806915096) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 8486403088396713525292) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14967038111) (lf 1130507970007253012) (lf 14967038111) (lf 14967038111)) (node (lf 3522875) (lf 7969741119849947774998) (lf 3522875) (lf 3522875))) (node (node (lf 30239321546787) (lf 126450951569432) (lf 30239321546787) (lf 30239321546787)) (node (lf 57729796874309) (lf 9150548930943806783542) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030211084331) (lf 1130522265135022122) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506539) (lf 101166210482214) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 855775195645329446) (lf 155653)) (node (lf 88859811120682653817520134) (lf 10469457960) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333810761) (lf 9150611981338590085174) (lf 57730333810761) (lf 57730333810761)) (node (lf 13355938164705535475754) (lf 1130514568956166192) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 112711552966797) (lf 125354795688036) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 112160655884364) (lf 7449485359) (lf 7449485359)) (node (lf 1513254010252492816) (lf 8412679173491640680512) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974903) (lf 90166933094408) (lf 974903) (lf 974903))) (node (node (lf 954848892909928580) (lf 1035940071326973963) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505339063) (lf 109958276907048) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564384981) (lf 8486529211176512684116) (lf 14564384981) (lf 14564384981)) (node (lf 3293455) (lf 738667311682322444) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 100059450884120) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 8043699245025388494892) (lf 1597507) (lf 1597507)) (node (lf 14967087265) (lf 1130496975025029142) (lf 14967087265) (lf 14967087265)) (node (lf 3375425) (lf 7969786155846221561878) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3375485) (lf 8781505956480817807402) (lf 1597579)) (node (lf 26940786647049) (lf 954857689472204844) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 981894675969933370) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 1130514570298343492) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 119852807553031) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1035953269090599012) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 8412634141893413404744) (lf 1744981) (lf 1744981)) (node (lf 1693419988130267224) (lf 855780690384781320) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 100066162565266) (lf 1117012562409111563) (lf 100066162565266) (lf 100066162565266)) (node (lf 136902151184567) (lf 1117010363385823272) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905995) (lf 9150621013826612281444) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277083) (lf 828744804740546580) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843104918) (lf 125351036928024) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 981879283881033772) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 1130507970409906202) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 7231889373497756303386) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 9328607256) (lf 111063023288394) (lf 11074117765)) (node (lf 94569476931722) (lf 1116992773615976502) (lf 94569476931722) (lf 94569476931722)) (node (lf 51132458639373) (lf 117654858416186) (lf 51132458639373) (lf 51132458639373)) (node (lf 1933488) (lf 792710503452475400) (lf 1933488) (lf 1933488))) (node (node (lf 3288473609) (lf 864791193341919286) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 900819985864507432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307415701) (lf 1026930673317609544) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986733119) (lf 111056043720712) (lf 7986733119) (lf 7986733119))) (node (node (lf 10330573011789929414664) (lf 109961632350232) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 8043600165833586163756) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 138000118136840) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457321) (lf 7453250299084138692628) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 1026930672914726936) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 7527136373262611120182) (lf 117111478853765) (lf 117111478853765)) (node (lf 125909249589412) (lf 1130525562998865952) (lf 125909249589412) (lf 125909249589412)) (node (lf 3359067) (lf 882793493264105504) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106507) (lf 100066027552779) (lf 122052770775120) (lf 106507)) (node (lf 130304007577771) (lf 1026926278626541632) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465227) (lf 900825485704495168) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 101165136265224) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 1026926277485690944) (lf 14161191059) (lf 14161191059)) (node (lf 11946721428) (lf 136347495383080) (lf 11946721428) (lf 11946721428)) (node (lf 14967038163) (lf 9150566957436944203852) (lf 14967038163) (lf 14967038163)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 125351036780568) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015575691422) (lf 7822284272944942678060) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832738461) (lf 1130496974353940492) (lf 14832738461) (lf 14832738461)) (node (lf 3309873) (lf 7010456384819777716246) (lf 3309873) (lf 3309873))) (node (node (lf 55528357437477) (lf 981902372551442456) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503909065) (lf 8412634131997808754742) (lf 15503909065) (lf 15503909065)) (node (lf 66527500755045) (lf 1130514568285077542) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457381) (lf 882795693897973796) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3506547) (lf 972868785957175334) (lf 155659)) (node (lf 127005875364007) (lf 116558702215208) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098123517960) (lf 900825483422728250) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1941613) (lf 1130534360165761072) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 10470121578) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 1026937273742819412) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 8486484164185122619456) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 855775192826560520) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238650343447) (lf 1117004867103031372) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841255) (lf 981896874993221672) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885015) (lf 8412697199984778100822) (lf 16711885015) (lf 16711885015)) (node (lf 3227925) (lf 7231889365801174908940) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 954863182198259736) (lf 6375596055) (lf 6375596055)) (node (lf 1614019) (lf 9150503889449974857772) (lf 1614019) (lf 1614019)) (node (lf 122060556402848) (lf 1130514567211335702) (lf 122060556402848) (lf 122060556402848)) (node (lf 3547567) (lf 999900282413105174) (lf 3547567) (lf 3547567)))) (node (node (node (lf 873787397950750852) (lf 3473789) (lf 972870984980430890) (lf 873787397950750852)) (node (lf 10920940892388331929636) (lf 1035922482765021228) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 981897982156300426) (lf 1117002666804314170) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960527) (lf 138002266128458) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433739) (lf 9329000488) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 1117019161895043174) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972254741) (lf 7896161336625625464904) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708208312) (lf 104465953177608) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 963870386419851410) (lf 1117018061242564708) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 34638710399003) (lf 1117012562409111592) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765570287955625001034) (lf 137998776573974) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211553) (lf 7453178241490100633620) (lf 3211553) (lf 3211553))) (node (node (lf 10625612834976808763408) (lf 900825483422728216) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55530505150469) (lf 9150611975841031946284) (lf 55530505150469) (lf 55530505150469)) (node (lf 59930430971973) (lf 1130525562596212762) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260753) (lf 7453367395972985421850) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221798021) (lf 119856096296984) (lf 130854232637544) (lf 13221798021)) (node (lf 33538393350187) (lf 116558702215226) (lf 33538393350187) (lf 33538393350187)) (node (lf 112713566560397) (lf 1117012562409111610) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 675621309442588680) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 105562444922938) (lf 5436219409) (lf 5436219409)) (node (lf 1499315) (lf 1026920777309929512) (lf 1499315) (lf 1499315)) (node (lf 972894631594852500) (lf 1117002666804592712) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 210014640521278) (lf 118754235842568) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 50031738707987) (lf 119857237147672) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592311) (lf 864785690750566444) (lf 4362592311) (lf 4362592311)) (node (lf 6241869901) (lf 138001863180296) (lf 6241869901) (lf 6241869901)) (node (lf 3244331) (lf 972878684514615316) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 954875276826345496) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 8412580088802280210486) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 1130496975964553252) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 747687705076613156) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1155211) (lf 105563585773579) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 954873082634993736) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 8043699256020504772672) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 82470351585288) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 1116998268757737483) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 963875879145439272) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 1035940071595622476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 8191020978444014092300) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682645) (lf 819749693805658136) (lf 121506840682645) (lf 121506840682645)) (node (lf 1441187619047702560) (lf 8486367059599694495788) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6376087583) (lf 137998105182220) (lf 6376087583) (lf 6376087583)) (node (lf 3473719) (lf 720658410730946582) (lf 3473719) (lf 3473719))) (node (node (lf 15369281699) (lf 1117010363385823256) (lf 15369281699) (lf 15369281699)) (node (lf 117661570236610) (lf 8043735279319965663286) (lf 117661570236610) (lf 117661570236610)) (node (lf 66527500754985) (lf 137999850209318) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408231) (lf 828755801064947750) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 792726999885283370) (lf 548899)) (node (lf 126456052433063) (lf 126454307012648) (lf 126456052433063) (lf 126456052433063)) (node (lf 1663051) (lf 981890277923356730) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 16845832296) (lf 7315693645) (lf 7315693645))) (node (node (lf 385041) (lf 94567328481320) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 981902376980660310) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1026926275271098432) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 1071947978161569800) (lf 16577781943) (lf 16577781943))) (node (node (lf 84022336846697872777953286) (lf 116555346771979) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 1117004865827602472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762026697) (lf 9150621006130030886998) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277079) (lf 7453277316283856453644) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 100062672109592) (lf 12819112095) (lf 12819112095)) (node (lf 1663171) (lf 954857686116761644) (lf 1663171) (lf 1663171)) (node (lf 1859683) (lf 137998776467478) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 7453367393773962166294) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 882802290967740464) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 864791194482769974) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1117004865827602490) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 16845176912) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 900814488306286603) (lf 1695919) (lf 1695919)) (node (lf 11215841098488869093392) (lf 900814488306286632) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726246480931749908) (lf 9150539933640156676168) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 122058139484168) (lf 893021) (lf 893021))) (node (node (lf 18143619768329) (lf 136347495776263) (lf 18143619768329) (lf 18143619768329)) (node (lf 32439015923739) (lf 126450951569448) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610379350219) (lf 138003608412254) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195173) (lf 6272631656766815633428) (lf 3195173) (lf 3195173))) (node (node (lf 106113677910173) (lf 981890277923356696) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111478853827) (lf 900819985864540214) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678058756990325784612) (lf 1130494776672829472) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424597) (lf 828753601639006240) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666230281) (lf 7113736203) (lf 972885277557784644) (lf 22541666230281)) (node (lf 26941055082509) (lf 126454307012666) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1117019159478976570) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 101165002031112) (lf 811059) (lf 811059))) (node (node (lf 96767761850508) (lf 125351036928011) (lf 96767761850508) (lf 96767761850508)) (node (lf 12282388627) (lf 109955995090984) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 954875278302806092) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 5682263784414951669772) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 94560953106456) (lf 120407194837147) (lf 120407194837147)) (node (lf 96111964126363120197550110) (lf 963864884029112364) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 138003608223752) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 7453367392674450538516) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 112157300195352) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 7822320307239519846454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911075) (lf 1130514568150859812) (lf 16040911075) (lf 16040911075)) (node (lf 3211615) (lf 7010555471708161441828) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1155085) (lf 112160655638535) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 1035937875927810120) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 9150503900445091135552) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 101165807435784) (lf 958549) (lf 958549))) (node (node (lf 10182981044251920580612) (lf 954873077803057159) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512784544503578646) (lf 105560230330408) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603545) (lf 8412679184486756958292) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 6124994649384040972300) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 918828887084204056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691389089) (lf 7822320301741961707564) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070927) (lf 1130488178797658132) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 738672809240461334) (lf 3391803) (lf 3391803))) (node (node (lf 15369281669) (lf 1035953265466703896) (lf 15369281669) (lf 15369281669)) (node (lf 126458200178882) (lf 9150539923744552026166) (lf 126458200178882) (lf 126458200178882)) (node (lf 57731139051561) (lf 1130507971483648042) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391851) (lf 855785095410728998) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 101166478917674) (lf 1335429)) (node (lf 57727112241189) (lf 94568469446700) (lf 57727112241189) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 1116998268757737530) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941709) (lf 1130522266477199422) (lf 1941709) (lf 1941709))) (node (node (lf 647199) (lf 109955994943495) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 1026940572277702746) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 1116998268758081600) (lf 14430134419) (lf 14430134419)) (node (lf 66528440295513) (lf 972870983906312200) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 84023517546408279781031942) (lf 117657073172566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 1035944469373550632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52233044189259) (lf 9150612001129799385178) (lf 52233044189259) (lf 52233044189259)) (node (lf 3522841) (lf 101164465848332) (lf 3522841) (lf 3522841))) (node (node (lf 14966579355) (lf 112155286781976) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 963864885371519020) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 1130494776270176282) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 972859989864153110) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 972881985465417790) (lf 4630618117)) (node (lf 96218878664867) (lf 963870386285101110) (lf 96218878664867) (lf 96218878664867)) (node (lf 59928551710733) (lf 1035944469373550650) (lf 59928551710733) (lf 59928551710733)) (node (lf 1949932) (lf 1130534363252768862) (lf 1949932) (lf 1949932))) (node (node (lf 2214731789) (lf 94567328989228) (lf 2214731789) (lf 2214731789)) (node (lf 12953460911) (lf 1035922479140667432) (lf 12953460911) (lf 12953460911)) (node (lf 121510330785989) (lf 9150548940839411433544) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056429) (lf 909834881834975240) (lf 2056429) (lf 2056429))) (node (node (lf 48930482233365) (lf 94568469331992) (lf 48930482233365) (lf 48930482233365)) (node (lf 11584834533905444192282) (lf 7084369473998944649260) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245001371) (lf 137999044263944) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 7969741118750436147220) (lf 3260711) (lf 3260711))) (node (node (lf 10805813393) (lf 918844280247222296) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182403) (lf 1026920777309962294) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 1130507970812559392) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 999900283084193824) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760533807327459983364) (lf 10470121512) (lf 972885278631592004) (lf 79791760533807327459983364)) (node (lf 90673421238057828838834188) (lf 918839887569453120) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472097464460) (lf 7896107289032050409536) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023651) (lf 81370839941128) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 136347495383051) (lf 1812127763) (lf 1812127763)) (node (lf 12416491669) (lf 119852807700520) (lf 12416491669) (lf 12416491669)) (node (lf 14967054551) (lf 9150548943038434689100) (lf 14967054551) (lf 14967054551)) (node (lf 3449251) (lf 6272559594774731063308) (lf 3449251) (lf 3449251))) (node (node (lf 8043492070650799079562) (lf 112155286634520) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565935550638) (lf 94565114003500) (lf 105565935550638) (lf 105565935550638)) (node (lf 1810637) (lf 1130485979237498892) (lf 1810637) (lf 1810637)) (node (lf 3178801) (lf 81370840432660) (lf 3178801) (lf 3178801))) (node (node (lf 15235113123) (lf 1026937269984591896) (lf 15235113123) (lf 15235113123)) (node (lf 14430052547) (lf 900819988146356278) (lf 14430052547) (lf 14430052547)) (node (lf 135805726941351) (lf 1130496976098770982) (lf 135805726941351) (lf 135805726941351)) (node (lf 3514795) (lf 999900283352629284) (lf 3514795) (lf 3514795)))) (node (node (node (lf 86321394720901) (lf 116558702665812) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 963882480913006668) (lf 1433647) (lf 1433647)) (node (lf 1513254010252525640) (lf 8486457142587358347328) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 8121147479) (lf 765702099425329160) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 1026930672914726923) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 963880277192015912) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 8412697198885266473044) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 7453160222693544607756) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1026915279751708696) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272048) (lf 900814490588217388) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610245099727) (lf 1130488178931875862) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244351) (lf 8191102048734865047574) (lf 3244351) (lf 3244351))) (node (node (lf 30239724216359) (lf 1117019159478976536) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 8412697182392592056374) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930564976683) (lf 1130525563669954602) (lf 59930564976683) (lf 59930564976683)) (node (lf 3285391) (lf 972878685722574886) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 882796791798988838) (lf 286725)) (node (lf 88859811120685952419553286) (lf 105563585773608) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 1035927976967716918) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355938164705535279146) (lf 138000521101360) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 6346382602072256233604) (lf 126454307012619) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1117004868243882060) (lf 3154468903) (lf 3154468903)) (node (lf 1513254010118275088) (lf 963875880487796800) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986798679) (lf 1071946878649925640) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 112157300195339) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 1117002666804314152) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764553) (lf 9150611997831264501844) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326223) (lf 828753600296828940) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 864791188308672536) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8412634126500250615852) (lf 5033730115) (lf 5033730115)) (node (lf 14967054497) (lf 1130500273559961622) (lf 14967054497) (lf 14967054497)) (node (lf 3408193) (lf 792716004769005590) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3391869) (lf 882798992432857130) (lf 1335443)) (node (lf 57727649128485) (lf 963864888726962220) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410282221763) (lf 1026930672914726970) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 138002265931850) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 125351036780555) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 125354795417700) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 8486421118188385828936) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775325369) (lf 972874282441244680) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117658348609682) (lf 1117012563684425818) (lf 117658348609682) (lf 117658348609682)) (node (lf 16711688377) (lf 1026940568519524392) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905947) (lf 1117018059967381604) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293467) (lf 7010438369321756573716) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 126450682773528) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 9150566939844758159404) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 1130514567479771162) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 7969759136447480545306) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 105562444922904) (lf 12348883024) (lf 13221601413)) (node (lf 95668988559498) (lf 105563585773626) (lf 95668988559498) (lf 95668988559498)) (node (lf 100344827939107644646129676) (lf 1117010363385823290) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958563) (lf 882782497342062600) (lf 958563) (lf 958563))) (node (node (lf 5435957257) (lf 1026920777309929483) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 918834384642424872) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 9150611991234194735176) (lf 121510330671253) (lf 121510330671253)) (node (lf 7449862207) (lf 111057654333448) (lf 7449862207) (lf 7449862207))) (node (node (lf 10330573015638421438472) (lf 112160655638552) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738356244535) (lf 8412535047308448284716) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 138000520839176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522857) (lf 765693307493105684) (lf 3522857) (lf 3522857))) (node (node (lf 2617548835) (lf 1035937872303685656) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 7822284278442500816950) (lf 125907571875973) (lf 125907571875973)) (node (lf 1062975421309026468) (lf 137999447556128) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391835) (lf 87967910199328) (lf 3391835) (lf 3391835)))) (node (node (node (lf 221195) (lf 100066028249142) (lf 130849266532432) (lf 221195)) (node (lf 95119232770189) (lf 105563586117696) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 9150485886046581620800) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 855766396733407240) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 1035933474257109003) (lf 10403111059) (lf 10403111059)) (node (lf 12349374612) (lf 900825483422728232) (lf 12349374612) (lf 12349374612)) (node (lf 14430134423) (lf 8486529206778466173004) (lf 14430134423) (lf 14430134423)) (node (lf 3211529) (lf 7453151215494289850380) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 126450682626072) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1130500272888872972) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 828750302432985110) (lf 3359031) (lf 3359031))) (node (node (lf 10773096719422698307588) (lf 1026938369496236056) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503843523) (lf 918834386655871030) (lf 15503843523) (lf 15503843523)) (node (lf 57731273498697) (lf 137999850012710) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506533) (lf 90166933454884) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3539315) (lf 999890383721447462) (lf 286731)) (node (lf 100067236438178) (lf 117658213859368) (lf 100067236438178) (lf 100067236438178)) (node (lf 99135754527527676485861384) (lf 918839882200645690) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742821) (lf 138001461477438) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046286980775231620) (lf 136349911810055) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 1035944472997576788) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 981890278997311552) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 91264834125832) (lf 16712130775) (lf 16712130775))) (node (node (lf 47830836387863) (lf 981901276328181844) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841239) (lf 1026932871938015272) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043081) (lf 981902373625217110) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162391) (lf 7453250294686092181516) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 963870381587218456) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 7896161321232462676012) (lf 13624713411) (lf 13624713411)) (node (lf 14899970208) (lf 137998776270870) (lf 14899970208) (lf 14899970208)) (node (lf 3195205) (lf 101165136936982) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3506557) (lf 855785096081817648) (lf 1089541)) (node (lf 10920940892388331913224) (lf 94568469839916) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 981897982089117834) (lf 981896874993221690) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960495) (lf 1130534361910591562) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695883) (lf 136347495235595) (lf 1695883) (lf 1695883)) (node (lf 26941055115281) (lf 136349911810154) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632900) (lf 8412670170690432434248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16711876792) (lf 107764488110088) (lf 16711876792) (lf 16711876792))) (node (node (lf 18143619768341) (lf 126450951569419) (lf 18143619768341) (lf 18143619768341)) (node (lf 33539064422427) (lf 1035953265466703912) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765570287955625000986) (lf 137999045009434) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244321) (lf 828750302298767380) (lf 3244321) (lf 3244321))) (node (node (lf 1297054836638023696) (lf 918839882200645656) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 55531042021381) (lf 9150620983040286703660) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731139018789) (lf 137999044902938) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342673) (lf 7969903251635556663322) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73735) (lf 125353654517784) (lf 7969876249829001691198) (lf 73735)) (node (lf 26941055131661) (lf 117658213859386) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 1035953265466703930) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 720657306387382280) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 112159514787898) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 100062672109608) (lf 1466531) (lf 1466531)) (node (lf 990909030104334484) (lf 7896161338824648720460) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162371) (lf 122052770775048) (lf 3162371) (lf 3162371))) (node (node (lf 10404224882845061103626) (lf 125354795368472) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576148527) (lf 900814488306401324) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 138002265882632) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 101165002719252) (lf 3260715) (lf 3260715))) (node (node (lf 11476967587) (lf 963882476215304216) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 864791191127326774) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012188368994) (lf 1130500274499485732) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3539291) (lf 8781397866791225835556) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1269899) (lf 105563586388032) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 963880281889751112) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 8412634137495366893632) (lf 7449862223) (lf 7449862223)) (node (lf 1126035161941164210) (lf 765696601867108360) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14161240211) (lf 1116998270033264704) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 981890277923356712) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 9150621000632472748108) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 666609717644263436) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682637) (lf 94561892663320) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806208975238779502624) (lf 864785693569187884) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6376054863) (lf 1130525561656688652) (lf 6376054863) (lf 6376054863)) (node (lf 3506487) (lf 6125057705276382412822) (lf 3506487) (lf 3506487))) (node (node (lf 11611185285) (lf 1026940568519524376) (lf 11611185285) (lf 11611185285)) (node (lf 126457663258818) (lf 8412670160794827784246) (lf 126457663258818) (lf 126457663258818)) (node (lf 57731273269289) (lf 1130534359494672422) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457383) (lf 7453250308979743342630) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 855785095679164458) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 10469851176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829979623499) (lf 1026926274868150330) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693613) (lf 1130511271360757822) (lf 7315693613) (lf 7315693613))) (node (node (lf 647185) (lf 100059182333963) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 1026938373254447190) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 9150611986836148224064) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 792726996127137800) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517438318590189256710) (lf 1117009263874179083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 963886874261880872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 1117010363385987158) (lf 16711885001) (lf 16711885001)) (node (lf 3293463) (lf 792710507210866700) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 1116992771199516696) (lf 14966595743) (lf 14966595743)) (node (lf 1728707) (lf 9150539918246993887276) (lf 1728707) (lf 1728707)) (node (lf 6913040483) (lf 1130534358420930582) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 882787995705966614) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 1071953475720249392) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 900819991501799478) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 963886874261880890) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 138004682096720) (lf 16040911023) (lf 16040911023))) (node (node (lf 927837191354318986) (lf 918828891312324652) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11215908654132681342992) (lf 918828887084204072) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400518164) (lf 8412679177889687191624) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 892989) (lf 12348882952) (lf 892989) (lf 892989))) (node (node (lf 48930482233367) (lf 136347495776267) (lf 48930482233367) (lf 48930482233367)) (node (lf 11584834534455804051498) (lf 1117019159478976552) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610379350171) (lf 137998104625160) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162407) (lf 6493992585651732906004) (lf 3162407) (lf 3162407))) (node (node (lf 10805829789) (lf 1026926274868150296) (lf 10805829789) (lf 10805829789)) (node (lf 125907571876035) (lf 918834384642457654) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076771388835266596) (lf 1130496975696117792) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473749) (lf 747685504442744864) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852274697) (lf 9329000472) (lf 999906875724660804) (lf 40133852274697)) (node (lf 90673421238059478307651620) (lf 10469851194) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464516) (lf 136347495776314) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 679987) (lf 855765297221763080) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 126450682773515) (lf 1204243) (lf 1204243)) (node (lf 12416606373) (lf 112155286781992) (lf 12416606373) (lf 12416606373)) (node (lf 12618104422856315822162) (lf 9150539935839179931724) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3252619) (lf 5903624713299868942348) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 100059182333976) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372719) (lf 981879282807029804) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853197) (lf 16845176840) (lf 14832853197) (lf 14832853197)) (node (lf 3391789) (lf 882786896194338836) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 1117004865827602456) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 7896107283534492270646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 1130525563267301412) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277151) (lf 792723701350400036) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9887652990688889487364) (lf 112160655638539) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062946280693907596) (lf 109961632628808) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1827023) (lf 7896161332227578953792) (lf 1827023) (lf 1827023)) (node (lf 2023543) (lf 972865486348091400) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 954873077803057163) (lf 10537312403) (lf 10537312403)) (node (lf 11437512780695877238806) (lf 1116998268757737512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 8486466160781729382484) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 6272568601973985820684) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 954857684640038936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691323553) (lf 7896107278036934131756) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070879) (lf 1130491477332590612) (lf 14967070879) (lf 14967070879)) (node (lf 3440955) (lf 6272640665065582018582) (lf 3440955) (lf 3440955))) (node (node (lf 1026915284114751620) (lf 125351439925272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 8412679167994082541622) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 1130514568553513002) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441003) (lf 882806693175001126) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 101166479114282) (lf 1597573)) (node (lf 26940786663433) (lf 864785696924631084) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 918844280247222330) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941677) (lf 1130525565012131902) (lf 1941677) (lf 1941677))) (node (node (lf 647215) (lf 109955994943499) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 1035947771532460122) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 7822338331533634011208) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466164312) (lf 93465468026888) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 100615985488019) (lf 1117010364661170262) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 116555346772008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52233044189211) (lf 1035947768177016922) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162395) (lf 855760901994168332) (lf 3162395) (lf 3162395))) (node (node (lf 12819095703) (lf 116553870163992) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 9150548925446248644652) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1130496975293464602) (lf 15504023779) (lf 15504023779)) (node (lf 3375437) (lf 7010483408616565243930) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 104465953521726) (lf 4630683653)) (node (lf 783720904639398026) (lf 981884784794615862) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928820162629) (lf 116555346772026) (lf 59928820162629) (lf 59928820162629)) (node (lf 15973843120) (lf 666609712007053320) (lf 15973843120) (lf 15973843120))) (node (node (lf 3288473613) (lf 1116987273641295883) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 1116987273641295912) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 981894677043822664) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056413) (lf 107757508788232) (lf 2056413) (lf 2056413))) (node (node (lf 48929945329673) (lf 100066027552792) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575931) (lf 7379517379178834346028) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675210) (lf 137999446966280) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309863) (lf 8191102047635353419796) (lf 3309863) (lf 3309863))) (node (node (lf 12953329821) (lf 954873077803057176) (lf 12953329821) (lf 12953329821)) (node (lf 117111747322053) (lf 100062672142390) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307497435301) (lf 1130514567882424352) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408215) (lf 101165808025632) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760605864921497911300) (lf 94568469331975) (lf 999906876395864132) (lf 79791760605864921497911300)) (node (lf 90673421238059478307602444) (lf 954868684588482624) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 8043681241621995257920) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 720658405899026440) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 136348770959418) (lf 10134659219) (lf 10134659219)) (node (lf 12349489316) (lf 125351036928040) (lf 12349489316) (lf 12349489316)) (node (lf 122610110881943) (lf 8412697194487219961932) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 6493920523659648335884) (lf 3514795) (lf 3514795))) (node (node (lf 981871590655615114) (lf 116553870016536) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105565935550622) (lf 1116987273641410604) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810589) (lf 1130488178260787212) (lf 1810589) (lf 1810589)) (node (lf 3211569) (lf 972858890352525332) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 1035944469373550616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503794371) (lf 9150485880549023481910) (lf 15503794371) (lf 15503794371)) (node (lf 16040911015) (lf 1130500274633703462) (lf 16040911015) (lf 16040911015)) (node (lf 3375461) (lf 101166076461092) (lf 3375461) (lf 3375461)))) (node (node (node (lf 95118293082253) (lf 117658213859339) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 981896879422521420) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 954868681233039424) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147447) (lf 792723697592205320) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670533) (lf 1035937872303685643) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 981894675969933352) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972287513) (lf 8486484175180238897236) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211535) (lf 675616915288408076) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1035922479140667416) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272032) (lf 9150485875051465343020) (lf 106115624272032) (lf 106115624272032)) (node (lf 122610245099679) (lf 1130491477466808342) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277119) (lf 747680008495218710) (lf 3277119) (lf 3277119))) (node (node (lf 56628540153895) (lf 136347495776280) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745221) (lf 981884781439172662) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076604459) (lf 138000118644778) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309935) (lf 999900283486847014) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 882796793409601574) (lf 548869)) (node (lf 88859811120685952352403462) (lf 109961632350248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 9150620988537844842550) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355929156955920744490) (lf 1130522265537675312) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7526974222789667537028) (lf 126454307315814) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 963886878959517780) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 9150548936441364922432) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 792724797103849480) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238247673875) (lf 112159515033676) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669479) (lf 954875276826345512) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 9150621005030519259220) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178773) (lf 7453232280287582666764) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 900819985864507416) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 8486421102795223040044) (lf 5570650179) (lf 5570650179)) (node (lf 14832836769) (lf 138001058545686) (lf 14832836769) (lf 14832836769)) (node (lf 3440961) (lf 855785094336987158) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3416479) (lf 909820590197129258) (lf 1597587)) (node (lf 57727112224777) (lf 981879287236476972) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043708269824413548682) (lf 1035937872303685690) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960551) (lf 1130522267282505802) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695889) (lf 126450682626059) (lf 1695889) (lf 1695889)) (node (lf 26941189365801) (lf 1117018062383415396) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995625029) (lf 918844282260521032) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712122584) (lf 96764002959368) (lf 16712122584) (lf 16712122584))) (node (node (lf 117659959222418) (lf 1035953265466703883) (lf 117659959222418) (lf 117659959222418)) (node (lf 136352328261814) (lf 1035947767908483112) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 1117019159479009382) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 7969669061156398088212) (lf 3326235) (lf 3326235))) (node (node (lf 35736342749209) (lf 7114014744) (lf 35736342749209) (lf 35736342749209)) (node (lf 55531042054213) (lf 8486529189186280128556) (lf 55531042054213) (lf 55531042054213)) (node (lf 1035953273856082082) (lf 137999044706330) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211601) (lf 909828290133966874) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 112159514787864) (lf 118759604682840) (lf 11074183301)) (node (lf 1417261) (lf 109961632350266) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 1026940568519524410) (lf 121509793849541) (lf 121509793849541)) (node (lf 958547) (lf 909804095508938760) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 1035927976698888203) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 954863182198259752) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573217476) (lf 1035937872572366920) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 210014640652382) (lf 118753162035208) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1269787) (lf 116558702215192) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 819749697295401004) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810525) (lf 16845832200) (lf 1810525) (lf 1810525)) (node (lf 3162411) (lf 7969786154746709934100) (lf 3162411) (lf 3162411))) (node (node (lf 2885984291) (lf 109958276907032) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 7896071254737473241142) (lf 125908377247941) (lf 125908377247941)) (node (lf 129757741613220) (lf 1130534359092019232) (lf 129757741613220) (lf 129757741613220)) (node (lf 3440987) (lf 6494001601647080685604) (lf 3440987) (lf 3440987)))) (node (node (node (lf 352267) (lf 10469457931) (lf 999917871512141912) (lf 352267)) (node (lf 130303739125901) (lf 1116998271174115392) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 7822338327135587500096) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 82468740972552) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 105560230330379) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 918839882200645672) (lf 1499191) (lf 1499191)) (node (lf 16577716439) (lf 1026932872340865100) (lf 16577716439) (lf 16577716439)) (node (lf 3227913) (lf 666609716033650700) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 7113867288) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 8043645201829859950636) (lf 35738356162593) (lf 35738356162593)) (node (lf 6376087639) (lf 1130507969470382092) (lf 6376087639) (lf 6376087639)) (node (lf 3408183) (lf 7010483406417541988374) (lf 3408183) (lf 3408183))) (node (node (lf 11611185315) (lf 1035945568885194776) (lf 11611185315) (lf 11611185315)) (node (lf 15503909059) (lf 9150503894947532996662) (lf 15503909059) (lf 15503909059)) (node (lf 57731273498665) (lf 1130522264866586662) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539301) (lf 972867686445547556) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 1071947978162110502) (lf 286739)) (node (lf 126455515504802) (lf 119857237147688) (lf 126455515504802) (lf 126455515504802)) (node (lf 14564270277) (lf 954868679756480570) (lf 14564270277) (lf 14564270277)) (node (lf 7315742797) (lf 138002266783818) (lf 7315742797) (lf 7315742797))) (node (node (lf 139275) (lf 136349911810059) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 116558702395476) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 9150566950839874437184) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 972868784883023880) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447000599) (lf 1026937272601968724) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 1035940071326973992) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 1026938369899003990) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 7969759128750899150860) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 981884780365135896) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 8412670155297269645356) (lf 14161584323) (lf 14161584323)) (node (lf 14899937440) (lf 1130522263792844822) (lf 14899937440) (lf 14899937440)) (node (lf 3342661) (lf 7231979443291280621590) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 3539325) (lf 101166881767472) (lf 872488965)) (node (lf 1400875) (lf 1116987276057837612) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1026932871938015290) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 138003205521488) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433759) (lf 136348770959400) (lf 1433759) (lf 1433759)) (node (lf 35737416572945) (lf 819749693805658152) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632852) (lf 8486457146985404858440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056411) (lf 12348686344) (lf 2056411) (lf 2056411))) (node (node (lf 13745439023113) (lf 1117019159478976523) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576115755) (lf 125351439925288) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765561280206010400794) (lf 138001460928574) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3277089) (lf 7969714097152671875092) (lf 3277089) (lf 3277089))) (node (node (lf 1297071879269629968) (lf 954868679756480536) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 97926090784102505085681668) (lf 1116987273641803820) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 1130534358689366042) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375445) (lf 972862188887408666) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 126450682494987) (lf 972881980096708670) (lf 188423)) (node (lf 59926672416811) (lf 119857237147706) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 125351439925306) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 747678904554258440) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 116557561364538) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 1116992771199516712) (lf 1466515) (lf 1466515)) (node (lf 990910679573102740) (lf 8412670172889455689804) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3187075) (lf 130849266532360) (lf 3187075) (lf 3187075))) (node (node (lf 10404368998033136959498) (lf 10469851160) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4228341815) (lf 918828887084318764) (lf 4228341815) (lf 4228341815)) (node (lf 1567303803656110156) (lf 16844980232) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3309867) (lf 7231979442191768993812) (lf 3309867) (lf 3309867))) (node (node (lf 12013838499) (lf 981896874993221656) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 9150449851752004452406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108203214782563847118798886) (lf 138001058660388) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195229) (lf 765702103586127908) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1400971) (lf 109961632350219) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 981894680399265864) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695947) (lf 8486421113790339317824) (lf 1695947) (lf 1695947)) (node (lf 991349) (lf 909811792090447880) (lf 991349) (lf 991349))) (node (node (lf 7748434236364146507923) (lf 918844280247222283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 1026926274868150312) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106603593) (lf 1117004865827848268) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 8781316788803793485836) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 864785690750451736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187618913386528) (lf 9150449846254446313516) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12913148743045081579550) (lf 137998105378828) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522871) (lf 6272631657866327261206) (lf 3522871) (lf 3522871))) (node (node (lf 15369347237) (lf 119853881704472) (lf 15369347237) (lf 15369347237)) (node (lf 126458200129730) (lf 8486457137089800208438) (lf 126458200129730) (lf 126458200129730)) (node (lf 66527500738633) (lf 1130500274902138922) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309929) (lf 828759099599880230) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 882806693443436586) (lf 1138821)) (node (lf 26940786663461) (lf 136349911810088) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979639883) (lf 1035933474257109050) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315497005) (lf 1130514569895690302) (lf 7315497005) (lf 7315497005))) (node (node (lf 253963) (lf 100064886702120) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 117658214023254) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 1035933474525855808) (lf 14698602707) (lf 14698602707)) (node (lf 1117028512710705334) (lf 909820588183601160) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517546404981246148614) (lf 1117009265149542484) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 981901273039798312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117012018962530504) (lf 8486529214475047567450) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326231) (lf 909828289194442764) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 105557411708952) (lf 10671579287) (lf 10671579287)) (node (lf 1859779) (lf 8043744281021662281772) (lf 1859779) (lf 1859779)) (node (lf 7181475939) (lf 1130491477735243802) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 909809593470238742) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 882809992917844030) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 918834390011314230) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 981901273039798330) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 1130534362850115672) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187857) (lf 981879282806915079) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681310224) (lf 981879282806915112) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530437) (lf 8486466154184659615816) (lf 119311307530437) (lf 119311307530437)) (node (lf 761917) (lf 882809985133166600) (lf 761917) (lf 761917))) (node (node (lf 48929945346057) (lf 136348770959466) (lf 48929945346057) (lf 48929945346057)) (node (lf 11584834534455804051482) (lf 136347495776296) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610245066955) (lf 137998641561608) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 6494001592850987663380) (lf 3211559) (lf 3211559))) (node (node (lf 12953329823) (lf 105560230330392) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289283) (lf 963870381587251254) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304034852) (lf 1130500274231050272) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490133) (lf 7453250305681208459296) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926082057) (lf 136348770959384) (lf 107759119499332) (lf 40134926082057)) (node (lf 90673421184014633310388236) (lf 136349911810106) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 990904631520952460) (lf 7527172407557188288576) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13651122103079349665842) (lf 972858889278226440) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1543675923) (lf 7114014731) (lf 1543675923) (lf 1543675923)) (node (lf 12416606357) (lf 116553870164008) (lf 12416606357) (lf 12416606357)) (node (lf 103367511432038939215151126) (lf 8412679180088710447180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 6051198665889813790732) (lf 3318163) (lf 3318163))) (node (node (lf 120407194820755) (lf 3892641816) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372703) (lf 1026915279751823404) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853149) (lf 138004682096648) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 909808493958610964) (lf 3457325) (lf 3457325))) (node (node (lf 15235080355) (lf 963886874261880856) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 8043681236124437119030) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007335) (lf 137999715991588) (lf 15504007335) (lf 15504007335)) (node (lf 3318163) (lf 8781442902787499622436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9887797105876965343236) (lf 112160656154700) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062944631225090188) (lf 1117002669220626504) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1958095) (lf 8043735284817523802176) (lf 1958095) (lf 1958095)) (node (lf 991351) (lf 87967909806088) (lf 991351) (lf 991351))) (node (node (lf 117108525670547) (lf 963880280748900424) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503480342) (lf 918844280247222312) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48934106505241) (lf 963886875604074580) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293453) (lf 6493929530858903093260) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489035404) (lf 963864884028997656) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115288670369) (lf 8412616112101741101100) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967038159) (lf 1130494775867523092) (lf 14967038159) (lf 14967038159)) (node (lf 3473723) (lf 828753600967917590) (lf 3473723) (lf 3473723))) (node (node (lf 1368103) (lf 1117018059967332376) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 963870382929657910) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282196222757367775272) (lf 138000118448170) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457387) (lf 909828290939273254) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 7453340383171314171946) (lf 1204363)) (node (lf 57727649128487) (lf 900814493943660588) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 954873077803057210) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 138001460822078) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 112155286634507) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 119857237278810) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 7896125307828606435400) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 1071950177184858120) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 118209782145171) (lf 1026940571136852058) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 1117009263874179112) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278171) (lf 1117012562409242714) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195163) (lf 7969903243938975268876) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 117653516009496) (lf 14966579351) (lf 14966579351)) (node (lf 55530505150531) (lf 8412697176895033917484) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789635) (lf 1130500273828397082) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 828753601236353050) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630814725) (lf 10470121496) (lf 107764488208452) (lf 4630814725)) (node (lf 783720904639398026) (lf 1026920781068402742) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 1117009263874179130) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973843120) (lf 738667307118723080) (lf 15973843120) (lf 15973843120))) (node (node (lf 5435957261) (lf 1116987274916986924) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 100059450884136) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237829) (lf 9150566955237920948296) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941725) (lf 972885277557686280) (lf 1941725) (lf 1941725))) (node (node (lf 48930482233353) (lf 10469457944) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094124077) (lf 7527091331768779194412) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 137999715434504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326247) (lf 747678908983590932) (lf 3326247) (lf 3326247))) (node (node (lf 12953329809) (lf 963880277192015896) (lf 12953329809) (lf 12953329809)) (node (lf 125907840344261) (lf 1116992771199549494) (lf 125907840344261) (lf 125907840344261)) (node (lf 129757741859012) (lf 137999447359520) (lf 129757741859012) (lf 129757741859012)) (node (lf 3424599) (lf 7231979448788838760480) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605869320014209030) (lf 94568469331979) (lf 111057654382666) (lf 79791760605869320014209030)) (node (lf 97318390292645) (lf 963875883843240000) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097415308) (lf 8412616123096857378880) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023603) (lf 747680004065902600) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 900825483422728203) (lf 10403094675) (lf 10403094675)) (node (lf 12349489300) (lf 126450682773544) (lf 12349489300) (lf 12349489300)) (node (lf 16577667287) (lf 8486484170782192386124) (lf 16577667287) (lf 16577667287)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567))) (node (node (lf 981870491076804746) (lf 117653515862040) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105565935485086) (lf 7379562415175108132908) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832804045) (lf 1130491476795719692) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 999880488116797460) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 116555346771992) (lf 1351717) (lf 1351717)) (node (lf 14430101705) (lf 7822338321638029361206) (lf 14430101705) (lf 14430101705)) (node (lf 16577781927) (lf 138001058676774) (lf 16577781927) (lf 16577781927)) (node (lf 3391845) (lf 7231979450987862016036) (lf 3391845) (lf 3391845)))) (node (node (node (lf 112711552868493) (lf 119857237147659) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 1026932875696308300) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 9150539929242110165056) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974951) (lf 101166075904008) (lf 974951) (lf 974951))) (node (node (lf 14295474325) (lf 954875280517398604) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091751) (lf 1026930672914726952) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 981901274113589332) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 7453178237092054122508) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 94565113888792) (lf 4228128799) (lf 4228128799)) (node (lf 106115624206496) (lf 7822338316140471222316) (lf 106115624206496) (lf 106115624206496)) (node (lf 1004422578034032798) (lf 1130493676490096662) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309887) (lf 6494019608349008805910) (lf 3309887) (lf 3309887))) (node (node (lf 88858040197222780681601030) (lf 94568469332008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 9150566945342316298294) (lf 48933166948361) (lf 48933166948361)) (node (lf 58830516477995) (lf 1130534359763107882) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342703) (lf 101166210678822) (lf 3342703) (lf 3342703)))))))
set_option maxRecDepth 524288 in
private def p38746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cc0968d3b23fa34da91acda31b7645346c48967246704cc6a45231863e2b32914c2451be5488e1b29229244548be5ad834916d948b69148c18a45701448a781ff236e3672914c34f06922f32913c33d242248961b4910da21a1dc2911c34b177948860de837ea43f04cc69d521b80da486a90ec19906c5486e1218241004a02bc8975219831e464290bc5e3211d48568a18380a29b065c8a6521380da1abc06f816702bd4846163834f066d450e0669142a41f04cc0978d7523223562906c325166d482e0128019241307d417147098e1220843725207a3fa0b7a902c48b2121426e84d8d3aa40709f413f8ddaa40311a48f051ff833a0c041b151fd81be45ba8fdc5650b1947e615291f78d76190a8acc19d22b147d616d8d36a3a7474c6bd817b1af918be02887010e76027c3178206a3e70a948d651e5846a027c8c087488dab1abc8668df48d9f0144141809f0dfe1b5439c86fb0d9e1d6c8f2516580de0a6c1208245048e070c8b251e5a3ca453a8f8c80f0e7147be06180bd1a6947b610b821d1a7d47ae39691e9901e1b9a8f3c6af219a35328f2c2e706b60d9415b51e38d5e11ac8f0d0cd1bc5477e027809f234e046a8eec0cb013d476e4198770a3b302c41b151d78d5e43328eac0c7018634f28e9c17d0306365a8d5c74923560aca8e8c6650cb2064c8ba831906c5473e41086f0a39b452415950918cae1ae48488802a39720c436551c98cde4464418c6b9212220c28e3d1b31c61458632b91610fb947160218084a38720843a451a5a34a1ce28e0c1bd070146fe02891b4a36711d48d951bd8df6207c37746d9813e1b6438251bb8dfe027a8dcc4710afd46de0e18244a36b072410051b38d5e13a42bf51b18d5e11ac8668e02a29b01b48a6400980ce093405e8008a35f01640018112a35b1aec31f51ab90421d723b1c763013d46a64078710a34f1c448d2c80f0dfd1d8e38090c702250ad604f8703056a1b5e36b87628e8f060c0c38d9080130a0c35782b122961d6c004804f0d9e360c3a390cd046a17f46c551a380ca019c6ce514380d605a48a151a1903e1c328cfc04f22e546760278033018204cc8cdc059228f027c8a386e2a3330a7c17f820c8e471fec391513181460334898519783a609128cac2ff06b5459613f8051013e452c37f83650daa0d6c39c82e703fd1cd68b28734a327060c089519182ca45ea8c7c81f0e694636410871ea3171aec8c4c27504f201bc14d9187839a09128c2c09f23071c7c8c0c8210df945fe0c9829506ea0d7a8bed1470e5145ee357917980da05728bbc0a3058545d60c9837306bd45ce04f91718df61b3c39481aca2df0664897516d81ba048a8b5c7130ff61cea8b4c11300b2459e3869165903e1b8a8b1c72b10421c228b0c833100545560379154a16f01c485b515f8dae1cf28aec83522b7209c3f95145a28a38d28acc3010245455e39e809f0dae1c0a8a6c6af2299455614d8240a2a70dcc1ad515180da45328a7c1c903fd45360728160a2970ac48a4c09f0eb6451e40f86faa28b1abc06582b10eb61b3c37d809f08c644fa8a1c041010945063578469227f4334716513d814602941b1513b853e44e60e5820ca26f0c843545135853e44ce0e5820ea2630e041af512f8d5e44b60368160a25711d42bf50818cee4202894c6630cb20fb41f7847509d50d7635d863a86b70d74057835aa24f0a8c31b912581620d7a891c3bd0edf157c26346df8dbe1dba890c1d503ae19b288fc5130d4d447625787b70d421b7636e881aa2371e0c1b546e190221b8441891198cee1b2a877d0ef0ee1445e31f82a506d1445616582dea2271a3c19086aaa2231a3c19186aaa21f42fc015510d8dc21e0a885c7830dc220c48835109891e141c88151078d061b2a882c48f0ac2440e07f84c8a2030dac17990ff8f0643f64198764a1f719bc35050f98aaa1b0287bc10f05e543d62b190f38c361b02403c8070cad1ece40b87b28e331b7438c50f1808e07d23e1c8330f8543be4198810a1db034416150eb837a164236dc6db0ed20bca874c7af21cf20cc3dd50e585820aec05a50e3804a009c2d350e1821e135a86fc661212508f614d823ca1bb0a6411f50db8a221a9a86cc5bf0d7e131a86bc68306960bc286ac67309de122425650d38032009c1e850d189d2138c07750cf8726427a866c07108de0e4c21650cb8e6a207c3ad50c987da1a441f550c78ff61c4a862c0ad0055430e33885b721831ae43f08817105142fe0e781d10cd942f6348846f07d942ee23783eaa17301c46a990b788e210b285ac6a70d161a341f950b38c76190c14b90b188f202d2250c0e3094142be2ad845aa15b196c33384eaa157118c24047d1903e1f42854c0dd0205429e2ad845ea14b145435650a38c461b02850c81f0f49427e038846f084d427635e8590a13735342938d52a133425416e50978d720da441288270f0942560f981eb0055424e2b186c0a12320cc41146058c1e1054302508f8cde1a7c2d8908d90261f7e41387dea117198c844c623210f156c36050858cd619740cb8199062d420e2a584150a5d41b62ee906ca1031a7c83fc6c920fb204483dc833106141e6337867b09f21a8283bc0ed02b541d6337867d0d4141ce2498495005541c6163834520df0cf419a506d83a60a6410a506b83fa08aa34ec66f0d39) (ReplayFast.packedGroup 6 0x66414f835e95e71b643b886b11aea46b44d389b7067a2bcc1b48229064227f43379081232f18941ae4af3934e1b648a686bd0f0a1e1c3c48827102e1e2c3b98815107a0cdc324864f0d96159457989fd0d4213b42c54d75a29a01b435786650cb21aec91c8d75027204cc6b89243232e36126bad14d00da1abc33286590d7636dc6be812f1aea47f48cbd21301be0c740b082930146465c16182db04ed48e611192391afa36c409782db1ae948e609c81331ae20b6c6bf46d98db234ea91ac31f062d35de3d687810df11b6636c8dac8def1f5c37b4d739b3234b6067826905851b6636c8d730d62089c6bb8da0988701ac067826923891b666d08d3b246a36646218d2d0ee21ac419086d9134e26dc4fe8349067a368c17f8d9b043a08841b492271b53491c3c346d9809a03c435e812f0272015c029813d1af6365c6d4830103220c146d18d9b051608746cf80d1038216140ba8dab1b4e01ac1348043031a11941618089052210bc23f91a30db21eb291ac0f10cca483e0ef82e2a35b269c1a489b6988703c43dd87709193074c14c82448f77199418f82de8ee31dc43dd834f1192069462191ad0d7a05c45204c438ee223240d291ad0f761af4357806d246a48f40cd815d02ee01cc91c8c43241e34da91cc7710f7646b44649239246948f646481a50f8948e60968c42a46b45346b89239188548ce149820ca4631a7c6c3c6b91026209c412474390021d0a464c8c90f760d3c3b848c9a462232435791ad0ee2488c9168d87249235ca6c3c7710f76310c9199223245a1ac40978d8706ee48d46cf82291b5948d646486af249148ce3b888c90d5e488c91692491a7548c68d68d971aea45346be8d3d025e264a8d6c6af235a01b406f815f225e058c906c19b0f8937066e08d7d027e34e26e0c137026a34f26c7cd8f1b8204cc6a851ad8f761dc4911922d0d6246b46bd8c431a7604cc6d08d9706ee367c1118d7785b63662621c34f13251eee6bb87bb1af6310c8d6c0dd024635e60c8819f0f89310e3dd8771244648b435e8c4302e22952621c1bd14a91f1635e858c8f77295435e87bb01be058c897819b0b191eee6bb914d177a1af433187c50992144462a84ed1a561a0c3578c490d42204441987bb0a06310c246856709ad1f168a68c3d1aee361c3578c490a92122c6958bbd0d061dc4911922d0d620c944d38c5509fe363c3508813104e1f1429685671886142461485f51b2535de3b88bbd05d61a0c46c86af1892488c9168343134e043c6218d7906fa0dfc1928c551aee03c488e8c3d01fe03e40af8d97026a140c6d4511d8cde122c27f854922391b7636e87b69aef1994171911b1b6604b46bb511b852644e26bcc8d90d5e1dc4911922d24921dc4911922d1b420ddc8fb47718ee2446a3c1c37106b51dc63b888d90f060b6c926835b2466269a3c1c7710f0648c46bc920d134d1e0e3b8835b134e491491a47718f061dc45e6925122360dc491e91aca43f199417151ad979a0dc41b98d97235a47fc6bd921f1325494670692310ee2493416d8d79241a264a913c6770d3d1dc63c192270ee20d6c706923105b635e490689b68ee31dc488d524f8cca481a3b8d2270d5e0b6c192924f2462368c6bc806d241a27f43b8924906fd1dc69188d79241a0b1c35e837724a20cdc3b8877910661e2c408883d20ea446427692538aca162a928c6bd067e25fc4a7826902ed493e9138373248a0b6c35e923502e2253a913c7830d62199416e82e3244e49348fe83711b32367c1128daca49b1ac46e88d49044e387a913c327064a0d6c47489b7244e368a925c8270f8949161b8923d833246b41b15239827234e291acda31ae60dcc6cb81391a7548ce07892271b460dcc922921f1b2d489e35780df23fa057c9188163246636ea88dc665247238323c1c33d22360b1c19b87790f1620f41b2835b0d6238349188105064e441c579833d058e0cdc3ba88170ed21dc441987831c1a48c491390d706d6085c0968dd105b635e2579c5650d5e196433189ef0ace2bcc4f4511b86ca0d6c7068da300da48c408286af13260c9c88d8e1d0336058406f8d79241b04bc6a4511b8d5e2ff432c86630aca159c5fb8af38a1613aa455d1a90e951ac657086b1034a48345798349067a22ac5668d2fa4221dc4419911a9157492c35788ab0d62063c0b080df15c24834579833d069248d408281a50cca19649268d2f062e35e41b587850f0e209c40b8773102a0cdc4b3864f02621a8491e524d8d62492c0c7920d06be0a8c1ae524b95c2483457983490d62368c8bf8193235a0d7a906c6b1241a492c6d183731b41492e35886af115649260c781bd02b9483691a810515c2199432c8343069e2b349068316a48f205c40a5235a46a361a91bc703013d48d63588ae1241a48c48bf9175235b0a8c8d652319b4645346c4520d86920d3c9188af28ecb45fc8c546b195c21ac41a18349069e2bcc566831f06f91ac691a86b11b2e45348fe8d7d1aea259c0978d3c8d63259c91b92351b0e491409c813b0d620c0469c46b19b0e2b84566835b058e1a0c17987650ece20cc41388110ee60cdc35886a124194916921819d229a0c0409180dd1ae5490e6bd91fd1ae1361e6c39241a29a368291fc7c10fb620ea91ec321166d48ee41387b0a46f48dc91a523985be47f46d0523792ce)) (q (ReplayFast.packedGroup 6 0x4cc0608179016202a402686bd0d5e016c371881f0d9a1c3400a8115070613442168e170b220e1470a91af881e0faa705c0af0152070c0e492289b970694082920d034638642028dcb09b6386a395d20d05ce0d6c1758da301b604cc0608179009a06b4396880f0dce1c44395811509a238646e5c3f501620fec70a8d9987160faa395c6bd034a48340b982e706b60bac6d181050346159409980c1009a016c02f8033043a372c93343478e3e208439581ac85530d9411982e706b60d2c6f0423386ca04cc0608105241a05e402683470406366c03289f90e1a1c4c40f87fb0dde1b8c3808233013e0aa46e4803300b2089c6f542a98182028c054804d05520164016802f1ac2310c0428ddd04ca480a154d20d1b3601941b280c1014602bc1548ddd18860b0c6b08d73848e3596017807484671abc3328659240237a40d0831d1bc249ec911841723c1080e09980c1241a05e48a082331b3e080c6cc91ad1b3a0a148b482211b59080e09980c1241a05e405880af009a08640e29169235e0a343eb8daf0e7a080a119c179228235cc09980c1009a01944fc870d0e26207c3fd86e30e021cec1198d651c1600bc10c8058a28304cc060821d04fe45a2119c04d026605e44fc87130ff61cec386881f0dc6030405880af046645048b48059051a00140198dd90407080c8c0c5c90c6d450610c822124f137666ff91ad1bb108ce026813302f227e438987fb0e9a1cec3808065018202c405180af03920a1404f82070b920b0c31b8247046a08cc8a08629066206847104d73826603040bc80af009a35cc03289f90e1a1c4c40f87fb0dc61c0439d928d043a08641108e0b1a5a375a705c179016202bc6e681c9050a027c10391b10b9218dc705434786ca069490686bd02e60d1c6b980650d7a06949068173009a04cc0bc8d7313f21c3440f86e30e261fec39d928d04320874388880f0e42036c057928b029e05342938dcb1b9a382411781a1244d372e05782611a5a37546e581a123023742946c133018205e405880af009a45a402c827f050a0a3400280331b9a080c13085c90c6e37fa6b9c133018248340bc80af1ae645a413f82851b3e09846ce4d73a41a02bc10e82191ae54a2e09980c102f24a2c3fd872f03594a2e0d2813301821ba4945928c9ae735cc6cf528b8e761af40d2920d02e61abc8668033000a02bc6e9928f043a4a2a947c0b1015e013410185c90c6e0d72946c6bd241a05cc057804d00b2087410c91d71ba64a2e6968e02868f483409980c1020a05e402686af1b36019406d89f90e261c443fd880f0e021c840a6814f23c201940bc86650cb2149c6f481a1063a37849118347082e027a944c28704fa3802943c2db06f94a162ee8636a507013401a840100b548063579200a50303146df527f86ce0ada93ec0af0152453c0ff91b7a36e36d28b4c04d235e1f5c39e81ff001e00148b451af809a1bac38a91aea34b4694102520d831e483293dc6af06922ee293ccdd724ef46b46fe52758d8a37fa939c7fb0ef936c66da91ad1b6149c60608dc4a4df088470f517d813e45f40d8526d813e1bec40f875b056d49ae1308d5aa4d31abc23490cd1b15499e70082eb1b09450614281c900ce1c0439d809f040e17243148637228238ea90ec2952439460606d818300ce0cc4175814d13f246a439046d1802a027c8c086d0a4cb037416f52638fae1d3a6e6cdcd1bde461e0379186a4c30c043c1525f852e18da92ed25d1b5d46b60e691aca4bb0cc46ff525b885a380a92cc0dd22b109860358261048146f68de809ea4af1bf404f52558662460e04f918302994946232924d813e428624190a10df5491614b863aa44f37bc1988e00a3d701bc46451ad80de097c1215199854218f26e0d1eb0355363e0e591989aeb37046c74d71809a02e403a805b15e747a437949f981b6044a40ac33104651b7606886dc8f6306643b9c29506bd1b760c7912f004a453403686650cb245fc3b9831c8db3019c11946558ee21b6432a92450dba1ec457947bb8d6208ac3a188188f63453403686650cb21aec0c791910eca0c74464827501a21dce14980b50d42083a358c66f244d1a86319835c82bb01b435e86af05260b0c05180cf02ba44bc06f81768cab1b646ba86d9229a01b435887710d5e199433086bb24aa1b740fa86a115e606940c7815d02c60b7c3dd832113fa326c62a8d1f175e015c6b8834106de0d246658785104e1dcc3d883370c9219542df839d078234242a484ac8dbb45343328659004a072c8b7831c8d432bcc35886d90cee19bc8a6806d0ee21abc33286610d7606940c7815d02c60b7c3dd85bf0dba1e1c40b8815244e1a84114822122fe0bfc6ee46dd8dba4932350c6650cb20c7433b866f244e1a8411485eb1ae246b44fc8e01041643b26b8c13d026e35c236ec39d0cde1abc928805706de323463183c118fa13fc24585490d421b74256436f86820aac1b7525580da1af43578019008e010c0af8161031e05da928c9a7235a26dc19f836aa49b2d6c9178b6d067a0daa924c33d06920da2922c6d91aeb01b4357866515e6063c0ae816305c52bce3b88af3063e35d2921c18b0312446419b923d906a48e64138772a40f0134060817d0356044c8d4872c9aeb1b648a687710cca1964903831695e71b648a687710cca196457983170632) (q (ReplayFast.packedGroup 6 0xaa43c18bcc9b6f01941458db71bf60cc455f4db782f202c405780a90d5e09141208029048e10b48a5846b1c513586026828b05d618bc061877d0ec201949068179015e02a411986c5228a497412382408efb02c405786370b9227e410247618516483405780a90ec248ac39e87d70e061bac9068179009a369c6d680c508ca101c04f800100b918be90682211b5a088410c821d05d60a2c0bc80b1015e01340328d611b6e49c46d881c906620d4c3bd877d101e1fec39c862f040e46046e34d6184320874175828b032a3584367c0af04660cc46e686cf06ee06d451946cf9be246b46e742338d5e08cc5dc400983f61b3c937920d0d9e368c0fc8dbb03f604143328659063a02bc9008dc90e56380470680090d5e433470b852715d93746146804d018649b2004d20d1b4601947058179014602bc054804d03660ddc93380c304fe365c710846d2296091c1208df3001209246b391c51ba1365e13f80b1015e18dc2e4820113f3432c15b46cf815e04140fc92011b921cac0fd920d23a2365c4fc8e150d9e09fc1428db71b6a0af48aa46cfa41a365c0328179016202bc054804d1b720dc46db80c30d9e371c31b85c9056e1d7c4078739040246d48db46cf9b6e11b48b286cf1b691cae0fc8105241a02bc395920123c2368c8e88d96a40306540d08dbaa3c31cac0fd81f9020a02bc8f082211c3e47446e251e1815e04140fc872b1b920d940fd80b101521af435786650cb21aec70a831d1c02478413f828524ce37cc12282610052359c2168e1908b6385c21985271615478606d806502f201343578e19018a119404f86fd10421c7c8668e170a4e053a8b8c0ff0999451e41388050cad3806705806502f201343578e0103fe1cf43eb8703219a385c234809f018a3862700c0b1015e02a435e86af0d7609fc1428e011be6091413080291ace10b470c845b1c2e10cc5624e1583f607e408280af0d7a1abc35d91d106b60b9c8eb8dbd0a4e385413f82851b6e36d41308d5f1b7e116c2198b0a9c2b01348eb8dbd08d201940bc927d0e7a1f5c3819281013d372670e91d11b851cae0fd81f9020a4834332865906860bac18e927b24461cac3b087831ac2367a6d7c065051602bc054804d066237ec122824104c2070c1238d6d03fe02e401780750def1bdc39e4d9f86922afa6b0c2211c711e0e175828b0f0527e61108dc48f0706540328179009a1abc8668dbd082e10546df80c5013e1bec37f881f101e1e94388873908fa27e402b927c8ec336ac0ca8d968e570bac93d828b241a02c4057872b0d8a0d242b38daf176e18dc1f18dad1766101c6d3472ba4f60d24119c0db00ca159408281790cb2198c2b4856723be2edc2758509130601545d941fb83f2041490680af0d5e199432c8d9b1b6647440ca831d1bc237a40fd823305691c361a58bb6856b0d2c93d41fb83f236cc0ca8de9240202bc08291d11bc2199432c831d241a366c0328179016202a402686af03f6376c12282410052091c2168de30a4e0aa415e8ddd01860a0415a42a98d5e2f241a78c1283f707e46d981951bd202bc08291d11bc248346cd86af066207ec60982338a4e47820fdc0af020a07e46d991d11bc20a1c0ca8de9240206cc0fd8ddd04070ddc6ef41fba41a366c0328179014602a402680c3056a091c12682491ac247146e441f984660aa40fc91f703f60b9c3c18dde83f708cc15481f9241a366c09980c102f201344fc870d103e1ca40d841f9834204cc060920d02f202c4054804d0d5e080c3958e1522e21cb4397880f0ff61b4c37387110e721c043b0914700b208740fd81f91b3e382403280db013e0054234838324b5451e09980c102f201340008003022a451c10e81fb1c12027c23491d71c05451e2688133018202c4057804d00be0fd48a38dcd050a46d48d8c5c907e1451e0609146a2e304cc06081790361451e13f82b69c2b04cc06081791c291cae10182e7034204cc06081790f0638443958dcf1c2b37046b9472ba41a36840328133018205e402691ad1be245c4142809f08d2475c7074203a41a05e48a0872b1b3e36841b882028e5704cc3954d73809a08640198058855308cc099920d055235cc3958da29ae705e41548d73046604cc060828b22d20884395920d1b59372e15e837e9ae70aa490682330266366c395c0db240d0d1e1988352855308cc15483471bc11b368f4875e868f1b346b0920d1b3608cc09980c102f202bc05481ab068e1cbc1a683310ff6376c3b08245048209840e682471bba372411182b08d9b48346cd8065046604cc0608179015e02a40d583470e5e0cc43fd8ddb0dea35cc120434781b601941a3814c855306949068133018205e4058804d0d7a0bac6d18e0b00ca036c154817102e61cac0d5804106fe1cb4397880f0ff61b4c37387110f56045426886cd00b600541fa838307d51b3605180a9006600d46e88e1504d20224217844b1c3242ac70b42a9a41a0bac6d180651c1603040828179014602a40268dcb1c321b34016802f006600d46b38dd11c2a02140438c43048e112c9338e17043a09fc231914a846704cc0608105241a05e405180a9009a0d9411982e706b60aa41758da300ca1cac6e58e0b1c321b34016802f006600d46b38dd11c2a021c621844b24ce385c10e827f08c6451c02f46cda41a368c06d8065034a) (ReplayFast.packedGroup 6 0x37b41a182ed001201346ec82910432071412281ff004a0b9c17581231b291d1e23c87471a670a8494249f985d645a23c1c281051637723a3c00923ee14a635784790afe13440c280650d7a0a5c8d984db0b22034405a806f1bea376c6fb8d830516118c290c0db05d6477a130c29104c1093e11c800f0299092e019805c83f700bc03c414b86ee383a0a4c35d0d5e43340a58e290a4214a4699814900ca013471880c508c61d1c13d829705420a8c14e8e091bd238746fd821d0392061404f86fd0dfe208440787490e72473411c914f049e092c2ff81fa8e8f052c71880c50012013423b89f91bf636dc04c81850e8e05ec70e8dc306c60d7c8bf82e7061e0d947048de9043a1e0a6dbc6370b92052c7148463018a019402692851bd238e414281c91a6308841a349f98296052400486bb00de232412082451bd2073405a8dd5057e086413c807d14051e0e4fc914e8297052c1518db702960a8414b827b0a3a14942938187029201943578783219a34c2705ce0b013d34c60268d311c4a380c6f180c508ca072410e809f068e1bec37e86ff103e2084407875b0e921ce4159823903fe1844125859b03f51e0e0a5829d0a4e1b520a5c0090d7a1abc35d8477029601c4708414b8296149c35e8e1723ee45fc2c6414b80121af435786bb02960a1c3c1807108e63846215842d016a0e3489f845e8f07149c0c38065009a38940628465013e1bfc407873908ee18dc2e492851bc638ac11091b48297149c0c380650296388436a414b9bea01bc46482450386073470a41498292052c8658e3b0f060a8c8b28e1c8f07364400491651c3a0d8c1af82e706ca1e0c6e191751c2138ee71d9145054636da8a2c6bb230201c4357847308561af4216838d228a117a8c0ce3b0a4e432c0a580091b92385c151836306be0b9c1b287831b7a45d470750cb8292432c8b28e1d054647fc708516580ca0cc46fd806f11920a7471082451bd238a40e181cd0516375410c8e31009a0314231834722971724898c4770c6d432e71d8db7054600241af91ff0a4e1af435786bb219601c4239842b085a02d41c682c12262117a8a2c009016a44fe0678642a197385c15191ff1c1d38ee293814900ca0cc46da806f11920a7412281c3039a3854710c06f053a091401486af08e610b270ac04d1c4a378c6e98477018a119414582190c6e17241a34e0b8dfe47a402e4e019c6a1b147184dd19b2a388406d833102a1373e6c48d8b0832365a382c705013d37363628e289b9336442938d8a9b8f36542358d8a9b8b118c71a400980120d726ddc6af227d002600480b1015e4a126dbc6af1c3a43342938e169b6b1b542938dfa9b6302c405180a90d7a1abc35d808501160074022842d08a936be02681330229365e2fe841e9acb0b9c1064d61850e49326afd1e90f51106614383310022004c0a8841904711e0e09992068efb1bec04f4761a5120a046f9472b880e120a367c6af1c6218be86684631c5118a68d18d9d03920d1a0fcc4691c490026004819103f21f12176c2ed051a0a3c6f042ed9bda0a2c71042e9848e0aca0fdc2ed05d24242004c1f9001248340bc80af015201346bd8d811b220194119926903f6360c12281cd1afe08643148d95051a18bc1a380c3017249ac6c2462f8b96364a314c009241a35ec0fc8d91015202c405781fb1b0609146c081cd1afe0864934823300ca05e402686bd0c6e17243148347051636248e8858c868f455c10041fb801207e46c892691b0208cc9068d7b00ca05e405880af009a0a141a38d950c6e17240fd82010e7a1f5c381809f0c5303146c643478012360414281f91b2249a49068d7b00ca05e4057804d23ae362c29385fd0d8a36248e88d7d0182027c37e88210e3e1e5c20f8011029d07e6004819f1b0207e40fdc2211b2507e6004819f1b0206846c481951afa199432c831d03f2488c15a8233241a35ec032828b018205e402681fb0e7a1f5c381809f082e475c6c541fb85160d2c0ff41f98012067c6c08233241a35ec03281a11b120a2c0ca8d7d0182199432c831d02f202c4057804d0d5e07ec10085c9068e18dc6c28d95219a362c235809f0df61bf440f88210dde1d240fc8d83066217f411c4347846648346bd80651afa03046c48179009a0a941bf922d1b2e36543148dd0846702bc05481c3039209146c141fb833e00240ca8d7d018248346bd80651b0206846c4828b02f2013439e87d70e06027c3578d8d219a118c6c541f9a41a067c6bd8065032a35f406080af0152090413082471aca356a004c179015e01343328659020a07e40fd872b00120d0c14582eb063a18bc3b0877d0d9e02e411981950f0649f46af873904c2203c6da877b068d08ce1758343020a48340d18d6101b60bac14580b1015e02a40268233066236bc10281ff0b92070c31b824524e936be0bc873d0fae1c5408d8567036e0aa2367c2eb0c5e1d8406d806505160d0c082920d02f201346d781a31ac21b3c0e281ff0e7a1f5c3818715013e15b408d4daf82f20bac145862f0ec201340ca878324fa1cf439c87d7101e1bac3bd8353066236c40198dbf00ba101c6e24d61868648340d18e111c120ddc6d78bb08efb07e40fd872b00120bac08286650cb20d0c18e862f0ec20a2c02682a501861df46b087831b6e38ea3c1c2eb0c5e1d841a1819506fe)))) (q (q (ReplayFast.packedGroup 6 0x105411088cd06a218a2389c6af0daa433415a828700ce014c004804d1bba07e4317809f0df6207c3d287131c56101c6c247138daa014c32a841521551b560298009018202e40628dbf1ad646446d342b580a6002435e86af056a47ac6ce806d22f6058406f84771bf2106606780d102ed0ad615a829700a6002423b8e290daa37dc6ce8ddb1bfa01a4231806d0516101c6e181f91b090ad605c80c50e2507e60c4818d1b2245346d541499bea46b46e9405383f2030c0628e0500a607e4060841880a707e406280b9018605243578e051c321c4c1988adb03f20524357805313410aa615a82a89a630cc41758bb883f347dc1ae8dcd1bce07e23e2c43312011c7e2b287c483f337340fc800922fe1af4710858c8a5319bc8404521a2fe1f1220cc009052a0d7c1b8917f1b710bb68d2809e85d30a148a741f98832386420c814900121abc332865905d207e429490cd23660c746e38e3523c60bac3158bfc83f31abc86681f91c610ba60c2814900ca0024026871f0a520bb404f86ff101e1c44174871f083211d400481490a520bb4357857f09a215942908dd88e3f061403284190e3e380400482971c5237946fb828b039234c238fc41908ee380220cc4190e3e3584230846708c6383c6dd4d618e3e10640328009009a1abc6ff857f1c1e13441768d88919320843cb471f88320524004871f08ce118c2948dba8e3f061420c814900ca002402686bd0d5e35842bf84d10a520bb404f86fd0dfe2084407871f0e921e5c3888dc505d243348d984db0a42373c2c888c901a2365e0378291016910ae038842a8a531abc14b90cd1b8614a46b7c33111a1358623a841980ca373431784191c3a37840c3835d00120a5c7148e1f1be6101c1428d848c5f1abc232862e8833373420c82ed1bda1abc8668065030a013404f86fd10421e5c0a490a1080a35bc6b08d97030a01940a486fd10421c7c198815101aa00246e88e371b6f13840924d6f87ea01940c2804d013e1bfc40787390dfa208438f81490706004400983ed1c1205426b0c6fd10421e5c0a480651c2236da20cc18500ca002402686af052e18dc86685c91c5210646b0818502920194004804d0d5e0a2c04f86fd10421e5c6c284071c5637f420d8433066235bc46880cf016937ae026809f0df6207c371805d000a0d1a20cc18500ca013420c8d619bd6101c6b08dda9c5301bc1208dd7857e02d220cc013030a0194026828b013e0d1c37e8221043220847158dd70e3e1d2420c92769b9b11dc1ae4d979b2e3732708c6c51c5237ec20d8261086635b2704c5c9069e081a6f6cde90d8a37b2701c4610905092e1bb81c0829347dc70886af02920024701857f0496382435e8e2d89b61642708ce1106b93886357857f0d7a199432c829522fe0d7c1b1859106e2137418c4d89a366136c6c48e1b01b6060c09b8e15813e469c08a4e118292092c70191f71c1f1abc004857f0d7a1aec14b90cd09b6370c31b859100d60f8c8bf8d6708b6387c70b8433080e23c2704d17f1c31381e357842d80e210b2701c1491bff11e41ae424b8292002412580b7018602e40628e050e260cc46b5806b08ea37e48eb83430aca199432c8e25238e37646f2831d05d637745de85fd1c6937e614980b48e2735ac1308df684971abc866824a849f0fec23e424b84960cc40c2814900ca002402686af049e11842bf84d11bf246cc26d8d8b1c4e036c09b81150e261fec3a68dff1a6638b42338e249bff362c14383430012199432c8de3063a07241758239118245a4315821d1c5a37747014df98292092c127833108c6105c357800908c215fc2b2800909b6269c6ec81371c5d377614b8dc2849f092c143818502920194004804d0d5e027c37e86ff1042203c38f87490e22377412791b308ea362c2bf80db09a2136c08a81371c4d3776125828700ca0614026809f0dfe203c388814900121abc23a857f09a237146fc82e91bba14848d98d8a9bf3379c8fb4dc58d5e002423a857f09a201346e284db01b6045409b8e369bcf0a4c9424ddd8d5e052400484750afe1344125828700ca0614026809f0dfe203c38886fd10421d2437d881f0f4a0cc42b282e9039208e420a8521215637668e38d8c9b8b46cc6ca4521830a01942904d31809a18dc2e48d311c653616026924c849f0cc4143818500ca17f412747f38fe6209c3a3c8350d8d092e8eb87470496119c2358e2484971d1c147818502920194004804d0d5e027c37f880f0e22092c8f591b308ea360c2bf80db09a2136c08a81371bf1092e3a38149119237140a48185051e0194026809f0dfe203c388824b05d3002402686af236611d46c0857f01b6134426d8115026e379a125c06f051e013404f86ff101e1c4437d881f0eb60d0c00486af1bb202cc2bf84d12366136c6c2821d04960ba4121424b8dfe203c39c86fb103e1b8c02680290386073410081ff0b920bac8948d7f07ea092a6c2c04d24ce381c6c281370231376603780090d7a1abc35d8241048a073413c84750afe02d426d80cd0b213716037814900120a446e1c6bd0d5e11d42bf80b509b603442c848c9851e01940c280090d5e376c8d984751b86360a3a3c1490e8e38b46e28dff00de23246f6834305da061403280090d5e46cc23a8d951b8715fc06d82eb09a2477a6dbc6ff101e1ce46ff806f1192) (q (ReplayFast.packedGroup 6 0x4c14a837106be068405880a322fe49848e988c1054a01a41a186af1b0235ec6be8d2b046636446e484690586091c0298d83013e0a14646823518920cf43a5874f06660da440787d70f0a1ce43cc8827040e107c402867f070e0e2432b40538026498414a837106be06846bd8dc91a5645fc15283430d7a1abc13081731ab6014c5308a4f14fa0cf421d8439212d027e0348d83056a0a1431b8d8d0b9203248ab82068027004c47840538d7a1aec22d40138026014c004809f1a9a3524034818f22f6058c8c8914d0012351469c91ef1a6a34dc140804f031200dc0b080750de2208437e81491a9d05860048247049a486c6a1409f801235240048d4d002605848f5835106fe014c034914d001235148ea8d391a7a013c0c48367040634dc06b812d013e066c6a9846922f9027e004914d1a72013c03486af03561cb4397880f0ff61c443808115013e134423084690afe354a101c0091a86351469486af0d76484c06f8d3504ea44bc126922f16ce066c5a585fb0bfe0ca46a94161801235240048d4d00a645343328659063a004c1bf82a9028e1dc420b80690f06453446080091a8235148ea8d391a7a0bac0c48367013e2b0437f91ed101e1c448fa80d7025a044a009c20300a601b43578013031e058401286dd2465004e3b08053229a051c332865900260c5c367401380a6051c00986cf8ee2080c8f580091a9a350c36785fd1aad057601383d68027080c02980091a9a1b3c6ab800923d6350c2fe846b050e453469c804f1a7a05fc03482931a9e195404f86fd10421d243cb831f02ba091c11a8013038e107469f84331a5a34d2101c0530e7a45343328659063a00246a4818f22f6058c8c881470ee24534332820305bd23c60048d4684070ddc15480090d7a1aec6a08d4d1a720bac20a845b04051cf63b08053229a199432c831d0e79080e1018bc29183013c0288d808e7b051c3b8914d00da00246a08d4d1a7a34e4145817f05d61c0c6ab85fd1a860a441228025225e066c478470380d2014400482971a9e1954231809f0dfe203c39c8703040e070c0e482451a851c0e14b914a8df7064405a46d5839607d2029c35d00a61b3e23b8d328c5f0a7431b420386922ed20a6c00911e1052e380809e80a7014c8fb414988c64772029c8cb0ec20d74032814b02f202c405780a90cca196431b85c900a6378c71580510516080c18e8d8b01b60bac0a483310392081c39e87d70e4a05320a4cdf50292090410d82bd0a47367c56042039c4a05e40588191033e1b54317809f0df6207c3d2848307ea0fe42018e231c4e0e2c27083ea80a7052c05780a900121af433286590d762bf418e8053235a0984120845b057a0aa4101819502e626846a082eb1b2635fc5f0821b068a2812101c527015e02c431b85c900ca05e46ea88c11ada148c3678de91c6238e410d804f051602fc17640538cca196457e831d029601940bc8053040606540fc83310e0636046f28db3009e036c23180c923051c0e0ca80090e060bac69c47038392014405780b10c6e17240bc86af177a2ee410384170e7a1f5c3818655013d2f866c68d311ab5080e332865915fa0c740a580090346080c5f0909b05512f860d982bd1b61080e35e86bb1182116c5f08331176a148c175820297c31abc6fb8ddb1ac636d421982eb17c134c62198a48976b1abc5de8bb9082a2ed257ecd790295080e10182a88297052c465c0091a75052e0a58761801235220a5c0651196052c03782910482091c13091ad030a00246a680091aae11ac6a080510ec126865188349146523c63628d529197052c23b82911c51230635d86bd08b61abc6e48d8d1ab610cc616834f17c11d860048d411a9e34fc69a828b007210cc05f91bd00f11b0e716857e8a47149c6e482eb1bd1052e0a5835c865f28c41a58a44829700240a58d3a86531b0c194832f0a45052e14b86650cb21d8418e86bd0d5e1aec0fc84770c6e26846e1857f00d6136c1f1845b0b22052c70b8e191c3e359c70d8433080623c20a5c6af0662230446888d9119a0d2c20a814b119526863328659063a00243578d411a72352484d8d308ec30d740fc8009052e1d840688477016a46cc69d80090d5e426c6b78d488f8b00246a647618d7a46cc2c646d59c4a03246de4655801234f40648d4e83f300246a1405380a60a1c1428de080a719546f9400983f21b54004829f06c60bfc92781f90daa002414f836305fe014c6d047138f6248741b883188dab47dc0fc80530012199432c829506be0d8c1b89241063118a6026809f009a1bfc40787111aca044a15ac2b51b29148e291851b212107e60fc91f68833105457e4351a5121d846f741f983f20d7215ac5fd1b0507e602980090d7a1abc14b8351052e014c00486bd0d5e11dc20c8477056a0a5c02980090e2634cc0fc8dc30c5d07e614b84770c6e172415a86d500a6002402686650cb2370c71490e503f20aa418e914d1b3636b414582210c511c4e35e86af0d7601b403580711aba116c3e28da48cab0a2c6ed42b5852e014c00486bd0d5e0ad41a8cda300da45ec0b080df08ee0d4215ac29700a6002435e86af08ee0ad420ccda700da45ec0b080df06a3106405a42b588ee34cc14b86d508ee18dc2e482b5050e08bc0298655009a1af435786bb219a1c4c036806b1b3636946d6845b08c6) (ReplayFast.packedGroup 6 0x182c6f64e0980ca01a42a385510ab224846f389109c0b0af43214d879b0e1a72700c1cd047d37fe30f892d124e37f603480671bd137de12d81e3114d37ce92387f49bdf491c87d4ded80d2019c30c8927125a37a62cb860686770b1c1a7833a9bcf122c2974de580d6033405a4de3871646ba6f0c045010d3776215842d071a429a38ec18f03761c726edc28106ce0d4a6ecc035018608a4200805c9bab15740bb457b8af6125c29e4dd3832e03940ac4dd18c46117238ec5390e39373e07581589b9b065c0914dc983120bac0894dc7892e15442b8853c9b8b037c0c7816302b1370e0fa82cd05bd353e1c584e91a9d36fe05f803b087e01e25dac249038e2ed26dec6390d8136ee01380e101c60fcc6dcc5d30bb219b26dac5190afd36ce2d3866c9b6301ac0ba4daf8ac21b026d6c397072a19b26d5c067050e49526d3c55b08a91cd639a82009b470cc44ab4da182da1b02455c8ab0471367e14a80d106ea0b0a125c0d1049536760e28d730e6a07fa6cdc2cb05b9365623a83f29b2711943be4d91805e0fec21f805b1b1b2bcc03b4d8b880a362602d8d858dda360e3d68482849706441254d81833e048a6bfd0ff06d135f61b883589a6b0a140e4806700a246ec8f88d349af70a5c1614d79815e07026b8c289237535be2af86c09adb187413b4d51834235426b5c10301c20b726b3c505091e448a6b0c6310f021cfa6aec04b07a1356e092802707d5355e41583d49aab153435c431186220c343364d5384fe172c3184d51854642c26a7c47507d5353615a80589a9710fc03b4d498f0a0da26a3c0cd0381351605280a306bd09be13786c09a870e2c1e84d4185ce0d8a69fc02907a534f685f81f49a7712ac0794d3987160fca69bc19306bd34d60ff82e706b10cce19990909a6713442e483f29a6347a402e4d2d88ee0e2c1f649a19342048a695c55d00121b02694c7890d712f861518bc388ee02d25dec2a306bd2ed613e91ab04692bf686085b49343039c16f48c1877e187c86f85be90670d941ac482f87160f52416c6b90f120daa415c391071e19b2414c04304de114c0444827830e1df2412c05922ce1d5a411c46708fd20861518360903f0c6c09248178dd61b5c15b441f808205a420f431b8d2a0c52189c3130cbe0c6a154c18d055120560c3919e868f01441a342ed80a20bb2407c183248520360be919c901742f4275480980ce2052127c0c5049d201e2328482900b0a0493f480180c635c23ffc17d1b5d1ff60be914083f7018c0fd47fb8012426a3f0c6af21710176026805c80b3013402c405b809a016a02fc04d00bd16ce33885b28b6b19c42da41ff80a207fa03cc06300f108d60338234829f01940a7415180ca054203ac06300e91076034841c840f0144103420180a20802102c0510409046e027811a822b013c08a4117809e045a08cc04f0231044e0278112883701a420d407780c601da258c673096112d633984b4896719cc25944af8ce612ba11cc06704711a7e337869e8d4719bc35144ad8ce612b211bc067046d16de33885b68b5f19c42d745b18ce216c23edc817100d1efe40b87be8ed3205c3b44741902e1d023e7c8170fc11e7e41387ce8f2b209c3cf4755904e1d5200ac80f00291c2e407870a8efb207c3be478b903e1e523c4c78b0f111de63c587788eb31e2c3ac47458f161d1238dc78b0e351f2e3ed87ca8f831f6c3e047b78fb61eda3d1c7db0f451e4e3ed87928fef20043fb47ed90021fb23c8c8010f211f8e40087e28da720cc36947f190661fc23f4c8330fd11e063c087fe8fb31e043ec47ad8f021eb23c7c7810f1d1f5e3eb87fc8fdf1f5c3f747d58ff61f52397c7fb0e5d153e410854e8f1b20843c6473390421cca35cc82f0d71200e41686b88f9f209435c479b90461ae23ccc82b0d711e5e41486b88caf203432b47839016195a3bfc8090cad1b4e40186568a9f1f3c2a740158da600523b8c331030a0a1c1a942e980a20ba23abc0db009e464a3a7d22324591d26345911e8e7b1584884473980de437211ec06f0479109e0388426811b01ac046408980d60222214c071085109160378244847f01bc11f424180de0902121c06f048514fe357853e8a831abc2a045438d5e150a29ec6af0a79021e0358086810b01ac042408b80d6022a38ec06d20ed056e036815a82b301b40ac415f80da057a2a2c6af0a89014e20980528e2700248f347118d161a9a381c39321751c060048d568dff00246a846fd8012353a378c0091a951bbe0048d448dcf00246a046dd801234fa367c0091a7917fe0048d388bf7002469b452180123552286c13f035910ee0c8916c887320043ab441f819a01ac043908901090e260c88122870f14341a8c68d0d4d0ca63118454856b1b9c407872d03590aa62b3856923bd09862c386c0846706542bf42038fae1dfa0d5c3491779014e00986650cb2014c8a6871280a7014c0098161852a0d8c0d08520813f1e043cd405391e20b9c0298013052a0dc41af81a122fe00246a0909b013e00243578b291a5a34fc10d8d54813f1af43578173153d014e0298013052a0dc41af81a122fe49848e98069013e46b41309155048e002469d8d3d213634fc69a80db007202ec03a814f0dde052640f871c813f004c14a837106be45fc93091d3015200246a08d43050a17f43818d5680a7))) (q (ReplayFast.packedGroup 6 0x1b6c41b524185e643ec917c6df103948b61a791c8a45701c403684970a852bce017805b15e607ea880c33d0cfa0b1c1a29100a4531a343555227803e02a40914e319c621e5a911d17d0959361e3378d86a43b0a640e9820ea4274a0c906d167022512ee0689207039648cc349829303ea0b0c30c859d0b7e0dd416586c10cda0b7c18b84bb02d642a2903c2932265480e0228088a4032c6458383a515f147fe30882310f36476c19a51f583b2076c33651ef80ce09f491b51ed81a20ddc16151e7885210b42aa884ea3c701a4234877ca3c308a47ff51dd851606348dd51d5861a048a8e9c19902b1474633f86c8a38f03448e2c1930169112622486c0a37b03448dbc195016946d623b83f0a367423434f51af86820daa881c55d0a06123c88151ab8b2e16d28d3c04b1aad469621984311dc5468e3278326a33f3ba409b8ed08c9f1a3428586a685ef033477342ef85de193c17b4bb58bfa2ed28cec02f086601da8c9c5dd042945ee28383d0a2a70a54161514f818a118c70a4d3b807a34ea8a2c06f053602d28a0c29f04191c261ff84ab0e12016a85dc0d701b63b4a384c70901e542e617391529c2b013c70a509b809600aa71cc5a31c4f1a4c3364e0f832e03940954e0989b637de23a83f0898b11bc2624ded83320a6c1ac492f84da033c044492d869e41d483e86ca924f158c041817692430a541b14919a0f61b1a488c5950b611fa63f487dc9207156436048d58ab2131a442c6772239213e24b853e8ff3037c0ac43d987b222123cac2bd07010f663ca83d90ff237b21ecc7950c16157446a83d9109e2484032806900c61e8c3e58de71222382489184c712060e742a584448f2b15743ca892f11aa383a47ec6590d81239633385be91ab1e54497884f12422354472806500d206f428585111232244434085671bce1f2c41d86cb064a0d0c1be48d58f2a24bc03280690a16144448c89110d02159c6f387cb10761b2c1a488d491731244891484f9172155c357884f0d82186c481854d217122e645c85570d5e1e5449788fd0d8224442a6861b120522e62ab86af0d82182c30e86191bda22e449387f7228219c43cc48fd8a22229a463c33d2135213e03480630d82182c85d44c587260fb21ecd14f098a22e41ec8341110a43ac47244c5a29e13143d0c61d0d810f6647e914f07b2231c07887a1124e1314496884f122124b62638e090f9210e46fb484f8c2a19c48bd83a722fa213c25a47a18f2a24bc353914f0cb2455a262c7950f4224ba1ecc3d91c4e244446384c5125a22e431191449c671f3c3fa4e2787b224b445c862311fa453c71390a11241389e03280691c66379a496c8c71c72244449691411c4d24b6308892c9c4f453c1ec8e27071a11242c484711c0e1b02713c39d11fa213c46380f1229e19cc0348e2722f646468be84b49bef185403180671bed460e30c864287b3231c71c83d8a28b1e544978e0f8d821e8632c86a687b3240c4638049073a23f4034806312220f442a6838d07b2451422243d980ca01a43d0879d0f661f0c86a8de71232371c49043cf879e00741ec4dff8d4e196c2e048c791fa231c488914f00ca01a47078de712421abc6ff86c0a30319a42e2517d8f6e200a6ffc8fd118e24448a7806900ca383c6f389210d5e45ec33980630c1637fc48183a3088a1e743f88dec9bff182c3118dff11721fdc8a08798a2f7153487989029c1f231c488914f1c66248435787c90fee383a719c795125e45ec1ce83a7124e1864719517b8a92122c3e387b3095a213e27e884ea29f15744424e338b7e196c35348c78ab2229c49084c9090e123c70489190f8e1a042b387bf1c66135c32e8795125e1aac3ca892f109e043c19088c69c6713dc42748a78aa6124426447959c66204c3588795114e249a719c795124e456c4968dfd8c1a37f270cd23b0fbe16bc32884ac9c13019403484870922123c49089190a63159c29847959c663864409924b1c121e54481914f22af1864360514f80ca01a4357915712420f1c8a751758922133284dc34906711e5670c88130c3248e43ca86b7213622123cace191026492c70487951c6601a40319145088a0e748ab86c0a2cb07bc171515780ca01a433186af099a24848a7cde71221450619f88d4a1bf0a8431b50b1891e132a70cce3321be450470c90b122970f042674e198cee38628a2c60f125945062ac90b1922242c471750df8cee23f486f90faa2531e643fb8606a213199c2e085bf00960e3c1e850df9c6613b427d84f5122224642ac90dd891e132286cc7f10ea5229e2f888a69c6738cc44286b721b2204c91c909ba136235286cce2f1c7242c448850cb878e1712858c4ff109d38ce44290b1124203c407f8911109e13fc71950b180d2018c85890ab217718646f6861b124e1fe448187a3217542f62768588a17711141d48885217303fc48850b18c1642ae2a890a18d5e1b0284dc06500ce484419c88c706860d24472831f20ef06f41be4e3b8782436271cc0ff110938de2d0802a9c6b206c87d4e3380ca01a46f3848b0f8e38c63d984ae9c5f19dc87d4e2d877e117a715c29b06bd38a61ce85ae9c4b03f42664e238b42167c0154e21892214f26ebc2b91bad379e2a48de69c3f36a41b54e1d837606d405a4e1b81a2070270cc4ed21f5385e0ef8e1181fe0b8a707c6c11bdb) (q (ReplayFast.packedGroup 6 0x1436060850c9b7711dc6dd53378c1a4dda01cc039266d4b8e0c392e2a58718349614d4b817e352a8e3c295238d14c62468530a74b186c3214d91817e3642404c28710114e8e0648806900b031c4024801805e2002945c55925154e1e0ea9386870b118c1c2534783364d1a99ec03726794c562b19314a743064409251ab8c1a46aa6dbc0e51b6d464e1509192a73f0d2c8834dcd834220823f0c0e51b9907ee05c81fa801300243f04da580ca1abc03490cd1b494e6e357815f004e45e4058842d0332004a29cc19b0a7122ee30b88ba84cf113c133939b0112006c00e823f016610a29cec6510a5d4e6e05280a7047e00a4214539988ea136c6f153978a1e16229cac1bd257d4e4e28284c6a723143c9c7c49111a94e363aa8258a717179c0f1861512214e261498212a70f0bec1085385839608429c1c13326394e068b3805aa6ff0dcc8d1537d86ee4d5a6b0c1c91ac14dee525833d14b94de619e8a5ea6eb15249ba5377875246aa9bac54d14f94dce4a3894309f625429b8c55909914dbe068858ea6db1a5434983eea6d71a542748318a6d30ea41d38af6a6cf341c1d48ceca257138c895453981da14e29b2c40509054d8e5108a290752288a9b0c1cd03e94d7e2a884910a7d4d760cd87f8923319b441587398b4a00aa2d6c67712310e161c2843108350ec60e98738807f00fc1fc85ad07614d6e0729158a6b31874161535781a2070416193558aba1e829a9c04501094d4630985aea59b19e42ca92cd0d3d4d3e309908ea69b157c266534b8a92122c25653498d8e41f487d53478a76056a9a2d23b09594d0e32e866b06394d061b983589c6b19ec26a87c11c694cfe06481aca67b02ec03b533b8cce133299cc1a523f51ff617587fc9a9b04cc6a6533784a601e299ac61925694cce1189070a6631564081532f8186087413f877d1c2a1b8c0018058a65b07241a351bf850a46fa6cec2191b391d7637086b08e671ccc3ae532ba3e20802994c13502fa06c2761c0530f89392676184371c914c9e2a49274a64b0ad46b949198d3a246440853238b2e18342d853218b3a17027e2cfc51d214c7e2ca85aea63b0a2c4fc531ba342044a98cc625262f19dc36353158c46020c22f531386924462988c5530d814a9e30d842889631a2424492a709614c3e30c85be9dfb185477e530d874e3ab2191c68f06461aa2985c6210d814bfe34692fea613122425653078d9a0aca982ceb1026a398a981c12d1cc53cb6796813302723c8a796cf2d025e3d92980c20722d6046a97fc3250d513eee0998fbaa5fb0d2c88392fb86d24be63c4883c9f8b085c7534fc39f8610047e252f784be0b0a3b6c7c10ed94bd62ab86c09ca33d2472882211e6d3f4610e82191fa1460631081ef23020b726edc17f1bb54bce13f83469b6f065c6db52f18aae05da977c47d1a6334c43d452ed88ee0fb2975c0a7014a18da974c44b25cf0e3421345398a7244b2972d12104194b8e2938150a5c3060c06d811aa5bf0e6c336524d8a76433a6b0c285040d1d4607484e5025515ee0c4811a855b1554211857a846b01a42fe81c9046a35841004235855a08d43a887810c610ab6156924d0c614b762848588a5b719b496cc473073610a296bce1d257d4b563cc87f70c011f263fb87c8a5a7049418e52d1824a007c05a52cf841e008405a52cd90261f7c2d752cb8cf21a72964c48f258f1a5433652bd8c264af2962c49307a54b0e1d392c18b2e16ba95fc55d0b194af61d285ef0b5d4aee0c991448fe71fcc30052b98d7e4ade0b981710082022295ac59d0b7d4ace16780f905c509d6311808304e94ac61da83c50055057600c815ca55f18541a081e305560972956c34b235d4aae022808ca553189c2e7529ba5124a1239ac73500b94a1694d9284a54f1ebc87384d6a5374a6c7f68861244e3fb405580a900de222c1188363069e4052952c7cf0ee94a8e2e0866905b93bf60f185b69df34a8c77e84311df14a8e21984371f294a86142877ca53f1a2c354529d8cd60b7a94dcfed10c948a62859228a51f156c94752998f064a5e3db84aca52b158c22d49078c2e241a949c6250d914a463cf928d90261a8a913d22725194a3e30d922c9177183c45d528da5123fb4430524f80d601bc310924ea517143c263528980d601bc15e9266a44f489c942cfed10d14a0e035806d0ac203fc0ba528189e237ba93ec5590a064372926c7d7246d489e192926f1fda489c432888b249a0b1c2a3866f23fd4206337834f21013c7678e82511fc137be6f78796a45b01c4035845aa44f489c192926f1fda49ec360922d01560084106886511160b1c42d860b067e08c493e8343066a1dd43e78619110617c40f1927f8b2e16c293ec07100de3e0430d8876a45b0c949378fed24f61b04305833f00e201b4440854124d2159430d886510f621dc2a6922ca4f702ac054807106c6004a93cc797248e38ba483c611120d49de20a852aa4eb122c257526980e201b42a99268a1ef1a2487b5271891213cc257526f9fda2242936c01f002e040a7c0c231082a3e0480f4fed8aba49b27c0cf8105d63fb2936c06b00da06f40b9526b882a181a934c4910a85499e30e8274a4bb1fdc3bb525b8f321f8c2d752558fee180a927c1ef04ed49361a78864906320c436451ff867e47fa921c66905c5490633e92408db7) (ReplayFast.packedGroup 6 0x547e34885e0aa3b33e44f084f71965546e4e484ef13d554665ca8b9d09e626023dfc689091a10542a5856721c21efc29552bd8b2e4af2a8bc55d077a448c26784930aba16442c48169216e115aa88c22f2a2154564f8854b13a9544e33f8d12aa23104c303550f814a028c1b0550d87160fbaa85c5970c0152ee23994baaa1303fca6050e18ace4382a83c10f1f114a4e33b88352525541634985e0aa07077ca7d50e1891a4382a80c1bd0aba53fe2848590a9fb15942c754fb864e0b72a7cc6810d062fe2a7bd2f90d9153d646487a6a9e71a2ca0654f18a2a1642a77c0a70afd53b6a7685490a963352a76cd010a9a338aa75c3a50be63bf2a74c48b091a33e2a73c561099153968728380a9c713b483a54778a9651da39cc6910cda168e2d18738a9c3186c1de8454a9bf516c015546f873a51baa6ec67d2851536e1db84cca9b3012c1e9802903e948fe91f84d6a9af1eb439854298b2e1834a1446e18cee1b829fcd3f90b61530e30694c2a9ab141486e54d3809634f2a14c5f12851534630d845ea99f1d543c254cd8932168ca2454cb87524fd499b54c98c2a18345d754c79aee11f2a62c5f1158d4f669ec94aea4ff078c93f86a28f2719c43c954c38d3a49fe846927ea96b1f7c91d927f296a12baa60c32705bd34a61a08d29235d191e3239336a96f0c84a5b54bf86960da2a5ec14b0faa15baa5dc071016952e60a38170881b17cc02b840d1df952de07f82dea96b03c490754b38d1e44daa58c39d08b93e0e0978f82a95f165c30154ada1824b0292ac7990b2e49522e7c1fd0b9d52ae6448341173d52a623992df08591f263e48600a80b12cc32392c08f2750143cb440d8fca1e4c206540390560f4a673d40319cd529e5b381e315d952966d683f2a7cb19c49f254a387524d2c32385b6a52f0ea494b54a1873a4c3a83fd07f21f5527e24c9094a93b03a4093549b88e210aaa4cc4990cd9525e209839d08a9525607d81f305c5524ea41804502e9524633f8cb6a91f0f142e1548d88e210a286ac3a321a9522e2ce85c2a50319ec94054898c324c82a43c6250aca4c5aa42c6190b8d50b61d1942c99a7334c30b860f1725334e669861116fd520e0b88175019a0222a40c48b210551fe00d802907a1389e2ce8e26a8fb0aac1b44def8cde37ba8b8c5610c3216fc33391709b6301b46d8514f80d2453aa3dc67d0cf62f1aa3cc0f322c606b2a3bc79b0f86420aa3ac38d085151cea39860f0c222e2aa39cbaf0c2e33baa38c1b906fd4bee97d86c8a8df121c263546d8ace4c5aa35c5e128d311dc1f553c78c3e4f1aa33c38d213d1f1e26a87bf8f7e1f1aa32c0410109518e312863ca8c32a9430a8a2ca8bf0aac3dd545d852618f2a2dc6930b4a19b2a2cc041019e0212a2bc55f01020f2422f54558bde2b92a29c39d09995146846869ca89f17c4562544d8aa6124426388a728970e3402483d2a4f319bc93c54498d2219b2a23c60d0c2228a2a12c60d2849442e885836aa88b154c24894438096011c26654418696425aa1fc2ab212d33f667e854b19a14576313940722ba4742a1ec6190c754ec630e93b0a87718ec9ac8640a8731894152863ea36718348d992c0a5971834a0385e3259550de30a879ea52f4a5c96052c3874e4b0c94bd2970fc950d62a4854d19b950cea00842aa8631f3c3c3542f8c4e19fc363542d8916488aa15c3a91c3150a60f1908ea17b156c85e517d8c260ea48be5427819a0212a12c61116d1508e92293eca84311cc31d541f8ab616229fad3f50fc91e8e2a683410f4550762a68798a42f165433c92169c6f171c2e083cb1c6d506e1528642a83318949d35245a48a190a92fd25f0c85505e3498318a82b03446bc82c2a44719cc9115413873a01cc22f54118bde4b0aa07c6250c75503628a86a6a81750042145409808602329d3c2a50c811e8e1d4860f0ce6200c3cb93a70f461f3c2228251266d4b7e1cc92dea8071834a0154018166029ca0054078b36189c3005293a52618eaa02c7cf266d339e67386150c262e22673cba90c2e339aa01c6110c1e2e12a00c2c327e54ffe0218086a7fb0a9413953fb8c1e183467453f9a11a1a8a9fbc60f0c1a29fa9fac7b709694fce239863e828306940a053f18c264b329f7c39308de10a29f6c4730c6d4fae1a58beaa7d319dc33f8d22a7cf1a048e553e58b2e18349f1d0c10b614f86151863ea5ab165c30692d4a7bf17d42f48b2ca7bb1f3c8d553db8d02159c8e54e258abe0f2471253d98fea1f3c96053d7868a4eda9eac025004e0914059842ca79302bc05893c8a7a706641af53d18c4e345a9e7c14702e54f361df93149bd318346f453cb8d060d2c364539d8cfa1a7a894c83b0d8d191e3db87e48a5f44a432286470c0e1f2429751298f3644a43e1939c83b7076c0e685c0a7930914014842ca76b4ed441b53c7877e4ad28bed17d09654f16250866ca787126c336436d9a520db2370c6e121f54f062cd86270c114efe1a48c50a77b14542c453bb8eea0b1c3ed53b98096117a9dbce1f20e94ed692386b0a767063c05a53b1857a18fa9d7c79f10261ac2965cdf325954eb633b908ea757204c34e53a98ce24e9a91ed23d0d914e9e3068597225135360608d4ca5df0314977492d8d0624b26d5c1851b554d960629364a59b178c966537781960ada8eec05123b9))))) (q (q (q (ReplayFast.packedGroup 6 0x456c4889609a95e077c1178272ac0f19b425c82e2ac0b204cb01d23b2611580630c95ff87824ad2afec42b0c363772afdd1f5048957e62ee9554a77b156c9de537785064ddaafac12d2be954de0419536aa17156ca7854e18c1a542aa57c60d295d4b062af94e0a197183496040bd8c3e432a01cc0bd007150062a8940083d318840f455f781ba4e82992d0cd00251d8e0278762902b019440a445981824c9222bc4590d7e115aafac17d227d57ce1fd803500b557c639d86e900b2001410054378ce250daaf7c54b0f2d57b602490d3020557ae33d84f90d3943562a690d4abd301241e855e7859e0b7aaf2c1df0b6d387e70f869ea4bf0a5c8de4f4ba4be18ea758cf4b1d6204bc7c4445d80d601c422e55e380da01c42a155e1823e0c62aadd0672ab5577e181866cabbb18d432055db8b3e0eec2df5303a60631ac2a68c76920315242a68900aa97552c2e355d998c2189c63155d7a2fe004aaead18d0dc9544e33b95128bb7176c33655d3837a3752ae8c48b09654a1e1a489829ed306841af41db9ed24a1c0f781daaa9f0f34aa755cfa13e004a0f4c5a103d21702ae6d1eb0bc2572e31a8244ab93063c89655c78856004a0edc61904ee076cae154998b42564a805c69529313f9e7f38ecb0432402aae2d2eb0c7d570e13b827905720912ae0c1f32ac156be0bb817301ea56baadfc2cb1c7156ee11888c6aa4708c412a5433aa4613c427d8c5aa80315c442753038a92152c6334f2d9e5a39cc9818e52a50f18649438f692866429c85783b92802381c84954338c324a1ca8e86af286656e6009915323ed102e02b840aa3f31abc33b90fb103a1e24409923b2b7256ec1a491f906d156f630c951d0cc21702addcb5126962d52adccb6326962d9aadbc3bb09261332adac6170c2230c2ad9d5910c8156c630b861118e14f0e34893c2ab5f01b401555ada25a05ca734c0711cd1569e35795a6ab570d2c1a48b38ab530d2419b55a7a0ce4b1aad2cad50a9a2b5aad1c0a101560b0aad0c29104814b1e24b92c6ab3f547c1f5559181665642acec2310669566e0cb8124ab330aac1165177815e45da8a9cd4522a5565e9758d7aab2b012c2df55938c321702ac8c0a705854a1e7b486190aba06f49434d4b8076352a943c6c10cc23c9c94385c4aa9b0734121528782e605dc8fe92869e5f06648964f2782e605dc036916f01be47f402480131cd30e340154e579cd23cbc72b81331e4d44fe06b8114a13b0af413c4f698c3201acaa68f69037a54749ca909d0a2e15e42bb90e529ca0dfc31f831f05460d8a7b4c6190ac203fc36086630cca1334a4a82e3078e07bc89f80889cd339d473481391ed139d6096812f1ce9563e15e827306fe563614d8244ab17004c1b891f6a2df00a401286af225a45bc05895899c0e004aab7c399084d553630c954d2ade158407f84cd0cc65472ac3c319062a06740925583aae6527eaad949ea8fb0d04a3e556faa9a4cd430c956f2a3a198433285c5292a07ac12181f92b06561616d88f0ab071bf437885fb2b061bfc1fb84ab183e32c41188b72ab071574ac181bb0112475c22a55839c124afaa77c0a329dd149691c91470a4a0cdaa89c6812a25560614f820eaaff0a8c31b557d88ea0fb2abdd2eb0c8155e60cf80eea52319bc9485577867a0d241b5557587f608b2ab9c2cb258d55c619f9210884b109422a481f903e0c4aab7d54d2adb18640f785c6aad74bb432041558aae0552a9ac49b01dd055624f81552a6a55a6a468542aa6b155ca9a853f08520554862556782a614faab2d3f30855558684a90692ac1558e34990670cd954ee30c81ef26412f3ea9d8bceaac303d416f555786922eca7e8c38b20d1148eaab85229d433a8473f8fd11f91557e18c955d81d219b2aa6c0450c3255348c180cf01120b0c22582931d865472aadc695278555662e086690b3e1684171954781ea00aa834c2cd059e00aa833c2d12ab13a86aa38ea0a09f41a482786c520cd5566169802aaa9b07bcaa6555786960d3c56855558542083aaa9d127002541fe33b907e9f5f40ac82783311f5d08d61468234a69319dc9a4532f80a24cbaaa8c64d09595536022806b2a9a553e1dd80ff2a912f3e60d834f179d553602280830c32552e1e8859f0b81552695982e3059a00aaaa3c223042e3a22aa2c0ff05c9321e0ed8244936326c4643502f9d6a40bc10e8ffeaa871a5424d82d30cd955062b09073005603dc264553f8aca4ed2a9ec2e505c60b2c193529581064a52386c3490e1941be1a4906e9d433fbc7e88ea0aa770d2c1a48bbeaa730384071866ca9f319dca7c4e2d8ac638b2a96d52d1fde088475055378ac63742a9ac5570a79435e16381fd21ad54ce2a593daaa5b087c1148e88a76b4ed498b551d8aba1b02643cc8718fd26c6a9684f12a5a13fc4d849e3aa3a13c427f89e2aa6319dc8d9552f8cee19c48d984a9275d549ea9384f109fe27a2a96cc7509f226baa8ec9d909f233c2a8dd51d2a3613f42798cba884310848574c87990e13cc4dc44219bba108485b552baa5613ec27f8970aa572dcc2808974aa5354a427d84ff138d54a6658850113bd275e27d850113ad25dea9484f109fe25daa94cb8d09f225d2a93ccf709f2277aa92d52509f613c465c5525996213d467b552398b213d463a5521874e52b2a8bc8b92a2d) (ReplayFast.packedGroup 6 0x588c0109289002e07d494d9625266201c430c86c100260dd48fb5331803e005c0b59330a45702a40508071003e005c03692692456070408185510a8619acb12922705bd48ae91593e700da01c42ab85430d5e1b040de866b0042005c48586990c3207d4a7d522b8aae02ac05481bd06be01b403885430cd6197400f922b024a1abc010831d26ae57e432053e78aae1abc3d047c9a4d201ac011801f002e008408185572b5d14ae20a860f0f9214aa93dc07100d60efc22b526f8c3618ea79bc22104523cda80fc325253d3cd6190927b015602849ac86c0923b09441268f34921702b4011890b0c9e0faca7983f292175ae445f926f11da0d04947890b2d5a24dc30788dd04622474492841511ba23b405580a900e201bc1af8349203d2476038806d24d21544a008541122e24742b2867306924f9ab56c54d0a965ab2b5cd28f121624dc944861d2d7642ac47689250a961054b5c88dcad77187431d56b9867a1894927892b25ab19c496a56b78c46424ab5ac6191e95408e1189022ad6715746d84fc7844208a41138fc6a4cf08c446e4e7b815602a41af4e4380d601bc9334e3f9cf65acc71f82491c855ace12682511cf95ac62a88542a047189c81156adad5a245a745ce8b04363a02b57c0ab015a18da74ac4c307a939ee7208e7b04a63a52b56d269124938de30f8e36ad57131422d56a98c3e16fa99dc55f078e4cec05e5451a8a2432ab53ca4f0a92292ab52c6af18915a8e13b80cf010d53de1a494f72aed5a862c4969f8d7e18ea846c3a9219516ce84685b2ad3b1424b4dc5710b115a6606b818b02295a5e1b98dcc86570cac2965695837a162ab49d1610b5d5a460c4913ead1f0314af952ef88664bbaa56c60d2959387e33e8e1ead1b11dc31d52dd8aee4b72b45cfcb0c755a2627f89e4ad0f18d431e514981964522b42c6930639173e34385cead072e1c9c4863cad030cf41a2907106d208bc9fe567f868a0cf484b567d809254f2b3dc29f227608340ea82dcacf3078c991567789b61c0ab3ac3990a6e10b2a91c33f2a4534fe00d8d3eac2b0104046555b859a0b7292fc6210b8148be2af83c7098d3fc6aad802a9f9711e492f4fc5869e19f42f58c97245e1ac264bc1fd2c291cce5b58c970462305a158c2b11f8a3a0a158c2b1043a08647ea42b19f96088c7f841e5844a085c74841c7818609f40e380330492088c158873303c91b36b2082230d994c463579310a47f1a0491f86caa8f3035c0be9478ac4f1584b135673ab120e340095671a4fa1564281966f8092131ab36c34f058e0cd2b35c48d24ed59a630f85c6accf037c071853eaccb15842665393891e4e4ab31cd1313f613cc683566185160812b2fc0b900b9597614e8244a44b41c41a29224acb7157c2675659874a4d42b2bc2db070159060199640acab08a402f53058066016a7c4d305027e04cc7c4565380460f4a03ac02f00e9594606d8114ac9f15642c8564d81b6053ab25d1f5047d5926238853b25cd591e0d296458ab21632b21c47125cd1b3636682b09ec705fc7b1564184460162b1fd44d0a8558f6017805aac6b0064b1a563b858e0cdab1cc19b02b14dde0cf8128a2930a0c8a49376ac6f275466d810f17cd58d601383d2ac6709f415b478f8f1e1be2b01c6210b7d566e0e982990419560e0c88170aac30394acd54fd88de0e4c1f953978daa4c1e165831f008e0b7a8fcc1070fa545ee1c6948ca26f187413950a181ba049a5c3c2a104252e160ce8128970315cc2c44b7f81864c1c02e48b588c611fa191c559272d0bbe45a8ab505de0c8c5bf8b8b0be217d45c28b7129124cd40f983b52ac228825bfc323253e0bba191c2ef156a0c8c5c08b8b0be217d45c28b71266a18641e08b7f064e25cc27f86430c760ddc312840f29fa4d225c0c2ef156a2e045c285f329e62dc25c0c711064a522499a861903e62e043219591071645ec1f54b81a66a103c38842ef956a0c8c59f8b870bd617b42f381fd17162dc45c2940d070e2e048528973021e0c945b086590cb64c3c1ce83c10696455c5bf82ef0a8e13ccb01876686470c8ca598b8a86472ad42f585f1170e2e14a448693156a0c8c5c09137171617c42fa8b8516e24cd430c839d07822dfcb0285470a9242845c143238d260c8c8fc913717150c8e55a82cb116a0c8c18f8b8b0be22e142ce88f12b0547e64b982cb116a2d8455a85eb0be217d45c38b8516e2167499a94892b060e741e08b7f169e13fc19e91f8ac6303fc88a562f8cf2189c363439b8cce14fc2a1839b29194bd635792f4884f11c4213562d8cd6197c275562b81fe229aa8cc9772a311f4e2b7814f231a1f4aa5bc2cb296d58a62af845eac4f41cc26348398fda20e2b12c31f2229588e18f8d9aac13165c3f187f72c1216c287cc6af21f139a60258e68a4ab19c492a560589e2581471746db8d061b6c88356219a4a184c677561f831e0562b0ec0cb08fd382e0268e0aabab4484108489380de01ac1388892a94b00c406c80c1029e575402d403f886200fa9c3d38707e6529401483070421586e0c0850c8e1300c4384561981860172b0bc6e900b53eeeb0b831c9f173e2c7dd8eb2ac2f0d0c3705615858e0bc2b09c62526910bd68a3876705e9430686093509cef04bc0968e76ac231fa42e8560f858a1b4ab06c2c7068a0bc2b05c60d0fbe)) (q (ReplayFast.packedGroup 6 0x35643148029039639f476b83f3044e177c406912108d659d47724629812638f47b880db00ca05e40578628812702c405180af1c7a024c144828f05063b6c7708edd03a64aec0ce81991daa3b447698133235a3b5c01982271aca209214cc145016a451414f82951db63b6476e806703920a6406192f30f02101c77356bd88c23b9c20380c509055ae60628e0aad5b177426880292c8559862c280d2ac8711dc1f941d585123bbc13e8edd0bba0752ad7c19d025556aeacd8edaaacf034437d555d9e863bbaaabc6c51ddd3d5e1fa840107da0e2c7714be1803a51a214cc1450b962f8477740cb9dde119c06585c904f602cc26883e31eae3b4402781892aae3b6414c8edb23de1f5c31885fd0d8a3b9477585712199555e0c4804f05d64c048dd91df23e2003c1035301801600349804f5787ce3d5a994c20722d64b8211ac46b04693676073955c83ab38f40688ed51dce02dc0528d9d1db20754aab820e83ab02dc71e8ee701a23b546ce8ed9014a083c05b8e3d1dce034476a8d9d1db207540eb8029026605f402680a71ab20fb41f98e8707ea134477493050dc61ba48f491a10e5e4cb408c93291dc20b9c1b2950eaaaf356423184651dca3bac73e94fc9b3b019c099817d050a08646ce880d263a0b9c23284671dbe3b847758eef1b9b0dc46e65491826620ce0918ed08d9b09f412488330d9951de2748eeaa8935ac42bf53bf9dbe363c76b53678c861afc2c8535b8b963bb2998c17f05021df2996c067050e46ea95cc0950136118c23284671dca3bac777807129fa3f2c2238edca13720ac84d5289833e0492943c1cb03aa0b8a915c0c500b947360658482a34b0c1476f517d87ea1c0a85cc4712ce940be17f8ede9fbb019c9964fc79db63ee66f68ed29f6f087c7764d53832a3baa3fec53b21991e062e5821f237e1cfc3c08d530bfa1ff47724d539aa63dc62338ee6868f09fc0288347239a070c0e48247047a3b6a483c5cb0892241a3fec21f0a6743343fe85331dc11ff60c681851dd614ec76945339dce0e4c2e5809b02f2051413f8d590ffa3b4c0c181871da23bac27485370a6653f4092812900320b9cab182050e7e0e6c3d6842f2c391ff629d8eeb03163b4439ad35b1dbd174e77385c904fe11240a282a51ab237ac23384651dde3bac2238ed501a6354477087fd1da2067c27485d30e051126000800d0e69111e2e485dd1db23bb413f821f1dce38f420387511dca111c224475180d2118c6f545d387ba0f8c0a2821f0ba617243a882e72cc2463c371805d005a04940749562888f1614223841088933bb471e85dd1db2087c13f96770e0613a476889f9233e45a477090b91dbd111e1c5948d088e3564224475182561d440738db893f33b448cf89f89ecb088c76b4f5787d63d562748f438d8a3baa03ec07d02ed3cfe30d92b89e6f0b7488a8f21808e040a77bd3bf19293bc663c834918713a5e74b8bcb069e305274bc34b06922eea743c4df09b219b273fd5ab16760d3c5a54e7d89c6139c8904e739f7239cc09b8f649cf304dc09e813f1e41395672a825104923bda72acef1049a3dc2728c1211c9f1a542754db18aae559a6c5c56308a935b68d28f549a6334c47ab84371dcd34c621f84311dc934ae0628d3112152bce0998118923f11dcafc85dd00520fca487d3671a45243602583d6919302e4579441d8862242c2fe87a711921072485c4311169241e14682211bd523960628d8a91c7238c7ee8fff04323ad2471c8e30442086c73f48e39f92089c74448d1aa5a40ba29ac19b0a6a45e2450d2871309222e10d82211d0921ee33f94f690ef394443b8e5b043a3cfa43bcf37043e393a158c2b110f63f1c43b82b110f63f1c73e4887841e0c72440c34b2aad21ee1588225044e086c7434877843e39e2438c33d148d21b6340949090d3184c5b848658682287a223c4470a66590a430c60f28ed20fe24794488f9319bc84b45ab887209621acc61f114105161ac8017028a01ac01080230aba56ba1acc90b028a21843e4886d10ee49a447180ab015220fc434887b067a13fc2d5886506b20b1c1a29241276e04b40998e5490b741d487790708b5749a443d86af10b60b2c48585f10bea17ac4418871110e18649278e27256a4f1c243839d0b56488a436c86d10ef589494d486190c22344485486191ca4a3c4408877111610540378071249e21844458869046237d4480c619120523969278881028a4a3c00b801f020601c4037883f10d221dc4458861082a08c47a18fb702723a5a471c06b0046005c010854711ca56bc440854b11c52396035806d24d21f240b7887b0a9a238e947887691b3143c2c848d1910617c442d48bb8782239494548a18abe0f1c22e489987824e4a423c8d1119a105446c484380d601bc6b6464d8a1e4dc22d5c90711760bba0a2c0ad015602a40508023251207040a2861906be5624a8e4145a512242c0a288e30be222620a2d22b0152028494481c10aba36c407f80f1121624042f888a124564a2405480a1038215746d880f101fe210c19e928f119e0694485866f028a212c423848b22f9051633784ff028a12bc25a864d0b5637ba0a2c7b90f6e1c6c40181450c1634aa480c84d123e221448748ff8d721e24abb48439086242a1b6c33d06d9233e480890d0a9623fa421c8cf108622144685289a536) (q (ReplayFast.packedGroup 6 0xfcc8688f429f6f039476985331a823b7414a8ee105223b6c19882931db207243a680b30126035401391c3231a08e40a885fd2db1350629980b301d2039c01380251ab2350476c85df07e6047c1084d419f6e030c6a08eeb08da38f43a68533016600fc48383f51ab63bb42708deb88123ba2483c9071dd935067b880c31c7a1d340728ed300ca024c29980b3004e13a41f983eb0b920fd46f5474d8a6602cc05280e51da6007c04d818702f606147758ed51dc235448e3829f1dde38f476e8ed9043a00fc14cc2991dd914ce0728ed3004e007cb638ed924c25b44b6d8eef28923b946a08ed52ace3b743a681871dd613a41f583f50a663bb23a6c01f007e498405a8d411daa0bdcb6d8eef2ace3b7423396d1016e1d3477096c71db2039476980652daa0d1a6a0d6db1dde3dc46a056d5adb63bbcb63935b1db135060728ed302f65b1c76c96db1dde4d6cb638ed901ca3b4c0328093003e00fc93080b5016e5b443a68d411dc1512601f874d1dc2512408f8362a8935b6c777846b08265b4400f803f24c202d405b874d1dc25b1c76c80e51da603a4049802707e61724b6a94491dd55b6e930874d1dc203a40738d591b7255fab6ac065030e35066a082ecada35b1cb65ced92d8b5b5c77652618e9a3b84b638ed92d8a3edc76e92611dbd5b16b628edb01ca3b4c074847508de11dc77585451dca3bbc29385fd16511d360728ed301aa00943a696d10e465b5423c84732d963baab6ac74d01d2039c6ac8db92da95b6628c842d1dc95b5e1108e3cadab18dc3a656cb9dca4b8c19896caad875b0cb2156d389d2590ab68c74d2d9a039476981852d8e3b64028806501d2039c0498d5902965b3c7758ee708c63b942748db929f95b3e2328ee68e9b1d34b66d2871dcd5b2e1228eda8e9b3bbc0728ed3030a5b1c76c805100ca024c06a8027004a091476d81c906621d3411c85fd1dca3dc40a5872302a2146485b8f428e9b019404980d50e9a470c391925702a211ac28c96c9a19a3b92b63d1a52d8d177e2eb85df0cd95b1e012820c81275b1c13d8025041a5b1cb648eef051e024ab64d6c704f600942edc5dd041d17562ea85daad8f3b641428edb04f65b160128244ad8711cc8f356c19abe473239ac18b030e06347688ed30e6a3b82b5ec46511c9494601f8124a46f0604928447f8b960a3411082010e7e1eb4b5e4289804a00fc4198467250e17240148d59009e5b04b618ed90526074c2ef92e51db6019c14492370efa1f5c3d286310bfa3b9423790cd0852125c217917d08fd5b0eb6092870386008401f828d2d86019c0348edb1dca0a440e6846f1dae02d471e80d104323b541008133231e1b8c6b956c3851a013c2339287038600fc8dd91f1040e0bac76f8ee1052a35f2b60c021031605f40c48eeb1daa3b8423a91c6851706248f4804f250e4cb476d86e300161df41458ed90bba48729c0c189009e4a1c09994a92d821b8c8f491a115e6044c268800b2702247c77756c1a50e5866362805aa953062402792870002000c01981131dae46a490385dd1dde4e06233828f2375489610e96189b9303046d1c13f00b500fe71e803f1dce1b162038eec807f3b9c943803f1db2368c2328eeb1c7a4e0c3624da39c7a52a476a8ee7250e00fc76c8da300ca00040058ed3032e06647688ee102664e046e44da3a9523b547739287244a00fc76c81791dda08843628deb1dd60a2c7708da300be5ab637695578f5a4e8aa54cee7250e489401f8ed902f2063c0c98e3d1da63b84032828b1bd64e0e1108eeca50f031471e52259c7a172401f8ed902f202c40578eed120e18dc77750bba2ce017a6d1c193033a3b540998ed08eaf0a143ab4d53867a4892483c221051a241a362c03f1db205e40cf81a1032a3b4477093831da918a635f86428187030c71e403f807e46943144093a05e3b8201fc03f1dde3b4471e928701261b123c6c4091dd900feafc8e3d0f1a3b5401f8d528f1b024c768403f83963b5c01981d31db6019c01f81791daa064c77082871dda3b9c20380c508ca382a362ced503263b840ca8eeb0d8a57e4aab46c59daa064c770818f1da600fc0e98da31db5024e71e803f018204cc3628eef2bf2072c76b803300b21b8c8d0809302f20664b5690bb02291b1671e8133018205e47b8878d0d8a000400180330ec63b5c14182890eaf3b748d68eda8d8b04cc01f878d018205e4362805900164832362d287009a00fc0bc80c10f1a20948cd8ed3051e0664770403f9c7a00fc9438eef2d7e072cafc403f9dda38f40bc80af1ab25b0411382291dd63b5c76f8edd22720c1417f82fb05ce0c1c7688ee1007e3b540c791ed1da642ec12f87571db61c3c198918d25c605443628ee50a3252a477756c1833e06840ca8ed1007e3b52b5fced7044e3bb2943d28702663b440ce8ee1033e3d0a979c55909994a1e76a81931dc206547a1478d85ce18a605792870419024e776803f9c7a024c777803f044e18a476b403f81263bbc01f82e70bba2e1a01fc0931dde38f4060817901624bcc76b8033104a016476986e30dca066c8d0878d1dd62bcc08984d109a6004477485dd1bc653f47718ee5007e3b9a979c0930c523bba049ce3d01823b840498ed303363d0a406c80d0f03566c0338eda8c5302bc2ee91328127069408281470346019404980b11c7a) (ReplayFast.packedGroup 6 0x25407682e70a663b4402780252466566c1068eed1dba3b6c14f80c304523b840c4814b23de0d1436b9632812b025471e42359dce1194775409581da0b9c2998ed1004a00fc11a809502663dc476f8ed51dde464c76c82eb0c623b8211ac46101da0b9c00f8025007e08d40528eed0452088476e8df91db108d610686d8812b08d404a809b08c2046c2e485331da2024c06a802700be0fd41f584d1022a431caf887711db108d604d846101da0b9c2998ed101aa1b8c8d0918f022a1344773846308ce119495c8ee51dde3bac1548ed91dda0bac11082351dc23b7c6e680d2846b046c2e480ed0a663b4401f82eb237e3b848a28eda82373b9c013811b07da0fcc2998ed1003e176c77584db1c7a467c11a809b02fa062476a8ee1238e3b7471e928707ea3bb46c29654846b009c08d83f30bb63bac26d85331c7a467c94383ed07ea1344768809301aa045411a914f218e3b9437482a900be1b669c18ed88bb74a1c2998ed10316119471e8235804e046c1f683f507e613442998ed10126035411a81151c2a431c0009616846b009c08d83ed01da0b9c2998ed1007e04cc76f8ed50bb63b6417582351dc23bbc318c3731041176e0128210823703b417385331da2024c06a8027004a02cc230847508de11dc10a8eeb1dca3b9c7778ed9031601a494382eb1dc23b7c08d8e15046a0fbc9bf8e3d02663b5211ac3f5120e38f208dcee7250e14cc768804f08c211d4775818b012611bc77280690efa1b8c076802709a2043c26983ef1dd2103c77195f31c7903b607684751dd614cc768846103163b9c943809308de3b94034804f0e0a1eb471e81178e563bb2076cee7004e03b41f685c907d614cc049928702363bac26d8ee91c7a176c08b919f080a3b7438a90c7046a457c3748ed900b6001410345db804e03b41f5811b1dd6136c7748533022e431c8cf84050dd211aa08dd287004e03b41f685c907d6126c26885331da2024c06a8d59031611948ef806526023b4c76c80eb0bbd03b629983f501da431c3748e3d02363b6411a8edd08d6467c207856d9a823b8a235c0c32caa3bb2154c533004a119c2328eef1dd6464c16987fd2cea03ba11ac025046a0a4c20b411b9c7a03b486386e90e2a457c1fa8093040a046c76e80950469046e1fa80932706046c02e4205843a489408dc00503fd03b61fa85331da2009c01f8d590ada3b8408d80910136062c0be8183046a3bac76a8ed31dba03ac0768e3d05523b6410e811707e608146dc82f705330a6477741178a663b4406a84d109b6467c08b42058126009c1f985c9040a360c39f42a9853e0aa208dc56d1dc20fd42998ed101260354013801f0236044c26883f31c7a17240998ed51dce3bb48e39287257211aa2b6c3f50a663b4404980d5004e06242bd811309a20fcc2e48e3d02663b547738eed25724a1c11a846b86a63b64223c5dd0c810d4e110844905d908d62998ed1009e024c06a802706a60a4c14a82911db23b8476d818900ce08d4b6691ba86a714cc768809301aa007c01f80b5016e03447738e3d1daa04cc0be81130ec6431c00086e92c310aa600f803f016a14cc76880251ab2062c0be81831dd63b54769871d01d6177c107414b80ce14cc768809301aa007c012803f0312052c76e82a91db20a4c1018df901a238f476a813306a61d8c20bcf710bb63bba1a9c293004a3592154c2030a663b4417581c902963b740c48067009e024c06a8027003e00fc11a874b237608e43158eef052e02d471e823781a23b5477681332dae45a20a5c5331da20624033804f0126035401382371dca052c76c82eb040608d48dd84631dcd052e0a5820388ea11dcaae414b9ab2052c76980eb01da177c11b8ee500ce009c01283f307da202426883f508d6080c77782e7232508de0a58ed301da03ac0338027004a356423782a91db2177c1f983ed101213441fa874d040714cc7688189012603542bd870f0e2a431c8e182030dd20d4c71e8417047208dc00282ab00b9105e31590df1ddd0aa6237814b1da614cc768818900ce013c04980d5004e072417582350e961dec8dd86d906a60aac3fe82e91dd61cec2b690c70af508d68d491f1023634cc6b0414b8a663b440c480d50e42054428c96c901aa14cc76881890e42054404980670a3218c40a58ed905d60aa477581c9009e009c11a83f309a2477c9708417115508d62e482351ac23bbc39d844724e6376c76a463188ea11bc77585271dc9052e03380930a663b440c4804f028e1c940a590c723de1f5c01380250e6e3bbc40485c9219a3b942fe8630901314cc768818901260354013802507e613448ef874d85ce084239bc2a10bba1cda392c533004e0094230872523261774169953507e51c96777846b2d911c862998ed10312019c02780930e421c8c8d4814b0e4a3b6440482a10e993ede71e8d419bb23bb2404c4610a663b4401380250e6e1dc62ee874d9ee23bba39bc21507e60b9c26892e08e4b1c9410192630e4247c40e482eb101207fc15587708a67024c06a802701ca3b4c03285330e9a1cdc777829705460a741508edd1dc23b6c76c80c3066201446a096d31dd65b0c77292e308d246126a0c7371dde03a40738d591b711cde2998d411dba0a441498edb1db23edc39b90d10b925b148df50d18a66350476e80e5052a3b8407380b3004e)))) (q (q (ReplayFast.packedGroup 6 0x294048803f2336524476a82f722720a6476b41139c7a00d40e2400d82223b840618ed1005a0294048806700d200040068edb1dca044c76b81cd1cd23b8c10181c50dc6463c0ff91391db107fe17581fe840700b40528e3d043a083476c41c5805a02dc71e8091007e11ac02c82f70389044e08880c31da23b8471e822302263b64175889482271e04088cee102223b6411c82891dc63b9c04880671db6074c0348ee5005a39a476b800b00020b9c0618ed1031202dc0538e3d04063b74089919f05321b8c8d0857b055313446f142999c7a088c01680b70d8a0172089c11322ce5902144c2390016000417380c31da2062401680b71c7a0a2476e80d11dce3b541fd8133241a016a144c23900ce3b6c01680b71c7a3edc37586d71dda08a41598247076108e60618ed1031200b405b8e3d009a1df43718ee7040608e42b68edc8473030c76881891c7a00b405b80a1012235641018edd1dbe0bec18382051dae00cc11186c51c1508160e5909a840700b471e80d1051104460618ed11dc2062401680b71c7a04440a5d3832639044617380c31da23b840c4802d016e029c71e919f02663b5417b80d11dba0874088814b1bc63b8a0a5c03508d60fec70586e3001a463c0ff4111818607dc34a82cb0639030e01680c30a6613a4270936e8197101409f805e818714cc2708ee91c7a1e3429984e91dd6138471e8edd01863b6401680b7040a1ea44038ee68187024401f91a5024500b6065802d08ea1cd4775402d819638f41018ed1031605f47758ed5005a16148cf402d9c7a00b42238ed9043a032c1018ed103123b8401f91451db6052c06186e3231e0ba4088895e8407052c29940c382963b9c71e802d088e3b6410e80c308d6017c77183f51b31052e1018ee10196052c71e802d088e3b6410e803f04723b440c1818b1da63bac0368d51053108e6773814b088e3b640168e3d09c23ba420282050f520aa2101c0cb031206342e940cb9dce052c01684471db209fc71e821d0186024401f82391db6032c771803507f611ac70586e300d200348c78ee503fe11bc17391450839032e11c8edb00de3b9c0a5802d088e3b6413f8e3d043a030c026803f0716080c8dd80691dca11bc8a280b51dc20a7477782b70b92032c8be8448856f111c76c935b07b1080e11c8edb00de3b9c016803f08fe080c1f69145016a0fac770829d0195080e71e804d005a030c2238ed904fe11bc772821d08ea3bac8f1875b056e0d9411c8edb007e080c7158ee084733b9c0a5802d088e3b6413f8e3d043a030c026803f00ce07247ee91ef2376172493191e908d63b8c1c5847f098a4bb41f68ee51dde02cc2fe914904720d941a48d351dc111fe71e802d088e3b6410e8ee723d211ac77183f5081e0812235c03507f648aa11ac17d1da9052e77396cf1dd600b42238ed904fe030c71e821d08d6052c08d8ee108ce118c7778ee500e235420a5c2352732136c7718ee71c7a026c01684471db2118c1fd8ee5029653f2235c091007e04942748234888f111c15093a70059118616a909a888f00b4152803f1dda051405a846b005a0a94223402d9dba00b4776441d9dc20bac41943f3806a0fec695435385224bda144c3471da90716a488ed481db10141f9402d805a17240768ed9083a38f2076c02d028a00fc2e585db1ddd00b60a28e3d007e18c40168221044e3b6476b8edf1bf2363c7708eef08ea3d0a016c6311dde051471e803f005a3b6414681c51b2e02d476d96cd052a019c8df8ee123e20a240768ed103120bac7b88352851338f420084091dc63ba49cc8f7123ba3baa016c47f0c623bbc0a2803f1bf2118404883e51dce1c5401690c504120a2238ace3d1dce101c94383f288ff38f423f8ed9083b107477346d9a242083a23fc6311dde051401f81c51b2e02d476d96cd052a46fc770918f0dc638f47ab8e3d00be017401a80ed1dc6467c1c5840f07d9071671e847f03923b6c8d681c51dad18c60a2803f0bb70a5c5e145d3a8ee3b42299c09124a111ae76e80c308ee11bc7778ee5041e072c0e98ed71db608945da441d87063bac2329287240e3b5c0198eed080e089c1f9cd8500b90e0e01f847507060a4c29992ce8707174c774840508ea356476e838307e613442748e7d1da2467c23586e32342084410782e7053e04640c48ee08707174c7748405250e00a41c1838b07263b8c7728463243a555476d841d1ddd174e23a93990d8a136c77183f329fa00d40118ee51dda174c76e82291a55174e01f8df90a674e240688ed51dce0d1e76f82e7060a0bfc76893811dc1081610e827f0186024401f91e923e2017c102919f05ce048a154c0c30905052e10e827f018617243a88ee50ba63bb208dced1031227e2076c091007e3d5409240938526024a04ac06723d63b6a049d02f0419024671e811b0b9203b417385331da2024c013801f02963b641758ee11dbe0254048818b02fa060c0858eeb1daa3b4c23a83731bda471c76d8edd03920874100918f0dc6017c1fa83eb09b637ac77640958a663b44076814b1db23b7c1758ee11c7a025408d85c905ce024c01f82a9068e35f476e43478126030c04a811b0b9238f410e8fdd1db614cc76880ed05d63b8417383470bb601941b28fb88bb7030c1a382b7001a4cac3af42a9852a0a6c76e8edb018608747ee414b9c7a) (q (ReplayFast.packedGroup 6 0x1ab26a6c5950839350628383509a6b123c86e84c7009234ce1c583d29a5743fc178478fa24255521d7c2c7228d00ee01d83af0f1e01da048c0910bc12f0e872837e920f08641139006912b22542ae817302ee47f448386c0976b0b2c3364a458a9a472a4fcc4792afd241e31c80d291570b6c18c48a182fa06b244ac1a1054635447f6835e911704e4a5248338cd20b4c1688825a5624c3a410c60d2a41205e1df9668901b203450e833d143520361a0833f148920262388306900f19cc8c847fd82b2057c0cd853c8faf3af42198eba8ea33be47c943a38ea20e8c586478d80e639547b782531efd1e066d683ea8ef7006c01281028ee302946bc476382fa35323afc025005251fc71b83d4874748043a883a315fd1d6e07d80f50b451d5e0248d568ea34da4900474d819a022a3a5c45f0aaa10b422b473f82764cfc8b18d3a8e6f011c02181748e6b0ea4a02472b8aee163a393c60324ba0cd2392c2cb0e4756fca6f47219c46580a38ec1ef2a91056e06f815a8e2b037c0c7815a8e17033437ac041010d1b366d683ee8d8b127c24e90948c6341a4ac4866c8bb7185c3098b9e8ba715d46d845cb8c3a3cfa2e1c025003207d22bdc55f21e515b630d90868a67183492a44bba7a2346223fc47f201e3fa410c8ece88ff222c74982271f99112630e8e04888f490c2e1441d87524d421e4c3c92699106e2ce948e882f4c1cb11438381f60b8a116c5f103c6185415585b127f21f9c3c4874506de04fc1164347a07a40741988fa886170b2cb11831f2c4a0dec1be8315008e12ea183c38d08590bee19e8a4e849301c423891b6805b00b478a8f0304923c4217bc19b22590ba675882e91e4604f473142e9826e04c472942b7815e083a159c2bd06f50aa61428fdc85333e24739428f891e48ba145c2cf01ea4592144c3bd2cb5097e333930e847318842e240f38e1603ca11bc4ed2c5508d617984d3220d080e1a782c70403043c27c924083ff08c4163834f067e0cd20eac34b28f9074e27880ca838b0b8c0a5c39d2bc9046e1ce9314822f0d0c83f4113846240aa088d3c703b5032e24483a90a9a12b2061c341286d027e00c80f5290502560f6810105c5024e3119294812319a432d831480fb0a8c8e24059819e010c0449093188500fe450834b069e265a003c465017e10cc293814f0e4e1c8c04f86f50836001c03b402d805a404c1288fd4805b094c1268fce801f03246c9400d8526446cb1282c2800b003c17380cb1db2030c7688005005a003488d8ed703aa56aa007c00d01963b6400280c31da200b402c8ee1001e3b6c0ea8ed70396024a007c0591dc2032c76c800f01863b4471e80951daa04cc01680b7012200fc0e9807d1da620940198ed704be08f202cc02d1dce032c76c800f01863b4471e80951daa04cc002809d013202dc14794a91dde0164371828b263501f68e9823d225a155c03e40cb81863b4471e80951daa04cc01680b701963b5c6b986ed0f5a0014773809d022d032e002827f0ead003eb6580951daa001471e80cb1dc20a0476e8ee7068e003a04ac02d01a2003676e800505023b8413e8edb05063bbc13f8ed9205e41b2002c0c3005a02dc71e8005022200340a582f72572119423380951dd63bbc76c84db02363b7cb4b8ee0801b044c76e8e3d043a003476c414b8226034c016400d82263b740028e3d001a3d92089c111000a026c0618ed1005a02dc71e80d11ee23b9c76a8eef08ca02540998eeb1db23b7c6e6814b1dc10446002809b01863b4401680b71c7a0b9c0888ed9046e001417381111db23b9c2328eeb0136030c768802d016e38f476e80d3043a4ae48b484db233d044677380959c7a11942338eeb1dde17741c1400d839600b40528416800b00340028ed9012a032e8178e3d22765afa04ac0051db200340618ed1005a029471e803f012a04cc76f8ed505fe4d0204ac0c31da2044411a8111001a001476c8095061600b417b80c31da2062c77581831da638f46ac83830e3a177a04ac02d0222030c76881831da600340028ed9012a032c76e80b7014a38f4048803f02263b6c36693be8227474c0dc8dec8223001476c809501863b4401680b71c7a01348cd800300661d8c76b82e7047100160068e3d01863b440028edf02663b541b981c4800b5b1401680b702223b740ff8365102e5b1401680b71c7a01640898001000907fe00681c5805a029401f835e822700b40618ed102fa3b5417b818b1dd602dc71e95f300be3b8c20293991dd100160888edd2d8a030c768802d016e029c71e804d0efa46ec8cd932f0dc647c400284d100be08041fa91b082235b1400680c31da200b405b8e3d01a23b540be91691dbe0b9c1b880cb00ce01947e340cb81863b4401680d11daa05f477380b7014e38f4026877d23361b8c00180350196385477182a91dd100360618ed1005a02dc71e8ee10312003476e80d11daa04cc088814b1db104460618ed11c7a00b40068edd01a23b54088911b1dae2034007ce3d22365afa006c1111c7a0034111821d04063b5c0e58ed8801b00b405b8e3d009a030c7688ee1031200348dd91f123521df43718111014e044c77181c51db20bac17681ff0b92003c2bd84d11a7107160888e3d038a00cc76b8239839600b4052820c838b04440618ed11dc2062471e804d005a02dc006877d0dc6) (ReplayFast.packedGroup 6 0x4c6e1db876ea60f03ecaa34423810609e415c82bf0ac6249c0ba90850126108c7ab80252b914c0610495049c8b03740924d9d9b3a04923ebc7d71c8938c62448e30a5f307bc31092a2a5ef187c84352e38c2657ba970c56502194b1e24483aea50f4a1c17152b981fe38443359664831b03fc708866b0991042e085818d248145d68ba82e2a553040cb12529d82060b8a94cc4891edd4a5e19286aca52b179c98f51758cd64dc27c1c55322e93d1e7c18f46a1b7436c288865d26e134a630a8d28a50f19ac26652818aca4d2293ac0ff099d49ce3358e1084f3020c3118278a4c71884a8e50c18c261654860452d8a9214b2930c1810359497607f929d2cc949562ac8588a4a71834a5a48d98ab22362928c33f145d17b692885ed1a4617cc66445ed8bda179c6625251960a2cc42f28b34a487012c6e15231867e287a915c29b221d489660e85ef185d41ae2f3906a899f15842674e3b8cb619742898e3aa41f54e425e8ee8a41b16840e585c0a40310cc0fd4e33a19638cca7043298ab60ca2842c06d27651d660f18759213935de1ea83d10c3e4c82240cd7709013bfe03180691dfd14de29b84712add056e0369085093a056a8f7caa10ace2a62805c6710ce634126bbcd7700f13fc6033806300d23c327cbc61d0c853bee2878559099d3be683984cc893f402c7f8449d8d5e19b424f849d00550e661cc95be8ea33be43a88efb087e3e5a7b8ca79150a29ec9ba8f70a3cb11e42bf50bb8aa25a6a7cec591032a16227b3c50b0b113d8e09b90bb02293d867b0818302fa06247ce4f619ec205ec0c28f669ec33d8c7b051558762455418a51e38cde48c28f0c4730851373e856951e904f01944134cd18332373a652cca519a20e9c672507da0ea41f49e551dfaafa42b28eec49709d52fa6548854d150926365f491dd132a13c44c651dd89e613fc5fc4be993162fa427c8bf2923b247400251d3a0ce577a2a0c5510ae615020cec19d03220df48bb416f82de05dc2ab8f2ea38b156c321845b019e46da0f8c62103e207a495845398a9a0ea49fa841c8a6b14e49ae85350991470e0cd8471225e009c70351bb8cbe19a42f051b788b64d4c22a51b1a36233a430b8baaa36318543098b8aa35353245d586111a4946969178667017934ae695836a867308bc19c4d7f868a35fc86b519f8ce252b28bcc19b22f134be1a28d2ea337005cb2946798cf217ac34f5191869245a28c7ca730bd6281a183c473060d46361a282c720ea4edc920881d025a0604afa878923520da439680c7035946160d2882ca2d715e47284e4b826a392a138c06b04e10d7e1af829527c145a61b58da90d6107c60f885bea2cf047c0775163a2c617c42fa8c5ea2c7515457741f19c4607c42e3510b8696442a197c32f06920d3c519515f891e23528a8c1a524a5453e1a2882ca29341ec8e84f6b9e6239dc7b5480b892e202a8a2c9c30c1a271a89bcc7b0c4e31f272ace551c5d202e405853ca25315c4a0f480b892e202c42742f985f20d6a890c3490dc1443e32f86650cd657ea87fd63b066a3b948b591bea1d7039cad750e18cd2197c332866b23ea573286fc7fd0a8503ae075815ea1a30d3c88347c7891a1f1c83640bb82f602ea734c6131cd136c633f8db0911705ec4454af382fa2bca79ac3251e6942763089522a0db152cb3541e5844607925c0c551170140be233961c82ab00940aa4e2d8c3e38b2815c50f2a2d404e10e91e09dc3101c770500f8c4643e2803c55f29b5369e30d8da69fbb02e4b1e4fd5857a44da7e7c02f2cbd3f3630e909c9c43154c710470b82d21c2a38ac1630e293f1e2479670832f065c8a84fb980a61c4a7dbc6af26493e4e165949e9f131834a974f7f8c3a563a7b8c67325013dbe33992989ecb0b4caaf4f578c3a570a7aac60d252d1e4e309879282ab00640aa4f438d02438279fc61329453c8e2a694ca9ceb04c473a4f15867a56a2212c55508493c4635792c6937f26fca8d4f038ab653fa77ac60d27b13bbe168945a9ddb17bc9ef4eeb8e06116a774c047221d02ee05d81ac9dcf0a4c8de4ee58306594202cc26900b13b8e2348431070a53d41274075849a01d211ec1cd04793b86019822724550a7614e8e008d9b196c33486610d993b7e07e80f70b453b7630f83bf08a93b6e90785b69db3121c33394a1095934d62838d349b5f18746d74ed7868a3a5264bc687192d3b5610792070b421702769c2c123053b460e6965c9d7715849c94eb19a7210420eec20903b93a5616390f69c6319cc7184e938d020d2492492f90d9539f63ef85930b5d39ce2ae90ea8a5b122c93a852d01e252e2734c54d2855398e2a692788da319bc9d7410d8aba5a52084c10d02121b422e7c5950b9d39566d495768f83156c2c644d58d02122426a87c12251394e2ca85e50b9938f63578491288a34f240fc81f024538ae306861516d936c62cd92a88afb15f46d84e058ce219cc6564ded8b4a0912655c1ef2a79275e1df930e937f26fc27a89d6937f26fc27c84ff195526fe4de84f1137d37aeb4586429bb7019c8f24dd380923a523c6c78d1caa3bd26e6c4910a0615c4a008dc7071a202e6e9880a9b2715742c8429f862e0c6414f86d88437148436e821b0dcd360e7d98f7702663a2210ac29f042935f61908d9a9af30c946b9c2dd1acb197c3544d598a22))) (q (ReplayFast.packedGroup 6 0x32cc9eb8cbf0d5e4d542b68b7d195215348ff46db8c364a4a0e9cdeb11e504160e988f9020a29c4523834f0db61594a50875c8d9715643654815873a203e281915e8db715644a1820314da1b2e2818588820b074c9b988f9020a074c7178813148e0d3c83f8625276248e49188a1f2cda08c453a41078ae24772082c1d3102a28d44388763020e291c52c855914e20b1c276867d020a06942c585650eba1b2c97e86db0bc617c441a8837018e203c09a92390ed206b4b3682f1193a1cb2082c2c709da19f48b4910b29ee440469585e30aca189408284d303ee29cc6e78a6c97a71244b1f410790e2291c5388a590ab2041a40ac1d3102a23e4438876317a6291a64ed1f1237d2f4e2768a6b14e2296427f84f117a606944798a69274e184c4e24bd3858e19f41b59169220234ac3c285e30be248e487f49c58cde1e7c84b91c9106a0a942b293cb0b16189447dc6bf0c7923e60e98a34902b074c40a8a3491e7156c2c8481590e21d8c5238a59102a29aa3e9d1c120ee24840d0939486671834b0441d383a615740de83330fa626f447947d38cfa06f41a1834f1b9623ec612433383a60ccc5ec8bdb0cee1f4c1a190dd11e51f4e0de8dcb167a50a4561433383a60ccc33e88f9037a15743e989bd89da16423e9c7d3125923e60de8c2511f20d0c6e588fb969a2b4ca148c2891f323cc9bf92e091e71b843e9c56527290cce0e981bd17b219dc19983431b962cf4561942917b50cce33b8bd3037a2b0c2f8875d25c215949ae87c117a1074e0e990bd0ec60ccc47987d31356080c8818c5a8fa7158447c81070a4b13b4085c0ff27be4dc2083c2c70cde41d4496907d1caa14949208813248e1594085846d034a080c08392390b161f0478a8503193e4b8c3e948f99386080c8818cb491e752a43329508902b0b1c33e9075125a41f472a92410a4a204c2368181025a080c0839239223a1f4c78a4333a17a1d8c0e988f911f60cca292c2c720ea24b483e8e552482204c40e846d24721e24b368f15249209f440a43338aba0b1c33e83331356316463184ff0406183483a892d20fe49040858def102611b4083854924721f4cb1d4333858e0ccc47a88f3196226f430685970a4a13b44e286db026a442a4e2c203058e19f433785650b16507c0d28c9d29ee4404697882d0a9611b440791f88a4b080c163867d0cde41d4496907d1caa042c409846d0c5a06a429294bc86670b1c337833309da13fca9489bf1f1245142f189c5299215242a689c1225226ea199c333125923ee2ae867d0cde52e419e93410c3a1e843578c6318ba165c24583af252523e665693f518be23ec47c8cc31386463633e84ff040624b483e8e55231a0604236862d03524474a5e50bd86b61d8c0e98c250aba19f46148bb3169a50a45694bb38c3a1d8436047a38106158c0b941d397b21d8c5d981d30ac22f045d990dd22420cce99c8e5483a72f4c5e0833d0cde2f6c30683330d5e4d542b68b3d17a21e8c2a684131b8e074a199c60d17a60cf433b866f17ae530419991cb1bde2f442b290bca20f043c163834f293e43da732c34f20f6476c7329106a93f1d9c36d92391ccb1594732963a9e4b043c2b386da9ccb051c9af45d3939203fc2488bdd069e440c2e98cbb02523a5408787691e4a39943c381392aed1db66158cbf01fe15845ee89c927be1324276876d220632ea3b6c34f1e861db474a4815818e205286ec0ff0ac2261c27690dd293d4f5e1638683198a32cc702848b0a9242442cb8cca85530d3c163867720fa41d49eb8813102220744968181247243f43c4846d2cda0bc492480c70551536e2a686d0a6e729ac27f9372a9972f4c27f8986a5c313b4970875ca6a74d4c53554c98d061e7c8e58767106a159417882f30d9207dc08286251b9d5016a5c94c909fe5012a64c9ab067a2662a60cbd30a922f5aa5ccc1f067a31623b1c88129722f02019c0330ec552e6440834f1815496e338925aa96b078c90b54ad809641caa54d3411b5e21c2a52c5eb1981528e11894aea94317c4503549f97ba13e45ea5491891e1ce2a47c54b14d14ebe2669287092a124c0f681e7005521c643893af181551deb1a909a9c93029c05881c08faf1f5c7248431087e391a997d32f02e9516e797837ea8ab079c83952c58ac203fc0c684cf26e2012c9625449998a270c27c8cb4a85713e464f53dda7ba1dd2a02cc2b067a31929facc25067a317a9f0c2311aa54d069a08c0b06822d329efc0ff0cd653029ecc77b05c54f460df8590a0d706fc05a408b819e022a3a2c1e327160aac3f3874520d54efe8ad87ea8833106458153b790ca2962650c5490a9a32828b0c2c722c14ece1d48a68a75f0cf452c48698c2a21a29d5c6130c1a329a9d3c54d14d1074e3cb879b0f66476c9d38c5718ca074c62d53a7a74e08c48388bdd17a2074c5ea53a7994e332c0e98cb8a707077c9914b8586022e129c0c61b21f14dfe2f88ad2a6d30b2c3c0535d9cd24eaa946c4ff251942de042801d216d4d6e30a860d16f54d4e2a48a6ea6a3188c0418276a10719f48f14861867e56723c1c5f10bc62c023bfc597082a1dfc3c187f70f9637a419690828667165c20a848b0752153419e9223295a21849d4869b06654a36734928ca6830cfc19e8b5ea67f0ea462c532fab9205da995c61b214d4c760c781630381) (q (ReplayFast.packedGroup 6 0x125e24b857c8f073bb43c18eed294a2bfa650cca115a501f6349807d089243741ab9234a1bb01f422490dca243051446c912106454376349831f2c46105c9cb81f5237e437291ac2cb063e588c9cb8314a44b1decb11841703e9482e1659234a41312442a991c9a1be037c2a151bf8d260514165831f2c46105c2e193970b460c642f084e50c6636e487291f68ee71dcc18c516b828a4394b4380b4a16f186c85b91c4a20305142c796a1246206dc3199100a2bf15242a68b0aa28b152c5445121837e0dd4773cd510c8138d63498315062e082c08e92d09bdb0254a2a4cad8cda1af42644c838d5e12443364c239d8647da5eed0732ac52bae1e18410923f0a6c6f641078036041a29ac04905c5041e0f682e3013f01047ab407d820e0f8c04f891f00fa0b2c04f86350c66041c1f186931ed20c740cf857f024a1abc2a88025003203743d09208822f13b49a4407d820e0f8c04f891f020e0f8c04f82cb00fa13b40a286330c6a4b5c3128693022e16342a8907f269214d45e9856714c114d61a48fba822f0b2c0a28d37063a559cafb93a11f2e482a03ec6350c660514918858f0df601f448f9684813f051408383e306ba190431d86bf0c3a1a4c93791772b22027c2c685350aca0b2c08b84ed17ba121c6118aeb0be238d46414aeb9c6a2baa611ce35184617c48908c409847448456c4bdd8596177a29ac1070c761afc0a2869307c649bc320861d22ee564404f858d059617849f786670a692f4e57585f119051dce165830124ca049229ac57f0ee62f742a1409f8596471c0688df903820c74ab0809f0249045e3208693028a5a842c88ee7238e178418e857f27de199cab08542820f041c6118cad022e159431286330ab24d2427691dd258a14d45e98f9d0afd32b66118565020e32b4b099144a2a3186c8e251459846041cb4f8cad0d32145c93785650dfe1e8467391630cee1b848909151244a15346f7834122be4d02611c1170c6a18cc3129145020e458c0a2925509da41fc9a4834918464e943e092d721da403c7dd4c23a2c6041c8a281170c6649542768e2f10261f7c312907f06920d0c92385590596308cab0968522d61abcae3516b8ab2175424a84912b921632611d1630cde4d7c215922500261e8461183412952457e2fa8ab08eff13e42808c20822f0d7434981070efe082c08b93689a5f04046975145820e1a6428b8107195a5a8431986930dfe4da288cd1192756330a87fc5610cce3b7c2644fbb949a159c5274c2399ce57bc5aa8adb184653ac6234d9f940617c45284cada3f2367c2f88cb509e232b26cfcafb09e22be247dc63b014e4d623bfd1bb0bc219843c080b3022f029ca1d41078efe18d431986250596045c08381452692159428188fa994317bc56e477f822e0f9c7e3850322be49bc1e941178efe1774165877f020e1a4c08b90ff0639045e270877f0c4a041c16592810bba18cc31a86250d26051491880b50242045c18e477f9942136c1658ca10d32367c7dd85d711e21dfa7ddc3e705fe175c3bf83e92b11367e650969f05961a4ca8f84e10cc20c743d086411b3e1632728d5ef1511328608396a10af2328434982cb04163eea47dc48f1ca20f9c6dc80b51a8a5622083c4ed23ba041c432c3e72289041e8fc88fb0c6a18cc31284ed23ba458c33781452a52446408385650af215c498b80b5106a41ec8b586bf0a8e1574321879f1bae21928b5d1dd028a16440dd91bd23ee37ac3d093b72481041e27691dd11f647e4a949119059618d431986250d36458c349866f028a48c405a812122d6041c33185dd237e0c742a3855d068621c44185119a756183c65148fb89da4b842bc88fb0416328631d86410d761afc9ab859091f713b48ee83e7228a0b2c97085710af215948fc91630d264724a8f84e90b26198418e8343223220d447d863b0c821afc9be859091f71a64337829511f618f4a0287a10c1654ac650879ea28b3f1c8a252e189da5a828dfc4ed0cde162c3d081a5036a54ac67393b726a61e7c3b6878506920dbc5694ca1994246fc57c822d19594a4eb3784c8a483182c35f879b0b2206ec3ed436b86d60da40d282a526cd48c69b786298c5216228fcc5f50bde13ec58c51dd828a074a8e4c4ed23764dacb5041d38c36074ca0f51bf994227648c5c54b1395328627d8ca0a2a33bc42f78c1ea28b0f4c8af4fbb8aca13a47dd51299dd21332880c635016943fe3128116a1bb00941688a6f862a29bc18c50bda7a202d27b2c0df02bd3c562b393129b9f0c7cb184d2f81f200aa695c2ab249132ce2a8859093b713e427889da9953199c2f04c9d8a922a6a048c693052a0a5c0484bddaac20c72537c3570249272606e831891f33d94ac34837a79650e4a5f449989321ce23edd48f14dd1dfe7438516825b04b4a3c45d3820a29dc2e98105185633143e981bd0aba2f741a789c90efe32cc07f910302e232ec70781471d2a043c3b385ff24724d54ab88b7c8eff15746658597139206f41638671069e1a0c3bf88370eea1da43ed8e95091632ec65f8dc70ae21f049f7483799964844b368147045e08c40b88b7d05b63f523bfcccb037a19c419f8b7d057a4d546e586af231632fc041848b0efe32a23b6c82d22a2472a2e9c10514ee04146328c2b06b62f7466588370ba61db241bccc50c1a0cf41638671069e) (ReplayFast.packedGroup 6 0x193298bc32325c3521c32052819472153451b4ba7974e282a8c7c07d1401458e03e8b450be22aba2f4c07d298a2fb2082c1050d32458c2f48105231d17a608285e90d32458a596d2f9151b112419345f5965a2a322f4c5e90bea041450952358ae21b2a8b1c1db0f052716059820c8553158407f95b7031a132424a9094820b04144e282a8a1df482445350dfa1be2dc43078b7aa1bf184430b8ca69adf0d2c3b642a985524b82690d35b16ee18446614ca18c4635ba590c3bb059a34ba154c1050552112403e835b0c3a3edc48142a9820a0aa44e2c07d0ab21864aed9489266a05140f586c1194234bc32c927d1ab917be54d854b14fd0aa608282a90bea17bc8818b2109ea17bc2fa928120ea43bc8b142a98bde17d45084105820a54ec08282a90d32076c69042a9938a041403e91ff21be5494a1984ed09f613c48ee82a8a1bf01f408289c50c3218ec31290df0bea1d8c83f50df8cee43ec408907b21bd47fea4481eb266a012c0a2859d0d2248d41f4835b2ce619b424d909aa1bf148c36442a996ea184415450878aa2437a4e2c9c5020a522499a804b0c3201f40f58ca11aba19648438d429943446cb43820c938b1124082859d0d220fa4a44933500961a640a281db03d648d424e89c5193f0f9c1e849c58c320ee421691c48db70cfc4ff42a989da19bc2788bd516ea271464f4105820a11242e482a8820b01f434c86db02092c6619e834116ad1b6e2fa931725022c6465082c7165e2ae43379163069e48e48ff86db0a9a2c328b1cab9165e07fc650485b8462216a154c2a922c54c5e03e86990bde0412970c07d25531a64082528180fa2b2c2fa8bd8938b0d2c1a0854d230a2712932c54917f547e62d185e0855301f434c81050bea47e46509265067a0aa2932c07d158617bc5655235828a0f9c834520b81ba4a225dec5bb177944a6724858ea1a70ee4b54471da43a1c72811d53902054086021804702ed35762ce838b28d53396247859d2ae50bbead882ef0c1e2db260bd3ef1b8d2e9e2a68a088613167c672411d861204746ce471d841e0a4c1394117828a425203ec07d028a186408b86430e3a07c40f482bf174e006414581ef1177021c7ab48339c92163238ec07d0c3220cc31d8643248a1c7497582c2906701f430c81170c86491438e82c321da051441988bb278e4ad434994890b3a0e741e281eb093a0f8ca7792310b1a13b435e85471c4e121c95f880d23bd1c7603e8619022e105cb1181eb25a21c7493292808e3b589430c84172c4607ac96880dd1da61a4c1f0916b06ae482a08bc07d0c32051460b85592bb6357408b81e91a5e1c726eec559016211e46c9c1c10b19045e03e86190c7618949228643028a305caed8559204243b42c685910aca045a2bac5750b19357600c83cd1b26576c0a285bf0cce198432d9128982f305c03e81ef182e01f45d3861919e7171c2e0954b0cd201248b24ba78c3249bc9d28ba728460af4aa9856c974f4e9415e926f266a522431983b90ada2e9cac44c1780fa460c03e8c17003a186434c81db19e6377401392a925f9305e03e918300fa1a640ed8cf31bba4b846ae8c172046434c1e8841722ee0492811c07d0d32076c6798ddd25c2357432d86690c320514a42909520464bf260bc6190b4248d432d8669182e0c748c1837125fb56447a552e180fa1a640ed8cf3161e377699a838b266a5224025859d0d2618640a2946b1aba419c104926f274a471424e8633188657f2679c07d0c321a640ed8ddd0c76190c67995969bbb0f9ca4486190c86310c99a804b0b3a0fa40a28d5d2b4e37748e252d1828a4ac471185bea503009c9205265ac46051441986190d2a408c1ed9094896b48ec3cf84b519a54906b21863aa46b083caaa945ca44b3b0c8c1420b8d2618d410585e0a3bf38bc93c8813268a334a871c085188655ea811c31f2c4a037460b4a819456185c5404d5d8c324c3c6ae85c0977b12dc336419983322ef2810d6232c4a03e484a4e078d2a123c6564d93828a171c2e083cd1c45348653585f5141533d63a5942108ad33ce34a831f05963cdc08f8c1699cb16846974c178632305c18b4c918b3e477a60bd20d2b012e9e30c86bd1c0e0d7c8c1845b04d245da5b5c8d90c821dc431b49db93b65a246794b69868228a2599d2ab082127765998cf509f22772599c4ff09e2279a596c54d15012c3e937861b28464712577cb69067e305255dcb6b067e305a442d0e32a851106078888485670eccaa0407d80fa0acc220862506d71e0c33b8abb06d617ac6488c4d069253dc83f81a5154613b46c9436b8cee2b745778349067a1b2483f883d09da0daa55dc6770bc617c456f896515e20d2483f94f709fe069446c8b1a86d71e241b5444180fa0acc937863b0c82182c30e8259ab420a9433791530882339455d85eb192231346908259174d2aee56e8aef165a2cbc55c83492045110633785e30be22c3c56f8af116662aec12cc34924920cf484b82310f0a40843aa844104b146fe64885eb15dd4376014801d03e90ace159807d0f06112489084172c4658940fa8029244a4e5473985091b29340e00c808893e713fc68185eb163115f64b185eb13e50ace18f82b30af93bb69af84712411339667285eb161915f618f96232c4a48d41be93970d2a06ceafb831282a706cc2ab8153256d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b261938e0c8bd717ac0ab82bf1f2d17ae0ab84490bd601f434c8aba8bd7055c30e81050d920f8433b80b1089205145298aef09da18ec85986250b1e0694a7b85ea95df055c08286c907c21124529867721f620743c48f97054a49242f546c982ae01f434c8b2d0d912aee19392f88d932aec0ab8b190cee187460a8f970c760a94312869920fe1b244d8883d0f122bba58cc44902ad2bbe9248d9e95bf54ec7a54abb82ae18747a583e30209275e55d8341067a2d62275c40f09d51d2e30c8817077e275c9d28c430b3e1d2a56ed435199e152c67d4aa3a4ca2fb2540cc390a9a30ba177d0e50c81096658c8aee82af0964177861902ae18ec3218f4b08f24e54acb49f38cd20b34167882484b30bbc12c810500fa1a643e4c50f1ce6042a3a3c0ff29a917a64fc864086d7122c93b42598bd2055c1b586250c7649bc320860b04b117a603e82ef272a159473984ed02ae17ac3a38ce7125a17a43e48e63268917ae2f58add0bc62b7a2f5c5f10bd631323a3c61b274a424c7a5863b016211cc490801285df055c177857d8c3218ec23b8f4a85df04140ab857d05de2364724877121da2daa2bec157020a01f40a282ef0ab20c8c28788d91f3a37ac35d841108ea34e41d990e5091e49f4273931701f23ba4aea8835056248e48c78a1313fe28542f181ff15b90bbe0ab8b0f05de1d1c4f9857c8e8f178c2f88b1b09fe2592177c2ef0e8e2a02177caa30bd6178c1774aa3942617c45514af196d2298a529d1bf0bc617c45784a2b94560cfc5294a81a4f22a042f5906b9412183c50a4fbb8086438a6fcc029004e00740fa929c85df1b6c56e4157820a055c17783e30ac20c8c28788d9267240ac7ce81630a1e0f849f784110afe12f4b584d6f81fe4974558c2df0b970f0c1d9906885df055c082807d05de18649e383e1266a52241da84290c86446c912951c85df0bbc2a386b702ae04142e584ed0b1216447398565034a01f434c83e3131a442c4d84977a16e261234dc54d18d9172e0ab8fbb0b963054717881d0f12204483d867705de151c35b8157028a1b2437086250aca190495f82a52b2245dc0dd83691bf24c0c9f78ab085df055c2ae807d05de1864a44918322363ee436042ef82ae157417784ed23ba39cc673869b09da041403e86990cde0f8c4c6897713620d046b74bd387523dba568c33f12dd0bbe08281570b9641ac673807d0d320c9c1ad8c152076142433b8def05de0d845688bd3067e080c4b7506b828a186c93791dd274a424c92286330a1245dc357857f25ad172e0ab8105272a15940de807d028a17649a486e10c4a0d0c31d85cb03360f845e14fbb8c3649bc9d290930bba3ee2654c2dd05ca03ec8344bbba60e0b8a55fd30720d20b7a558c53d0cba32a23e4d163067e2afa2ecc0a50146029c0dc836317850d861b08341067a2ce21b0cbb1067e2cea177c341067a2ac20b0ca5d0a9a296a0abc161020a055c46c94150bb1055e0b081570a8e041403e82ef0c320f8499a8643248a45dc1b0967322ad0bbe0ab82ef0e8f2e9c2f8870c85df05848ee84ed24de189460a907e82c304140ab8547028a05842ec850f05760f84835416182ae151c082807d05de2e9c2f8870d07c24cd48ab918302c259ca386ca8b0a9a29fa2bac1b70ae90bbe0a2861b1775055e0ab880d0f92055c7dd807d028a47fc33b9335073a04141f093c72c02186487c86250c6a02d432180d105de13b49188cb30afd0bbe03e866f21f649e483f881305de1d1c38650f9a87a1f227ddc61922ee190a3a3d23b0f3e4c246694157820a1f241f093c7266a0ed42148145078a41a430c948903d64b441ce960100fa3b4c8b583e30c7618943a390f905b6055c7dd8977067e2934b028a4a9f7741fc9a48fbb067e0d3c50c50f9a66a1864a4481eb0c7605141e283b520d24b4416f80e311e236e23a3c7c9020a58049e3814529124cd41ce83c5076a0f8421486191da645ac0f583e30c76189433b906925a219bc87c82db02ae477c2768977220215943a3879f0c22185c54151dfa4f2477c66986c58916122454941578d8a055cabc8544a1f307ac30c8105028a41a496882df11e236ea80ad01516c542de4db896f03fe265a816d02d168a18345a3502d8c2218546005015981e07fc63e4aeb981a07fc63847c9a16e01f434c83270f912466715942519251f268e290b70f9243e433e807d0cde20341978d9f06b637bc3cf902d058e13b43b3883505e2532411a821f14191f2603e90b7238a0a94406832f1b3e56841ad87c9202a29941188a1c8bb3051428793390c86190457580f90d7610442ec8fd1097a246260ac07d25c2148a568cad10be23052790c2dd1e420b7a970c5f11d2d42de87c91c5216e4d6c33e866f0f3e37bc41a84ed25c244028e2d44728c144ee89d911b06f542de9ad810521f2471485b535b9b3e1b6c19f85f1145143e603e8a010be228fa790c5c31e412ac655885f116ad2eee87c93a524de4914160863317754c6616693d8a38b339c9378633274a0b0430590f9248a05145ddcbbb016941ae2c88f9d20d542de337879f102619f40a290b707c243940db837d0342538c88050b78cde1e7c41a83771bde13b488085910aca4c64b4f4bbb8c3647140db95fd216e1f0255fc07d157e17c45dd534580fa513c5f15339914e0c8c2ac8f9d2256) (ReplayFast.packedGroup 6 0x4a2a161c699064e0f7460a82c30d32027c082867d0d3a20743c488132472443c83a81050cfa1a7440992390d32027c887881d0f12075434c809f0c32217c42e900f101a288c8c68a1aa21f27fc9998a02a0eb075449d42c385861a641938c15020a2964502894100ae3ad26d8c1fd1b610b0e34c832707ba305404f8619020a0fd482386430a12491498090ed05863ef405b80cf1d6a05f478d8133200f0ad47ee409fa49e07bc655918105ba2c8404f4e13877641a260ac3dd0c321a64193810508b92d2e869927b24c925d630c8699064e4a8a07bc0fd01ee388a04fd53d2632027c6b5485b9c264d52399d54501fe490c92e445d9c2654721eec3dd0d320c9c082835b1d2e40f21eec67d020a18341ee845d0e6641d4a2894c3102620741ce915b0f122034841885b12ea186c6d3841329c2189431f82a5200d25d65d381e326c5216e0828699064e19f4a28839d101e25d4467885a92eb143c823485b87ba1174082867d0e6641d440890fd102651441ce880f10b61f7c95492bd14911cce22e83dd0cfa041434e88130fbe1ccc99148cf8e06369a399ca1d03c62812253c56d0de9117630e83dd0cfa1a6419381050d3a204c3ef932303be54f416e8665059a3d5c02089031ad50f9e30e80a5057e443c13943dd8c1a19f434c8327020a0f7483a9451298620441ce81df24ba53ec3358665058a4d142b684a708ba041433e9451073a4974a6181df0c1a304460a9083119e0f9c65444a7a0ea204487e8813247219f4a61860d1696420c25389752666078c56b445da6ba129c61d908287bb19f434c8327020a1a749a288130fbe48e48ad932303be55141ee933b03c62d8c9ae8b6087bb041499181df2a8a432c1ce8699085e158c30d845d202a32a4a0885d307ba1cca9a2c1050d3219f430e869d10261f7c99181df29f61994a8e533b95d24d74573500f91e2240a28fd281201e147a871c2310c4e52ba41bc61b106d319e8718aa495d7319c20a8c768e672bac30d8d8b082653846f486270e6530ee19e8341169d30365b0833f1819305683a8813247230545c8933318754ce68418bf50bdd4cc61ed906892f725ec99989a290cb140c4324143a49e18842e0866925ad04260848142a62f2d147348b3ea613077c1ce9252a6070d045115301a3fe3e32096c0c90259383e0948e0f2142560a96bd4952ab107c614581f098830cf45184b9997324ccc62040bd817a0d6496b52e1ab6a2d6a96bc30926753e4e1ad87608e434acc39082390cd20252648c6631f250f2633583c88aeb15442ba47838b3a3242048c293012117b63c185eca177142c85d4075817201d23afc0210ebd4a76064929c9c6f434c71b4b5396a645c26b7d2831add0aa694182a8a5a31694980418d8ac206320aac02702a93c9e35e8f26a1a7167c8694eff80ca3bfa805c66f201543ae18690ea8213013c08442358d0208d239ac6130e693cde1658f3681db03140764f938cce3e4a76ac2931da91d7e00d875ea58f031c998400f8302003a003c187000d14ae2a5852a93bb2774b31529d830206ba384c13d0e1149de2a68f548f2715343c94721a49e1c82932d5c11951494e9a895112a6d48c60248d6aa44b292c19f8a22a3ff4284af38126a3bf28b419f8a54a3bb4de452651bf86820cf44b6516ba2d613fc27d89aaa2d726bc2808c58982330445b1833f181d30461a0833d16a12ede4a0833d127d2d968b58a5f09f225025a9d2832a9d2d2e5db869d102243f44098361101a1adc33794512986165c1ce81df25722d4c5a5833f181e46fc6084b4b8cde25d45b292c716952d4e4068bb728a20e74a6181df2572165c34e881121fa204c1b086b70cde0d0419e897516a646fe244960f24a52db68c78b6d067e30628c7c341067a2d6a8b5c341127613e4512516394ca0d045164c35986a13c427f899e986b267427c8c34a28b0cf4894c93f09f229325dbc67b0cfa51ec19e8bb6a1f343e452d510b94ca440619e8a54a1f7140427a89e8a1f30cf452450e3820a2a0c9ae8a8ea16f18744814eeda41210a405887f91dd9233e2a395e3119d42c602483d6a0ff0254a01507d8cda20ac25e95e89f8f398c9454739891e49f47e380f90e71401e197836895d72bac5b0414b82964972253c66f0b2e46cc25386d29f374a0c95c85cb1c213dc60978f9a9daf077c16d94530b6d147e51c854914790cde335900707910cd6337869d102648e48a38337066a147c1188b4287930b3469783c920d125d65b18b51171a3b5c4ba4e95869e3a52774ca9f0a962a0a731c3c3076634bc839864c9bbb0414368485b90b60d145128e9512751b6e36d8a029b3f06f42ae95d301be05ca67dca51067e28a2626ca51067a298a3a3c5610e8d054e05181529397272c27c8ccc982b189c83e4bf58ae2371c89484289703143c5b5d38f11722e0487783b30851106e0f9841a96d30f748344b599412152c5074b19951e15345414a8d8d6e4dd48a28f708bd719ec33e8bf4820b041403e8699028a055c2f58b19151a35ba58ccb190bd6055c30e84491f2e18ec7a582bf1bb92cb628290b096370f04a424b1980fa04140ab85eb08921874aff8c1506b615645d94aef9a5e54f2529c66b0cbe4b948dd45eb8bd6055c30e8a5308923e5c9aa863b05724fb4aa94a5382ae54ec2f5807d0d3211241ad8c1526aa)) (q (ReplayFast.packedGroup 6 0x51f44ab44a5aa564f2c31383e312f911760f8867d020a1a7c40992390296027c08d86992a324ccc61a41f1826a027c08286b1102648e44bb41358296027c33e811b020a140427f845d03e204d434f881120f6129428f8611183e0414981867d23c6151c33e81050d3e20743c486c8894b13fc27c8a8688bb1a6422e81db020a07c408d809f029613fc33e869f102241ec252851f103a1e242ae86c9a55a0694a7f451faa564f2c31383e3172112960a5811b020a07c409a8c3488bb046c33e809f029613fc0f88105026a2d4461c942915ad0a3ea148b1483e3046c27f814b013e19f4082869f102648e480a414b813e19f408d84ed020a19bc0a581f1094a147c364869f248e1c84247828f0e66420c2a3845d1132373426347338c22183c4b9472187ba19f4082869f248e1b24276866f07824e3c49d86112106151c263914b01c6124c22e8359212a469228fc4a502962502252c1f10236125e27682a883e3052c04f867d023613b408281f10d3e204c3ef9239094a123c28f84970ede0e74865897a892f1b2433e810519ce125a364c3411275147e2769104894b052c08d825f07ba046c04f814b04be2d94082867d09da24ec30884972246198c2b644978d3e491c337894d23660e749c7845d929657bc4a2425f823613b4085c699021507c60a5809f12de26d4a6e89588297027c33e811b09da041434c8501029615640f8880f051e226486f810b276e37343ed91e283e3046c0f88105026a1dfc08d814b09da06aa0f8c14b0236140427c809f0cfa13b4082855903e222645af869f102648e40ff8c0a83e3316c0d5c3c104be23520a5c11b0a02027c33e84ed020a1a64337869f10261f7c085814b101e0e7486592a915e2203c6b383b319ce2fd42f7879e8297046c33e810503561a7c409813509f2027c0f8814b0efd07c691c8b988357046c27c867d09da041434c810b0355027e34c81f108ba0c9c04f445d892e11740f8811b020a19f434f88130cde25344a38597236612941d7893e892f046c27686990a3e11740f8867d020a1a7c40987df092e203c1ce90cb1299125e22e81f102360f7422e81f10cfa041434c84971299052e2cb860d0cfa041434c814a88bb117408d84ff03e2041452e81351495117608d84ed0d32117428fc1ef249e45d43908b2129f5117608d850108ba4aa224bc60d0b2e052e0a5908f058a540a22ec67d020a117434f88130fbe046c09a84f903e213b424b8a4d101e359c1ce83b327ee432c99c44978cfa041422e869f10261f7c08d813503e2125c407839d2196294224bc45d023607c48a2445d823614040f8849708ba296224bc1050cfa07c408d84f90357297c0d58a6288bb07bc1e08720884b273427a89ba87bb252427a8942868b183430789d085e74d5401f835b0d910b0e92781ef2a7a0bcca7d41f18cfa07c4082869f102241ec9e5862506ba4d520f8c11b020a0b0c0f842f381f64cc20f8c69909da042c8b58845135e19f4358881322b60bcc0f889b485e718342cb91b3211e0ea41ce81df24a626b2161c699023613b408589b122d613fc0828c0f21020f8c89b41358cfa1a7c40890fd067a0b1c1a282f3026a387a0d5c8152365052e34f88130cde165c8d99147073a0f7208dc1050586046c5668bcd0d4620743c4814b168e06aca3e414b8586046c0a58a40866b1abc2a887a08237041433e869d103a1e24161811b084a458c19a845d068a295222ec369142a0aac51644258236041433e869d103a1e24408907b05861a6419383352202027c8c6883718cd0cd608d82c314c9046e34c832702360414212411b820a1a6419382c30cfa1a74409881d0f12046c0a58335231e204483d8836866b0ab422e8335165e2ea4a3e8345189d0cd619a8e69171230c41a2947c88bb2c745c9947d068a30f20a5c2c30d320c9c0a54335963a39a4588414ba6aa1d3c1ad8e0c823719f41618699064e046c5b682ad18fa041421281050d3a204c6498919029639a430d8c70855b2174399411b85861a6408d8abb1925046e1618699064e046c30e82c311d2041433e869d102648ec91c8699064e052c359861318e2020c19a8c7d055a12b41ce932a855b23a4244848b190a323424b82ad1bae306413a822f2cd90cd607f83372a11052e082869d10261f7c0a58c7d0da2152497a8c8c8237041433e869d10261f7c35a86b7029631f47348e19023631c20a5c14b2a890b0e082845d0d4620743c482c3066a280428f832f28f9147e161851f066a286222ec2c314660cd628f82c30d320c9c08288c3112e1a6419a8611205a183c59f8b4b03b50cd60828335084b186422e4335820a1ccc19a8341182a4a445518bed0d5e15342b68be2866b041435188130fbe22c45a28b410b2e4fe4865931703be0d8459c839d0c360b7465492911cfe0b1433b84250669225e34c8897155e0d043089291158249940ed8029004e167c4124ac1955e184444b86a310261f7c3998acb158e165c9fc90cb1cd215240ef839d158a2b24654861b0849230e28f82c30d320c9c5608b3b1186041460a8bcb24ca00a41218bb10462407260ac61124fd147e34c8327182a027c08282c3182a443c620918d0a3e4a443068a3ea31b187434c8327201d443e1618c15146541d69e681da982b041434c885b864e216a42ed25d25060eec93243dd890e) (q (ReplayFast.packedGroup 6 0x2e440258b3b168a012c2ac94d91b8620dc5374b3b89862cec16f866522ad2e463b9913b008e2e4446a865d0cce124ca3583ee9723011c3b985111312174c30c900e971351a43204773808e1564224962501f22d1c3b984c314de536408bd1570776045c2904a6f8c364c444294773808e589407c82cb0ab21dcc8ab93350cb22d2c5374b6599b6159c671477388924e5c86e877307dd2d2e89a920706f52d1e6219214968b07ac1dd8a0a9677012c2618dc2941741a45054b399312174a09bcffb026e3dda590d6b91c1602e478c42519eda3dd41288ef296234114820843f1e35011e5889183008e588c98c8d7916762c4415889bf0a2e2ce42e94b11808e588c98c8b11165e2cec1bb8b21168318649514b3ba4660844aee820c965f3f54b2e93b09623011cb119319159a35e44df85171efe090c59785d316222c8459cc6430c360f3c1d18b149643011c6bc962305822c82597c0471af2145c4df86ff0c32171cac986690b3e0b8c97b95e896434c6412189bf0a2e174c5888b21079e0e2c30d94690c752c863818b150746186c22b863b17c2021258ad05b20a6101c75f4b119fce17cc0ab8c511a4a2eac4fb823100ae3a6a566d23322820dfa51dc04907a9011e023844914760b541bb8641230637e4a344a3b808e112451d8acd0d7e186479082cd03ea00742d64acd889218ec5669469236a0e2c99a4acd9e420b345f081f49477145c19286a90b0e196432f91571e4116b651d83ea8227044c10e8f4682273cec0978f78808f044c192851726ce044c15e8325137e145c02396250b22163c2b293772d3e395c312895102ae16b249ec94f127a24fc49d89451f02252a089c047159a1e54796837d05be48ac32f86a90a2e26fc4a8894f127e24ec0ab8112808f0b6c02382d92cae1e541be810305823c8400f80270c322c4458a88f32bda4cd41f74b158a2e4a7c4c88f4a96230df4a5983570a2e42cc2c74af1850a0a3474f49e993d2159c4f749df93be27d44f78f3f13a5117e22f842a95af009c00e8102959b47fc165898e8ee70b2c349831506ae0b2c3498772958f36b48628780836303040d84ac18092012c17245fd9d8a3a742fe8ece955f1624551c4751b312a3618f922695172c8c56787bf165511661fd8fc300ae3f9422c90088d9b0c7c6fb86cd24aa1a5cb034a3b88ea16224c4c9891476101c1fc8eac94773ad41fd9040947334442b38d1a826b130c1db813494670c7c9139548945b0c94b1182cb0d1e0d541ab91330ee5282e69782de93cb043c59149d1821e300a4ddccf9021e2fca4dac2311729264e2a48aa0932302cc8ec48218ce220824c7c2dd05be011c854498b8bae0c623edc3c1083657fca4586bf05b61f6a4c4d0451d5e100481f4987a30207bc4c2d23105c925f61d485ae8a73165429c497b8b223e7470d49779c921f02390c6b70e4229e24b9c55b283e369c7ce91b892d7156c47988531f3a351a4a4c55911aa0c8c7ce912a9283140427a89e491d3335c27c89d0918728842a58a26917729242a58a4e8a3f147c52d48b196aa15245a84899941e152450548978fbe456c865949729c1216e64e8a8a90a71084a0f48518922046c1c6854281db119407643e787ce22ea422ca370a9628f241bd1430b211f6e0f58ef88b5f1f7c91d85af0ca212ca3bfc06f00d609da3b7cd671b9a203a3a7c59723664c2499147218c1e3942364c60f18d914961d2933e8a3f152c530451b86824c0c2788a24894b1acc546445d8c1e2d3a1e4c54914c10bce0f7924f23020b741da83c520d10b0e2cb85af28de1b4a12fc5972d2506ae86990951c6d052e77d8e6303ce45d209ac3c905bd046e248956926bd042e1ce92b8813f046c04f810b132613e428084ff17ee2f6c5f88d670ab2203c1f18be511320e7460293f11801042e04f810b129e027c085867d020a26dc34f881d0f12204483d885110a60d2c9e5939f08da04d4a5f8e1f018e0a0c0c09172826b042c04f89b70d320d04179897e8217027c08d84ff026a2a3c09a810b0236140404f8a75101e0e742ac8d6707c622645418aa927e22a9209ac11b09fe027c276810504be31f42ae834b026a387c0d28590826b027c082811b09fe097c63e86990682216c5c9410b823613fc27c809f0d3233dc2928a96813f046c082809f026a042c0a58991127a262c27d89870d32263427681ab05861b4434c86110c1e25ac83a8988858715242a6898f131250042b88e2d02ca163a0d5c98506820b0c4b5414b826a027c49e8135013e046c085898b130a041433b85970c1a46cc34f8f89211e0e741d488130682077c4c4915b24a625aa085c09f026a046c276810b127904d604f811b09fe04d451c81350236140404f814b0356156444c8a348357140427c84ed03562f520f8c5591131052e09a811b013e04140a5880f073a19dc8d98a3e829713e451d4135823613fc28084f9013e041434c813504be2634a65814b03e21174308860f168241d45ef445d820a1ac4923866f0da211745f793c7182e2f7caf78bea88bb1ac4408907b1026456c3139407285e14a4209851b1b8e4faa0f8c34105862d020a5c105013e1a6433b8bed10b62d04a148ac6826b2f1c5e08bc51d7619dc1ce83c123662f2a04fc1350296027c33e811b020a07c434f88131022207491c907b0f1211742529333007e) (ReplayFast.packedGroup 6 0x16e208bc0d3008e045cb119625082e072c34a82cb211207bc1728f37131e126c26f829e85cb41fc40741cb81a60b941bd8047022e1a5416584172c4a588c185831903960d8cac0859d107e408a1b1c1172c46011c34a80d305960c2c9cb83188617011cb1186950596105c4c7848f101e4b2485f85bb03e90b9602381170d2a0b2cb1180d306c60dd4172830b101e42240f7907e86c7045c06980470bfa0b9634a82cb082e5894b119023131e0c642eb9206822f12648c1844901a612641c0856d022e0dec0db967b008e4374a6c880f1e4219a41b1899107da0a8cacf411781a612641bd8381036e59ec2bd804705ca0b7408b89910cd20b3c15184bf101e040c00e959f07d912660698047057a4a1424c81b721ca12e433a86192d1919d62b6922929b22ce225cc047057a4a1424c81b721ca15dc36580d3097248a416e89852c5a161c41b44998d9a19d40f9804701a60af4942837d0ee6126449080d305be07cc02385fd0206009c05883ec8ee7034c15e92850cd212fc98746cd857a15b433a94d9008e034c9148b388ceb011c06982bd250a17f41be922905ca0b744c884bf1ad600741f69489167117f6281964e8bd3199416e954d03f2148403e8aad145e08c452b445f8d7a1abc35d80132ce6117a2dcc7c523ee446c02945ada4a2295a2bdce432509137e1659023131e262a25fcac11fa112e621d89a085df05ec0be88cb229a17fa15dc3fd272903ae7ae8f711d95034e06980eb008e06f42ae84db0b1903ae73980d381a60dc47db856d01d5068e8b281ef0cd2497a075c4b9034603ac02382bb05aa16ec74342bb834612e4075959322ae19a42cf84bf2bd20b8a0d1c0eb09722a3402381a305aa07cc0f582ef09be3a1c6d685b925da18ea0d1d48501d7034c15e80d301d60b5402384b9151a170c86e84df09b2138426d8e87217e169c1b8837707d236e49f790e50c76068c35f87fc81d7011c06984b906ee0aec27084db01d61634898969e81d7034c1b88377151a011c1f490e5034615d47b280eb05c512e60698377151a12e4023457983c62df225cc58f07fb15e42bb90e4838f29fc5418a21150a537451b40d3a74a034a0dfcf6b027204cc79440d3a306034a09acd43011b071c046840907fa100c75e40d3826a034c0df93ff036e2a3422490dd0971034e2248135151a50241bf86430d7e19040698d510b1912660f582ef8b3a0bae9e184990055055e6988d6d1ea504d60ab813523ee4bda09ac157026a0b8c3349592826b055c02381350a0657b4a42413582ae0c7c02382eb087604d2175c04702ae0dfc92c8134838f02340e383ff07ee3b220e3cec1080a415a0abd3a505d64c645468325063e2cbc1218157036e1d3432082ef170e17b4158802d13fd055e5978243079e0d9456682b10746071c0ab8a16838f3b047f19033038e409225cc2ef2ad50bae02392350d96140c407880905d615b4479837300250bae023880f063e48d419288651a7e17b4108844905624aac673824305d50ede01383d485d700b455e88c308b1085630c85c4826b1e0cac94117ac460d8a077c117079e466c69f80ff031a52b4264408d962a02341fc83fb1d950236763840120c1011e023808d01de0bac19281350c321aa432c951c826b023402380ef05d60c94560929f026a0f3c1ea91c120ee43d4014838d1d8628b410a4135822e0c9494180ff2a8a04d416f94d90cca1e82175c0470a2e03fc0de95d303b6011469980ff0ac205c4941857b076e04d4493916f03ea28ca08bc5610ac60f3a046c0ef011a011c08b8325253e06f47f69077145a16340d0899129c9045e023851703b64a0c07f92b92cca06f4ae993af0cba198c3338493204215ec36086d50b1a0224497946b0bd251c2077ce73008d02362ae80478ee6011c04684b905b60b5417584bf096e16b430c83c7022e455c98894672736004c5c280ee8b5b011c04684b900961124a6c86d50af63ee49d244b9811a1dcc18f804705d6130c17182cd2a1a0e2c49642eb808e1564557808d8ee6011c04682db0ab2133424982ea87cb39dc735408d808e0234276855911aa124c27685ac811b011c3b98a8d138a0c9418f808d0ba50bbe32086330c6a02d40df80d2811b0bbc224808c85df1abc0238a8b250e2b6425c877305ae2a3436682eb0aea36e41f282ee811b1dcc545808d05d5116636d86d085d72e241f58377043311d42c6408d8ee62a2c0238ad90e06562c46786cd25664a1c014815f0486562c080808d09720b5c18f8127151a271419285a32c0e19d46dc85df0c820ddc1b8858d0aca08640ab8ac50be629ba10cc2190f8e29ba10ccf610432116417587d70bfa2f923e3cce70f8e282c5654ad9808e2a2c26384930b592a2e2ac804694df2a2c58949c594de271256ac37100252a2e4b48a8b166d2b2e36d86d1142a46cc2f749e592d227945674a6f8c3216842e249c58c321714334859f14dd24b6334865f28d6241e4e28de28d9b1dcc0238559250e0b5c19286cc88b311644838fe28f8f24b456c8ae115b61f1c56a4ac5966233a44fb80570fad08667f0900304323ae2175ce6b05d63a42537cd2f05c5282e56583a515891dce3b9962305ca011c224928505ba29bc08082cd0716282a537c0470ee60b7433588d50a2215643329623106f455c59c477388921dcc94280470ab2)))) (q (q (ReplayFast.packedGroup 6 0x34c1678bcf06b646c42d68127064e3e1c7ec89e5154e295c0f1825f169224b44c040e382ba080406980e306b60c9c5e789f306f108060698669079a08520e3cab90c2e2c320aec0d302ba080467382cf0cee19ac17a845927de071ca8c94292a4d071e2f881c7210e28ca0e3c5f1244a4d740e3445999ce2e9c36d810523c50bd667d870d13b649e2100c0d3013e011c33582cd1f8d0576069897501c727cc02340d381a608040718be90b5a0b8c07894fb008e0bd48d8815d0a72295a17ac02705e909462a387f881c70804069802705c60bd4078825101c61292128c67704a10bd6a4486192481080695980d381a60b8c10082f517d216b4078812702060124a4491b114ae116402385398e6a402c35c86850dbe14e239ac4ed08211a16718880715c2344229cc9e119f23a545f9445986b60c9c5e78aa7206e3e1cb1b83a913750bd610082e301a619dc078810329f6011c20d810504a22c645d3870d236650a49b14251820a1a7c4098ce723c6489467d86db12fa071a100c20129f62e04023420184a208042d691b114ae097e5538aa114862a645428671069e54ca100c2e304a253ec16e9615020a339c33b869f1022439c17a8a1919f61b6c8ef825f28520b1c1a7893b0402289217ac69f102648e48f18845118622ecb36834f045e3c741b8802c84bf44a449f8a4d1e86293a128c0d329f6011c3ed82dc81a71a5c4e286af05c603c4b0a8a6f178e4c640938ad70422090c2d3866d090e11645f482f515fa094452f80d3159a097c2f38c5284a32bf43428ce720162774a8c898d0b2a09448b08ad881a7339c29c8a5f01a62e1a17acb23163e2b8c4b484f305e9116622c87350bea4a0458c870d29ba3f1450d4735820a339c368922519f6477c39a81c688b304146738ba708b12f1e34b89c505c629bca7d8bcb008d29be3578a6e938b0b8c34b8bc7179a4c6456b8211138a427c6114bcda9f6011c2878a8b06452f1ea7d8047178e2f2e98c92b129092f1ea7d8b1b008d2ef615590108d9b243c99780430d99224e054806f014202ac05692cf11252ec641589d083af075c71180ab041d2ea60378892973301ac7ab4893828a01ac4494b158e66259a449c02d0562224a55fd0af1bca23ca558cce91a3610546924a5d86820954a67947c93a342fc6d9490f8e6e520a17acacf16262cc45918b1f166e0b1c1d48abe84bf097c60185e7180d097e34282c704be348c4878d131562341a12fc5e703fa166c17a40d384be2f9c5f98c031812034c5fc425fa0161a1416389d11a4e348c4878d1304be341a4e8c2c720161a140fe8a5d0b360bd458a86878b361a1a17ad00b1a0a34444e8848905e929766778d251a2a2974684432da496456c3cf832d29012b365668d249727170c95946058f92011a196c32d0c092d4e5a9885d055245c416a8bbc97234fecb1046878d0e07f42f39611271528c6858890d05c52866518833f1431085e10b82f095c32b8467c4b87987e30cc7aa8c50970b2a842a58a848d8b1b14543848d15112da620d8b68968b078c1b14b3ba4d216741e68c82930f0c9c4c34b3984224e14aad4b2f87524302342cb2f17f21a146034b2f8d0e1a246894b15972a2e2c5a48bad173a2ebc1d486870bce097e244825e8a733424693853919dd07ae0f5882484a3314c5df89a904a2311257ecd231a22300c4fb877303fa043c7ba41339f623dcc0998e8295c30ea466d4ad983c616d49c5890e84a3043c0fe8250904b388c4124acd9a4e179c59b4acb99a6185c308934b19c1297e52f89f6958b0404a484985a65e2614a494a37946e299a55fc689156312242cb8f6e8b47168cb0349bb937627824e2cad70ef62712557d3d31a6e05ca545c4751d611fe68e48429291a02c43fc853e94e319c457e44cb8a0a123c55884ca8ee71dcc6924a6f9dda4b7c9044a5f932a26a41638a5e8b6b16d48d585951a4d297e4ca89d513f627ac4f0868714bb16542448bd293a327446884a37867a295a519c66f1b0e1a74390cb1926ea491c3904a2d923a3cca505c04102051ff62c98e2881c7038c2a887fc938b169c9e249b58692147a4d0c1a106bd264e30a8a208a371a644a0944889331a6424c851b09e2297a4c8ccfd0a92153466f498b8c960d8a22ad4fd08a9261602286cc925f288c2a48a26925b441c5ce49218c261ae2467d44d21dd21a6a1786272c1620d2432c5db19b920de309861516c10e061c08a2e8faf186c1de96288ea30cf43cf86b90f0a1de4b40415782ae1f5c09787508f1b04cc7c846cb8f1a04bc71f44bf9e9e3adc09c8fbe87cb154425f41bf837e0f9472d45fd8d9617f2419d1b50c75202e53593b314e11ff6b33948d23911f1e41983f08f07152454943cd879a384a1bcc51706f11dce628823117551b369978089014644b2365c33f0682306a33ac9b9067a26a22fecb5d067a2dba2f4cd09136a30fa2dccc3b1819146e28d8341145d15ee4348ca30c2e2dda2b8d6a304e5137e4c98a9087930f2452e44bf8ae2202a25cd267117d12669818a5c87030d045334379937e40ea1b1c67127c50c2e27f89ca85cb251c2a4894a836706cc1bc42bb828a413a08bceb51f7a04cc7c640d3891249da023c117008e034c7f682bb2381072e65481e703da2afa08bc4490396034c08b8047245217a20e5c0d3022e199416e86af219a) (q (ReplayFast.packedGroup 6 0x424071860f15490e7e62686d08617034c0718a630213034c08490f902121c7416582e3061604041d5839f01a620345db91dd20f2204c8ad910b0c3a01042b88029045e3bb46f4841505f50eae084871d05960b8c1858101073e1ad403e80d3101a2edc8ee95eb1026456c88585970c3a01042b88029045e3bb4303841514c1010602095c2873f1c74084807d01a60c2c407839d2a62442a185c1090e3a01f40698bb7251a4dea17ac5670969078640787fd259105861d484b2821307840b0871d021201f406986d10d6220743c4881120f619dc2518a5b10ea2a0c4398a49128a46cc1a4919124920e7429481a703520a0c407862b24ae29ec78a854e855f19dc5418a09285228820f0c60d02122a0a0b0c1090e3a2a0c504867728520b2c53c8a21066a0b8c53e84411289042638e816101a61cd4165807d0d6220743c481091176147c17a9249283214a2084c07d0d6220743c4881b0e32204c8ad87df0c260c2c248872b246a13b42878721073a0eac1d2839f086a29d452c8a6d140e21bc4a192491f06538499181e105060abc11180f10c5604220b0c71d01a6184c03e81610cee0f320b0c07d0e6a15340b08ba714961ac440e87891a560cd436147358c261cce03e86d08e574b3403e953100fa2aa43588693102639f46414721873a0e949458a468e3b034c04f46db874a32ba361ca230a9a28822d7c0f10b5d173e2f385ce83a74a3c0e946858aa6214208dc553023507762d281dc828707bc0a145f589264c6a2e3ce3b223d168635790cd2bae004c23a86bd03421b0a0adc66b02b5167e1698e348a73486cb25452b819248da28ec2a9258909b635f826d02e605dc06f8f2e896b12342954333a762189419944818c3a18f2069c44901a511764c591e288b315341d4955126b9034eb1180d2884b0ea42db440ba71e2522069c105250a034c2ae81bd0b1a15943ae834324420b04168819b08ea4392069d2850d32034a1eec5512d39075e2a58ccc808301040eb43cd8cde1a7c39091e2876b02cc892437984120c7207bc66701ee5992185d0ef114e4e3c1c68eec81fb158400c80fd265d0946681825085a306f42ae92b683bb0b440ee4251837a15746cf95ac84870f7428084f914d908e62128501285508464e5830b09e22732100c4790b11041e05f848081c7038c92781c7017b1a6405e82cb01c6493c3348239079a27cc0238986817b038c1718107017a084498c8f570c42522438e85c708960802083c0e305c6188408381e903ae3d5a108c0471f9a3b4c40b86f4840315b4aa98ec30c7d075e2b886f5014a09120e3c1c72b25038ea4480e32909071e334859f0b422eea071c1c70d32038c1659623292a0b8c07a81db2b26526441295a31126388a071c1c701c6027c02383c5076a41a417180f51c46564a0e3d489290a08040e3962303ae1a6408283bf2556084430c9499048609441ef8f4a84a3546497e802c8423080408281c72c46075c1df95930cce0ed41ce880d0cde19dc1bc80f10d3a204c91d821104a212d210ad5910c7d0806a4281c72c46075c5878699040108465198acb19a64d2c5c1860f17450806af6953c83af52240e382cb04020b8c08080f92c46085440781d68403071c1e080bd2c460b2c34c82010d26167459d94672b720842100c1c72c4620341dd83c1017a0414358881d0f12117420584ed04021b4422c8eed114d080686f82010a021ccc4db8d2b12fd102e22e81050d6220743c481c72c4620341dd80bd0d32102c36884591dda54f2205c45d020a071cb1183c1073a02f410086b1102241ec40c879108164c4c72a85652c8d117608286b1102241ec0e39623101a0eec05e861908ba41ac368445d94262854b17862723a2502c2b28e2105e9116628f82f528fa230a205c4590c2e25bc2058b5e88b3315c20589ac86f3588c34c953c85eb26d445d41d78596196c71181d7015239ec9694211a0fa54f20e3c0e30d32034c04f8817008d038e942809e81a7034c07181c683e3184c30a8b3e838f041404f81c7008e07c410882f507c60de217ac6b110261f7c17a922508b22d3c73484ff12d9116677e83a914910bd635a86b110261f7c023848f07c628ac94a825f873a4a2a108c1f10d62204c3ef867719ce478c108825f108a48d4940425f8cee478c2a386b1102648e43ef834f24221d740a3851d0aca213c9ba88c328523bf41ce939319fd084645d8a1b246a4e2c1f185f483e31ac4408867719f607c467391e2838f1b6c1088105038d084602386b30a8e2e9c5089393073a0f8c9668a1283e317bc528870d1cca28fa0e3c6770d62478c40981c7286e184c55a40e381a625d407182f503e2041433b869f1026097c10883790da24a047e285f486f328647e28a2a84230bd4023866f0d6a182c359949913e6521410892a305c60e7407884b5056213b41bb872b1e95097e33b81050d3e20643f6881301a625d407182f503e219bc100825f0f3e28648ef8db114550bd602386910b3a4c845b4841b0d76408c171425f982e5a9a100d2e12b6a11720f8cba70db6041402386770cde1a7c368881313e6521466982e3073a03c425a84ff1629038e0f8804681a70574071820101a6295c33585ad201646c45f486b90ef253e412f8a43069e48448e581470aca154429f420181a60b3433582011f8e011a100c0e302ba) (ReplayFast.packedGroup 6 0x3bf4221825c859b0cf43cc42a183c62b3a144c35b002508662878288842b260411889a882af04eca7a83848277118c218824e8263019c95040fd806a016cb4780c11f69011672b8e79008a39d409d8e5c808b39e47258e4c8067011c019835b0e06004a019c047064e085434582d702ae00cc5a9859d0432111c3fe403385ae011c19381572d66085401980452d661a2c16a80fd009604c40fa86d503a2168a07ed6650cce0862022ce112572063495982cd07164e6401587031c42011407e4033808e0c9c10a803305ae055c10c86670d161a9c2ae90f526aa170c3668d3d20421614381853c80670b5c0238327042a1a2c171866b0cd200cc1c5946b065e0faa019c157008e0c9c10a82d705c60b3c093804705c60be42ae82cd0cd65acc34590f5094200cc97282a10c8100ce8dd82b10c6618d41d18e1d0a463f7c75b8f8f00663efa250d2331b7a46ea1f3c8251d46089c7e9421985aa1a2c2d1913901661e020abc15705aa011c19382150d161e046d694691c925a7c10c415782ae011c19382d721b50cbe05992e482af011c193821505ae202c223854105ae12844058215008e0c9c22384bf0d16055c167866b0e06421c09382cd0cd257341f3856d0e06011c197858d06b61c0c23a857f015e45dc10682b10ff10cbe023835b0ada5a7c2ee832f0ff1055e167866b0e06421c09382cd0cd213b402387710b0e294c31286c1008e1dc41068d370ada57343d086390e9a0ac43528157160e2c24585856709a9086610c8780888f1a2c2238d5d0ebe241a25fc80b008e0b5c25084bf0a830f3c9cc89771bc512fe0238763059e19ac381908714b24d4c1ad8e0510e215b488c9185097d0f9e2b682cd0f420f9c5f0969e89830aac52e44a185c60b5e0238327042a0b5c16d84c10d16201c07f881b0cda0e5425087030f0211d42a08dc5257d209611282291d01206e333875b01564b92403c0470b461d6c4038ba88b4719b41ca946a89830b6c10a8047064e168c0108017003e02ac081820d0e22130479a8ba88b470b6c16b8047064e0854345880b10364acc08085a290372b5c5c4804707d651a405988fa9017011c1938711042b011c10a835b1f6d201e42195a2897f250c40584be8f8f14440c646a592a6255c4aa895b12c23e044b34215842a011c9aa83f1236a56ca10ac6a5008e08546fb87c6842b1afc10a46a58c3a20ca098c2d503ce04c435296b728ed04c6b5b80ee822715849d740eb90ee03ac0898131027a398410f8e5e8227044c747821f1d4903ae0758131027a39aa1dbc019076d0cbe1ad832f127a015c74581be8ffb0b8c32f86a68ff328545018a0f13fe28247c08a008cfb197433e47db80fa14a225cd5a300de22bc47688dd117e12e41a48bbc897312e449b421587e246d410a472183de366a2dfc2cb0d1e0adc88a80f90e42366a142c1c9050a376a07bc3c101ee16fa289c51322211e46833802b093e4e6c13646c38d2a1b0a3bdd1772b2215fa136c2d304d91d2e1e0928a8e6b23041ef874a8c074efc301472b8086509a1e5d0e9264d0ee61dc83cb20cd0d56995945927490c561ce8a7082431a541659623008e2d2c284812106320c54739898f06aa156496e90bc8db703e456245eb8d2617aa189c449272d0b8618995f706f90ade16582e1222a0adc0f38d9a85c30b2c38e86db05c2170c390d587226a44cc18b80af02491c761658d9b222a03ec07a86d52b0d1c661a48ad28db71dec15bc2b72b022724ac342b7862e0c5415b8e4486af001448e82531e8104861ab812106251b3e4ad83a912b91b0e16995e08cfb199c33588f88c8f191c0b046558ce2153459744ef891213bc96146378b5232941d486da8c0f47d42b8454f808e589473985090a9d17aea0b80dd2b0d09be290856c84db126c8b342698aba470483b81bd04de09b4360826923fa05ca2a7c2cb0aba03d447e95868a3f56348f58314896b0e7471944b3815e02c431b427180de09c2159c2b32c4d1166177809e8103158c04093b885df0414023869902ba15740de8fed0c0a540433b89bd0d3a204c40887d30bb21f7c91d90e7035e034c0ef902105b64c8cae98089066a11620d7c04707ea0d94217856d0dfa1b3c32a82ef035e535c242426f837a157435790ab04de09acb2b92f088b316a44ef84b308b22f9466c8f4319c112ce5f88cf71e8633fa251c0830c4642240de8f27214d117633392f284a30b44128912c881718545a2415d813e04140ae43bd877a102a220c55b077a0c8c287928b1df6164485c914308ad10d631288968667188c15e83328817422c945415d889205721e6c92f055f0ef41cf415d8cee0f340ae861b0ab60eac15743cd94aa286ca148a028757189493742af8d62204c0ae9081112e29020aec09f08920abc04f810502b90e7e287840a82bb057433e80470c2604240ef934f0d3e165c40987df0b6e0e741cf845d0892477a1cfcb1927223ba2185c91122921f720aec10903be19dc9a7859714810426071810914fe057406980e3021231320aec0e302120c2c082815d0bde1ac440e8789066a28445148d2b14a105761e68699073e042407183ab0bde220c19a815c8757038c084839f07562a542f58def09f225321e6c07d07561b421cfc3ab079a038c08480d3073e48d42f743cd8212038c38683ab01a60e7e082839e8757))) (q (ReplayFast.packedGroup 6 0x3fba30bd33d1e7117167d98e891b0604e48b68f388a9f48348c945418f4a4d921bdd43127150ce68c4837a84eb1ac48c88349102620740d292390f121e8c1b482a5028e0ce413a451f80fa1d7213cc2791da209d2289c32111e102f684a80bc89831a2c34885168637419c18d443d8cc210f223bc0131846363c47842b7a79244ba0e3c56101fe4eba090cc5312622cd409081df15560adc5d681e3038e348a090c2b7166a048464c8bad1a560aac3c28755213a349a21ec1ef2b250f160f78cf2856f2aacb5d81210c3a4d54a11955281ef03dc0ed412188922aac5d68121067e314a090c1bd0aba16441e280f1175a0adc67681210c0a341c2a68617008e13b42848e311a250f160908c07175a27ec02381bd0aba05c43f080450a12344c6938c53039b0b1c0ff834f0eea1da487b41219556314c49881cd1a0e19ccb12831f2c46048413490771696544c5d683430a9e0adc19f93950c1633b42b28a44839b373c55541b3a3d60b2cb12831f2c4607348d6851f2b1a1a540d943538692130215bc1bd035d092e190868f008e4bfc94f8513056d07b62e286bb0cd904d61a58ac2820f18942c4813503da041c38880470aba29642ae858f034a29cc43d8a46820f04d408381ed0b12157453b41ed8b12157435f9255283e163c0f68629052e47b440d841108ee0e2c85a8327059628c41e281ef190e15c20f6c5890d7e190c92a941f26de206c2088d7b07162b0497c83d6826b4954a0f81ed07ea04d4a448d2d290904d61fa9255283e04d2083c5890aba4954a0f8109020e0fd40f6813583e604d20f6c3f5079e0232083c5890d7e190c1a9858f283e16242ae81090a821af492a829726de10f40238d7b048e0c2c0f381ed079e4aa4023869900fa0b2c083824b137e4d5c85680a9093d041e78d90451d6a4124588802f08ca041a21ed36f283e16242ae810924aa10f440dc5890aba49542c781b708920ddc23b90e5003e3cdc94243538b121574a0f81090a8e49542c7862926de206c1a9843d020a0ddc823443d9af60c2c208838b12190d4e14b80471af60c2c1e78e49061604240238353210a4aa469b887100fa3ebc948905b20c210f460e481b87ea011c6bd81ed0269202e01780371cb511a6232846920bd109e29d84268ffb3ac454585890b1e157472446cb8c9e145454593bc86af1b2c1ab8a2c8ff3019c6b847219aa201ac44a4529820a14a2106c029041a1abc8fb90cd1d85083635d92332332083233cc04717811976288851c861707bc07141e5a36a08bc340865d03ca17b432e8047045e1a0434f87db0ff220643f686790e420d2462f8ae518c650a45af41e58bda33246628ccb1856412c582804718ca0d2419e905106164bec17f81e48ff317b432e8047045e1a0434f87db276a20642b387ed0cf21c841a4833518b91c86614859b0b9919e60238c610692309a32ec22f0d0217b426a869f10261f7c32e8cc11602331ca1490cb16f21874290926f120618da32ec22f0d02011c2f684d50d3e204c3ef95d90c4e2c0c661938b16f619741a48c288cbb1d742b38335197908be1178cb70ff22bec1178cb7008e1c841a1835b0cf232d42f3865d0a5216fc65d430b8c4e1834185472198422bec1178cb70cf232d42f3865d008e316c1a4903c8cf319740238c5b15f608bc65b86790e422ce45ea81fd06960d6c7f94679808e316c57d822f196e2dd41a082ab0cf22f546bf8c208cf31ff40238c5b15f608bc65b947d0f0e52cc92386788ffb011c405465d845e21b40238c5b00660c8465d807d0d3e204483d8cb70ffa19748e847fd845e32dc3fcc62719711d7e19080328cf319e465d4727869e325a2f0c34f0e4d08be3fe87f9196a17843128cb9100e32ec33b81050ebe14a434f81df1026456ca57822f1faa202e32e8c5a8ffb2dd43fc8cb515f6078c3fe8cbb100f1a2c3c0d4b30f011ff63fc875f19691fe63fc8693008e2bec62d953b16ea0aaca598cbb00fa038c0ef87bb03ee357499a47f9aa762f542f08683197218945ba8c2103fe0d3c91e475f9972165c306875b820a4eb22f0c5e10ff2011c04f8cba8bc332e41658693008e316c57d94b3197604143588677102620743ef87890bc232d4a14932316ea077c30e82e30ebe1d6a2f0c693008e316c57d859d2a76038c2f08b7503be07dca2f47f98d161e0601986a88ebf30848f593fd24911d6e47b85e10eb629b232ec34918410de6335865d06f11d36632834918551a9630c863b08e64b6498790ab25cd1a8e30c90aa8bbb011c19345b38182017a2d1caf506922b8a2a0c0cd27fd135666486271995049e2708126899f0d04a1f4113820a116434981128847158445394e7099e12544c2411381fe108c22c85610b521a64b12953d0226170c71e86cc82271a6407f84592c4a54f40ef82cb2506079c089809520e60e74a7384ed0a4219b42c985a28847186c98884d50cce164c33086691c4a4a0c87f8edf09da4d341ce85410846077c2d1c5b30d4515062d48d3d1c21135629084d5176a116226ac61b0ac2123c2499457245a11648398209219a4b04a3544bf948625445558a17153207f40878f7a894308c484e90d9295d111e3068671233e4f943cc839d03be1fdc9294443877e076a086c50902190cbe3cf82251a910be6339941c85af0f048b8425d8ce2185c3ef87550f3e) (q (ReplayFast.packedGroup 6 0x3fbc7fc80031ffa119442280b71d423f247e78b2104a61b9414191cf2002480403c827d1fed017628c805c80ff039c27093a080bb01fc78280030136026402e409b816e3fe442280031ffa119403f8f0501363ecc0bf812b1fea003c2b784d102fa3ddc07393a082ff1f543d5848282fb000c7fe80a70c5104ae21f80fda98e352a04dc0031ffa06040d2800f016e028c04d81ad1d12360cb0d80e7024a03362708ffa8137000c7fe8ff9108a555c398407f9ff2000c7fe8465001e02dc05180cf019a3a247f78fb3009a060404d80fd1fe60d9c140929d0e521f44413856f00fe3e7a07ec0e723a9026e0668fb3016e3ddc6c188a10e5a47a40d84003801e211405b800301363ecc0be812b1fea3a240e782b501f904ae0958e8882fb05fc0be8ff321d63dda095c09b1f66073c0958f7702fa4e640dc8ffa8257003c00180a301ce0b2c09541cf8136000c00786690cbe028c6ef8d9d1b05026e001800f0cd2197c0518ddf1d12026c05080a7014a46f47f780a31bca3c1474488451002003c052813b848e094c1268fc91fd6073c11f409b9b3a161409b40039ff2134404d8ff502763a24b4786e30dd246843c5872f09b613a47fd8f7700063b947f98f9f2d22062479c850d1f661c5428c853b070a3fda09dce89013b136c27481368137134409d809d01364e642748ffb1eee3a2409b800f0cbe19ac42280b7014e028c05280a11d120c347d98de5237a3c147f788d1005e3d8c5bf80db048e09347cf85391fd50c3674481b989ba06c674488451fba16cc78280cf11a104ee09d84db1ff504ee1f9800f09da3a2409d813f026e04f47d9830d08763ce209dc3f3001e3a2409d8f77061a44f209dcff9000606c438b400383723ecc0be84d1108a02dc57987ff05ce000c1ad8365027506e6268800f108a029c05180a51bca3c147ee86e323421b5c7bb8ee51f3e33440dc93d28daf003c18680e71b010fce05380a501423fcc1f98f050dae3ecc8de8fef0502136c7fd86e1031213a47bb46e19d1200bc0268063001e211405b877d1c161b8c7508fdd027a0b6479c46d79fe63a240bf83f31e0a211401784db1ff615066e484dd8dd21cbc28643f3908a3fe405b80cf019a3a247f78fb306ce05fc26d8ffb027600042a0413b827e37046e4400f9ff2003c26e8f0502763fd436b83f31bbe119c23190011fee138c273844b25b50fce26e8f0507e63fec74480cd1f6604fc7fc88e500061b5c26884dd1e0a03347d980cf1d120fcc7fd800f108a02dc2748f7711a205f47b146d789ba3c141f980cd001e32cca774541809a4b1c2a041b18f5a4d9209dc3f31ff63a2426e8f05019a3ecc09f8ff9019e3fbc0078845073a03f437486ed0e5e1eb409d8ff70e0a026c0d8836506ce3fcca87936b08221c0a26ec6d70142029c00780a509ba3ecc8de8fef1d12211437088c9048e094c12688251f911b860078e8907e63fec0518137027a3ce42748e448daf003c7fc842f086610fc7fb917b1fe917de6ef86c089bb3a2401783f31ff6003c4228ff91b9204fc37286e9239e1cbc05d8f9f0dae3fd426e842f086617da36bce8907e63fec01788451b921b948e78d4b1ff112163d684848c2f3e7c2fbd6491fed137605b807688d73ecc26e8e8887e713b40078565108a3fe49cc84db1fea3ffc2358f05019e033474488d11fde3ecc6ec86eb07e61b5c3f78ff7100a53f42e486e10bed11ae00793991fea136c4228ff9016e10fc2358fef01a23a2430b882320021e9ca7e890b1fed1e9e7fa8ff9087e003c42280b71bbe36e485c86f9916a3fda30bcfb30f521e9c8f491cf0fb2185a235c00f00e60a94b30429da3d2210a13ec42f087e3fd41c691e0847b09f4295407f89a25582007cff91ffa1194007823d1fee0e4c1538f05019e3a247f7828304fa1c148008feb0f5247848f4807f08960a747fa8ea108d50a9e7fe8ff908ca0a9c37c87ad0e090a9e7fe800f1d1208f47fb80991ff2119442280b7054e3fbc0688fb3109e3ce409c9006854f0e4c42282830e0a40043d491e123d210bc7e782a703f5213e7fc8465108a02dc6c287d99f6600bc42280a3109e3f7211ecff908ca211405187d90f521e9c8f491cf047a3fbc06780d11e0a3ecc7448433267a00bc7ee8f39109f37246c18ffb09c2391211ec845050209f47f9823d1e0a3a24421d0131f9d08f67f58ff91d123ffc7708fc904ca08f23ecc8451ff202dc23e84331e0a033c8e68fee801f3fe47fe846500ba3c1406687051d1201347d98ff908ca211405b87a5001e209c09f8d831f3e36dc7fd400f809a1ea43d291e9001e000402d4705908a3fe405b848280bb3fe47fe8465108a02dc053806300ba3ddc027818b0efa1c143d287d908fa10bc21f84331fea3fdc86785190ade18a626884d31bc63fea02ecff91ffa119442280b7014e029405088431f66559c7448fef005e18a4b60805c8c5318a4744484380c63fe47fe846510861344428884f001d21464228ff9016e029c37187a508fa10fc7fa8de31ff63a240178da290873ff40c080631ff2119442280b7109e1df4a5e87a50a3211f421784331085213e0268e888807100c7ff48459ff23ffc2038e889087433c7fb440988123ffa412ce011fd5206e4648039048e09347e487a3853a3faa26ecd83027213749058f38832f14ec0cb4629a026) (ReplayFast.packedGroup 6 0x1ba401c405f80ea017c74440759ffa01d49f783f50e061344237842f08963fe478280bf08ca01fc0668f7680ff018c0078f39000e000c06b818b1c2a44fc13d870f210a473c99e8fb280eb3a2402f83f5071a11bc8f3870280bf0fd4b3b84091ff5016e0078f3901b21b8c3728149239e053c0018187030a3ff47f984712576471c03a4059880e3622017c09100fa23444b4400f813a00bc0078ff500b63ddc06e8ff900fe017c744805914163c1202fc559101e131c9c795f70b1e067c895405b9ff23a2402d80df1f3e003c7fa80071bbe02dcb4784670dc640048d08dbb09a23b9202dc00f1fea02740018ddf1ff201fc7448059094e3c1201ccfdd1d11003e7448ff900723c140078059085e10cc9f78ff680b3001c0178ffb080a3f7437687ad0dd21cbc37291cf0172027423e846508ce118c7fe90011fee4d1c038881b1f3e3fbc05d805d1f6500e60178ffb013a001c7fc8e89018a101402d87a923d24c1402f8fc918862342007c38b005e3fec04e80070006035406e80df1eee3e7c0c180391e0a1bd47fc8059001e045438b87ad1d12016e04e8ff900061bd40178ffb018a10140764059800e000c6ef83f51d123ffc06280ed0f5247a402f80592a5900e606e8f7701be03f47cf402f813a377c095802f00b63fd402484c3071600e441795e901c2156c30f8eeb2d5616749e1405b9ff200bc74480b708ca118c7fe96771fed00be04e8e8902563c1401780b9000e0fd4207805b1ff23fd4376807f090904ae001809d0dea156ca328ddf214502de04e800700fe5a3c6af824e813b001c05b8f0502d2059c7d98f9f02f602747fa8ff9019206b4093c72d23d2040eb478e88813b3a2405b8f0502d23ecc0b38f9f02f6001c7fc80c9035a1cb48f480031bbe02749828fc910525472076c42f08961be204ec09d1ff102de0768ff51d1202dc7d981031f3e01b47fc80a507ea10141c58ffb24ca374a052c0b9000e3f7405286e91ffa1cbc93040759fd601d47f74103816e01cc2ae93ce816f3a2401780ed1fea001c0b18f9f01fa3ddc21d95f728023fe405b80cd01b610bc219909f1fed03367fc8e89080a033207ece891ff23ffc0c1802f0172001c20380db1fba10bc21986e30dda3fdc0a487ad2c9a146470192e681db3a240038d911ff1036e7ee80b91b1902960648007005e3f7437286e9239e1cbc03b919d017610bc30b405991c620a402c407f800610bc21f86f51e09013e30c943d08f24a7c7a54039a4da0124417838b20d24262007c4d109a60fac23a8ffc800f3fe4003800f1f66013c79c870b2286188c74480391bbe01fc22686c080ff450c194870a809f3a2401c8ff507f603140078fb3025e04f47bb8ffb09c24e84ab080271f3e013c6ca94fd2c863ff47fb90010a4e10c41c294f51045013e0078fb31d1204bc7bb8191027a3fec270812900723fd403f93a1009e377c33e800700d6000c1f0859f1b72026e8e38640809f55847cf87031ab63fdc23a8ffd0a4e055a01cc007001e3ecc6ef838b00723ce4097813d1eee3fec0c884e1081e4e6409495610cfa1c0c9b68ffd1f3e15147fb85271ffe01f420386a9197d00e6385845108a61b02003c00f1f6600e47fa80071eee013c05480b103263a2409b812f1e720124261838b081e378c51d90c907da13642ce8630809f001c02781371d11013e04d80071eee013c78280bf001e3ecc0018ddf1d1204bc79c917f1fe603b40e0931d02d616147cf86c11ffa036c05240ed801e3ecc01c8ff50136001c7bb8e89025e3ce48bf84c30092377c2c390770d82040c6b585bd04d6170a052c4651b563fac14882630481001e0078fb3014a57dc79c8f052ac23e7c0c8812501aa00e47fa8007081e03b2003cd4f0e063ff40038ff6814b003c7d98191014a45b479c84e101d9029604d800f1f6645fc0528f390d86003c7d98191103e01fc076cffb027a3a2205bcddf016d029601c8ff50136003c7d98ddf1ffe051405280b7871e0e44ab940a5809245fc18d409d880e3ffa04dcfff1d123fbc782800f1f6654b404d840710861bb43d6809d0b0a3ff423291cc813b1ab40828b04813700e47fa8f051d1254b4017840f1d12003c7d98ffb026e04f40768f391ffa0274afb4099817e026201cc03907f63a2201ccf05087e0e740078fb3007202948bf809a814b003c7d9805d087e02fc07e409b9fe601b403780711f3e3fac22b8331119900e67448fef1e0a0a7421f86f30f5207ec01c902f048e09347e487a3200101e69d08f7680bb119c23290011f963ff2007c00f1d1100ee21f803a801f069409c813f1b063ce47fd80dd08d63ff400784e1024e0494ab085eb01623e7c69c94fd1fea3fdc2938ee31ff1003e0d2813f1ff604e479c8d8301ba0b2c09340038146003c02e80b701363c1474480cf1fde000c7fe805d1f663fe442280a51fd601e41328ea12d5a16ca052c04d00ce08f203cc00f014a01e205bc2cb0b89026e00182a68133531c03b405d801e029c05180a51bca03447828fef0276017203cc1d9047d017604c86f3014602940538de51e0a3a24017805d1ff202dc6df920100f23fd47fb842f25cd026604c8f39014602940538de51e0a3a24007884523d23f74097813d1eee01fc7fd409980ba000c7fe800f0e2a3e7c0c382d9014602940538de51e0a018c744802f01a2))))) (q (q (q (ReplayFast.packedGroup 6 0x14840268047013e0b2c185809b2212389c30c86c10116190a04dc5211201005e02681db002e013c05786192c8a011c1e2838128e6163c2768b8514ee2a84542942d1521022eacb969e80f356542e0404d815e013c00b83f52306186431d829700f24afc05c851505e6022c026858d0d7a142404d80bb1d66285c4a8822704423e2c7ed8003033a049407380e90baa481a05dc0af009e005c1fa91830c3218ec14b8079257e02e428a82f30116013428491ee813747bc824404d81c604148d690451d6a40747de8f1b209203249d1804d00ce11940c087a90f4a1df48f48131050e3f74001903d022e0c3c89c4079802e02bc30c80b90a2a4afc8c1804f00f2112415f81e9195607bc37a95c280f3005c057858d0a8e1af430c80b90a12145427692bf23060a9446c863b009e01e419395a322ee565c16594890b3a4cd420d8e2703be0b6c0f5811d01760e74243934303ee026c08281bf0f7624e204dc80d28e6488c54840798c32005c05c8515015e013c46c92bf09da14242c685470d7a18ec18f8a8d13e601e407882e301362ab44a88a991542290c3df8a84813713b408286770d3a204c91d810509da026c99a839d020a1b14256922519a64a4204dc0f100fe12cc34b85bb1b3a19b40df8ed9128d01e6027918306e21a94057801707ea4afc045807901c646b416d8ff1013501e6057804f002e0fd48c192bf0c3202e428a85090c760c7c2a786a500f20b6c850948923de12fa03cc08b000a01e405f91ef1cb2088479e40bf9ebe3d6c7ac843316c9026e0718105235a3cc472d8f5f1eb63d147a8804d050e14aa03cc08b000a285c0828e5b1ebe3d6c7ac880b08d24bba00bc079002e186405f809b0c3202c456f409b80f2026c3bd9182813750f403c809b23ca066c259804f2936005ca778d5100260b44a44819f015e455c2c0837d0e220b6c02289508137041404d953e817f53bc8594079809e526c00b80790aee5ad203cc691266a1674a44804f0c3201e41f180bf24fa576c90740bf8096327a00bd24f009e526c05f864f018a011c0ed86192b46005cb57863c802f008c00b933500f222441e88ce5013d031630c863b07c65aba05fc0ad015215fa04dc6252879013e05787c10136193ca85875f009d026e057809b03b6110c0888f0300fd026e05787c10ab6186405f948921561b0447e86630cc2199421e81ed1012026a05fc0af0f82186485584211886190a05dc61906bd02de1188352815f186405d8587248a02bc05f86c11a6e02da05fc0af0c3202ec321858706ea1b0405bc6a5002502be30c80bb0c7649143218587015e02fc87681bd0d82310c05b94d0817f10f498540bb8c3202ec2c18deb0c8618ec03895d71b7902ee30c80b9820e18ea05bd17f002611ccb3940af815e564c30c8dff0c9e145432d8780816b166c30786030b9902be8c18b4106ee034430c953d2b7a0704a0a8195015e10f413040af8c32507ca4c8040814b2d741a48b6e813b06ac1ea409b8c36116c8db80cf2b8902661508c02810f04148d9407f8c324c3c1cb924080f311dca444075ab2245dc6cb405f9cf612e202ecb390005016e95a93210096350a02cceb90f1a3f0201ec3490fb500ee18f96250f2a05a419c40378b36189c00840318fc24ddca4e853e805f156c2ae81088023184411882c70bc1003ea44857c800f0ac43c78007001e3b3c1118fe8801f08a41128e84800f40d475482271fad000e7fc8fff001e3ce4744803100063fdc0038463018a0162001c011007a00dc01784db005e000c7d9800f1e7245f4867924d0a323e7c4458e88805f000c7d98ff90192001c7fe8181035a00ec7fa8007024d000e01d8ff5006e01c400380031ff2016c744804d018a5a3c371814900be11bc1c994fd0e063ffc0178f7700ba02d4124908502f2064c7fe8f9f24263fcc2328827069a054428c842c80bb000c0038071006e3fe402d846f29fa1c0c7ff802f1eee00ec7fa8e892d1e47a40578ff91d120314026800300ea3fcc0c495dd00ba365c9968fea80eb0a8c04d402f832204a437d8515005d017e0078f3901aa035c03c405b80763fd4003805b0dc6040a02dc0372342136c03f8ffc80230044782403981ca4e8201bc039006e3ff201cc03900223c1401ec44f089a17da01cc039003a523201cc03b1fea14dc238800f1e7200e47cf80d900223c147fd80070006377c0438d3b0e0e052401e8fb302da10ac0aa839b0a32053c0c181851eee3fcc1888388807b003c79c8ffb00723e7c06c817b0e7e3fe201dc01100ea3c1201ccff91ff6004478280371ffa11c429d92e91fea003c79c84ab007a00e47bb917902ca04b47d94039806e065c7fe40379ff6003c79c8e890062001cb5e8ff880233fe405f800f1e7200dc00380391ff6016c7fa83f70956352c01d86f3002203ca02dc0391ff63fe40078f39006e016c7fb843308c6100c04c405b80723fec7fc800f1e7200dc003805b1ffa119404e405b80be3fe402d8fb3014a3a2202dc05f07163a24038800f1e7200dc0038fdd01b610bc86784270a32016c7cf409d91ca3a2201ccff9001e3ce401b80071d1236447fa884501b610cc7fb80390123103c381407f801e3ce400384d109c25a647bb40758006112c6f08071071a072c9014039881e13440078f39000e017cb3b84e11ffa3ddc0c5913f218e) (ReplayFast.packedGroup 6 0x48bc1ce819f2a6225020c7d52721f622e40cf40bd817a0446088801713b5044627686770d3226fca938087073a104205ec11109da58ac05e411183560674088854b031e13b405e819509f2336493a839d035b19dc0434195820a274c4e6867b032a46ca0d5c18f09da02f40ca80bd031e0674815819f0a0213d435992cd0226279a0cfc0b509f208ba0cec18f09da02f40ce902b0552146a0cec18f09da02f415481110a9623a20cac39d24e904460ca84ed017a041433b869f10261f7c408818f0a8e19bc0cb811126460b1470b41979a1a13e44f74195831e02f424b8d0b09f227b20c7c9e30a9608440c785470d32276c4df81918c3e0efc9e38454831f549c082818f095254c20c7c18f0322075c678419189f2462c4f1418f817a13b40c7808301ed063e0c78b8d0cee0a3a0c7c4ed0cf6021c1ce8972817b13b40c780bd03220654278867b151e021c1ce869912e612920c8c0bd031e13b4082819109f219ec34f88130fbe253c0439323073a077c4b981088323063c549854b14f60abc12140bd831e13b40c8819515262a542a580bd14f506563c18a868323063c27684f912960b942a58945129a02f62fa8359245e125405e418f848613b40c884f90cf6063c9c7839d0782253c043894c831f063c0ca80170e19063e0c7819589da074a0c8c4ed16d6005c54a81d3031f1acc0848b1903be165c3ad41898ab249f446c83230c9a143c100849104650386190940d01c1061e19e914e830b4a0c0e3417f83c617cc3c287870fbe1d04aba8efc82f305e40858187132e04dc4d381852226260c027817e830b061c4cb818502162edc8df89a70d6e05e428885150a16267405a899f0ebe13bc47892631345061e08580db252e042a0c2c10b030a53cc0a8c51502a1061605a81790216005c4d1818513360e944d3919f0a9a267432e893e830b05e413741838a1e0aca0bfc711134905e60bc8137021617cc2f380b529e626920bec2cb063e588c34985c30626561a0bdd679026d042e0858179802e268a085c9a9021624fc08286b11026456c3ef867702f225b406a89a682f326a409b81050d62204c3ef9679134d042e49f89a9020a266c4d486b110261f7c33b89a7264642348d981df021626720b6c6130fbe15341d485af1db505ae03e869e82af0deca3e40b5938e02d431296bb02ad058635791952649055e05a862502ae50f40664157808e25c409b81e3135626640a4c611016d02d64a180b5008e26ac4cc83490c3a4bd44e093550e021d8489382a31ed21a840a493d308561fea05ac047026e005c05a8971019a26ac15584a11331052604185630c6a18cc13c8aaf08be36f2018c5110ab204dc8898149019e14745ac8a0121762834018875f09ee541a0a4c1490a22054632792970ff9053e07f90da8293144434587490d5614743af90bb16b104de09b8149026e25a449c801712c61164068881d0f12052c4ac8957029b4e941529248829743d418f88f08293005c4b1895b0c2625a433b893912ce04142cb875b2366077c1ce92b90d9d04de49c801712c615740a4868b0d1a23f44b2895f026e255a0a4d40d01ca1aa209fc0d7253d04ee7cd8d6f24ea03fc16a81c4826f18744a989670b5217242688135006e255209ac3210b7d04c6287814a825b152c1b5412b8d5e0ada094d4f30d95049e2a68160823b373c3024107820e5a8208bc5492ba1045690c87650d5e57243b080272b1202cc053818f002652ec38091c30299044630682c28207186c4b540fd83e607aa07bc61b10a503ce05085d881b714540234037867e00da06bc32129e60382067c04715ca1c6406d8047140e035c56980cf296e03b41ad80e6819f011c572833d002e033406d8af7019e077c57c8793160503b639e8daf00660ab2073c6af041a573a06dc0d7140e011c87a88f10ec20c841ad40cf808e2b9450380d71afa04d40678f9321e9033e00b8a0701ae35f4561804715ca033406d8af70c26039c58180cf25ea187455983410d721de49998ad2819f005c0668af70c262c0c06b804715ca35f409a841922ba033c58040e7940e035c2a687c715f1036e50380d70ce219cc0668af901b62172072c32101c3193c01940dd9ab2036e1908d410065035e5038b03160a0414023809f01ae077c06888130fbe4c8c0ed80cc81af035c5818b05020a038c066867723660e7495c83a281af011c06b8a0681b3005c06640d7960a035c0a180cd08b201f4041867726560e748d98b0281af2b94582889b113a2acc1a0861b002e033422c807d01a22044a8e907b0dfa2b4c581803d23224c4c316852a81ab18343a740d180fa1ac2066cc25008e2bfc62f8349019a33142e9867700fa1a7c01e881d0c4a1e24924947d054a12045bb40cd819a033e3278806819b011c62f8349019a52cc5ec861d067a2bfc66090d71afe1b7c152883d28c64742066c04718be2bfc5bb8d2b0f0a48e406694b317b103369998cc28193183c93540c58c3203da05fc6b11026492c19586d081773e14753812f1e9102e6a3e8341271a1e1205ac9c303c625c2057d0fd0fb9026604c8b48813703e408081eb1635022e2cb8a7080b7173c3f4931e802f18648558016809f189c6d888392795013633f86270169005e30c8017009e013404587110a22016a045c0170c32193c0268832802f013c00b8619020a)) (q (ReplayFast.packedGroup 6 0x18c03386af1b4a00146b180f91ad100166d2916f0d5e020c90c80052b1a091400980b3085500166d2806900ce37d438f91c31bf50006034806300ce00046d2921b1ac637d490c91c3257d0006054951d011e186c00080050a161d7c6b282de800b0004a8e860b00ca019c28e8129012e0014005818f04ce3e947d183ff1cd9002e2ae8164800b5474000860b0a3a04a400b80970aba018c0338177000a06ec005807502561c440a283d9113e229445485e50099025e04b83ce811f02a4000855d29e6145487a81912926023c09e816582ca164209ec55d292601a4031806702ee00140dd81951e1a391c90e8075027a3c1c789821d1081023e28a808e832b01a40318f1f011f59242c4400b811e002c03180671c823c3c3848f0a831f023c005806500d2063a0c8c5150821063e7d68e6f1e561c247d540978b7a193c3af8d7280031574000809702c6164495f850b100e38220a2c06900c6019c9f78f0d1c8e0ec410e8f06825701a403193ef1e2504a6031806711be22cc06788f511de0d0415585ab05f1025e87a809721ea1574000951d0256142c3af806500ce04a41338fa0825301940348fa6800304a428a855d07ea03d4095809702c6162c000853b05ed04ae3858590812f4fbc77f40018002025c03480631e3e3c042a08e46815302a406dc0db252d03e69ea812a81574e6c6d240a9911e03e4054855d037a01a4031811d09462454484893501561534307879d088a0ea495f892903424c2c145912f1b4903e649a88bd115a047448a80ab0fba06f400b892903c64cdc0d789088157019403487c30fe2379c6fe89230d4624a2054d221054a02a445e8935115a02ac00b892881571844031806703c637f486c8256815306f46e540a18c3618fa038c017101e140c88180a10ede507c4048070814349f4007880f289601c60048289216d01be650800f261634d2036d009200a1004746406bab92516a007c80f078214140048747001e4a6c32780a10152070400f8123064e0a6442b815d1099003e007800903ce203c1d98d2f099611240358326801f203c1e183b3001201b4aa4800900da203c1d9800f1a5d01b605080ab04e21dfc94d9358801f1d1c6b380090042003c03686f523460f8c97593b080db008400780090a0a0d447e6832680d71a3488f400f82024cc416e4009891e1a541658009001e359c282880f076601ac33086af195a427c00983e30d2a44d4455811f032d01ae00482cb032a003c4078695091e0f8c5d8400f801e00240ca819105961a54247806b1762203a035c5ed0a41003e2ac82cb001e0024247804700de133436d82db00d601c49348e7b1ba201b2037c00f0012123c0ca9443008e0b2c71c83d324fa130c36d80ff24d2040a007c00911e20b6c93e400980121d1c004800f2c4614146b382cb091e03e426392930766366c0c792c9028a01bc2d28b98831f1a5435d86af008215c4a33823b00263da418084ea828b359c0ca82cb0d2a123c964861d031d03e6004800f1ace1a5424786bf0d7a0512007c5051ace06541658695091e535407c8b2d1c0e539c35f86bd0786003c3bf9491031d002616582e30c3a0b2c04a8008833b417483183fb1d9900260ce8009101d067e76186ee80131dfc0ca82cb091e130c727838b0aca11d4abe83d300de1684ac4800904e60a6c0d08abe80df123c0378722833b1dfc1658695091e047c40784c30092065c4158723005647d413b841f2afa163a0cbc6af219a065a0a2c1450081065e4789159002506561659165059610f4964862103de1dfc18441918a0e1a54353418f8b4e27440a2c01b0c0d03e61d98b2c801f0f8c037826d27362214007806f004e006400f80250b761e42037c06f023e1a5424d84eb003e00941ef83e305a6009c69780f9001e28c40a289f924dd051601395890ad903e616d88f1053d01be013801701f228ea036c14500e201bc0368347108e410a093c5950bce102a088c21301664e1a06fd59b271209ca05fc41d0ca2049a05ec6632ce62352043c01701be02fc08880bd020a021c3688941033e0abc0c74087817e25040cf811109da021c626902b01fe108c0c681852506079c7314087817e25040cf8111010e06440db81bd19f60c8c8f293b08323250446c819e831f0d1430784f919ad037e08884ed21f6067c05f81950782235424a849301c6063c27c80de831f215484a40df9236425205fc111017a041406f90fb033e02fc0c784f90da2184c1578cd8831f04143688613055e274a05fc0df21f6067c0438197022202f408286b5031e13e424689e90eba02fc4d3418f8d6a13b408286b110261f7c09d8a9681bf044404381ad09da0e741cf8973033e0e9411c4087810e06440c782110c1e154435780bd09da041435886d110261f7c00b859113b616247ce908d264615940ef93b5021218940de864118220ae49ab40878322063c2769269114e4e3c1ce868501be06740cf8677010e250407183bb21290676276823716d50646276952721f606440cf41959a1e13e44fa4191ac562daa0c7c4ed031e04140ca85550d3226fc0ce819113b506760ce8677017a13b4082815d0c1a165c3588ddd211e20640ef81ab274a0ccc4bd41abac4612620cec6770d3202f427681051ce61ac44d888130fbe456c00b89db0c1a1d3c0619518832b13b4248938f1172) (q (ReplayFast.packedGroup 6 0xe2c9b682cb0036008401280450cc2169471181d107de13141f68d571a7e384405380090abe186c8db4045804a0e2c9b682cb008a015427281970cd901566cc80b102490116012802100360e2c9b682cb008e011403683d5212a366c19085171e223a1c866805480db320c25b84c3219a19b416f805582c2308a022c02107160b2c023804500aa01b42b0910501fe13246cc950d076a0de2036c0471c921dc41f683eb1a6e02f439c40558716008402a404580da006c1c5936d05960a646ba8045064219b416d84bd2632076c1ea406d8042006c1c5936d0596011c04683ed07d608242688319063a02a403691d2811b0094010801b07164db4165804708de0ed4009831d062e0814104832107de002c96480e307a901b6012802100360e2c9b682cb07da0fac104949106320f54190800b1922038a02ac02500360274a3f4049a136008e0248d7d2a79007602a8029004e0b2c0118395003a0e4c03680130e460e5c24f83f10162029c6fb8dad0d1e011c04685170ab23be407f8d9280db01544c4839305960c0c17f8c231b59015607c80471a8a02344c480f906020bfc19082cb008e0b9c1da83ed07d6172426884d909b604a405495731b7201b448f812b00aa3e642008e6680ab046420080550316067208cc04715e23a640e4864126521ec4738405580a210040ce9065205211b46b0873b23e2431c3fc8055023104ae00082e720ae416475e90551f2a01f4146846d0442062c005805505d904a6046804701f20ed41f584d907da0b2c0948db90c820a549ac863a82531bc41fc852081f3023407c83eb01621c0c009898906424db428b81291b3a391422e412993120c8407c851707d602b4381801307de51a49b682cb008e0c742ef8209010656ca07cd36d0596023427084d9063a03e41f4958901bd03e626283ed002602cc36c40df8596138474385d72d0902ae175859d03e902a62e482e70e260584ac480530dce0c0437785ff04fe02a4465932923e6070c0e495cb03f102a60cc91f281374e1406f4097885a4e04214405b8c1a189c02d4095a64634745d1938b1651024e288929681070254839407f864a407c02e40798fc2558417e8f1080eb005c5c8406f85ae224404d83c11df501960878c0880c7187498a8093060e18ea005c065001626e4031895080cb019400b89f680cb002c4dc813702f226040f1814913f901863398d548017002c00b89f7089201944a8400b808e05e49c089f100de27dc3388951001601844f08981091627f40a5833f0b2e08544ca8683277659b2037c735278e0efc03f40698682049a033c5e70ca9018e1b2814313ee002c4f0806113aa0ea42a686130ce604dc4fe81790cea467c3c98349065d018625189b9010615b49958f270eca05e41a487608017158407f80610016020c4938175022a15b2005c0ff00c2086402389b910ae03144fb8137016a17cc4c0800b0fce05ec4fe406190ae03144fb80ff026e27543098063016a011c1d285f32a7a077c03390c32a2a0cd4030406780c6011c33a406390ae0314031804d9f3635bc16a804c80cb011c09b898113aa16a40f189fd00c615740de89e1266e1f943db950113d626f4065406393ee2544030c98113fa04dc0f1811d137205240bc404d812a38440f3818280171e246958178800b0e740c24001809a00040028365013e002c0328067000a00041b28061013d0136000800506ca027c026806500ce01860688813247201d2026c001000a0d9404f804d0fea491c068404d800200141b2809f00c60f640328067009a01a40688061102501a6000800506ca027c2ce948904160004082806900ce461c3529026809b00040028365013e0134325865302d6204c91c8017000a019c83788d2809b00040028365013e018c1ec806900ce1824312804d00de204c068406f800a01940338061a472231c469404d8c3600040028365013e1a4c030859d29124cd403c92d10772127402691ad0c81018e034806727810136000810500d2019c8669026800b00040028017020a0134031939d1189018e00280d100010136002804d000203441774005809a204c3ef923b22b6005c031938100de37f400082ef2c4a03c4b1181df082e01f435789050c2602fc0028911122607d41ec84911ddd01be91c800100ce234c03788c500fa0c7c0d9901c80c7204c91c800100c60bbc462806f11a5018e032806300ce0c7cb1281b31e123e840b38f6480df0194033833a800b0014000807d00c201940348063082e0c7c16596232c4a079c0ef89110b620f642c986930cda01bc7d38f1702ce056a002c005015501be3499539073200aa026c01711c2000404f88e7001703446f98dfc800302a4000886b009a217c031806710b20aac0058863069601bc35980b8801752cc005406f800202a4435804d10be01bc43c867310b20aac1a094410c222222037c0a9000221ac42c804d10be0aac00580670a22444c4318d5310cd0136026800b066a000443f80ab00ca01a46f3853110f221f42ac806e809b1f343bc804c811f19c44904075918e235a026c001015201940338867118e21aa005c88f0003000400587530fe2005c026400b8002002c45e80a911d6018c00b8929255e22b2005c00111b6002c3bb87f7028601364948dfd1269002e05488eb00ca019c46340018aba00043d0800580d2) (ReplayFast.packedGroup 6 0x8bc2ae8f6680a701b403492f501562f5c05486270b92033c00b80cd0bce165404d80ad0d6a19fc3f98869082a014c87a8bd08153172403480cf00da026c0548bda815b033c0558bdb0c4e166c034807900da005c97a80cd17ae179c96a8415088e2f42055c06d0b9201a404d80cf015307f4373951c80d3005c0678079019a02a4034800d167a179c0278b7a8153011c00b80cd16be01e40679341024d01e62a380790152011c0068b3d0ec60d6c5d940a985ce151c03680470d8202863b18f92811b165433f81fd0bce1c9c3b587ed0ba101e603c80cf002e03340468157001a2202046c00d0cf101e606780d927161d143ee90fd0e4e011c605406d80da1aec35f87a080db033c03c80cd008e4d0435f86bb00b243cc0468b5f18ae318c60594b303c601b41188bc123564a94b36408d8d7e1aec87980cf00f2033402393410c1602845b88b7b169a0d240548b730a9a0be41d48793011a1f8c11290ca81530164a5986bb01da287a050c6bf0d76016487980cf055602846148ca729660d240468a750a9a03b465840a1819e01e406681e30d7e1aec02c90f3008e4d04a59809d183a1e4c52380ed183d02760f18148811b01e40668671008e4d0430590970d722d7c6318759181501e635f86bb22ad01b60238c630b2e10bc2d486bf00b20e742928d350a2208bc388938f2bb20bd462e405f808e003404f4059801a005c2e940558c4a0282025c6c919250126012854916cd00be0d2854723f500b67c993548057145494b4025802e31e40128c7b005a31fc2f1802b0c3a01245e280d11026456c02581df005e0cd463e91370c1a501c44b8aea809700b463f8049178a034440987df002e31e40128c7b0bc64c8c63e4049805a31fc00b8c79008b0b9c22c402d935e005c63c802518f62ba42f3802b0c3a193c63a8335026a31dc5e296830ace07f4087900d26ee3df2015c01716c631e40128c7b15d24e2c3ee90fd005600345e28727181d00ae00b802b18fe00940a8402b98f22d8c30a802518f652d45744025802e31e409f8c7f15d219dc0128b63285231f2012c13f18fe005c63c8025001a1162012c33518ee187409f8c7f002e31e457485f10d62204483d863b0c4a51b41f18c74800300048b94023800252f200ac001002900766778b8b046230ca00dc899125e51f41e4400d803652cc0068a77004600740128521216e09bc00d81ef019a003405a8a6b251a29a2012c01b001a52cc03e8a768047005c00694b3003a077c00d80cd1a42008c00d875b0b2e29d2011c047008a033a006d4b3003a077c00d80b5019e0b2c02381db019a0034011802504de4d542ae857b29b200ac025802d11a20b6c4878f830eb6164c78880790a2e03aa016c02b0036033c00e94b303b60034011951d26aa43740239591254e371c1f5402b8036033c00e94b303b6003401180252a3a4d542e1826f0af6157406681df008e00b490b80492b4645dc31c80550d6236a401540558d2647e489687368093157446882db0d9900b6067804726aa0112012d4b303b6003403e801b019e008c066804726aa012a011c6af0a421b9c10f90cd033d0036a59801b008e003401188f0801b006ca5981db019a00740ef80b5019e0b2c02393550ada15742e186d50af6408407d8737036a06ec16f800d060a44b49a08045288a01f402f80bb055631649468c56803b00740129355004a35f400d856d021229da012cd7d1b36006c06780470436008e29091950ec201f43a6401d9afa006c00e865b0d2a1a4cac981e4803b00b4023801b019e0b2c17182b122ee454c18e8e450092086c6be95a1004652240ee94cd019a0074983804b06aa0422011c01b019e0b2c10d82b11afa011cacb847f09aa01f407186b1019a348440987df0ada07840118024805b35f46cd801b019e011c17f802d18ca2df4155874d00aa012c066861929123b52016cd9b05fe0c1400d80b5019e011c03e80e3019a00b414990ed026601640f18b5f06922d32016c01b01c6033416582e300fa14846cd8305016a033c0239341076215b4084857b1c22017c01681e3228604ca02fcb7129b62dca02ac3e72061012e2bc804598ca332c5be8149185500ae00d80cf008e309c6308d2b16f1009677e931f16f1008e31b938b0c4e2dea00fd4d305c500764158d2f0ead006e012801b003a0e2c9b682cb008e011400f80231cf6426c29a802a804700741c5804705964db400d8025004601b41f6801f008a0c7418b80df0bae57e42ef8321107e138c0258461234e0aeca9d805f0a0213ec424404b87160fb4023967d1aed008e00f838b008a4db41658047158e012c011401f871601149b682cb008e007c00c80551b325434a3480a7076a0c742eb953917ba0f546bb953b001a190202ac38b26da0b2c023805500db02cc1da83e9110d01561c580452a86006400f82cb07da16741db800901564aca022d36d0596011c4788161063a0ed41f683eb09a202a2012c01d07164db41658047004a011408f80e91b321c0c33683b50025011602a84e5032e55ca012c01d07160094a86946900aa16749379634804b138400e801b023e00941c583ed0b3a0b2c33386610bbe4db402380452226167433086670012534c5778049ab462ea2022d1130cc20b2c0238a3b234e54f2012c66107164db41658047015a0124862401b803a)))) (q (q (ReplayFast.packedGroup 6 0x364000803d2852020c05d8136807b005c00082470106037406840018002036404180d11026456c3ef807d0cee006c185800d007a035405d884b009a273c84689d8807b020c00d8c47017a27b2000cb55012a2d9c19e808300fa4644068881d0f12492406388b7102241ec9898181007a0a0c06c862b0036000400b80bc81b3036404180d1103a1e2404a8c8d18922e8c6958b2881bb20743c4809501c9036600d80d92d4a4d5206cc095191a187404180cf81a220743c480b7a836492204ac0b7019e020c17785c901a2204c3ef807d2c46077c04a803b0035033e2248083016e0bbc2d4801b008e03640678b2681b31a4c18f83e30e39033e04180b70cee2e84a148d1c816f005c6238083003627b405e8d18810702dc00d8083019e53b407f82ad2206108c28780cc819f020c5d28c4b067e005c68d8b2b03c602dc67186130ce21e643f184391a3e08c49d491ab086e096a066c00d0065020e00b80b70036033406c80831a0206147cd8d3f008e033a041c0b719c6153430e80d917fe0334041812118962cac05b8ce3002e346c309867101ba43847ea8751191d0376a7d82bd1faa47ac15840d9819a312c00d80b719c6005c68d86130ce20b2cb118e11191e53b419e8349212e0a947cb40cd9a3e02dc06694ed1a02077c6258ce3002e346c3098671266e1f8c16680d8819b079c00d8185019a0474067cb2b124a398c06740cd80362494026800c8107312c59580b719c6005c68d8613124a179c06681df03ce24443ee90fd0e4e2ffc165800d01ba020c7e340dd80362cac62580b719c6005c68d86130bce03340ef89110fba43f43938bff0fc619c4a7682cd191e0c7c1349624819b2cac05b8ce3002e346c3098671003603343ee87e321fa1c9c5ff82cb2c46384464794ed0599033600b8d1b1656179c2ca80b719c6006cb2c8d4d00a63e6c68040b7816e005c68d40b7803602dc06680dd01362e9206ecc4b019a323c05b8bff01ba07fc68f40dda4721e140ea8b2a819b312c05b8bff0036347c2cb84a3174a0cfc1d58010816f006c05b80cd09462e92066c01b0ac602dc68f861b0d82312c11880cc816f323c06e8ba50c2a312c5958d1f03c602da06ec01b015b018c9aa401b81ba02b40a8801a81bb02b4a79801a81b3112464740ad815a2a8200dc0ad001a011c00d8b2b019f177402c408f83c6566203fc6710c26023c84b925b21861b7c32982168037005c54d80dd141e033c029807f00360b944ec882113dd006e0238a61001a28f406e8a0f019e011c006805306962a241d384fd01b2151c9ba801b1f26428a00dc92f00360aac0bf840c81b301fc4108a9e819f014c00b85f3153502fe30c8817278e0efc8698fbb19e902b606780ad01b2003405f80e3278e0efc7dd90cd08ad02fe06c80d1103a1e24409800d015a033c03f80df01ca289ca1b8441017e2262072cb25188e2e7c6958c8881bf0364165800d015a033c18f96252c462d1c3eb8f2081b302b40ae8017188e0eac06c40bf819e19dc0ae800d017e50a454f40ad819e19dc05688c316b2005c2f794291dd102b6056807f1bb902b606780170159033e06780df0c1a2a7a067c0cf00fe1ccc2a380df01a2204c3ef807d0c3a1e840728a9f086a0d72072c10927063ba206fc30b1535033e185807f02ba2fec6238b2501563f140238d1701b2037cb3680cf1bba17bc1de885a81bf0d3c16387750ef2491c3b4883d1c5e08d41f18d0a81b32fec1a78528819f17e468c40bf879a230a03fc2fb017e283c5308a9b00fe2a840ae85f101a2588c40981df0fbe4c8c54f407f941e02fc125807f203e28f40fe8a9c817f0bec05f830b03de29846bc8aa0817f289c19f8a4e817b02f405d81050cee1a7c40e878900be337430780bf173e033c5fd803b191255dc19e81a50da2236456e40cf820a080c8408d0b07c612ea01dc2bd0c3a00ea05fccdd0c1e2c9408286770d3e20743c48813247234ac19f81ff19121b445fd8dcf15b902f605d81050cee1a7c40e8789102648e402f80bd019e2c9405f8d2b046207fc6448bfb21ea03360d981f8817f03345cf833d017d033e2b190cd1db903365cf8275017f128c64440bd8176005c54d40bb820a19dc34f881d0f12204c3ef8459264602ec0ef9623017a02fc5309249007a01561528054817f116408286770d3e204c3ef932303be588c40e878922b603540a694a6817b116408286770d3e204c3ef932303be588c05d91b3103a1e2402f81091f3602fc1d480bd18d502fe08286770d3e20743c48025017b4924a0c803c8177116433b81050d3e204c3ef932303be0b2c91d805f017604247cd82e301e230b405f8c368177116433b81050d3e204c3ef932303be588c2cb915b149e03545aa94a7045a2b6a05ac99314fd02b643285db0c2a2e0a055c2e7013d02a619a861d2a3a55943e240a180de003204dcbcf0059018e357806280f30cf447f406d94ce23b407f850f0262086421140598016014c0068057179e0d6c755405380f2016494f806d00a629ca03cc0e500b101b6006804700da0284a8e40698ce218542674053808e014c00680690fd6005c06680cf0bce01e46d88a3480f3014c53a406980a621c400b80cd0ce2003403480790b9201b43cf91190c1a2f6c067809b03fa1b9c8444053801a01b402c92f501562f5c02985650ace) (q (ReplayFast.packedGroup 6 0x2f601a80b500fa042405dc61d0a42547205ac45900fa09ba055c449006b00d417785a90043017cb119625082e0c7c9cb90dd0b8607d402480210aca147c1a1831b05c102a60ef962280ef14f40004049863e4e541918f36808b4d7c0004035806a02ec05a80ab008a19bc054861b00ee38ac3cf90ab009101de054861b017602d422c80ab008a19bc03b90ab0f3e00bc45840a988b20b2c05d80b500fa02ac02285a919ce02a40178b4f02da2d4205dc0b508b2034440e878910321d0c03e80ab0eaa1f7c02286150aba017c16580bb0152030c05e967903c651f49c5836f05564abc1158343034a097403981f70b1a53fc6758dd524165a1205ec02f2b4902ee30a807d0c3615b485580010176432c77e80a7163902ee1ce91d71b4d02d605c85a9014502ae40980d108b102a62d4805f020a027c06882cb10261f7c047802502da2b9c5b0967918e1028e02f808fa506017203bc60d0c2a01142d4845901a2204483d807d0c16157497a800112322d6c02f91911e2a0694a7f8b9a806b017c01a82af0b5201dc30980b480ef19bc022815d00fa034492388130fbe00d402f82af00ee04240ef85b7015228240518349149101de50e8a05106e296c0548efc806b057406888130fbe01f401a8a1d140a59e4532403582ba0b2c068881120f6204c03e80ab008a00d450d8a2323224c4c0b681a50aca1f04510403582ba034440e878910321d0c40987550fbe01f430a80bb03c63bf4a3e938b06de0aac04792af0b62097412a822b006a030403b8599050e1bdc10340bb8c2a0574501802f80fa0d2401740b9855e017a054c39d074a57bc02993910001029e2a48732808b01140688813059601f405386b70d6a1a644068c1102da16e405c84ff015238644eb839d0c36362c20992cb16d902a60538c110d3202e427f880d008a034440982cb00fa05b42dc85630cee48ec3ef86b701520b8c1c180f101ea44742578001090e1abcaf187248173042c8df8ad08153077c9918b6c808b01141b040a78cee017c287810500be1ad434f88130fbe04ec40640a3808a16e42f880a3005e182c0f880d10fb620743128789222d00be8b486d1005e1d72051cb610cee50a463840958c26109202ec50f00b9020e5c780251de246ba027c2bd23ed00f62ae82bd23ee1e8201dcaa7007a32540239501007a013c601803b154d013e62882c7069e013c68880011e4a002a027c04f154d01c6b11831f2c4a0b2c18985ea807b2a9c1b2803c80d31de4430404f809e00f601e8c50809f4f9c357804e8077325401d8c950aba01a4a8e88fd0ee60c7c33291551be101a635d8c95009f15b40278c5080774f9c01d80470aca043451c403b98a204742518d0500023494674812d0f9620ec868803b180500f677b803c809f01a46928bab04620cfc67491b10146054c16880011562051c0274069837a24ac03480a701e60c7ca724069837a24ac12893950ae643945e187210c81017607f9275031a539c21180ef0b9637b201ecc9516620cf4692803d00021abc9f3856d175646a467482ab28fa05249f0878903be300c03082cb1c22341201ec55d192a0cf428c805d028e01a40568ce900ea2ac401e878506d20a94054403d8a96349464a833d22b61e7c322803d019101a66928b3117561dcc8d482ab28fa05249f080b90f0a077c601807324720b2c0b988611c2206943248d050a920db202ecd25192a2cc402e8bab2b764434a3e405d8a32349464a833d015a00f467480751562013e2a5852e809b0694a7f800c807b14643b9803d0ee632541a4800d06b61d849aa8aa6807b00f434093e907c6344201ec61d0002325401e8d111472506c749403d9a4a32541a4833d00e21424682900b0a9200f403a876d0aba2a9a01ec349067a156c479876d034a17e4a7b403198120d3c62a402d952a29441018a3e8047290c3448a988037011c04f4001802e00040188023191201345e4802d00a626cc01e8025074e13f400d83cf18260d6c1a7904d0a16013a00dc031004601345e4801b0c36304c1ad834f0ec2424a01ec04d005a000400d803d01fe03b43af866505bd013e0118031136600b4029800100361d7c576925d00ae4c34012403d80021cf400d4031808e00b60008387002e0004a7980230a2a4a5c6458c8100361574016911315da2f242f381fd00ba26cc707810f29e6503432c81111ef900b6011800100563222011c031002e0134011836500362fec1a5802d0046345c592804d17f60d945cf94ab055635fc6234023807a008c0268bb8807b0004a598023007a2b245a181e302922ff201ec001296600f2026d4b3000100f61a48365005a006a011c34b05ce0d9400d802d004500c609f8000804700040118ab7174600c409f8ba08063179c027402380460d2c173836500621d142a38001027e00f4000801b029e2642018c0230a8e00041a582e706ca00f48af8031162d00f67c990f280470d2c3388023009a25e42678136804700041a586830ce2006c01e83410c2a01a404191cb28821e5c41888a3034a06a40d3856505061ecc236855d0f8253c42c580231616014c28890d5162d00f600d800105ce2adc2ae8ba30c9e00f470780950be6179c02994f31741025655b8001009e3e3406b8ba0810719c4694404d8c1a27ba01ecb4312f2043c5cb40018106025404f80830cee) (ReplayFast.packedGroup 6 0xeec1f28132811b005c00280b9012a0134099812101c6023402f8b81001902e602680b90a06074a05cc04d0242151c33f8017000a02e430d812101761594a0782af00a617943638835112e006a05dc491055e014c2f2858d1c424d7c2098dc500364bcc31384b48173186c02682af00a6048400b80050cfe04eca078e5310721b1a026c1192702049a01ac6330c7500c60c984490c3a0d7a00dc0d90062013400d80d101fe04c4006809a8063036405d804d01a2031400281250ce2031c00080b9006a152c07482af0016033c06985030192159c246800d0061034e30d80f711e61bfc6d040cf809a0abc029800b09da13dc07b88f3019205a493e40c7817602e409e80d1009a031400d80d70682002c91a80c9220e034c02e800c809b013406780c6809b036406780bb01aa19cc02680b9006b006c06b83410f3e1e146958034809b013400080d50a9a03a409ec6af21e9033e0268075866a0002026c04d00ea031e00b812480eb006c06b804d01760d0406a85490ce61e7c3c280351a5602e2026c0b901aa1524339801b01ae0cf41a480d90aba031c069807527b601e402680c8818f091c00d80d7019e00ec03ac0ad00e900ee163868306920cf43cf879b239659fc0c3876723b615ac2b480c705e20a148384005800a00ea011c0050045028600280a080b3001402c409b800a026a036c00500d901d60028074803b001400e406f800a01ba005c005001502660028098814b0014052413b800a47ba090c005024104de00285a2826b00141504133800a2e12096c005146d04ae0028380825300142f44127800a137a092c0052351047e00285fc823700142d64119800a2fa2089c005236104460028bce821b0014a74410b800a2232084c005122d041600288ec81fb001467c40fb800a2fe207cc005188903d60028c1a81e7001466a40ef800a2f9a076c005171503ae0028cda81d3001467740e5800a31ca071c005142d037e0028a8481bb001451740d9800a2ab206bc005193503560028d0881a7001460440d1800a24da067c005126503260028d14818700145f940c1800a2e5205ec00516dd02ee0028bae8173001462a40b5800a30ca058c00516b902ae0028bbe814f001461f40a3800a2d2204fc00514cd02560028a56810f00145714083800a2c4a040c005173901f60028b2280e3001455e406b800a2bd2032c005159d018e0028a9880bf0014521404f800a2c7a025c0051521006e2248005155a005c00d4031800a3024018810f247d006e0028e7309da4e542b280472a022cdc5d7803b03c646a4005811d1a1206f42ae804b19de43d49c0861b0dba006c04088f10daa0b6c2e18ec300d605c2025c0051a2a1224340803b0752032c3da87af0fc6439c2da84d700e2019201ac005166d00be2488000805b009c07e90dc8043588cb12939705c1006e2ad951d037a4e548e1958502e1001600b805f005a0084017801b055e042486e8005006a046a002c005020a0abc67385ef0da100d60178021055e006c08485c32c7200bc00d8021055e04242e180351c42057a01ac02f00360084157810921ba170c21480b102b100b6017801b000a33ea010c02f0036001467d801b006a008408280050da200b442d4035805e006c8e2402d87ba017a010c02f003600140168cfb006a013c0108094806b021c0829291000a00d442d402d803600b201ad3810e1900b6002802d129900be0178449013d00be224861d003600145288005019e298a00dc105003601f4000802f006a02ec0689247000a19bc12c804f2bde029c61780b9187100d601a801a805f006c0178035807a0082017c07d003600bc9aa800500020344409866f00c6028c56e80350f3e0cf40128c9318da465c1964035800a00d4025402f800a000412c8083005e025601a8918805f017c15780a7005e0092041c0d1248e00143378ce7014657bc0538cce80fb1abc2b680a32156182c357856d26aa006c068881d0f12204c00281050cde01f40d281bd04b2020c3cf854d15024644636407d8d5e15b40aa90ab0c164d5400d80d11026157400281050cde01f412c879f0b1a15940028a810eba00d434d8ef080fb1abc2b693551fda054c02f831f009215cca72401b8aba027c079929b037a00f43e99395003600049c081550aea15cc0698bc320420b6c044816e8037001404f801b2a0204143588813249648ec9ca8565010e1a6430281bd0aba14b43ae8bed069e30e2027cc4f0c222d5a01ac33d019e182c01740058156116403e80d110261f7c05a80050212077c9919247012a02f42488001009e19bc88592e2800b00140ef80c0800b013c22c80d1012a00d440987df00fa184c00285b6818302f49398094817b025434c80bd00361f240ae40bd812a013c309807d01a2204c3ef805f017a02d408481df04be16da05ec5611f363b5cb18404f817a025405a80350182440c30e8113009e04146348c6f0d62204483d89030d5e31c400085672c5d013e0278dae8183057403e80b50212077c06888130fbe4c8c01a80bd089231c205ec365013e02d401a80bd1862187406740bd820a1ac440987df012a02d401a90cb26460e740ef81850211025622c807d01a2204c3ef80bd03be030404a8035264602ac30e80b518e2033c61840c18156009403e80d110261f7c05e81df264600d430e80cf1879))) (q (ReplayFast.packedGroup 6 0x20407c81e30085009e00b80050002006403186c10c7602ec31280310752009a018c0050b2e045c3da87f70c021054013c02701d500ae35d80b906ba190c0158ad4805300042b6855b274a0ddc2d0858c8027000400d8017000a006418f8449014604d44c68f2301de004c2b6402789e60f2c7a1402580021124023831f0a12540400b8007020d008e05580b10d0e021a009c6dd2b0a17ea007c67309121a043694001804a02540078025014e008c002861d26aa01d40568663016a0ea401e92bf006204540098001071a1bc2012c00f0c3a009401b800d059600ec2ae9355015a23f401e92bf0b1200c4284801301aa034c05980350052009c10793a1063900f601e89a1002500ee0078023201618740318033025a1e7c3c280b7013d00de0078023004a00dc096900b00c60014123804b0916017c01982c70d06027c08590910b2e00ea01bc09b001d009603a800e80472aec0a18023006e0032011c61d0081003e0118017201600140308025023e186c03180732a3a02e400785490106013a007c01b002e00142ad861b286e1e6c3cc87850fe210e4007808724920154a51400f83c64abca09800e80e701cc03cc349012901ce0198067899e038a011c061004a047c0528023001a028c033801a804702c406080172016156c30d806301ba547401180b900f24f6c0d294ff0101019e00b80050b2e02c4060900b00c61a0c16380dd0c36547401192050171009603380bd00c2047c07a801b0462009401983ab0a650096030811f003601ec03980bd01ea08c403581e3004a186c031856300fe008e2a4802280ff006c9d4800f082652c203dc0bd00d6078c030806301ea08c412d87530fe20eaca51406180f6027c00b900b00f604ac019806100c61e7c3c280dd1a56025203dc01700c20014041900b000a018c03d82e702221a0c08f8061010a1e7c35c87670f0a1de4044947d212e03b405883a92c1a087c03f408981ea02f40ff801a80f701ec03086732016042406080a7004a030c30c82cb25ae006c0ef814880f7047c0308017000a020c042807a81070304053808300490216030854d002e03b407280b5000a020e04e801a80f7018c2ae80610f3e200c3c287b700f602d405880f501560dbc00681a5002e53fc00289bd019603e203dc06310061edc3cf87850aba01ec07680a3017a003403c81a5002e53fc00289bd0196020203dc06300c234ac072806703c60ea40074067802e0012030c06300d6013c03880830ce60d04030854d0ef2200c3db80e30aba021c03c81a500ce0194006801729fe00144de80cb00f9019e999801a808307a40f781430082068a031c01700730014306801a806f0efcab680be803f165c00d40098a060022007c08b003500260078d41002e001400480d9220a038a004c00f1a8200244078047064e00e2007c06f07c635040078505220a046c6a08121001e002400f8099102a001400d805b00e200dc043401f9a8214148828033000a04842ca82af001e044c18a880e8013002400f85c70019007e05080098d2a0024247801f0202019c03d9623000a00240068747091e1a5400f810100ce04ac24780090d2a007c006810100ce0abc089801b07c60484338874700661e6c3f887970f9e018c9c9839d252a01c4871808680f7561469e40678a2634f46be401f8d2a002424782cb001a535459686bd003d018e2ae81210ce2151c35f812d00f6184c0318067026e19fca07883080f7156c06f40638ab2012a000c0d3291a031c0004045805e011406788d5019251d2015c47301a9001e023802b00164a141fe804707b60f8c27184e709d211d401580970c8619048a88b3308221aec312862f21622434003835700e1008e05c856c8033006404880470056012c22480470056008c00c80f12c4a038c02f80dd012a005c2b6800501be078c1d4801b00874f740ff40238086199435d8019012203c4023802b2c4a0b7c90f802306e60ddc23b93f308bd008e00d8017000a165c005900b01721af4a7f809500be04340118063137a0ebc3de8f428087006407884492c4a487c0218c430e56021489e837e807b11c406a401981e2574c9ca801924423fb401e807b1dcd00f6078939500324884ae9803d23ee15b40449625227900660de855d02e2066c7f690e508f20d740de855d02e2066c7f690e501920b0401e95d30ada022400c80d08123024c078927d00160244023850f0c9a0c8c24a928905d10246078804711b206241bb864080ef440c06682ac8073411475a80d7208e140ca868aa31d6a024401c8fbd01ee3564261800b02723d3201cd0492086161c07b8d59096e130c00580771e9a149c0978fa900723e3207bc51709821aa2074c3f508f5014e203805280af015c02940d98be6014a06bc40500a5035628c842a81a7146484f40d18a3244b2000c53f0001033e2a18000819315cc00040c78aae0002062c553000102ee2a8800081731abc00040498092011a047c06f011d016e2f3805a811b024c08e406f8b8e01ba008c33f002101662a68646809b0034088403381c600cc09986af009a42dc06e8017000a037c35b80951702014ca7587dd1cca003402f4033811a013415780e3008e00340198058811b0134046876f0a06040c026808d055e011a046c0b9011a0134281813307c6233a05cc04d101e123c28183c70e96) (q (ReplayFast.packedGroup 5 0xc1ad8eab000a40e4029903c800b42940004003a966000600b8039002200240028671000600040068033025a001c41681a511b1001e00680050ce20044001812d007200cc3cd87c3000e0064005856720da006a006c009002a023c000400780ea00040048015000e00bc062850f0c9a23640b180448017004400a8349016900260008559002a000c004800d001e0d6c07387a10026002c0668eab00ae038a008c0010006005400e8011000601b4000401d803a000c00a81050002017403b401d8006027a00cc00100120d2407c4015802a0004157855f0012428c06688f0802b005400082af000a19c40018009001a002c066800f06b63aac02b807100d61854039401580020abc004928301fe0cdc06682de802701dc0004011801a0d6c07390b6800f001c0018079013d001e00380dd0006027c0898033000a19c4033400f80060132003c001055e0014001800701b204dc00082af000a03640078001001201f2007c003025a1a0400193a524de0a9431292fb00d5001e0018001055e0024006811106b6033481e40038002002402382af00de00140019623063e58c40ef844902fa044c09085950042448408d803306c5000e22480470002000c03780050242001c1ce801b001e165431380230462004477a85e700c9003e038805b0145001e000839f008d000e0008449008e143c2ac808d00de0abc0048b9311b20c8c0db961f008a0f846da4001802600042248003008e1424a8080171e420b3c16580070b1e58b40db81228007004c00b800500021124012800305ce1f4c00580331e421994162856d001e0ea400d82e729f2165c01884f32531003e07580ed004e02d2001c013004a005c00280010032112400180fb0fa6002c0198f2124e20b143d7801f001d000e009800311e215b2001c0010892005cb1190dd082e4d84b1290f10036004c9cb800300a2070c2e1804900420d0c0548025000a0f5c00a808101f203ac11883a9202d005600d8017000a000400c848900b2122400b80050036165c8058001008e004c22483d7291a03b400e80b5202e4064340901b075a0e8423180e90f52005416480690cad00960008047002e112408480fd004a030cb118417005a4d842e180490252406c6f8856d01e60f5ca46901708624062012c0010892030400d80a7039a002a009c001008e112418f800b0026030402780c3004a03f40538027839a006a012c017000a030c000844901820f8c0538121271602bc3934013804a000400584490032006c00980290056009c35f803501d603b40e680b4806b005c002854d075200c408784f324e212c43dc85650e3605042c6403180fa) (ReplayFast.packedGroup 2 0x80090002002c0028106800300040038002800300040014007800e0332000c0e10001002e38880008013145400040078d1a0002002c001070e2a2a001c001214a001400380030a4600fc02b80171d2e036475a4005800a001e06d8000800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38746 : (runProg 6 (evenMask 217) (s38746,get4 s38746 0) p38746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h68 h76 h84 h90 h93 h94 h99 h104 h112 h116 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38746 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R Z7596 u28 28),(R u1 Z4 1)⟩,⟨Z940,(R (R Z4906 u14 14) u84 84),Z940,Z940⟩,⟨Z1834,(R Z5495 u117 117),Z1834,Z1834⟩,⟨(R Z2740 u61 61),Z6500,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z291,(R Z4092 u14 14),Z291,Z291⟩,⟨(R u7 Z1137 7),(R Z5007 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5617,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6797 u68 68),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 Z486 90),Z4524,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1373,(R Z5133 u84 84),Z1373,Z1373⟩,⟨Z2262,Z5766,Z2262,Z2262⟩,⟨Z3386,Z6940,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R Z4782 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5259,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u112 Z2481 112),Z6184,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3613,Z7232,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R Z7655 u104 104),(R u65 Z29 65)⟩,⟨Z980,(R Z4926 u14 14),Z980,Z980⟩,⟨Z1898,(R Z5523 u93 93),Z1898,Z1898⟩,⟨(R u126 Z2816 126),Z6600,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4152 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5034 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,Z5655,Z2131,Z2131⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6829 u28 28) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z538,Z4631,Z538,Z538⟩,⟨(R u90 Z1424 90),(R Z5159 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2304,(R Z5853 u117 117),Z2304,Z2304⟩,⟨Z3445,Z7038,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4818 u76 76) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,Z5287,Z1720,Z1720⟩,⟨(R u121 Z2542 121),(R Z6256 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3674,(R Z7333 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3979 u76 76) u84 84),(R (R Z7746 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4962 u14 14) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1939,(R Z5553 u93 93),Z1939,Z1939⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6719 u68 68),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4316 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1228 120),(R Z5089 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2175,Z5693,Z2175,Z2175⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R Z6861 u68 68) u116 116),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4738 u14 14) u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 Z1515 62),Z5212,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2345,(R Z5980 u68 68),Z2345,Z2345⟩,⟨Z3510,Z7107,Z3510,Z3510⟩⟩,⟨⟨(R Z805 u76 76),(R Z4841 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1752,Z5431,Z1752,Z1752⟩,⟨(R (R Z2608 u116 116) u122 122),Z6336,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3722,(R Z7459 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z194,(R Z4056 u14 14),(R (R Z7844 u104 104) u116 116),Z194⟩,⟨Z1105,(R Z4983 u14 14),Z1105,Z1105⟩,⟨Z1977,Z5593,Z1977,Z1977⟩,⟨(R u121 Z2958 121),(R Z6753 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4447,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u99 Z2224 99),(R Z5728 u117 117),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3341,Z6892,Z3341,Z3341⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4760 u76 76) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1604 u127 127),Z5236,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2393 126),Z6052,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3548,Z7173,Z3548,Z3548⟩⟩,⟨⟨Z868,(R Z4866 u76 76),Z868,Z868⟩,⟨(R u99 Z1797 99),Z5456,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2661 u116 116),Z6416,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3778,(R Z7537 u116 116),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3839,(R (R Z7625 u104 104) u116 116),(R u1 Z10 1)⟩,⟨Z958,(R (R Z4910 u14 14) u84 84),Z958,Z958⟩,⟨Z1838,(R Z5504 u117 117),Z1838,Z1838⟩,⟨(R Z2745 u61 61),Z6524,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z296,(R (R Z4107 u14 14) u117 117),Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z5013 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z5626,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R (R Z6808 u28 28) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z497,Z4547,Z497,Z497⟩,⟨Z1377,(R Z5139 u84 84),Z1377,Z1377⟩,⟨(R u112 Z2273 112),(R Z5784 u117 117),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3413,(R Z6972 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R Z4802 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),(R Z5264 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6200,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3619,(R Z7253 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R (R Z7680 u104 104) u116 116),(R u65 Z33 65)⟩,⟨Z989,(R Z4931 u14 14),Z989,Z989⟩,⟨(R Z1920 u117 117),(R (R Z5528 u93 93) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2837,Z6664,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4175 u84 84) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1187,(R (R Z5047 u14 14) u117 117),Z1187,Z1187⟩,⟨Z2147,Z5661,Z2147,Z2147⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6838 u68 68),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4687,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1449,(R (R Z5168 u84 84) u117 117),Z1449,Z1449⟩,⟨Z2313,(R Z5874 u68 68),Z2313,Z2313⟩,⟨Z3469,(R Z7051 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z775,(R (R Z4824 u76 76) u93 93),Z775,Z775⟩,⟨Z1729,(R Z5299 u117 117),Z1729,Z1729⟩,⟨Z2560,Z6280,Z2560,Z2560⟩,⟨Z3691,(R (R Z7360 u28 28) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4012 u76 76),(R (R Z7766 u28 28) u116 116),(R u65 Z70 65)⟩,⟨Z1077,(R (R Z4968 u14 14) u93 93),Z1077,Z1077⟩,⟨Z1956,(R (R Z5562 u93 93) u117 117),Z1956,Z1956⟩,⟨(R u57 Z2937 57),(R (R Z6726 u68 68) u104 104),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4356 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1254 57),(R Z5094 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2185 u122 122),Z5700,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z6876 u68 68) u104 104) u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4742 u14 14) u76 76),Z615,Z615⟩,⟨(R u63 Z1557 63),Z5220,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2354 62),(R Z5996 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3519,(R Z7126 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),(R Z4847 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,Z5435,Z1756,Z1756⟩,⟨Z2613,Z6352,Z2613,Z2613⟩,⟨Z3738,(R Z7491 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4068 u14 14) u93 93),(R Z7851 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z4991 u14 14),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5599,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z6760 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4456 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,(R Z5117 u84 84),Z1352,Z1352⟩,⟨(R u99 Z2233 99),Z5741,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3355,Z6897,Z3355,Z3355⟩⟩,⟨⟨Z689,(R (R Z4766 u76 76) u84 84),Z689,Z689⟩,⟨(R (R Z1628 u28 28) u64 64),Z5241,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 Z2415 63),Z6080,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3575,Z7198,Z3575,Z3575⟩⟩,⟨⟨Z897,(R (R Z4872 u76 76) u117 117),Z897,Z897⟩,⟨(R u99 Z1808 99),Z5464,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2674,Z6440,Z2674,Z2674⟩,⟨Z3784,(R Z7566 u116 116),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,Z7634,(R u1 Z16 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z4915 u14 14) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5512 u93 93),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u62 Z2781 62),(R Z6560 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4116 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z5019 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z5638,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),(R (R Z6816 u68 68) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z512,Z4571,Z512,Z512⟩,⟨Z1386,(R (R Z5144 u84 84) u117 117),Z1386,Z1386⟩,⟨(R u112 Z2280 112),Z5805,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3425,(R Z6980 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),(R Z4807 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z5272,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),Z6224,(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,⟨Z3656,(R Z7263 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R Z7703 u116 116),(R u1 Z37 1)⟩,⟨Z1032,(R (R Z4952 u14 14) u93 93),Z1032,Z1032⟩,⟨Z1925,(R (R Z5538 u93 93) u117 117),Z1925,Z1925⟩,⟨(R Z2848 u56 56),(R Z6680 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4196,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,(R (R Z5059 u84 84) u93 93),Z1203,Z1203⟩,⟨Z2160,(R Z5668 u117 117),Z2160,Z2160⟩,⟨(R u62 Z3190 62),(R (R Z6844 u28 28) u68 68),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z550,Z4704,Z550,Z550⟩,⟨Z1461,(R Z5181 u84 84),Z1461,Z1461⟩,⟨(R Z2321 u61 61),Z5930,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3475,(R Z7080 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R Z783 u48 48),(R Z4829 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1735,(R Z5418 u93 93),Z1735,Z1735⟩,⟨Z2582,Z6296,Z2582,Z2582⟩,⟨Z3708,(R Z7409 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4033 u76 76) u117 117),(R Z7796 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z4973 u14 14) u93 93),Z1082,Z1082⟩,⟨Z1968,(R Z5575 u93 93),Z1968,Z1968⟩,⟨(R u57 Z2945 57),(R Z6737 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4392 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R (R Z5102 u84 84) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,Z5712,Z2189,Z2189⟩,⟨Z3319,Z6884,Z3319,Z3319⟩⟩,⟨⟨Z625,(R (R Z4749 u14 14) u76 76),Z625,Z625⟩,⟨(R u63 Z1569 63),(R Z5225 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6016 u68 68),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3525,(R Z7143 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z847 65),(R Z4853 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,Z5443,Z1760,Z1760⟩,⟨(R Z2637 u35 35),Z6368,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3750,(R Z7512 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4076 u14 14),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R Z4996 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5604 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6774 u68 68) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z440,Z4472,Z440,Z440⟩,⟨(R Z1363 u28 28),(R Z5122 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,Z5753,Z2245,Z2245⟩,⟨Z3373,Z6903,Z3373,Z3373⟩⟩,⟨⟨(R Z701 u94 94),(R Z4772 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1637,Z5247,Z1637,Z1637⟩,⟨(R u112 Z2428 112),Z6104,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3589,Z7204,Z3589,Z3589⟩⟩,⟨⟨Z909,(R Z4881 u76 76),Z909,Z909⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5469 u117 117),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2681,(R Z6456 u28 28),Z2681,Z2681⟩,⟨Z3801,(R Z7586 u116 116),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R Z7646 u28 28),(R u65 Z21 65)⟩,⟨Z973,(R Z4922 u14 14),Z973,Z973⟩,⟨Z1888,(R (R Z5517 u93 93) u117 117),Z1888,Z1888⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6584 u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4140 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z5027 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5645,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,(R (R Z6824 u68 68) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z518,Z4603,Z518,Z518⟩,⟨Z1391,(R Z5151 u84 84),Z1391,Z1391⟩,⟨Z2295,(R Z5824 u117 117),Z2295,Z2295⟩,⟨Z3437,(R (R Z6996 u28 28) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4814 u76 76) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5279,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2516 57),Z6240,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3668,(R (R Z7285 u104 104) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R (R Z7736 u28 28) u104 104),(R u1 Z41 1)⟩,⟨Z1049,(R Z4956 u14 14),Z1049,Z1049⟩,⟨Z1933,(R Z5545 u93 93),Z1933,Z1933⟩,⟨(R u120 Z2908 120),(R Z6704 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4235,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1212 120),(R Z5067 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2166,(R Z5676 u117 117),Z2166,Z2166⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z6854 u68 68) u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z557,(R (R (R Z4733 u14 14) u76 76) u84 84),Z557,Z557⟩,⟨(R Z1471 u61 61),(R Z5208 u93 93),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2334,(R Z5964 u68 68),Z2334,Z2334⟩,⟨Z3501,(R Z7097 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z798,(R Z4836 u76 76),Z798,Z798⟩,⟨Z1744,(R Z5423 u93 93),Z1744,Z1744⟩,⟨Z2593,(R Z6312 u28 28),Z2593,Z2593⟩,⟨Z3715,(R Z7449 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4051 u14 14) u84 84),(R Z7811 u104 104),Z162⟩,⟨Z1100,(R Z4979 u14 14),Z1100,Z1100⟩,⟨(R Z1973 u104 104),Z5588,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2954 121),(R Z6745 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4408 u93 93) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1322 90),(R (R Z5106 u84 84) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u99 Z2217 99),(R Z5721 u117 117),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3328,Z6888,Z3328,Z3328⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4755 u76 76) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1600 u93 93),(R Z5230 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6032,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3534,(R Z7161 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z854 65),(R Z4860 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,Z5448,Z1764,Z1764⟩,⟨(R u99 Z2656 99),Z6400,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3757,(R Z7522 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z270,(R Z4083 u14 14),Z270,Z270⟩,⟨(R Z1128 u94 94),(R Z5002 u14 14),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z5611,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z6793 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4489,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1368,(R Z5128 u84 84),Z1368,Z1368⟩,⟨Z2252,Z5759,Z2252,Z2252⟩,⟨Z3380,Z6909,Z3380,Z3380⟩⟩,⟨⟨Z705,(R Z4776 u76 76),Z705,Z705⟩,⟨(R Z1653 u94 94),Z5253,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u112 Z2434 112),Z6136,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3596,Z7223,Z3596,Z3596⟩⟩,⟨⟨Z919,(R (R Z4894 u76 76) u117 117),Z919,Z919⟩,⟨Z1830,Z5479,Z1830,Z1830⟩,⟨Z2723,Z6480,Z2723,Z2723⟩,⟨Z3808,(R (R Z7592 u28 28) u104 104),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R Z7603 u116 116),(R u1 Z5 1)⟩,⟨Z941,(R (R (R Z4907 u14 14) u84 84) u93 93),Z941,Z941⟩,⟨Z1835,Z5497,Z1835,Z1835⟩,⟨(R Z2741 u61 61),Z6512,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z293,(R Z4100 u14 14),Z293,Z293⟩,⟨(R u7 Z1139 7),(R (R Z5008 u14 14) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5619,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6804 u68 68) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z488 u76 76),Z4535,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1374,(R (R Z5134 u84 84) u117 117),Z1374,Z1374⟩,⟨(R u112 Z2269 112),Z5774,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3388,(R Z6957 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4799 u76 76) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z5260,Z1659,Z1659⟩,⟨(R u112 Z2484 112),Z6188,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3614,Z7244,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,Z7659,(R u65 Z30 65)⟩,⟨Z982,(R Z4927 u14 14),Z982,Z982⟩,⟨Z1899,(R Z5524 u93 93),Z1899,Z1899⟩,⟨(R u126 Z2818 126),Z6608,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4157 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5042 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z5657,Z2136,Z2136⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6830 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4643,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1427,(R Z5163 u84 84),Z1427,Z1427⟩,⟨Z2306,Z5855,Z2306,Z2306⟩,⟨Z3446,(R Z7043 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z754,(R (R Z4820 u76 76) u93 93),Z754,Z754⟩,⟨Z1723,(R Z5288 u117 117),Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z6260,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,Z7335,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3996 u76 76) u93 93),(R (R Z7757 u28 28) u116 116),(R u65 Z67 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4964 u14 14),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1942,(R (R Z5555 u93 93) u117 117),Z1942,Z1942⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6720 u68 68),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4320,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R Z5090 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2177,(R Z5694 u117 117),Z2177,Z2177⟩,⟨(R u63 Z3230 63),(R (R Z6869 u68 68) u104 104),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4739 u14 14) u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1553,Z5214,Z1553,Z1553⟩,⟨Z2346,(R Z5984 u68 68),Z2346,Z2346⟩,⟨Z3512,Z7112,Z3512,Z3512⟩⟩,⟨⟨Z811,(R Z4843 u76 76),Z811,Z811⟩,⟨Z1753,Z5432,Z1753,Z1753⟩,⟨(R (R Z2610 u116 116) u122 122),Z6340,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3733,(R Z7463 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4063 u14 14),(R (R Z7846 u104 104) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R Z4985 u14 14),Z1106,Z1106⟩,⟨(R u7 Z1981 7),(R Z5594 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4448,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5113 u84 84) u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u99 Z2226 99),Z5730,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩,⟨⟨Z679,(R (R Z4762 u76 76) u84 84),Z679,Z679⟩,⟨(R (R Z1605 u93 93) u127 127),Z5237,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2394 126),Z6056,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3550,Z7179,Z3550,Z3550⟩⟩,⟨⟨Z877,(R Z4868 u76 76),Z877,Z877⟩,⟨(R u99 Z1799 99),Z5458,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2668,Z6428,Z2668,Z2668⟩,⟨Z3780,(R Z7544 u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R Z7628 u116 116),(R u1 Z12 1)⟩,⟨Z961,(R (R Z4911 u14 14) u84 84),Z961,Z961⟩,⟨(R Z1842 u35 35),(R Z5509 u93 93),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2772,Z6532,Z2772,Z2772⟩⟩,⟨⟨Z297,(R (R Z4108 u14 14) u117 117),Z297,Z297⟩,⟨(R u7 Z1146 7),(R Z5015 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5627,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z6809 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z499,Z4548,Z499,Z499⟩,⟨Z1378,(R Z5140 u84 84),Z1378,Z1378⟩,⟨(R u112 Z2274 112),Z5790,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3415,Z6974,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),(R Z4803 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5266,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R u112 Z2503 112) u128 128),Z6212,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3620,(R Z7254 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3877,(R Z7683 u116 116),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z992 u28 28),(R Z4932 u14 14),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1921 u117 117),(R Z5530 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u63 Z2839 63),(R Z6668 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4176 u84 84) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,(R Z5049 u14 14),Z1193,Z1193⟩,⟨Z2151,Z5663,Z2151,Z2151⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z6839 u28 28) u68 68),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z545 u67 67),Z4688,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1450,(R Z5170 u84 84),Z1450,Z1450⟩,⟨(R Z2316 u61 61),Z5886,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3470,Z7062,Z3470,Z3470⟩⟩,⟨⟨(R Z779 u14 14),(R Z4826 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1731,Z5301,Z1731,Z1731⟩,⟨Z2572,Z6284,Z2572,Z2572⟩,⟨Z3692,Z7371,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4020 u76 76),(R (R Z7768 u28 28) u116 116),(R u65 Z71 65)⟩,⟨Z1078,(R (R Z4969 u14 14) u93 93),Z1078,Z1078⟩,⟨Z1957,(R Z5564 u93 93),Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R Z6731 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4372 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5096 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2186 u122 122),(R Z5703 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6879 u68 68) u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4743 u14 14) u76 76),Z618,Z618⟩,⟨(R u63 Z1560 63),(R Z5222 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2356 62),(R Z6000 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3521,(R Z7133 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),(R Z4849 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,Z5437,Z1757,Z1757⟩,⟨Z2620,Z6356,Z2620,Z2620⟩,⟨Z3739,(R Z7499 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4071 u14 14),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R Z4992 u14 14),Z1115,Z1115⟩,⟨(R u7 Z1993 7),Z5600,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R (R Z6762 u68 68) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4463,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5118 u84 84),Z1358,Z1358⟩,⟨Z2238,(R Z5743 u117 117),Z2238,Z2238⟩,⟨Z3357,Z6898,Z3357,Z3357⟩⟩,⟨⟨Z691,(R Z4769 u76 76),Z691,Z691⟩,⟨(R (R Z1629 u28 28) u64 64),Z5242,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u63 Z2417 63),(R Z6084 u104 104),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3577,(R Z7200 u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u90 Z899 90),(R Z4874 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5465,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2675,(R Z6444 u116 116),Z2675,Z2675⟩,⟨Z3786,(R Z7568 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R Z7641 u116 116),(R u1 Z17 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4916 u14 14) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1871,(R Z5513 u93 93),Z1871,Z1871⟩,⟨(R u62 Z2789 62),(R (R Z6564 u28 28) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4124 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R Z5021 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z5639 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R Z6817 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z514,(R Z4575 u117 117),Z514,Z514⟩,⟨Z1388,(R Z5146 u84 84),Z1388,Z1388⟩,⟨Z2282,Z5809,Z2282,Z2282⟩,⟨Z3427,Z6986,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4809 u76 76) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5273 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2507,(R Z6228 u116 116),Z2507,Z2507⟩,⟨Z3658,Z7266,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R Z7710 u116 116),(R u1 Z38 1)⟩,⟨Z1044,(R Z4953 u14 14),Z1044,Z1044⟩,⟨Z1928,(R Z5540 u93 93),Z1928,Z1928⟩,⟨(R u120 Z2857 120),(R (R Z6684 u104 104) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4207,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u56 56),(R Z5061 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2161,Z5670,Z2161,Z2161⟩,⟨(R u62 Z3191 62),(R (R Z6845 u28 28) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z551,(R Z4713 u117 117),Z551,Z551⟩,⟨Z1464,(R (R Z5183 u84 84) u117 117),Z1464,Z1464⟩,⟨Z2323,Z5942,Z2323,Z2323⟩,⟨Z3489,Z7083,Z3489,Z3489⟩⟩,⟨⟨Z787,(R Z4830 u76 76),Z787,Z787⟩,⟨Z1740,(R Z5419 u93 93),Z1740,Z1740⟩,⟨Z2584,Z6300,Z2584,Z2584⟩,⟨Z3710,(R Z7413 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4035 u76 76) u117 117),(R Z7808 u104 104),Z158⟩,⟨Z1088,(R (R Z4974 u14 14) u93 93),Z1088,Z1088⟩,⟨Z1969,(R Z5579 u93 93),Z1969,Z1969⟩,⟨(R u57 Z2946 57),(R (R Z6738 u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4399 u93 93),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u121 Z1277 121),(R (R Z5103 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,(R Z5713 u117 117),Z2196,Z2196⟩,⟨Z3321,Z6885,Z3321,Z3321⟩⟩,⟨⟨Z629,(R (R Z4751 u76 76) u84 84),Z629,Z629⟩,⟨Z1574,(R Z5226 u93 93),Z1574,Z1574⟩,⟨(R u126 Z2380 126),(R Z6020 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3527,Z7146,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4855 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z5444,Z1761,Z1761⟩,⟨(R u99 Z2651 99),Z6380,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3752,Z7513,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z247,(R Z4077 u14 14),Z247,Z247⟩,⟨(R Z1124 u94 94),(R Z4997 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z5606,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6783 u28 28) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z462 u14 14),Z4473,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1364 u28 28),(R (R Z5123 u84 84) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2246,Z5755,Z2246,Z2246⟩,⟨Z3375,Z6904,Z3375,Z3375⟩⟩,⟨⟨(R Z702 u94 94),(R Z4773 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1638,Z5248,Z1638,Z1638⟩,⟨(R u112 Z2429 112),Z6108,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3591,(R Z7213 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u90 Z910 90),(R Z4889 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5471,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2682,Z6460,Z2682,Z2682⟩,⟨Z3803,(R Z7588 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R (R Z7647 u28 28) u104 104),(R u65 Z22 65)⟩,⟨Z974,(R (R Z4923 u14 14) u93 93),Z974,Z974⟩,⟨Z1893,(R Z5519 u93 93),Z1893,Z1893⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6588,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4141 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z5030 u14 14),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R Z5648 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3079,(R Z6825 u68 68),Z3079,Z3079⟩⟩,⟨⟨Z519,(R Z4608 u117 117),Z519,Z519⟩,⟨Z1392,(R Z5152 u84 84),Z1392,Z1392⟩,⟨Z2297,Z5826,Z2297,Z2297⟩,⟨Z3439,(R (R Z6999 u28 28) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4815 u76 76) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5281 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z6244,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,(R Z7288 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R Z7737 u28 28),(R u1 Z42 1)⟩,⟨Z1050,(R Z4957 u14 14),Z1050,Z1050⟩,⟨Z1934,(R Z5546 u93 93),Z1934,Z1934⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6708,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4240 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1217 120),(R Z5068 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2167,Z5678,Z2167,Z2167⟩,⟨(R u126 Z3197 126),(R Z6857 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z559,(R (R Z4734 u14 14) u76 76),Z559,Z559⟩,⟨(R Z1473 u61 61),Z5209,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2336,(R Z5968 u68 68),Z2336,Z2336⟩,⟨Z3503,Z7103,Z3503,Z3503⟩⟩,⟨⟨(R u112 Z799 112),(R Z4838 u76 76),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1746,(R Z5425 u93 93),Z1746,Z1746⟩,⟨Z2596,Z6316,Z2596,Z2596⟩,⟨Z3716,(R Z7450 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4052 u14 14) u84 84),(R Z7813 u116 116),Z163⟩,⟨Z1101,(R Z4980 u14 14),Z1101,Z1101⟩,⟨(R Z1974 u104 104),Z5589,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2955 121),(R (R Z6746 u68 68) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4415 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1328 90),(R (R Z5107 u84 84) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u99 Z2220 99),Z5723,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3333,Z6889,Z3333,Z3333⟩⟩,⟨⟨Z647,(R (R Z4757 u76 76) u84 84),Z647,Z647⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5231 u93 93) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6036,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3545,(R (R Z7165 u104 104) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z856 65),(R Z4862 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1793 99),(R Z5450 u117 117),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2657,Z6404,Z2657,Z2657⟩,⟨Z3763,(R Z7528 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z284,(R Z4084 u14 14),Z284,Z284⟩,⟨Z1129,(R Z5003 u14 14),Z1129,Z1129⟩,⟨(R (R Z2051 u48 48) u56 56),Z5612,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z3021 57),(R Z6794 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4491,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1369,(R Z5129 u84 84),Z1369,Z1369⟩,⟨Z2256,Z5762,Z2256,Z2256⟩,⟨Z3382,Z6911,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R Z4778 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5254 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2438,Z6172,Z2438,Z2438⟩,⟨Z3609,Z7224,Z3609,Z3609⟩⟩,⟨⟨Z922,(R Z4896 u76 76),Z922,Z922⟩,⟨Z1831,Z5482,Z1831,Z1831⟩,⟨Z2729,Z6484,Z2729,Z2729⟩,⟨Z3823,(R Z7593 u28 28),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R Z7607 u104 104),(R u1 Z6 1)⟩,⟨Z942,(R (R Z4908 u14 14) u84 84),Z942,Z942⟩,⟨Z1836,(R Z5499 u117 117),Z1836,Z1836⟩,⟨(R Z2743 u61 61),(R Z6516 u104 104),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z294,(R Z4103 u14 14),Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5010 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z5621 u117 117),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z3032 57),(R Z6805 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,(R Z4539 u117 117),Z493,Z493⟩,⟨Z1375,(R Z5136 u84 84),Z1375,Z1375⟩,⟨Z2270,Z5777,Z2270,Z2270⟩,⟨Z3390,(R Z6961 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R Z4800 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5262,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u112 Z2487 112),Z6192,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3615,(R Z7246 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R Z7665 u116 116),(R u65 Z31 65)⟩,⟨Z983,(R Z4928 u14 14),Z983,Z983⟩,⟨Z1902,(R Z5526 u93 93),Z1902,Z1902⟩,⟨Z2825,(R Z6656 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R Z4167 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5043 u14 14) u117 117),Z1182,Z1182⟩,⟨Z2138,Z5658,Z2138,Z2138⟩,⟨Z3107,(R Z6835 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4644,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u90 Z1433 90),(R Z5166 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2308,(R Z5858 u117 117),Z2308,Z2308⟩,⟨Z3447,Z7044,Z3447,Z3447⟩⟩,⟨⟨Z758,(R (R Z4821 u76 76) u93 93),Z758,Z758⟩,⟨Z1724,Z5290,Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z6272,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,Z7339,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4000 u76 76),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z68 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4966 u14 14) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1949,(R Z5557 u93 93),Z1949,Z1949⟩,⟨(R u57 Z2935 57),(R Z6723 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4347,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R Z5091 u84 84),Z1235,Z1235⟩,⟨Z2180,Z5696,Z2180,Z2180⟩,⟨(R u63 Z3231 63),(R (R Z6872 u68 68) u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4740 u14 14) u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1554,Z5216,Z1554,Z1554⟩,⟨Z2347,(R Z5988 u68 68),Z2347,Z2347⟩,⟨Z3515,(R Z7116 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z814 1),(R Z4844 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,Z5433,Z1754,Z1754⟩,⟨(R Z2611 u122 122),(R Z6344 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3735,(R (R Z7481 u104 104) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4064 u14 14),(R (R Z7848 u104 104) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z4987 u14 14) u117 117),Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z5596,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),(R Z6755 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4451,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5115 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u99 Z2230 99),Z5738,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3352,Z6895,Z3352,Z3352⟩⟩,⟨⟨Z680,(R (R Z4763 u76 76) u84 84),Z680,Z680⟩,⟨Z1606,Z5238,Z1606,Z1606⟩,⟨Z2401,Z6060,Z2401,Z2401⟩,⟨Z3572,(R Z7192 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z885 u26 26),(R Z4870 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u99 Z1803 99),(R Z5460 u117 117),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2669,(R Z6432 u104 104),Z2669,Z2669⟩,⟨Z3782,(R (R Z7559 u104 104) u116 116),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3841,(R Z7630 u116 116),(R u1 Z13 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z4912 u14 14) u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1844,(R Z5510 u93 93),Z1844,Z1844⟩,⟨(R u62 Z2777 62),(R Z6536 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z298,(R Z4113 u14 14),Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z5016 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R Z5628 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),(R (R Z6813 u68 68) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z500,Z4560,Z500,Z500⟩,⟨Z1379,(R Z5142 u84 84),Z1379,Z1379⟩,⟨Z2276,(R Z5792 u117 117),Z2276,Z2276⟩,⟨Z3422,Z6976,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R Z4804 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z5268,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),(R Z6216 u104 104),(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,⟨Z3633,(R (R Z7255 u28 28) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3878,(R Z7688 u28 28),Z35⟩,⟨(R Z996 u28 28),(R (R Z4933 u14 14) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1923 u117 117),(R Z5534 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 Z2840 63),Z6672,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4183 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1194,(R (R Z5052 u14 14) u117 117),Z1194,Z1194⟩,⟨Z2157,Z5666,Z2157,Z2157⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z6840 u28 28) u68 68),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z547,(R Z4695 u117 117),Z547,Z547⟩,⟨Z1455,(R Z5178 u84 84),Z1455,Z1455⟩,⟨(R Z2318 u61 61),Z5890,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3471,(R Z7072 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4827 u76 76),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1732,Z5305,Z1732,Z1732⟩,⟨Z2576,(R Z6288 u116 116),Z2576,Z2576⟩,⟨Z3696,Z7384,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4028 u76 76),Z7772,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z4970 u14 14) u93 93),Z1079,Z1079⟩,⟨Z1959,(R Z5572 u93 93),Z1959,Z1959⟩,⟨(R u57 Z2940 57),(R Z6733 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4380 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5098 u84 84) u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2187 u122 122),Z5708,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3317,(R (R Z6881 u68 68) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4745 u14 14) u76 76),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1564,(R Z5223 u93 93),Z1564,Z1564⟩,⟨(R u62 Z2365 62),(R Z6008 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3522,(R (R Z7135 u28 28) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z843 65),(R Z4850 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R Z5439 u117 117),Z1758,Z1758⟩,⟨(R Z2634 u35 35),Z6360,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3741,Z7500,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4072 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R Z4993 u14 14),Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z5602,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6767 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z4464,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,(R Z5119 u84 84),Z1359,Z1359⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨Z3359,(R Z6899 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z693,(R (R Z4770 u76 76) u93 93),Z693,Z693⟩,⟨(R Z1630 u64 64),(R Z5243 u117 117),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u63 Z2418 63),Z6092,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3578,Z7202,Z3578,Z3578⟩⟩,⟨⟨(R u90 Z907 90),(R Z4877 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5467,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2676,Z6448,Z2676,Z2676⟩,⟨Z3789,Z7572,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7643 u28 28),(R u1 Z18 1)⟩,⟨(R Z969 u67 67),(R (R (R Z4917 u14 14) u84 84) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1879,(R Z5515 u93 93),Z1879,Z1879⟩,⟨(R u62 Z2790 62),Z6572,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4131 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R Z5023 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z5641,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),(R Z6818 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z515,Z4583,Z515,Z515⟩,⟨Z1389,(R Z5148 u84 84),Z1389,Z1389⟩,⟨(R u112 Z2285 112),(R Z5812 u117 117),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3428,(R Z6990 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),(R Z4811 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5275,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2509 57),Z6232,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R Z7267 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R Z7732 u116 116),(R u1 Z39 1)⟩,⟨Z1046,(R Z4954 u14 14),Z1046,Z1046⟩,⟨Z1929,(R Z5542 u93 93),Z1929,Z1929⟩,⟨(R u120 Z2858 120),(R Z6688 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4212,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1206 u56 56),(R Z5062 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2162,Z5674,Z2162,Z2162⟩,⟨(R u62 Z3192 62),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z553,(R Z4715 u117 117),Z553,Z553⟩,⟨(R Z1469 u61 61),(R Z5185 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2325,(R Z5956 u68 68),Z2325,Z2325⟩,⟨Z3498,Z7084,Z3498,Z3498⟩⟩,⟨⟨(R u112 Z788 112),(R Z4832 u76 76),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1741,(R Z5420 u93 93),Z1741,Z1741⟩,⟨Z2585,Z6304,Z2585,Z2585⟩,⟨Z3712,(R Z7418 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4036 u76 76) u117 117),(R Z7809 u104 104),Z159⟩,⟨Z1098,(R (R (R Z4975 u14 14) u93 93) u117 117),Z1098,Z1098⟩,⟨(R Z1971 u104 104),(R (R Z5582 u93 93) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2947 57),(R Z6739 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,(R Z4403 u93 93),Z387,Z387⟩,⟨(R u90 Z1316 90),(R (R Z5104 u84 84) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2210 u35 35),Z5715,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3322,Z6886,Z3322,Z3322⟩⟩,⟨⟨Z632,(R (R Z4753 u76 76) u84 84),Z632,Z632⟩,⟨Z1584,(R Z5227 u93 93),Z1584,Z1584⟩,⟨(R u126 Z2382 126),(R (R Z6024 u68 68) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3528,(R Z7147 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),(R Z4857 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,Z5445,Z1762,Z1762⟩,⟨Z2652,Z6392,Z2652,Z2652⟩,⟨Z3754,(R Z7520 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4079 u14 14),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1126 u94 94),(R (R Z4998 u14 14) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5608,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3018,(R Z6789 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z472 90),Z4475,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1365 u28 28),(R Z5125 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,Z5756,Z2250,Z2250⟩,⟨Z3376,Z6905,Z3376,Z3376⟩⟩,⟨⟨(R Z703 u94 94),(R Z4774 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1640,Z5249,Z1640,Z1640⟩,⟨(R u112 Z2431 112),Z6112,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3593,Z7215,Z3593,Z3593⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4890 u76 76) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,Z5475,Z1818,Z1818⟩,⟨Z2686,Z6472,Z2686,Z2686⟩,⟨Z3805,(R Z7589 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R (R Z7650 u28 28) u116 116),(R u65 Z23 65)⟩,⟨Z976,(R Z4924 u14 14),Z976,Z976⟩,⟨Z1894,(R Z5521 u93 93),Z1894,Z1894⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6592,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4143 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5031 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5653,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3092 u64 64),(R (R Z6827 u68 68) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z531,Z4616,Z531,Z531⟩,⟨Z1393,(R (R Z5153 u84 84) u117 117),Z1393,Z1393⟩,⟨Z2299,(R Z5828 u117 117),Z2299,Z2299⟩,⟨Z3441,(R Z7007 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4816 u76 76) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z6248,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3671,Z7298,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R (R Z7739 u28 28) u116 116),(R u1 Z44 1)⟩,⟨(R Z1070 u93 93),(R Z4958 u14 14),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1936,(R (R Z5547 u93 93) u117 117),Z1936,Z1936⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6713 u68 68),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4247,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),(R Z5071 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2171,(R Z5683 u117 117),Z2171,Z2171⟩,⟨(R u126 Z3198 126),(R (R Z6858 u68 68) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z561,(R (R Z4736 u14 14) u76 76),Z561,Z561⟩,⟨(R u62 Z1504 62),Z5210,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2342,(R Z5972 u68 68),Z2342,Z2342⟩,⟨Z3505,Z7104,Z3505,Z3505⟩⟩,⟨⟨(R u112 Z800 112),(R Z4839 u76 76),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1749,(R (R Z5427 u93 93) u117 117),Z1749,Z1749⟩,⟨Z2605,Z6328,Z2605,Z2605⟩,⟨Z3718,(R (R Z7451 u28 28) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z164,(R Z4053 u14 14),(R Z7815 u116 116),Z164⟩,⟨Z1102,(R Z4981 u14 14),Z1102,Z1102⟩,⟨Z1975,Z5590,Z1975,Z1975⟩,⟨(R u121 Z2956 121),(R Z6749 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4416 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5109 u84 84) u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2222,Z5726,Z2222,Z2222⟩,⟨Z3337,Z6890,Z3337,Z3337⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4758 u76 76) u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5233 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6040,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3546,(R Z7168 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z859,(R Z4863 u76 76),Z859,Z859⟩,⟨(R u99 Z1794 99),Z5452,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2658 99),Z6408,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3775,(R (R Z7529 u28 28) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z287,(R Z4087 u14 14),Z287,Z287⟩,⟨(R u7 Z1132 7),(R Z5004 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2052 u48 48),(R Z5613 u117 117),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3022 57),(R Z6795 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z484,Z4495,Z484,Z484⟩,⟨Z1370,(R Z5130 u84 84),Z1370,Z1370⟩,⟨Z2257,Z5763,Z2257,Z2257⟩,⟨Z3384,(R Z6912 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R Z4779 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5256,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2440,Z6176,Z2440,Z2440⟩,⟨Z3610,(R Z7225 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z926,(R (R Z4899 u76 76) u117 117),Z926,Z926⟩,⟨Z1832,(R Z5484 u117 117),Z1832,Z1832⟩,⟨Z2735,(R Z6488 u116 116),Z2735,Z2735⟩,⟨Z3824,(R Z7594 u28 28),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R Z7610 u116 116),(R u1 Z7 1)⟩,⟨Z943,(R (R Z4909 u14 14) u84 84),Z943,Z943⟩,⟨Z1837,Z5501,Z1837,Z1837⟩,⟨(R Z2744 u61 61),Z6520,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z295,(R Z4104 u14 14),Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5012 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5623,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z6807 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z496,(R Z4540 u117 117),Z496,Z496⟩,⟨Z1376,(R Z5138 u84 84),Z1376,Z1376⟩,⟨Z2271,Z5781,Z2271,Z2271⟩,⟨Z3412,Z6965,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),(R Z4801 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),Z5263,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u112 Z2493 112),(R Z6196 u28 28),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3616,(R Z7248 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R Z7676 u116 116),(R u65 Z32 65)⟩,⟨Z986,(R Z4929 u14 14),Z986,Z986⟩,⟨Z1919,(R Z5527 u93 93),Z1919,Z1919⟩,⟨(R u63 Z2836 63),Z6660,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4171 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1183,(R Z5045 u14 14),Z1183,Z1183⟩,⟨Z2141,(R Z5659 u117 117),Z2141,Z2141⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z6837 u68 68) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4675,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5167 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2310,(R Z5864 u117 117),Z2310,Z2310⟩,⟨Z3449,Z7049,Z3449,Z3449⟩⟩,⟨⟨Z764,(R (R (R Z4822 u76 76) u93 93) u117 117),Z764,Z764⟩,⟨Z1726,Z5298,Z1726,Z1726⟩,⟨(R Z2556 u117 117),(R Z6276 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3690,(R Z7356 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4008 u76 76),(R (R Z7764 u28 28) u116 116),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z4967 u14 14) u93 93),Z1076,Z1076⟩,⟨Z1955,(R Z5560 u93 93),Z1955,Z1955⟩,⟨(R u57 Z2936 57),(R Z6725 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4351,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R Z5092 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u122 122),(R Z5698 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6874 u68 68) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4741 u14 14) u76 76),Z599,Z599⟩,⟨Z1555,(R Z5218 u117 117),Z1555,Z1555⟩,⟨Z2348,(R (R Z5992 u28 28) u68 68),Z2348,Z2348⟩,⟨Z3517,Z7124,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4845 u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z5434,Z1755,Z1755⟩,⟨(R (R Z2612 u116 116) u122 122),Z6348,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3737,Z7490,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4067 u14 14) u93 93),(R Z7849 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z4989 u14 14),Z1112,Z1112⟩,⟨(R u7 Z1987 7),Z5598,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R (R Z6759 u68 68) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4455 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5116 u84 84),Z1341,Z1341⟩,⟨(R u99 Z2232 99),(R Z5739 u117 117),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3353,(R Z6896 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z683,(R (R (R Z4764 u76 76) u84 84) u117 117),Z683,Z683⟩,⟨Z1614,Z5239,Z1614,Z1614⟩,⟨(R u63 Z2413 63),Z6068,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3574,Z7193,Z3574,Z3574⟩⟩,⟨⟨(R u90 Z895 90),(R Z4871 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u99 Z1805 99),Z5462,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2670,Z6436,Z2670,Z2670⟩,⟨Z3783,(R Z7562 u116 116),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7632 u116 116),(R u1 Z15 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z4913 u14 14) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 Z1846 99),(R Z5511 u93 93),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u62 Z2780 62),(R Z6548 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4115 u14 14),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R (R Z5017 u14 14) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z5630,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),(R Z6814 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z503,Z4568,Z503,Z503⟩,⟨Z1384,(R Z5143 u84 84),Z1384,Z1384⟩,⟨(R u112 Z2279 112),(R Z5803 u117 117),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3424,Z6978,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),(R Z4805 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z5271,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),Z6220,(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,⟨Z3641,Z7257,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R (R Z7695 u28 28) u116 116),(R u1 Z36 1)⟩,⟨Z1023,(R Z4935 u14 14),Z1023,Z1023⟩,⟨Z1924,(R Z5536 u93 93),Z1924,Z1924⟩,⟨(R u63 Z2842 63),(R Z6676 u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4184 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1199,(R Z5058 u84 84),Z1199,Z1199⟩,⟨Z2159,Z5667,Z2159,Z2159⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z548,Z4703,Z548,Z548⟩,⟨Z1458,(R (R Z5179 u84 84) u117 117),Z1458,Z1458⟩,⟨(R Z2320 u61 61),Z5918,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3472,Z7078,Z3472,Z3472⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4828 u76 76),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1734,(R Z5308 u117 117),Z1734,Z1734⟩,⟨Z2581,Z6292,Z2581,Z2581⟩,⟨Z3707,(R Z7393 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4031 u76 76),(R Z7792 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,(R (R Z4971 u14 14) u93 93),Z1080,Z1080⟩,⟨Z1960,(R (R Z5573 u93 93) u117 117),Z1960,Z1960⟩,⟨(R u57 Z2941 57),(R Z6735 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4384 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5100 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2188 u122 122),Z5711,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3318,(R (R Z6883 u68 68) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4747 u14 14) u76 76) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u63 Z1566 63),(R Z5224 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2370 u14 14) u48 48),(R (R Z6012 u68 68) u104 104),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3524,Z7137,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z845 65),(R Z4851 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,Z5441,Z1759,Z1759⟩,⟨Z2635,(R Z6364 u28 28),Z2635,Z2635⟩,⟨Z3743,(R Z7510 u116 116),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4075 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R Z4994 u14 14),Z1121,Z1121⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5603,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6773 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z436,Z4471,Z436,Z436⟩,⟨(R Z1362 u28 28),(R Z5121 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2244,(R Z5748 u117 117),Z2244,Z2244⟩,⟨Z3372,Z6900,Z3372,Z3372⟩⟩,⟨⟨(R Z699 u94 94),(R Z4771 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5245,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2423 u48 48),(R Z6096 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3579,Z7203,Z3579,Z3579⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4879 u76 76) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5468,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2680,Z6452,Z2680,Z2680⟩,⟨Z3799,(R Z7578 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7644 u28 28),(R u65 Z20 65)⟩,⟨Z971,(R (R Z4919 u14 14) u84 84),Z971,Z971⟩,⟨Z1885,(R Z5516 u93 93),Z1885,Z1885⟩,⟨(R u62 Z2792 62),Z6580,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4132 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R (R Z5025 u14 14) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),(R Z5643 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3069 u127 127),(R Z6823 u68 68),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z517,Z4584,Z517,Z517⟩,⟨Z1390,(R Z5149 u84 84),Z1390,Z1390⟩,⟨(R Z2292 u76 76),Z5823,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3430,(R Z6995 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4813 u76 76) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5277,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2512 57),Z6236,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,(R Z7278 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R Z7733 u28 28),(R u1 Z40 1)⟩,⟨Z1047,(R Z4955 u14 14),Z1047,Z1047⟩,⟨Z1931,(R Z5543 u93 93),Z1931,Z1931⟩,⟨(R (R Z2877 u117 117) u127 127),Z6700,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z334,Z4221,Z334,Z334⟩,⟨(R Z1207 u56 56),(R Z5065 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2164,Z5675,Z2164,Z2164⟩,⟨(R u62 Z3193 62),(R Z6848 u68 68),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z555,(R Z4716 u117 117),Z555,Z555⟩,⟨(R Z1470 u61 61),(R (R Z5188 u84 84) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2332,(R Z5960 u68 68),Z2332,Z2332⟩,⟨Z3500,Z7096,Z3500,Z3500⟩⟩,⟨⟨(R u112 Z794 112),(R (R Z4834 u76 76) u117 117),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1743,(R Z5422 u93 93),Z1743,Z1743⟩,⟨Z2586,Z6308,Z2586,Z2586⟩,⟨Z3713,Z7428,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z161,(R Z4044 u76 76),(R (R Z7810 u104 104) u116 116),Z161⟩,⟨Z1099,(R (R Z4977 u14 14) u93 93),Z1099,Z1099⟩,⟨(R Z1972 u104 104),Z5587,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6744 u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4407 u93 93) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1317 90),(R (R Z5105 u84 84) u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2212,Z5719,Z2212,Z2212⟩,⟨Z3326,Z6887,Z3326,Z3326⟩⟩,⟨⟨Z638,(R (R (R Z4754 u76 76) u84 84) u93 93),Z638,Z638⟩,⟨Z1585,(R Z5229 u93 93),Z1585,Z1585⟩,⟨(R u126 Z2384 126),(R Z6028 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,(R Z7158 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z853 65),(R Z4859 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,Z5446,Z1763,Z1763⟩,⟨(R u99 Z2655 99),(R Z6396 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3756,Z7521,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4080 u14 14),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1127 u94 94),(R Z5000 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5609,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6791 u68 68) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z473,Z4480,Z473,Z473⟩,⟨(R Z1366 u28 28),(R Z5127 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2251,(R Z5757 u117 117),Z2251,Z2251⟩,⟨Z3378,Z6906,Z3378,Z3378⟩⟩,⟨⟨(R Z704 u94 94),(R Z4775 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1649,Z5252,Z1649,Z1649⟩,⟨(R u112 Z2432 112),Z6120,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3594,(R Z7217 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z917,(R Z4892 u76 76),Z917,Z917⟩,⟨Z1829,(R Z5477 u117 117),Z1829,Z1829⟩,⟨(R Z2691 u56 56),(R Z6476 u104 104),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3806,(R Z7591 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,Z7654,(R u65 Z28 65)⟩,⟨Z977,(R Z4925 u14 14),Z977,Z977⟩,⟨Z1897,(R Z5522 u93 93),Z1897,Z1897⟩,⟨(R u126 Z2815 126),(R Z6596 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4147 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5032 u14 14) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z5654,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6828 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z535,Z4628,Z535,Z535⟩,⟨(R u90 Z1421 90),(R Z5155 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2302,(R Z5833 u117 117),Z2302,Z2302⟩,⟨Z3443,Z7023,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4817 u76 76) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1718,Z5286,Z1718,Z1718⟩,⟨(R u121 Z2541 121),Z6252,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,(R Z7322 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3976 u14 14) u76 76),(R (R Z7743 u28 28) u104 104),(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R Z4960 u14 14),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1937,(R Z5549 u93 93),Z1937,Z1937⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6717 u68 68),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4248,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),(R (R Z5088 u84 84) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2173,Z5685,Z2173,Z2173⟩,⟨(R u126 Z3207 126),(R Z6859 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z564,(R (R (R Z4737 u14 14) u76 76) u93 93),Z564,Z564⟩,⟨(R u62 Z1509 62),Z5211,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2344,(R Z5976 u68 68),Z2344,Z2344⟩,⟨Z3506,(R Z7105 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u112 Z804 112),(R Z4840 u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1750,(R Z5429 u93 93),Z1750,Z1750⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6332 u104 104),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3719,Z7453,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z166,(R Z4055 u14 14),(R (R Z7835 u104 104) u116 116),Z166⟩,⟨Z1103,(R Z4982 u14 14),Z1103,Z1103⟩,⟨(R Z1976 u104 104),Z5592,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2957 121),(R Z6751 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4423,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5110 u84 84) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u99 Z2223 99),Z5727,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3339,(R Z6891 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4759 u76 76) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5235,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2391 126),Z6044,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3547,(R Z7170 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z864,(R (R Z4864 u76 76) u117 117),Z864,Z864⟩,⟨(R u99 Z1796 99),Z5454,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u99 Z2659 99),(R Z6412 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3776,Z7531,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z289,(R Z4091 u14 14),Z289,Z289⟩,⟨(R u7 Z1135 7),(R Z5006 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),Z5615,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6796 u28 28) u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u90 Z485 90),Z4516,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1372,(R Z5132 u84 84),Z1372,Z1372⟩,⟨Z2258,(R Z5764 u117 117),Z2258,Z2258⟩,⟨Z3385,Z6926,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4780 u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5258,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2453 u127 127),Z6180,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3611,Z7227,Z3611,Z3611⟩⟩,⟨⟨Z938,(R (R Z4904 u14 14) u84 84),Z938,Z938⟩,⟨Z1833,Z5486,Z1833,Z1833⟩,⟨Z2738,Z6492,Z2738,Z2738⟩,⟨Z3825,(R (R Z7595 u28 28) u116 116),Z3825,Z3825⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38746 ok38746)
