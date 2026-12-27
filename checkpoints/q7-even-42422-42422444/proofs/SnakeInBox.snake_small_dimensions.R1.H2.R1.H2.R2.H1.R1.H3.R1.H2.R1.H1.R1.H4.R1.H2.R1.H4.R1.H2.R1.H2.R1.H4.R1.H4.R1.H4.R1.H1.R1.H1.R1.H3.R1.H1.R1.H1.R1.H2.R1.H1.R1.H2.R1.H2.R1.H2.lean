import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s19980 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150611983537613340730) (lf 155653) (lf 155653)) (node (lf 7449468967) (lf 828753600833699860) (lf 7449468967) (lf 7449468967)) (lf 52232775720983) (lf 837768490630152203)) (node (node (lf 10182981059645083369476) (lf 15301640264) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639157) (lf 101166076461092) (lf 12416639157) (lf 12416639157)) (lf 15504007363) (lf 1008892084881113116)) (node (node (lf 10805813397) (lf 1053965465221333078) (lf 10805813397) (lf 10805813397)) (node (lf 13356277955) (lf 8191327250706466537534) (lf 13356277955) (lf 13356277955)) (lf 131407411994799) (lf 8486511174787770613804)) (node (node (lf 15369347237) (lf 5682272791614206427148) (lf 15369347237) (lf 15369347237)) (lf 1053962173398212802) (lf 3326229) (lf 9150639001836842729524))) (node (node (node (lf 188423) (lf 8412634137495366893632) (lf 188423) (lf 188423)) (node (lf 62126769446957) (lf 7010483406417541988374) (lf 62126769446957) (lf 62126769446957)) (lf 16711885013) (lf 15435874315)) (node (node (lf 12282224791) (lf 1008918473160179788) (lf 12282224791) (lf 12282224791)) (node (lf 34088820293674) (lf 8191210143922015158310) (lf 34088820293674) (lf 34088820293674)) (lf 125909249589412) (lf 125354795368476)) (node (node (lf 14966595743) (lf 8855464095949909688410) (lf 14966595743) (lf 14966595743)) (lf 125907840311491) (lf 811091) (lf 9150404814656219037748)) (node (node (lf 12416508069) (lf 720652913172807692) (lf 12416508069) (lf 12416508069)) (lf 6375989319) (lf 3195173) (lf 7822338321638029361206))) (node (node (node (lf 112161730035853) (lf 125357211287616) (lf 112161730035853) (lf 112161730035853)) (node (lf 3959873587) (lf 7305631313796454940698) (lf 3959873587) (lf 3959873587)) (lf 1826911) (lf 8412526031313100505116)) (node (node (lf 1269787) (lf 9150666036628746534988) (lf 1269787) (lf 1269787)) (node (lf 1581229) (lf 972878686393663536) (lf 1581229) (lf 1581229)) (lf 66527500755045) (lf 8486322023603420708908)) (node (node (lf 10805829789) (lf 8855473108646722584676) (lf 10805829789) (lf 10805829789)) (lf 98531217821735768226848774) (lf 7986798647) (lf 1116991671688036404)) (node (node (lf 90068884478223274941366282) (lf 828759097855049740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16175079629) (lf 3309873) (lf 9150593966940080570422))) (node (node (node (lf 1543675923) (lf 125351037157448) (lf 1543675923) (lf 1543675923)) (node (lf 3557064724) (lf 828755800662294560) (lf 3557064724) (lf 3557064724)) (lf 6510329888) (lf 1026906483658915868)) (node (node (lf 981886983818403986) (lf 9150611997831264501844) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 864796144299327662) (lf 1071965575314260038) (lf 864796144299327662) (lf 864796144299327662)) (lf 129207851638955) (lf 11543314476)) (node (node (lf 15235080355) (lf 5534689831825006821388) (lf 15235080355) (lf 15235080355)) (lf 99739700883462732043010058) (lf 16711876792) (lf 981883680853770292)) (node (node (lf 26391299309604) (lf 8781541968785162420236) (lf 26391299309604) (lf 26391299309604)) (lf 48933972369429) (lf 3211615) (lf 1008908577555415098)))) (node (node (node (node (lf 286739) (lf 9150639005135377612858) (lf 286739) (lf 286739)) (node (lf 16040468655) (lf 7969786154746709934100) (lf 16040468655) (lf 16040468655)) (lf 53332287348821) (lf 12214255627)) (node (node (lf 117108525670547) (lf 15435874376) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 7453250308979743342630) (lf 136902151184567) (lf 136902151184567)) (lf 8634112179769926238370) (lf 1116978477548617756)) (node (node (lf 2214846491) (lf 1035953265466703958) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 1071961172301643838) (lf 13624729795) (lf 13624729795)) (lf 1080995317645164718) (lf 9150611975841031946284)) (node (node (lf 10846928735012479320070) (lf 6272586616372495335436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5167988748) (lf 3277079) (lf 136351522422836))) (node (node (node (lf 221195) (lf 8043735284817523802176) (lf 221195) (lf 221195)) (node (lf 11216124835161333678096) (lf 747680008495218710) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 52232909840411) (lf 16643981323)) (node (node (lf 1319063) (lf 119860458373196) (lf 1319063) (lf 1319063)) (node (lf 12819325099) (lf 972878685991010346) (lf 12819325099) (lf 12819325099)) (lf 61029942616103) (lf 126454307012636)) (node (node (lf 12819095703) (lf 128657491050586) (lf 12819095703) (lf 12819095703)) (lf 125358017388738) (lf 2023651) (lf 7527136372163099492404)) (node (node (lf 1515687) (lf 828753600296828940) (lf 1515687) (lf 1515687)) (lf 1695943) (lf 3227943) (lf 9150503894947532996662))) (node (node (node (lf 647179) (lf 1035940071326974024) (lf 647179) (lf 647179)) (node (lf 12148170899) (lf 7969741122048971030554) (lf 12148170899) (lf 12148170899)) (lf 12913153249393488019486) (lf 98966515908636)) (node (node (lf 85232590831888008332066826) (lf 1053958868151484500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1417373) (lf 855780693203468336) (lf 1417373) (lf 1417373)) (lf 66527500755017) (lf 9150422824656682041388)) (node (node (lf 15101075617) (lf 9150639028225121796196) (lf 15101075617) (lf 15101075617)) (lf 126457663250626) (lf 16577781943) (lf 8265060178308352278580)) (node (node (lf 129204361715875) (lf 972878683977744396) (lf 129204361715875) (lf 129204361715875)) (lf 16107962574) (lf 3342661) (lf 9150611981338590085174))) (node (node (node (lf 10403111059) (lf 136347495612488) (lf 10403111059) (lf 10403111059)) (node (lf 12148056213) (lf 101165808025632) (lf 12148056213) (lf 12148056213)) (lf 15101321377) (lf 1116978477548503068)) (node (node (lf 18143888236557) (lf 9150621005030519259220) (lf 18143888236557) (lf 18143888236557)) (node (lf 860289795624386718) (lf 1071975470918910040) (lf 860289795624386718) (lf 860289795624386718)) (lf 129207784521898) (lf 8265096202707324796972)) (node (node (lf 1351717) (lf 6124985642184786214924) (lf 1351717) (lf 1351717)) (lf 129206509478091) (lf 3178765) (lf 12080300084)) (node (node (lf 97318390292621) (lf 1071933684510949388) (lf 97318390292621) (lf 97318390292621)) (lf 48384216547348) (lf 3285391) (lf 12482838586)))) (node (node (node (node (lf 1335443) (lf 981890277923422272) (lf 1335443) (lf 1335443)) (node (lf 12819226791) (lf 972878684514615316) (lf 12819226791) (lf 12819226791)) (lf 66526963769431) (lf 116553870278663)) (node (node (lf 954862087519248530) (lf 1117024657037197384) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515701) (lf 882806693175001126) (lf 1515701) (lf 1515701)) (lf 57181383442500) (lf 8412724189696705167388)) (node (node (lf 2080595991) (lf 1080990361923141718) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 8191327255104513048646) (lf 15235375299) (lf 15235375299)) (lf 7584202856) (lf 126455380754476)) (node (node (lf 12282290339) (lf 7231817308207136849932) (lf 12282290339) (lf 12282290339)) (lf 13758980237) (lf 3244315) (lf 954863182198407222))) (node (node (node (lf 42334217805837) (lf 116561118134336) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 999900282413105174) (lf 16174686381) (lf 16174686381)) (lf 122610245066955) (lf 7822194192156302082076)) (node (node (lf 1319061) (lf 9150593979034708475980) (lf 1319061) (lf 1319061)) (node (lf 12550758555) (lf 7969849217236121141290) (lf 12550758555) (lf 12550758555)) (lf 135805726941351) (lf 131951865233436)) (node (node (lf 1318945) (lf 8486529217773582450784) (lf 1318945) (lf 1318945)) (lf 1630279) (lf 1859763) (lf 105565196386356)) (node (node (lf 1515697) (lf 8191102043237306908684) (lf 1515697) (lf 1515697)) (lf 14966972619) (lf 3162411) (lf 9150539923744552026166))) (node (node (node (lf 1433759) (lf 1008922871206674504) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 972878684917268506) (lf 12550824099) (lf 12550824099)) (lf 123160269373598) (lf 9150404801462079504412)) (node (node (lf 120407060603027) (lf 9150566961834990714964) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244527) (lf 972881985465417790) (lf 35738356244527) (lf 35738356244527)) (lf 66528037642313) (lf 105564659515436)) (node (node (lf 2885984291) (lf 136354743648356) (lf 2885984291) (lf 2885984291)) (lf 57729259987013) (lf 66528373178456) (lf 9150503893848021368884)) (node (node (lf 1053944579064430763) (lf 7305766414088694906892) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6107603027) (lf 3260743) (lf 126456051843126))) (node (node (node (lf 7748434236364146507923) (lf 1035951066443415624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 531458844581576742) (lf 8191210140623480274976) (lf 531458844581576742) (lf 531458844581576742)) (lf 6913040483) (lf 8855355975473992138780)) (node (node (lf 17594132414476) (lf 131955623329876) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362584096) (lf 7969876249829001691198) (lf 4362584096) (lf 4362584096)) (lf 110620845065368920025317422) (lf 116559775957036)) (node (node (lf 55528894275589) (lf 7010429357724455305228) (lf 55528894275589) (lf 55528894275589)) (lf 120410416439491) (lf 3293453) (lf 8634085131775761973300)) (node (node (lf 3288719403) (lf 7305604288900155785236) (lf 3288719403) (lf 3288719403)) (lf 117112149942421) (lf 3187075) (lf 8412670162993851039802)))) (node (node (node (node (lf 1409392645) (lf 1080969471201968192) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 855765300040679444) (lf 1450033) (lf 1450033)) (lf 66526426865737) (lf 1117012562409111563)) (node (node (lf 10256777044238822162438) (lf 8486457149184428113996) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711688377) (lf 999900283486847014) (lf 16711688377) (lf 16711688377)) (lf 125909316706469) (lf 123155772080156)) (node (node (lf 6375596055) (lf 1117024657037197398) (lf 6375596055) (lf 6375596055)) (lf 55531042054213) (lf 16175186096) (lf 136350985551916)) (node (node (lf 15503646887) (lf 828750301761896460) (lf 15503646887) (lf 15503646887)) (lf 1695823) (lf 3178785) (lf 1035927976699035702))) (node (node (node (lf 81000834017453136196747268) (lf 9150593972437638709312) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3691421747) (lf 7453376400973216923670) (lf 3691421747) (lf 3691421747)) (lf 122060489244874) (lf 9150359765465805717532)) (node (node (lf 1515681) (lf 125358016593996) (lf 1515681) (lf 1515681)) (node (lf 1532085) (lf 8781541985277836836906) (lf 1532085) (lf 1532085)) (lf 1108012517094375590) (lf 8412526040109193527340)) (node (node (lf 10625756950164884652048) (lf 128657893703776) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 56630687948871) (lf 8121147495) (lf 1008905279020531764)) (node (node (lf 32438747504683) (lf 7305676342096147333132) (lf 32438747504683) (lf 32438747504683)) (lf 16040845519) (lf 3178801) (lf 1080963973643943990))) (node (node (node (lf 2214731789) (lf 1080980466318344264) (lf 2214731789) (lf 2214731789)) (node (lf 29140480991253) (lf 8191210137324945391642) (lf 29140480991253) (lf 29140480991253)) (lf 1843297) (lf 9150449837458353291292)) (node (node (lf 120409073868947) (lf 9150593983432754987092) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691372719) (lf 909835988728627270) (lf 106115691372719) (lf 106115691372719)) (lf 60480320979018) (lf 1026915279751938092)) (node (node (lf 12013838499) (lf 136354877866086) (lf 12013838499) (lf 12013838499)) (lf 50033081294923) (lf 16712122584) (lf 8486457135990288580660)) (node (node (lf 26941055131685) (lf 8781505939988143390732) (lf 26941055131685) (lf 26941055131685)) (lf 14295916691) (lf 3195211) (lf 136351656640566))) (node (node (node (lf 46732801187861) (lf 1035953265466703944) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 828755800930730020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15772459235) (lf 8486457122796149047324)) (node (node (lf 88521223397517) (lf 1080983764853276758) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 7969885257028256448574) (lf 1597507) (lf 1597507)) (lf 132507192090799) (lf 1116987273641639980)) (node (node (lf 12148056227) (lf 7969660049559096819724) (lf 12148056227) (lf 12148056227)) (lf 981897982156300482) (lf 3260687) (lf 9150611980239078457396)) (node (node (lf 3154468903) (lf 7231844334202947633172) (lf 3154468903) (lf 3154468903)) (lf 972894631594852500) (lf 10469212171) (lf 1116994970223034426))))) (node (node (node (node (node (lf 155659) (lf 125356808634426) (lf 155659) (lf 155659)) (node (lf 7449600047) (lf 828755799856988180) (lf 7449600047) (lf 7449600047)) (lf 48934106488855) (lf 1116991671687872523)) (node (node (lf 10537312403) (lf 1053968763756265544) (lf 10537312403) (lf 10537312403)) (node (lf 12416639157) (lf 1071957877390688292) (lf 12416639157) (lf 12416639157)) (lf 15504007331) (lf 1026906483659030556)) (node (node (lf 10537312397) (lf 1080987063388209238) (lf 10537312397) (lf 10537312397)) (node (lf 13624713411) (lf 972881980096708670) (lf 13624713411) (lf 13624713411)) (lf 1080995317913796814) (lf 8634085127377715462188)) (node (node (lf 15369412773) (lf 828744804203675660) (lf 15369412773) (lf 15369412773)) (lf 1679437) (lf 3162391) (lf 128654940913716))) (node (node (node (lf 319495) (lf 9150503900445091135552) (lf 319495) (lf 319495)) (node (lf 62126769446929) (lf 720658410730946582) (lf 62126769446929) (lf 62126769446929)) (lf 16711950553) (lf 15704342539)) (node (node (lf 100615985488019) (lf 1026932871938097228) (lf 100615985488019) (lf 100615985488019)) (node (lf 34088820293658) (lf 855775195645329446) (lf 34088820293658) (lf 34088820293658)) (lf 15369535652) (lf 8634112140179386712092)) (node (node (lf 10671579287) (lf 125358956118106) (lf 10671579287) (lf 10671579287)) (lf 125908377182403) (lf 811059) (lf 100067638165556)) (node (node (lf 1368229) (lf 7969732107153134878732) (lf 1368229) (lf 1368229)) (lf 7449731143) (lf 3227941) (lf 8412634131997808754742))) (node (node (node (lf 112161730035853) (lf 126456722931776) (lf 112161730035853) (lf 112161730035853)) (node (lf 12282405043) (lf 720660609754202138) (lf 12282405043) (lf 12282405043)) (lf 53332690034775) (lf 8486313007608072929308)) (node (node (lf 50029725442067) (lf 136353133035596) (lf 50029725442067) (lf 50029725442067)) (node (lf 1581213) (lf 101166881767472) (lf 1581213) (lf 1581213)) (lf 57731273498697) (lf 8633895976193365557292)) (node (node (lf 12953329823) (lf 9150621013826612281444) (lf 12953329823) (lf 12953329823)) (lf 98531217821735768159698950) (lf 7986667575) (lf 12080185396)) (node (node (lf 129204361732267) (lf 7969786150348663422988) (lf 129204361732267) (lf 129204361732267)) (lf 15034073292) (lf 3162431) (lf 123157516910646))) (node (node (node (lf 1812111379) (lf 126450683002952) (lf 1812111379) (lf 1812111379)) (node (lf 12148170917) (lf 891813892027105312) (lf 12148170917) (lf 12148170917)) (lf 6510280736) (lf 1035913683047874588)) (node (node (lf 981886983952621714) (lf 125358553464916) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864796144299327646) (lf 972888582535184458) (lf 864796144299327646) (lf 864796144299327646)) (lf 130857656139978) (lf 9150503889449974857772)) (node (node (lf 12013887651) (lf 5682263784414951669772) (lf 12013887651) (lf 12013887651)) (lf 99740291179273090748661770) (lf 3195139) (lf 1008905279020646452)) (node (node (lf 26391299309580) (lf 909804097522712588) (lf 26391299309580) (lf 26391299309580)) (lf 46734814781461) (lf 3277151) (lf 1035930175722291258)))) (node (node (node (node (lf 548883) (lf 9150666026733141884986) (lf 548883) (lf 548883)) (node (lf 11745452199) (lf 855785094202769428) (lf 11745452199) (lf 11745452199)) (lf 48934106603593) (lf 12482723851)) (node (node (lf 117110136283283) (lf 1080992560946430024) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515703) (lf 828759099599880230) (lf 1515703) (lf 1515703)) (lf 1876069) (lf 10469687324)) (node (node (lf 2214846487) (lf 1080989262411497558) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 1071964470836527172) (lf 14161600707) (lf 14161600707)) (lf 1076488969238724782) (lf 125355869110316)) (node (node (lf 10847144907794593103878) (lf 6493947545257412608012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 42336164282380) (lf 3326231) (lf 9150422830154240180278))) (node (node (node (lf 352267) (lf 8265096213702441074752) (lf 352267) (lf 352267)) (node (lf 12953460911) (lf 7453250300183650320406) (lf 12953460911) (lf 12953460911)) (lf 51683154083914) (lf 7084324429206577840156)) (node (node (lf 12416458903) (lf 8412724216084984234060) (lf 12416458903) (lf 12416458903)) (node (lf 12819325083) (lf 101166479114282) (lf 12819325083) (lf 12819325083)) (lf 57731273252903) (lf 9150638988642703196188)) (node (node (lf 14966579351) (lf 9150666044325327929434) (lf 14966579351) (lf 14966579351)) (lf 125358554259650) (lf 2023635) (lf 864790090273521716)) (node (node (lf 12416589989) (lf 7010510422517748121612) (lf 12416589989) (lf 12416589989)) (lf 1827023) (lf 3260711) (lf 112162400469046))) (node (node (node (lf 647199) (lf 1117004865827602504) (lf 647199) (lf 647199)) (node (lf 12550856883) (lf 828755800259641370) (lf 12550856883) (lf 12550856883)) (lf 123710025195727) (lf 819740898920677404)) (node (node (lf 87421711769747) (lf 1080980466318360660) (lf 87421711769747) (lf 87421711769747)) (node (lf 864793395117523100) (lf 882809992917844030) (lf 864793395117523100) (lf 864793395117523100)) (lf 66528037642341) (lf 8412580083304722071596)) (node (node (lf 1008911880453079196) (lf 128658162139236) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 15436669122) (lf 136356019617974) (lf 8412634130898297126964)) (node (node (lf 129205167022243) (lf 999900281742016524) (lf 129205167022243) (lf 129205167022243)) (lf 16107962572) (lf 3162439) (lf 125356540198966))) (node (node (node (lf 14161207443) (lf 704584) (lf 14161207443) (lf 14161207443)) (node (lf 828761849185206420) (lf 7231979448788838760480) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101272225) (lf 10469572636)) (node (node (lf 15944730714125) (lf 126458065109076) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 122058139566174) (lf 1581121) (lf 1581121)) (lf 1071985919098699946) (lf 8412670155297269645356)) (node (node (lf 29140078338083) (lf 6272559594774731063308) (lf 29140078338083) (lf 29140078338083)) (lf 120410282221763) (lf 3195149) (lf 9150566944242804670516)) (node (node (lf 11611234469) (lf 828747003763834900) (lf 11611234469) (lf 11611234469)) (lf 46734747664404) (lf 3309935) (lf 7822338323837052616762)))) (node (node (node (node (lf 1597587) (lf 1008911876090298432) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 101165002719252) (lf 16040452263) (lf 16040452263)) (lf 66526426882121) (lf 1117009263874179083)) (node (node (lf 1237015) (lf 16107044936) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 891813892429758502) (lf 16711622837) (lf 16711622837)) (lf 57181383442468) (lf 8486511165991677591580)) (node (node (lf 4228112411) (lf 15435874390) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 999907975907491910) (lf 1613893) (lf 1613893)) (lf 62129789796400) (lf 9150638997438796218412)) (node (node (lf 15503515811) (lf 7305604284502109274124) (lf 15503515811) (lf 15503515811)) (lf 112713566560397) (lf 3277083) (lf 100061330079798))) (node (node (node (lf 80999653353768227677749252) (lf 981890277923536960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174817457) (lf 101165136936982) (lf 16174817457) (lf 16174817457)) (lf 122610245066907) (lf 8412490002516081475612)) (node (node (lf 12416458901) (lf 8486529206778466173004) (lf 12416458901) (lf 12416458901)) (node (lf 105015911211163) (lf 8191210146121038413866) (lf 105015911211163) (lf 105015911211163)) (lf 1108016365720846534) (lf 136349911810076)) (node (node (lf 35736342732817) (lf 125359358771296) (lf 35736342732817) (lf 35736342732817)) (lf 56630151028807) (lf 1728691) (lf 918833285130944564)) (node (node (lf 101166882275492) (lf 747674510937079820) (lf 101166882275492) (lf 101166882275492)) (lf 16040714443) (lf 3195179) (lf 116560447045686))) (node (node (node (lf 1695903) (lf 1026937269984591944) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 999900282681540634) (lf 12550824083) (lf 12550824083)) (lf 1008928926708908190) (lf 100066027552796)) (node (node (lf 120409073885339) (lf 119860995244116) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244511) (lf 999903583229689918) (lf 35738356244511) (lf 35738356244511)) (lf 13282196226605860028488) (lf 954857684640268332)) (node (node (lf 2886000675) (lf 9150639029324633423974) (lf 2886000675) (lf 2886000675)) (lf 57730333745223) (lf 8121139304) (lf 112162266251316)) (node (node (lf 1053944578930204834) (lf 7969849200743446724620) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6107619411) (lf 3293511) (lf 9150639002936354357302))) (node (node (node (lf 1220629) (lf 1053965465221333064) (lf 1220629) (lf 1220629)) (node (lf 531458844581576726) (lf 855771897110446112) (lf 531458844581576726) (lf 531458844581576726)) (lf 7181475939) (lf 9150503880653881835548)) (node (node (lf 15944663597068) (lf 136353669906516) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362469408) (lf 8191237178713918963774) (lf 4362469408) (lf 4362469408)) (lf 13503521126143398363182) (lf 1008900880974135340)) (node (node (lf 10773132750418740527108) (lf 7231790286609372577804) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 129206509461699) (lf 3162383) (lf 9150593965840568942644)) (node (node (lf 3288719399) (lf 693635713455046676) (lf 3288719399) (lf 3288719399)) (lf 119311307415701) (lf 3219847) (lf 8486457139288823463994)))) (node (node (node (node (lf 2483134469) (lf 1116998268757803072) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622125) (lf 5903651740395191353366) (lf 35737416622125) (lf 35737416622125)) (lf 66526963769417) (lf 1026943867054456843)) (node (node (lf 10256777044239291965446) (lf 8855392030659290234956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2039993) (lf 101166210678822) (lf 2039993) (lf 2039993)) (lf 15369781444) (lf 8486529180390187106332)) (node (node (lf 6375858207) (lf 16107044950) (lf 6375858207) (lf 6375858207)) (lf 55531042086981) (lf 974947) (lf 819754093060210740)) (node (node (lf 127005875298467) (lf 7010483400919983849484) (lf 127005875298467) (lf 127005875298467)) (lf 5302214727) (lf 3211553) (lf 1080963973643829302))) (node (node (node (lf 11544002701) (lf 123158187999296) (lf 11544002701) (lf 11544002701)) (node (lf 3959857203) (lf 828750302701420570) (lf 3959857203) (lf 3959857203)) (lf 122060489244826) (lf 94568469331996)) (node (node (lf 1777825) (lf 8855473095452583051340) (lf 1777825) (lf 1777825)) (node (lf 1532077) (lf 1071950177185366058) (lf 1532077) (lf 1532077)) (lf 1108016365720617126) (lf 8633886968994110799916)) (node (node (lf 87046201075363972919820304) (lf 9150666047623862812768) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 98530627489893313900199942) (lf 8121147479) (lf 1026919677798449204)) (node (node (lf 58827831877675) (lf 7453250294686092181516) (lf 58827831877675) (lf 58827831877675)) (lf 15101190349) (lf 3211569) (lf 12214517814))) (node (node (node (lf 3288473613) (lf 1117009263874179144) (lf 3288473613) (lf 3288473613)) (node (lf 3557179428) (lf 8781559990880253329434) (lf 3557179428) (lf 3557179428)) (lf 53332690018337) (lf 954848888547246108)) (node (node (lf 837756402579759250) (lf 123159530176596) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115691372703) (lf 972886383511928902) (lf 106115691372703) (lf 106115691372703)) (lf 60480320978986) (lf 1035922479140896812)) (node (node (lf 15235063971) (lf 9150666053121420951658) (lf 15235063971) (lf 15235063971)) (lf 50032947060803) (lf 16712122552) (lf 8855392017465150701620)) (node (node (lf 26941055131661) (lf 7453376395475658784780) (lf 26941055131661) (lf 26941055131661)) (lf 14698569923) (lf 3342667) (lf 864793387868880954))) (node (node (node (lf 46732801122309) (lf 1053967664244621384) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076626847213796245654) (lf 7969759141945038684196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15369789635) (lf 9150539909450900865052)) (node (node (lf 10805813403) (lf 1117012562409111638) (lf 10805813403) (lf 10805813403)) (node (lf 4765294659) (lf 8191246185913173721150) (lf 4765294659) (lf 4765294659)) (lf 132507192058063) (lf 11543429164)) (node (node (lf 15369281699) (lf 8191020978444014092300) (lf 15369281699) (lf 15369281699)) (lf 1053955576194228418) (lf 3293455) (lf 125356405981236)) (node (node (lf 4228243499) (lf 7305631310497920057364) (lf 4228243499) (lf 4228243499)) (lf 117112082825364) (lf 1008900880973791243) (lf 12482953274))))) (node (node (node (node (node (lf 286731) (lf 8855473085556978401338) (lf 286731) (lf 286731)) (node (lf 11879702699) (lf 7969759133148945661972) (lf 11879702699) (lf 11879702699)) (lf 52232641372183) (lf 12080021515)) (node (node (lf 12147925139) (lf 1080990361923141704) (lf 12147925139) (lf 12147925139)) (node (lf 12953526455) (lf 7231979450987862016036) (lf 12953526455) (lf 12953526455)) (lf 15772442819) (lf 1053928081825906716)) (node (node (lf 720662262378037388) (lf 1117015860944044118) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 8781623061066245931070) (lf 14161584323) (lf 14161584323)) (lf 1080995317913796782) (lf 9150593961442522431532)) (node (node (lf 1026919682631049378) (lf 8781325796003048243212) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 42336231399437) (lf 3211543) (lf 9150666023434607001652))) (node (node (node (lf 581639) (lf 112163071557696) (lf 581639) (lf 581639)) (node (lf 11215908654132681342992) (lf 828752501456273430) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 136354476007636) (lf 16107044875)) (node (node (lf 100066162565266) (lf 1080976068271849548) (lf 100066162565266) (lf 100066162565266)) (node (lf 34088820228122) (lf 7969786166841337839658) (lf 34088820228122) (lf 34088820228122)) (lf 1892455) (lf 8855473069064303984668)) (node (node (lf 12819095707) (lf 126458467762266) (lf 12819095707) (lf 12819095707)) (lf 125908377247941) (lf 679987) (lf 9150422829054728552500)) (node (node (lf 12416589991) (lf 738667311682322444) (lf 12416589991) (lf 12416589991)) (lf 7449862223) (lf 3162407) (lf 8486421108292781178934))) (node (node (node (lf 385041) (lf 128655746220096) (lf 385041) (lf 385041)) (node (lf 12550840499) (lf 828753601236353050) (lf 12550840499) (lf 12550840499)) (lf 52232909938767) (lf 8633886960198017777692)) (node (node (lf 50031738724379) (lf 1008922871206690900) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482925) (lf 7231979457584931782704) (lf 1482925) (lf 1482925)) (lf 66528037642343) (lf 9150404810258172526636)) (node (node (lf 15100813471) (lf 126459138850916) (lf 15100813471) (lf 15100813471)) (lf 127007486173379) (lf 16712130791) (lf 7822338320538517733428)) (node (node (lf 129204227498147) (lf 891813890684928012) (lf 129204227498147) (lf 129204227498147)) (lf 16107815116) (lf 3350935) (lf 8486529194683838267446))) (node (node (node (lf 1812127763) (lf 128649974693960) (lf 1812127763) (lf 1812127763)) (node (lf 12148170901) (lf 972878685319921696) (lf 12148170901) (lf 12148170901)) (lf 15101321433) (lf 1053928081825792028)) (node (node (lf 1286173) (lf 8634112170965712289876) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 111063023288394) (lf 864796144299262110) (lf 864796144299262110)) (lf 130857656139946) (lf 112161729380396)) (node (node (lf 15235113123) (lf 5903624713299868942348) (lf 15235113123) (lf 15235113123)) (lf 99740291233317385855918090) (lf 3260675) (lf 1080962874132316212)) (node (node (lf 26391299260428) (lf 8191327223218675843084) (lf 26391299260428) (lf 26391299260428)) (lf 48933972254741) (lf 3318163) (lf 1080966172667084858)))) (node (node (node (node (lf 548899) (lf 136351925076026) (lf 548899) (lf 548899)) (node (lf 12819226795) (lf 891813891221798932) (lf 12819226795) (lf 12819226795)) (lf 66526426882133) (lf 1116998268757737483)) (node (node (lf 14295474325) (lf 1117021358502264904) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 8781442903887011250214) (lf 16711622839) (lf 16711622839)) (lf 57731139264549) (lf 9150566931048665137180)) (node (node (lf 4228128799) (lf 1117018059967332438) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 7969903275824812474438) (lf 15235342531) (lf 15235342531)) (lf 1974385) (lf 8855473077860397006892)) (node (node (lf 10847144912192639614982) (lf 828747003226963980) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 5167939596) (lf 3162395) (lf 864791188845625398))) (node (node (node (lf 614411) (lf 8486457142587358347328) (lf 614411) (lf 614411)) (node (lf 16174686383) (lf 909828289865531414) (lf 16174686383) (lf 16174686383)) (lf 51683154083866) (lf 774704902646890524)) (node (node (lf 1515671) (lf 8486511192379956658252) (lf 1515671) (lf 1515671)) (node (lf 12550824107) (lf 7231979454286396899370) (lf 12550824107) (lf 12550824107)) (lf 61029808136231) (lf 128653330300956)) (node (node (lf 14966841503) (lf 131956025983066) (lf 14966841503) (lf 14966841503)) (lf 1026937276964839618) (lf 2023603) (lf 8633941016587685855284)) (node (node (lf 1450149) (lf 7305658327697637818380) (lf 1450149) (lf 1450149)) (lf 1958095) (lf 3309863) (lf 8265096208204882935862))) (node (node (node (lf 647215) (lf 13690830920) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 855785094605422618) (lf 12282388643) (lf 12282388643)) (lf 123710025195679) (lf 8486322014807327686684)) (node (node (lf 120407194837147) (lf 1117009263874195540) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 891817192172601406) (lf 1564735) (lf 1564735)) (lf 62129454227529) (lf 8633941012189639344172)) (node (node (lf 1335331) (lf 9150666049822886068324) (lf 1335331) (lf 1335331)) (lf 15436726471) (lf 2039929) (lf 8633995059783214399540)) (node (node (lf 837765199746654370) (lf 101164465848332) (lf 837765199746654370) (lf 837765199746654370)) (lf 1728595) (lf 3211591) (lf 8634112154473037873206))) (node (node (node (lf 12013756563) (lf 1035947767908483144) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 7305766425083811184672) (lf 1499191) (lf 1499191)) (lf 123709958062240) (lf 7822338307344378200092)) (node (node (lf 18143888187405) (lf 9150639019429028773972) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 130854232637544) (lf 35738356162593) (lf 35738356162593)) (lf 1957999) (lf 8486457131592242069548)) (node (node (lf 55528894275619) (lf 6493920523659648335884) (lf 55528894275619) (lf 55528894275619)) (lf 129206375243971) (lf 3244301) (lf 119858847760436)) (node (node (lf 792728653582860428) (lf 7010456383720266088468) (lf 792728653582860428) (lf 792728653582860428)) (lf 48384216432660) (lf 3342703) (lf 9150503897146556252218)))) (node (node (node (node (lf 1597603) (lf 1026926274868215872) (lf 1597603) (lf 1597603)) (node (lf 16040583343) (lf 7305766418486741418004) (lf 16040583343) (lf 16040583343)) (lf 53332287332425) (lf 136347495612427)) (node (node (lf 10256632915856606773254) (lf 16643981384) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622837) (lf 909828290939273254) (lf 16711622837) (lf 16711622837)) (lf 55531914428452) (lf 8634085118581622439964)) (node (node (lf 6375596059) (lf 1117021358502264918) (lf 6375596059) (lf 6375596059)) (lf 46734412161093) (lf 7584153648) (lf 128654404042796)) (node (node (lf 12282355879) (lf 693631315408535564) (lf 12282355879) (lf 12282355879)) (lf 13758931085) (lf 3293467) (lf 1008906378532159542))) (node (node (node (lf 81000833945388945089052676) (lf 12885606464) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080969475564880044) (lf 7305766419586253045782) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 122610245001371) (lf 8486276978811053899804)) (node (node (lf 1515669) (lf 8855464088253328293964) (lf 1515669) (lf 1515669)) (node (lf 855786745484361882) (lf 855777394668585002) (lf 855786745484361882) (lf 855786745484361882)) (lf 1108016365720846502) (lf 7084360466799689891884)) (node (node (lf 53330676293661) (lf 126458870415456) (lf 53330676293661) (lf 53330676293661)) (lf 56630687899719) (lf 135255098540210) (lf 954862082686779444)) (node (node (lf 1400875) (lf 8781397853597086302220) (lf 1400875) (lf 1400875)) (lf 14966972615) (lf 3244331) (lf 1008906378532274230))) (node (node (node (lf 1695919) (lf 1035944469373550664) (lf 1695919) (lf 1695919)) (node (lf 6863008549520194945170) (lf 7231979445490303877146) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 123160269275294) (lf 9150422815860589019164)) (node (node (lf 120407194820755) (lf 8486511196778003169364) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356211759) (lf 104465953521726) (lf 35738356211759) (lf 35738356211759)) (lf 1925227) (lf 94563771940908)) (node (node (lf 11208532131) (lf 9150666050922397696102) (lf 11208532131) (lf 11208532131)) (lf 57730333745221) (lf 8121139288) (lf 954862082821095476)) (node (node (lf 1053944579064422562) (lf 8191210129628363997196) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14698586323) (lf 3342663) (lf 9150666024534118629430))) (node (node (node (lf 29139004465171) (lf 1117015860944044104) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 8191327234213792120864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7181492323) (lf 112160655638556)) (node (node (lf 17594132365324) (lf 1026940568519524438) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953526433) (lf 882809987549134910) (lf 12953526433) (lf 12953526433)) (lf 132507192090855) (lf 1026915279752052780)) (node (node (lf 10773348923200854310916) (lf 7305577262904345001996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 129207314800843) (lf 3211535) (lf 123157382692916)) (node (node (lf 4228259887) (lf 828750302298767380) (lf 4228259887) (lf 4228259887)) (lf 118761551708356) (lf 810733698323546123) (lf 9150539925943575281722)))) (node (node (node (node (lf 4630618117) (lf 12885491776) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446959) (lf 828747003898052630) (lf 62126769446959) (lf 62126769446959)) (lf 12691792317210438565960) (lf 1117015860944044043)) (node (node (lf 10671546515) (lf 9150539935839179931724) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 1071957877524906022) (lf 1531963) (lf 1531963)) (lf 15369781412) (lf 8634103132980131954716)) (node (node (lf 10805829787) (lf 16643981398) (lf 10805829787) (lf 10805829787)) (lf 97926090784102505085681668) (lf 974931) (lf 8412535051706494795828)) (node (node (lf 1035927981531652258) (lf 7231844329804901122060) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 6375989323) (lf 3244321) (lf 1116992771199664182))) (node (node (node (lf 13691486349) (lf 8634103152771341254720) (lf 13691486349) (lf 13691486349)) (node (lf 3557187619) (lf 7010483408616565243930) (lf 3557187619) (lf 3557187619)) (lf 122060489179290) (lf 810733699665920028)) (node (node (lf 1777849) (lf 9150621000632472748108) (lf 1777849) (lf 1777849)) (node (lf 1532061) (lf 891813893100847152) (lf 1532061) (lf 1532061)) (lf 9076870067985174806694) (lf 9150395803058917769260)) (node (node (lf 10625756967207516225552) (lf 131956428636256) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 98531217785703672605851654) (lf 8121147447) (lf 1035926877187407924)) (node (node (lf 58827831894059) (lf 7969759128750899150860) (lf 58827831894059) (lf 58827831894059)) (lf 16174932173) (lf 3244337) (lf 8486484158687564480566))) (node (node (node (lf 3288604689) (lf 14227767368) (lf 3288604689) (lf 3288604689)) (node (lf 3557179412) (lf 8191327230915257237530) (lf 3557179412) (lf 3557179412)) (lf 6510329944) (lf 85767678918684)) (node (node (lf 981871590655615122) (lf 8486529211176512684116) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911309487) (lf 999907981276201030) (lf 105015911309487) (lf 105015911309487)) (lf 58830449360938) (lf 1080958476085690412)) (node (node (lf 11476983971) (lf 136355146301546) (lf 11476983971) (lf 11476983971)) (lf 58829979623499) (lf 136905708208312) (lf 9150539922645040398388)) (node (node (lf 24741897609229) (lf 8191246158425383026700) (lf 24741897609229) (lf 24741897609229)) (lf 14698569875) (lf 3178841) (lf 9150449853951027707962))) (node (node (node (lf 10182836931262867980292) (lf 1080989262411497544) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651826838) (lf 7969786163542802956324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15369789603) (lf 116558702215196)) (node (node (lf 10537361557) (lf 14630469718) (lf 10537361557) (lf 10537361557)) (node (lf 5033730115) (lf 891817186803892286) (lf 5033730115) (lf 5033730115)) (lf 132507192058031) (lf 119858310889516)) (node (node (lf 125905692565667) (lf 666609717644263436) (lf 125905692565667) (lf 125905692565667)) (lf 1053962173398221003) (lf 3195157) (lf 8855473082258443518004)) (node (node (lf 7449468971) (lf 720657311219318804) (lf 7449468971) (lf 7449468971)) (lf 118761551593620) (lf 11543085067) (lf 9150593969139103825978))))) (node (node (node (node (node (lf 548875) (lf 126456320278586) (lf 548875) (lf 548875)) (node (lf 12819243183) (lf 828759098391920660) (lf 12819243183) (lf 12819243183)) (lf 1777753) (lf 1008906378532012043)) (node (node (lf 14295408787) (lf 1117019159478976584) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 828755801064947750) (lf 12953526455) (lf 12953526455)) (lf 15772442787) (lf 1080949679992782876)) (node (node (lf 1302559) (lf 15033172054) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 999903577860980798) (lf 15235326147) (lf 15235326147)) (lf 1080995317913600174) (lf 123156845821996)) (node (node (lf 1368103) (lf 6125012663782550487052) (lf 1368103) (lf 1368103)) (lf 5167988804) (lf 3227927) (lf 131953475846196))) (node (node (node (lf 106507) (lf 954868679890862144) (lf 106507) (lf 106507)) (node (lf 11216124826914795126800) (lf 828753600967917590) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1794139) (lf 16643981319)) (node (node (lf 1237141) (lf 1117004865827684428) (lf 1237141) (lf 1237141)) (node (lf 32438948806682) (lf 909828291207708714) (lf 32438948806682) (lf 32438948806682)) (lf 61029942616135) (lf 9150620974244193681436)) (node (node (lf 14966579355) (lf 9150639022727563657306) (lf 14966579355) (lf 14966579355)) (lf 116561924366530) (lf 64877763379250) (lf 864790089333997620)) (node (node (lf 1450151) (lf 6272640659568023879692) (lf 1450151) (lf 1450151)) (lf 1695947) (lf 3211559) (lf 8855355989767643299894))) (node (node (node (lf 385035) (lf 136352327729216) (lf 385035) (lf 385035)) (node (lf 12148170915) (lf 7305658335394219212826) (lf 12148170915) (lf 12148170915)) (lf 105784551419033653416149022) (lf 9150395794262824747036)) (node (node (lf 85231410240267290920763402) (lf 1026937269984608340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482909) (lf 8191210149419573297200) (lf 1482909) (lf 1482909)) (lf 62129454243913) (lf 100067101294636)) (node (node (lf 15100813469) (lf 8855491123045232099428) (lf 15100813469) (lf 15100813469)) (lf 13826056386) (lf 16712130743) (lf 918833285802065972)) (node (node (lf 129205167038635) (lf 909828289194442764) (lf 129205167038635) (lf 129205167038635)) (lf 131956429406412) (lf 3227973) (lf 8634103147273783115830))) (node (node (node (lf 10403094675) (lf 131948912230472) (lf 10403094675) (lf 10403094675)) (node (lf 12416622757) (lf 999900283084193824) (lf 12416622757) (lf 12416622757)) (lf 123710025179297) (lf 1080949679992668188)) (node (node (lf 18143888236565) (lf 8855473099850629562452) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 999917876880851032) (lf 864796144030826654) (lf 864796144030826654)) (lf 130857655943338) (lf 954857684774584364)) (node (node (lf 8338730055520019054755) (lf 6051198665889813790732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 120410416455883) (lf 3318163) (lf 1116991671688151092)) (node (node (lf 97318390292645) (lf 8781650055176219508748) (lf 97318390292645) (lf 97318390292645)) (lf 48384216547396) (lf 3228009) (lf 1116994970222919738)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868679756546112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452267) (lf 909828289731313684) (lf 16040452267) (lf 16040452267)) (lf 53332287348809) (lf 12885426187)) (node (node (lf 14295670933) (lf 15704342600) (lf 14295670933) (lf 14295670933)) (node (lf 16711622839) (lf 855785095410728998) (lf 16711622839) (lf 16711622839)) (lf 57731139018789) (lf 119857237147676)) (node (node (lf 6375612447) (lf 15301640278) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 8191264204709729747014) (lf 14161633475) (lf 14161633475)) (lf 62129856913457) (lf 9150620983040286703660)) (node (node (lf 10847144912193109417990) (lf 7010456379322219577356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 13758980293) (lf 3195163) (lf 918834384642572342))) (node (node (node (lf 1155085) (lf 9150539929242110165056) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 972878684648833046) (lf 12953460909) (lf 12953460909)) (lf 50033282596890) (lf 7527046286976412385308)) (node (node (lf 1777815) (lf 8634085144969901506636) (lf 1777815) (lf 1777815)) (node (lf 12550824091) (lf 7453340383171314171946) (lf 12550824091) (lf 12550824091)) (lf 4353927054535982596166) (lf 9150666010240467468316)) (node (node (lf 8191210140627843104918) (lf 136354072559706) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125358554316997) (lf 1859795) (lf 9150449850652492824628)) (node (node (lf 1515685) (lf 7453232280287582666764) (lf 1515685) (lf 1515685)) (lf 13893198023) (lf 3326247) (lf 8486457137089800208438))) (node (node (node (lf 81605370723245044590002182) (lf 116554004594760) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 909828290133966874) (lf 12282388627) (lf 12282388627)) (lf 123160269373646) (lf 8633895967397272535068)) (node (node (lf 102814874558611) (lf 14227783764) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 909831590682116158) (lf 35738356244535) (lf 35738356244535)) (lf 66527500738633) (lf 9150449846254446313516)) (node (node (lf 2617548835) (lf 131956697071716) (lf 2617548835) (lf 2617548835)) (lf 48933166964805) (lf 66528440295513) (lf 8855355988668131672116)) (node (node (lf 1053937981860438178) (lf 7231979437793722482700) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5839167571) (lf 3227975) (lf 8855473083357955145782))) (node (node (node (lf 14161240211) (lf 14630469704) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 7969849211738563002400) (lf 34638307581975) (lf 34638307581975)) (lf 1859683) (lf 8633995046589074866204)) (node (node (lf 17594132414484) (lf 128657088397396) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362584112) (lf 7305793463174249873470) (lf 4362584112) (lf 4362584112)) (lf 62129856929895) (lf 9150539918246993887276)) (node (node (lf 55528894341157) (lf 828743704692031500) (lf 55528894341157) (lf 55528894341157)) (lf 129207314784459) (lf 3260685) (lf 8486511179185817124916)) (node (node (lf 1433647) (lf 7231817312605183361044) (lf 1433647) (lf 1433647)) (lf 119311307530437) (lf 3252619) (lf 8265096210403906191418)))) (node (node (node (node (lf 13020446866) (lf 1035933474257174592) (lf 13020446866) (lf 13020446866)) (node (lf 8781505959783715651750) (lf 8191210134026410508308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 66526963769429) (lf 704523)) (node (node (lf 10256777031044682629126) (lf 954875276960628812) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581241) (lf 972878685722574886) (lf 1581241) (lf 1581241)) (lf 57181383196708) (lf 9150593952646429409308)) (node (node (lf 4228112407) (lf 15704342614) (lf 4228112407) (lf 4228112407)) (lf 55530505183301) (lf 16175194289) (lf 9150666019036560490540)) (node (node (lf 15503581351) (lf 8781343810401557757964) (lf 15503581351) (lf 15503581351)) (lf 112713499443340) (lf 3326235) (lf 1026920777310076982))) (node (node (node (lf 81000834017446539126980612) (lf 119859653066816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 855766399552307222) (lf 1466419) (lf 1466419)) (lf 120410684874907) (lf 8633850931400998748188)) (node (node (lf 1777813) (lf 9150611993433217990732) (lf 1777813) (lf 1777813)) (node (lf 1581243) (lf 8781505956480817807402) (lf 1581243) (lf 1581243)) (lf 1071983720075411622) (lf 8264952087519248678956)) (node (node (lf 10625612834976808796176) (lf 9150639026026098540640) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 56630687883331) (lf 2023543) (lf 98961818452020)) (node (node (lf 25841543503907) (lf 828755799320117260) (lf 25841543503907) (lf 25841543503907)) (lf 16040714439) (lf 3326251) (lf 1026920777310191670))) (node (node (node (lf 13825851550) (lf 1053958868151468104) (lf 13825851550) (lf 13825851550)) (node (lf 1482805) (lf 7969849208440028119066) (lf 1482805) (lf 1482805)) (lf 122610177917086) (lf 864776895194464284)) (node (node (lf 120409073901723) (lf 8634085149367948017748) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732412989545260630046) (lf 1071961177267748926) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 61030076604459) (lf 1008900880974020652)) (node (node (lf 11476967587) (lf 131956831289446) (lf 11476967587) (lf 11476967587)) (lf 1663051) (lf 8121024600) (lf 8265096207105371308084)) (node (node (lf 1417261) (lf 855760901994168332) (lf 1417261) (lf 1417261)) (lf 14295916739) (lf 3162443) (lf 131953610063926))) (node (node (node (lf 46732801122323) (lf 15033172040) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 828753601907441700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504023779) (lf 954848888681562140)) (node (node (lf 88521223397525) (lf 1035947767908483158) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194036617376) (lf 8781532989073698357310) (lf 869299194036617376) (lf 869299194036617376)) (lf 132507192090831) (lf 1080958476085805100)) (node (node (lf 11611185315) (lf 7453151215494289850380) (lf 11611185315) (lf 11611185315)) (lf 129207314768067) (lf 3244303) (lf 8486529193584326639668)) (node (node (lf 7449485359) (lf 7010483405318030360596) (lf 7449485359) (lf 7449485359)) (lf 118761551708308) (lf 1116978477548142603) (lf 116560715481146)))) (node (node (node (node (lf 4630683653) (lf 7822338327135587500096) (lf 4630683653) (lf 4630683653)) (node (lf 35737416605713) (lf 7010456384819777716246) (lf 35737416605713) (lf 35737416605713)) (lf 15101272277) (lf 15301640203)) (node (node (lf 12282159251) (lf 116561923440716) (lf 12282159251) (lf 12282159251)) (node (lf 34638576050203) (lf 7231979452087373643814) (lf 34638576050203) (lf 34638576050203)) (lf 125909249589412) (lf 9150611967044938924060)) (node (node (lf 12819112095) (lf 123159932829786) (lf 12819112095) (lf 12819112095)) (lf 117111747289283) (lf 974899) (lf 8486322028001467220020)) (node (node (lf 11879637157) (lf 7305631306099873546252) (lf 11879637157) (lf 11879637157)) (lf 7449731147) (lf 3277089) (lf 12214403126))) (node (node (node (lf 13691617421) (lf 9150611986836148224064) (lf 13691617421) (lf 13691617421)) (node (lf 3557187603) (lf 7231844337501482516506) (lf 3557187603) (lf 3557187603)) (lf 120410617757850) (lf 7527082315773431414812)) (node (node (lf 972878685320429716) (lf 9150639015030982262860) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1581237) (lf 909828291610361904) (lf 1581237) (lf 1581237)) (lf 62129454243941) (lf 819749695013699628)) (node (node (lf 10625756967207516209168) (lf 136354475212896) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 98531217821732469624815622) (lf 7986798679) (lf 1080962874132201524)) (node (node (lf 90067113590792198824411146) (lf 765688909446594572) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16175079631) (lf 3260721) (lf 119858981978166))) (node (node (node (lf 1204243) (lf 123151745466440) (lf 1204243) (lf 1204243)) (node (lf 29140413874196) (lf 828753601639006240) (lf 29140413874196) (lf 29140413874196)) (lf 53332622901280) (lf 1008892084880998428)) (node (node (lf 981886983952629915) (lf 8855464092651374805076) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911309471) (lf 108864000032838) (lf 105015911309471) (lf 105015911309471)) (lf 131407411765419) (lf 1116987273641525292)) (node (node (lf 12013854883) (lf 136355548954736) (lf 12013854883) (lf 12013854883)) (lf 58829979607107) (lf 136905708208312) (lf 116560312827956)) (node (node (lf 26941055082509) (lf 891789699013197836) (lf 26941055082509) (lf 26941055082509)) (lf 1744981) (lf 3277145) (lf 954865381221662778))) (node (node (node (lf 10182981046450943836164) (lf 1117018059967332424) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 909828290805055524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772475619) (lf 981870486714236956)) (node (node (lf 10537361549) (lf 1026943867054456918) (lf 10537361549) (lf 10537361549)) (node (lf 5033746499) (lf 8191264200311683235902) (lf 5033746499) (lf 5033746499)) (lf 131407411994831) (lf 8412724198492798189612)) (node (node (lf 125906229436579) (lf 8781316788803793485836) (lf 125906229436579) (lf 125906229436579)) (lf 1053962173263995074) (lf 3227925) (lf 126455917625396)) (node (node (lf 4228243495) (lf 7305649324896429572116) (lf 4228243495) (lf 4228243495)) (lf 52232775721031) (lf 819754091852234763) (lf 123157785346106))))))
set_option maxRecDepth 524288 in
private def p19980 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x108c2b04c63879e10241f44c6188e2124a62fc2990ac1317603380da98b714bc24d4c5987aa0fd262bc20f169d3156184834898a7148c24a4c5186060c9a2acc5590a521272627c3d507ed31361ea83fa83c7009c01581e29897060c1354c4984661462623c52f09360c141934c45848609aa621c3250941310620683e8987f11e42714c3d86de10e261dc31307e930e623e8016986f08341724c3587d214742aa4c338a361242618c47d08f6005a617c3d5087130b614b82f6985714ec2aa4c29880e1552613c08d07ed078e11081e2984b01e40794c23881a1552610c1c709c9307e23c849c983b08ec1534c1b82ae073a60cc029004e305e09a80f0982b11cc26e4c1387a210ba608c20d05660ba25b5c0230ba6173c5b58577000a062a1cfc02d073e15ca607c13717ce00ca606c56b0b99160e2c18568981703b40194c0988fe138a603c12300d2036a602c03317ce04e20acc53502b2005c23d81849807036c06f806f08712f2e2438bca98030eac22a4acf861a0c2c29a4a2d945a2b3a5ffc5b5064d2ff6294855a97f704a402b4b718b062dc25fcc47909352fde28b823497eb11c424a4bf380aa0f0a5f8c207168304b45de427d825a2d020bac151038209f40ba4bef85f60cea5f6c4f700ad2fae2e285ae979f04a45e74be9827200d45f3c56b0b352f962da832a97070ee45c14be383e612a428784f0968308545a04be1876a0d325efc47909d12f762bf856c97b70c045eac3b5068d278e1d48bd493b7276c25589e297b3025c5a2800e97af0ea41e14bd586020d1a5e9c301064d2f2600a8328976b09041514b4b83e612a42878b4b03152e962b98b7097470f9403f4b83842a14225c0c097174603225bdc21505c92da65da858916e917ce180832a8b6300ac0ec81510b6116d618383050a69168e11c825a84fb168c2da427584ea14b413e45ad8b5a0cf22d2c0230b4916c60f885b08be3009c5c045ef80462da22f6c059170517ae0fa8ba48bd3042c5e445e783f22dea063c029018d06260118188806f009c01b4039804e00e20e0c02b0381032601480c8867f009419f433d804a0cf2019c02700650d8e01683628677009419d4343804a0d0a1a0c02506810636011818c831f008c0c740978042025a04cc0210131026e010809a812b008404a4361805a0d821b2c02d06c900d601380348bcb17bc2f345a38bde168a2bfc5ef0afd15ce2f885728baf17c42eb45c58b8a17b22e4c5c50b91178e2f285ea8bbf17a42f145a18bd2177a2cfc5e90b3d158e2f985628acb17cc2d0400f8aca003a2b1c563001d2ed60118bb496eb01940108b74979b04245e64bd18a8a15625a1c30916852f3e10a8b928b6316c40e04bcd8052018c07380c69797121400b45bb83ea017417682248b6716ec2d94b6588b214341e4446788ce048422a4a2d952a09bc51645db8b8a176a2c6c5f10b1916965b281bb0b492f260308094978f004c1964bc5824e2ef25e1c01306552f060338016977f027c0384579841e142a0c5c0230315013e2bc804e977b0eac02b4b81970200da5ddc22d00ad2ee61768136976f0eb42834bb583f22d925d9c5cd0bb317cc2ec4bb1840a015a2e0c04f0b82025a32bc2ed0cad2ebe1d58456975b0eac23284529757150c2934ba9874e0e025d3c2cf026d15ce2b9804e96d32da40c54ba585da08a25d1c5870b212dce007804f16e6158a5d0c0550791171e2f785c68bab17142ea4b819702013a2bac575009d2e7e1e9844308592e7610382e4837f00ac0df415d82ba082c0ea457b8af6013a5a4c23b04b916c62d88b4904492e6e0ca8b99851609da174c12505d12e5e2608552972b08ec1514b93875a015a5c8c23b04b52e3e0e0804f16e616ca2d4c5ef0b512e3607381369717014c1c04b8980a60ba22b5c5f30ad50b8e171822696f700ac011815316f607042d38b878be616ca5c2c02316f52e0e08480e9009e00d45c0c5730be215a25bfc395007d18d631a864302de1a6a2bbc577009d2df6027833d0aee173e2f785ce8b5b16b42f285d296f7054c0c54b798ad616ee2f985ba96ef0e9c02b45878bde161a2e0c5870bde15da2b3c5670b81160e2f885828b2717a42c945a58b4a08925bac1110129163e2f9858e8b9717c42e54b738be615d25b8c599027116262c485e90b552dbe2cd857d8be615f25b6c28b04f52dae2b385ac89b311cc26c4b698b5a013c2b3857a96cf08340e84b6582a606225b1c06901c50b8e02785b90be215ca170c2e300a20b825b0c3ad0a150586268855082bf057c0b0853496bf14e4264855096bb10442aa4b5b879e0fa22afc28f0abd2d6609a82f096af08340e64b5588162d4e1e783e696a3004c1934b4f82ae07ac0e64b3786122cda5a6c3af06120e025a5c2270b4b16945a4c5f10b71170e2f885c2968f17445a2c5e90b1105660ac815b0a692d0e1d7834696830ee402b4b3f8a8a157a59ec46916770eac1e44b398412142259bc3af06f12cc60c184a288a30c0c598444f88a2014c2274b35824211a4599c3ab08a52cc61c78b2f874e0de2596c3a9068d2cae10781d0965305740e64b2786ba10ba592c06f01b92c8e29e855496430f5c1ec8016963f155458ec51f04b52c6e12082cf05412c660ae820b03392c5e22183d308551ed658b879308361ed258bc41108261e5258ac22103c1) (ReplayFast.packedGroup 6 0x36cc6dacd5b1a3536ce15d83571b6636943a941a58ab6069428c4db386ae1d2c35c8db180620e22697cd2f039d1d36018838a8d771aec3a6803101e1368611c8da09b5f105c6d6c5390aa932ae2608caa9b57066425c4da982d2128a6d3c0791a51369618d83869b47155428e8557163e0f9c24786a09b4305a412d4d9f87ba036421d47c7931e1f1a694cd2907d5367661586829b3701e461a4c81879e32026ccc837162e20d26a8c3571aa21dd26cbc38f074e0fd41eb83d5070136561d383c89b270a2c0d94d9187ae362a6c7c5511b1b14ec29e87ba88bf04d422f4d8b877a0e02173c05305cd2f061fa83f706062f026c4c38f07e9361e499890f162e248a5c5cb8b01b9361626584cd1119360e1818d769b0310841fb4d7f883e0fd26bec41f08d90cce02d83329af7106c20989009af3106c5914d7788420fd26bac89312ae130c4a74d738022004c0ea80550701359e02880531acd35c61068d55824a0b92494c92906ae35526b7c073169135b620c87429ad7105c2ab47818f0230543bc48f9879e23e26b4c0c51839356e1888d5a9a5f08146974d4982ca35226b3c1d5002a0e026b2c40d083221926b1c417081a2402433c40d0832219a6b0c3e71abf0c4c24d4d5d824601a406e445f8886117a6adc30309351a1620686849ab3331c2a940f5826a03d26abc471097e12426aac939162e245a427c4110836213a6a9cb17119d2c464978959112a247419a8443162135463b68b170ed131061e78c4096bb14ec5ae4d4f8a761da26a6c31916a9352e203855c945701e45154d4982ae12726a3c40d1855310603c8c409a8b01e44c74d438a420f9a6a0c11d00ad34fe03c825c926313244984d3d80f2098269dc181094534e620a8417111934de18c8c729a6b060424e4d33880e02fa698c13501dd34be107851890d3105420b840910d134b603c83ec829704740a54d2b87d234a6292825c8e4714f43914d2796461c8a692c415082e1d02602c059180933b62608cec99bf017466f4be980b22fa2691c317193533560318cd499b3008c66c488589822212690c207023d302e00c8c0a8bd701742f54cc3824e330a673c12719cd335e00c8cd69a3f12fc63045e9804217a2219c12708650aa610682a89653082c5944d1d86fa0dec1ea830307f5346e1d3837a9a3300a40158c1c9a2f0ee410780569a2b02341fd4d13829211b2069c0d319e9344614d85609a1f1514686c29b0ab5342e2a28c8a9a1314c425c4d078a6609ea682c2fb067d340e0ec85ba9a030c6c6394cff963e192267ec53f0a76256267dc4cd098e13444a14cf9911213bc4474cf78e76214c03c866091d323a418d88bc90fb12fc26684cb110d18ce43f887d10f110ce03784328c6318bc319831b0c6133d61ea843a99e7049c62e4cf18a6a16d4677c483002d330e1d88cc2852b0a542ad4505890a0db4271415582aa0672281c50300aa1412676c5390aa532d62568cb499bf03b466f4be980322fa2675c5a7031533a627a84b699cf10d406e4ce587421702154c2a9169d303e02c8c0e99c70464202809699c30e3c2288c4f064d337e0ef803299bb08841794cdb8356127255cc20103f22ae266bc0ed19ad336601581530ac5335e02c803499ab0064075807e99a715fc2c84be981da2fa2520c01900b22902668c325199f316c1fd4ccd83762c6a665c4cf0aad332609a8462996f05bc1304b85895232da2f8c1f917090cce0f9814f03be17c401b83330ada16a40c54cc78a3e0972662c46508a92f7623b849c8bdb0e8c1008029003617b225dc0290bd912de25d8529096d29060768bdc933f331452080eb133d331607680e71325330e21a845299830bfc1b04cbf87a20f9a65ec16f092d2f7601a8bdd00fd0a262a382890ab532ee23b84b899730bec1a7833a8d231a0c2088690996f053c65ac201031532ce00a8b2107f132c61db8348995f0c0c1bc44338866038a656c3110a6910b6062842c995714e42a84ca98632329e2398490994b14741f44ca3862e133c2484ca18926146c2a943e38a420f8c24a4c5788f22f7c62b84e2993f0dbc1cb4c9d88ee126a64dc4c3193311c42484c5198a2126a64bc41f189d32565438a9509ae2a72649caab139a076c5614c918846317a647c54108ea149a646c5450ab5322e14b855a9913108c2ae4c87829202fa640c31b07cd2abe27a85189513060c24e49eb93ea27ac074896e94df14f42a9498f847209721adc16f17210d661ac835b16e526064c0898704de263a52bc473092528ae20b8c3493ef06ec1ae8aaf145609bc54449ed80e60972151c2410545266e4f68c8113ee03ac4cd49ed93da28f2151c0c50545274e52b8a6f01d2274a642c2cf05e1320e1e883e893db27b4076898e9903039c074897098ff06ec150416382c6059429a4c7d807e0b2401e4c7b94d603a452a41e983d200fa08fc11f00ad31e61db834c83cf08140f38c7782ae073263ac9cd0032284a442c4cf0996221243ec4c50992130443e4c7388e61252638c22105dd171621483608b6f17142db45938b2615bc01a4ba3803e2e8a637c20d00ad31b62728b4c98d7018403289628b8300842e04c6982a207740df45b38902152429a422583e208942d981be98cf0e8c253833c96f32de41134c55824601a405243af875e3152159c2b316ad0e36018838c98cb)) (q (ReplayFast.packedGroup 6 0xf54279438b81e201dc06982bb07aa10ec1cc80ef071619cc31c816f18e60c5c334438b81e20aec1cc83570c6a208c367803107160c5c40d463580ee0f5421d874901e20aec1cc83570c6a1c14458803107160c5c43a463587aa10ec060872a81e30e644a840ef81820d5c35e86350782191c3bc872f0ee61e0409a80ef01e201cc0ee83fb062631ca31ac6470e5e03043a487510ee616de0188c1689e731cc3a5826087330aec03b839909e616dc03b80d307aa10ec1ab86b50c7630546768407036a0fd41898c73178205a431a82510326120c0b346b59b3a1a462038d968b6f16dc42086d11b56133c40e45b787aa0d5c2db8691080e3622348cb1f0aae05bc26786e08b6f0f041ea843b01821a4403983f7080e16da348c0f31a62098412e86ff0a46077426e45b78aaa1c2c499851b026a305c26e81db05e513ce03b80d305760e641ea843b0e9213cc2db863b080e1ad231dcb1f02de18ea2dbc6911b3913ce15d839906ae01dc1ea843b01821d2427985b708e62094651881c8b6f208445c86ca89e701dc1ea843b018213cc2db86b5080e192235ac3d507ea19d61818d1a8c932c7c0b787068b6f34c403983a71a3913ce1ea843b01820d5c27988ab11721bfa279c3d50876030409a8c171a620bcc03983f7080e2c7c0ef870a873301dc0698649057601dc1ea843b053a0e64398867507aa10ec0608d9f1a6201cc1fb83fb080e0c4c59184f3194e133c3a144f38e761c745af824b0e2a1dda1ccc0c10a1a0d5c3a486b70d6a305c69886b900e6136460a83f707f634740fe840706260e646558c7309e616dc63446b58e5222e435a4749874e0dec00a841f17811ade35b8749117300c41c580f30e970c4c03983fa8d731d2c01886b88e5734c403983f7080e3322342c98f0d0a2c8a38ac54919e11a16039840707ed148614c8233036510ae6ad837e80ef10ac03b85210d091b0e12582b48d0b234c1ab8d5311b5178e1e883cf11f5174e2f185d280ef01dc38a82bd0d591656629825a80ef01dc38a852105761cac2a686c28a3f18e46d5869e80ef01dc215c521074b0f041be40778a421cac15d87150a420d5c45c89ff00ee0af4359407787a2143414e868509b2305428f81fd00ee10ac60983a5022a031c2ca85e319da13ca4ffc91f125e248c37e841702de2c7a45cc2bd0c911c5629087150e57356c6c5837e8e2b1cac15d878300f2252c65b87148e571484332872b1b460aec45c852113fe0f046d249ff80f203945a6835709b20ef41c0801500260c3c04881851b5e2e5c0b78c7304be27fc18c82370472129c3cf85b311112e5e03c8b971b6d36be52b8ca902de1b826d5c16f14ad36961ab8d868e57148445c80791b46147c3958d5b1b15368e290837c917314841be88b905d636ba45cc3570cca1dec26c83c111721cc261cc52d0a6212ca1bec3a706f919966ad8ba88c5f104c2aa45218a4218bc15e867c8c5f18bc33282bb1b3e0dac5aa838f093614bc298852902b12406179890103c92d5661c849c8ccb18bc1e0852105761992480c0ed04c11d5620887548ccb1d7c47786f111c6236c0b78a5718e60adc42e883106aa3322318c13505e5148631783c11202148415e86650c6219ac345866f16aa194c1898da90b4518c629082bd0cca18c267fc4170cbd18c634c866b0d6610543188bdd02d233fa480c2bd0c92199631783c10cc920fe0ca82748f8f092c393c54904f51c4e0b4849c8ccb0adc33280790e2620ec63188348e27199415d835700f21c4c49c8707131e1f0c1258db08e271c4c20a840910d51c4e09a807901de36941f44665856e1cc43ba8743026a10542314641881a106442f45258a9236aa290c6410a4a0aec3898727057a191431b86ab02de148418c86648e4f0af434e47138c82149415d86c38d0a0af4324863b02de168c63983190cd219bc32546418c82149431783c1057a368c20684170d011a1615e86a08c831e0c29286410d0a0af431e4641857a1902292c62f05761c9c292883f0e2601e43e38db3131e1b0a389c9010e2636ce0b78d3c8e2719bc38949018cde252241fc079145630d420683c11201149615d862f0e4e01e4292883f1b6632dc6dbc079131e1b1a6d9c83f00f2263c3e5483f80f20d5c41f82b71b6632dc33786ce9b67092c03c8db1172f19bc36f831907da10541e08704907f2e5c15b866f107d2e5e1258357172e36c603c826104ba148c26e81b503ba076461282ef01820b3415a4b978cde1c22292c62f0e4e01e45cb851f84c20974292851f07d6123c2a94b978c5e1c9c395c3c11b6d1c9e3c18357172e1dec15b872706322d543954daf856e1cc238fcb230e3d2e5e3bd84d9078222e6276851904320bcc09a87748d4710645914685899e32a2337c5470cdd19d61e087748cdf0a342ad45418a822e5a317c2bd0c5e19f431782bb06ae227c6d886f08c5f0af415d88b90c9218bc33786370cea36d434e467582de0c6c33a86ab0a431254290847107ce1a8c2038bd08ceb1254290868507cd18be6da862e8c631aa46d786988c5f0aec15e88b90c5e0d5c33a8db30d4118be1ab862f0c620e1a6dcc16f0b4536ce18d8c15071607746804cad861e32b245ccdb51b660aec45c4da5879a030421d48b986ae36941ab80791b6222e26dbca2b126522e665b88b89b4b1c2c6d286e49b67) (q (ReplayFast.packedGroup 6 0x77453e49a3934607640ef89bc9347268c0ed8a7a972f03445cb4daf840a07426d5cd5b06f53696102820909c923ee47d8c1e9b4708140e64813902623cc65fccbf125d367e0ab81d29b23360c6c884f7074e30fa47dc47918a2360a453c1bb18391fbe47d88a712291f8618180168fbf1f7c3f084190fdd1f7e20b87de9b3b01540e64d9980c2025a6c8cd5b06f1204e40988c293ef27dc38c41c189ae0702187c30f06f11e7612d8b9104721e2a3a4c74908361e726c5c3c1007d362610a850a9a6334c438c4d87901a0b3c3ec4d8388f230fc27481571a4935de1ee80d11aa635963b9843e9aa710ec06880169037113c40d479d8f221e5420b879c995732ac28c412f814204ba4fbc7d9101a257446189f7125d35462a48c690a6934d6591879e8fbf106c3ef406b84f601ac29a4d3192ba06ec4064d2589d213e40e64cef8dae105c3694ccf848e092400b4cc78e5a1552634c24d18d1105636f8705082a1bba655c3ad078531a6127801698a70eac1e14c3b84260672615c27b185609da60bc277182e09ea615c20d182f04a41724141813e09d2065c0cb010605040824b119642005c04483f690372c4449f4813912a0c5447947b1901a30743c447558eaa1ec23a5c74b103620bc20a88388e971d2c20c841710252f065688ac105da29925d5c54b0a692ea623c8d34972f0f7421d4b8b8c86154a5b7c53912252d7e26e88ce8dab2d7c20c840d0da92d7e37384130da523266b2885708262322541c55514ff14f43eb4a798a560fd24ffc43f08ad255653c8a8309ae29fa4a3c301069524a62618954914f0d7445348f987a223e2480cb230f7d20ae41585508f030f443c0484b8636212a3c2c71702de1e12425c319109523fe0b48a56918b11d426d48b996ba243a458c07307ed22be29783d70d7512062408cee915705bc249476f89061dba447c31f07f5203e0b7826104b601cc291880f07f521a618983fc90cb05e400b4211842a084425b48458a7614f43db483d98561eda419c5d70ad120ae28d8492904b013c2ef8446904708e45d5482188123202407c31309291f060608b9e8f5b06b424e47298e5210fa3c0c3cf10651de602983c28a2715f42e6421f8442144a10dc21f0436013a3b9c3b106f51dc6220845c8edf064c25c476b802a0c9a3aec4d111e114762aa851d07cd1d5e20d88d48eab1f0420a879c8e971d2c41547418eaa1d043b984150eb91d563ab8d250ea91d5e39c84190ead1d2e20d880e8e931eb420c87948e631d24434884f0e611d263a586410e911d2e46288d9082621423a4c87508162412398c8cd081e216a396c53d0a721f42395c4110e6d1ca61d88454896712e425981970a0d094e268873c84a3094412980168e3b2ea41cb4715840a073a385c07f16de04e2381c1a10ab51bfe208841b10d51b4620383fc8d9b0d741c346cb8a7618ba35dc4b9096a1ae61db83468d6f0c9464e40d38842034a35ac22112011ab61f285568d3b35240e74631844218c234ac477093d193e0ef82608c8b05bc24a437f86060dfa31bc6370996134443d4637928e133c44544dd8a76154a077c325093501de03b83a501de01dc49440d3811a0ff203bc07701a60f5421d83c10e91034e03b84dd01a60e062108c5e81a701dc26e82bb07aa0e0421d80c101a603bc1ab8db50c6e1cb43228771026a1aea31bc3d50876030434a86ad0d3a18dc0b785a30cde193a356c6b507aa20f435686cd02de097c2918495084230ea35acd310d5b01cc2108c4e89bb03bc1c08db509ba24e234ac8af0d2a22e438146518822106c43244dd92ba252c44784cf0836155a1c0c07707aa10ec07782b701a60e3c1fd8073018224e44228d310d5903be077807709ba0e9c1c0830f1b05137603b83d501de13746c18d1a89bb01dc07783d5071e35da077c0ef074a03bc26e837c8b6f069c25b439982de0e6226ec4dd0b6e1dcc077876b06ae2c5c3b345b78b6e01dc07786508b6f01dc26e80ef0b6e0aec6c886b5062631cc0b787188d6b0adc1fa840706ae211c49f8cc90d1a2c5c344469188fa126a328c3a708a20e041878d1489bb137407783a51aa1137615b84dc8c772c8c3e544dd81de0df432884dd057a0aec03b86910c7519260468cce8b6f03bc2db46438a7214ec48944dd81de13741bf8303061e190c03b44dd81de0e9403b865101de0aec1ab86491b320d5c23984dd036a03945ac82cd0d6a0e3c32146b58a660f5c1ec8b8b0569190e1fa83fb080e01cc32146498d221922328c0ef074a16de1ab86651b0d147e20988fe81df0adc077439984be1d2c24a438b899e29ba077c07707aa10ec0608d9f01a603bc1cc851f0e9216dc359893f0716211a2dbc8c3127e1c6442385b70d65147e03b839901de034c42386b3064a0f541fd83c100e610ec0608d31127d13ce23e817b09390e66077807709e6147c1928c9d07aa0e641fa451f80ee0f5419283fb00e60fd4203851f0c87331c2aa451f80ee0c9464e83d507f601cc1fa840701a610ec06083c10a3e34c431e8b5f0c85147e3b78b5f0e7113ce6da80ee8733210c29c8c28871734c403983fb0606005c078c47d02fa1272077c07701a60aec1ea843b073203bc1ab80f1071613cc31c866902de147c26c84c309da1a9c2d18651033218d65a184b689e7211c1ea843b07820304395870502de) (ReplayFast.packedGroup 6 0xa44c442258b1e166a100c499030906360a881d9044906260fc8cd8829b25b44b385b112d5030e0098328801b005400982550b69000e098841f08da000c16182b7180e33cc006403783e208a2001c1310006107c14b846d07560bac22c80c3046608bc11581ad078a2dfc1c18037014e015c083813d0b3615ac4c18a25143a03a400d803481870a5c1d582f7025a05341ea8456806f107c23683ab017e325c0958456800704c4049841f001a042c14b846d07560bac22c813d0b3a166c2cc85870b5200dc5ba809b012a000c00483f105ee069c119822f04560adc1e28bc5063e0e3c5968189031a030c2528b38818706240108c2101862ae410081ff08062c120c4ca4708062922061c1890ae6030c52343f187e202341d58562829b04b41d5814c806f024c20f800d010e0fc4046829708da0eac01b82f70ac70adc0968cf3029b09f44ff838f18920f12061c39b0746296a01bc5d90126008414b83ab083e069c119822f045606b45e283c500760e0c18f838f056e2d0402b8017145a05340168b2d0ee6260417f839b06c20d8c26a8daf020215ac4aa801b0ac600dc01a80c303ba292a4c0ca9304de2b323b9c0931302019460789c908062712006c297083e02fa003cb6b067a001c00685ee8ba70c0c3b944f18ba613c266cccd919d536461b7843e97fb13ec25a42938526060c5fe849c8bc30a442f0482b899620aa2f0c18309e62cc424e826b060e021400b43118a5e10ec21f83110ee5111e22380c90b1e17826c5c47f096935b61e48369072d0b6e0a182db05ed0f1e1c883c69ac712b42548ade9aa7047406d4d13823210046cc4ce7874232e2040c5850afa0202105c20b00ad337e1cd82ff067532260318109019130860e881cd02ca138a60bc06919cd303e08880968b07335c2c185e8981711946294b9b88f21392177c2d105dd2dbe23f8c208b5b0e8c0a785ac95d303145cf4ae395262a262028a9891f70904167827091af006466f475580b2302a2d2c547051e3222199c02506650d660168358837b06f42d245ad895a16b465a471d82163662327c64f05e51b560c08bdc8c93107c1fb4507883e344a1b3c47715110d966b188570836235a080c05100a6141a04ec2c7059204041e0809c84ff09e40d0827e813b040404e80f9864a192204ec10109e60d9424d852f0a6211ec04e8365093611ec298852f09e623ec080801701061cc407c8071013e126c23d8c9d0ea903e6041849b08f61c74251806901f2109436a4365820213cc19083650a5e14c4571809d802e020c5cb80d100e210fc04e836708a92b8e3988ae295cf027c13d4ae382020d9424c832116aa020c23b85310a5e2b8c038809f0ea92b8e080836509320c845aa84770a5214c415e82c300d21d54145827b13ef09e440dc1951aa91d56212834b0ea91ae616782ee86cb04042798321002e127415e88fb03a60d941ee80d1071e10fa1b2c05f070603941c784250e62113c4fb881b15522b9c5718a51073a045421480c90b2e176c1b0836505fe135c56d86b915d1206e0d58519072a0ef459680cb00ae13f4398842516de206a4fbc08300d203ec36a49c38a5614b403848fb82020af423c849b093a0e3c6c1410185920402453c477102715240cc86ba8f6311ec191849a8ccb247444a840b11e505666e084a28203056408082bd1b1636ea0acccab02b206b45ee442b9aaa09d20acc2bd046608b42158665007e04046dd81588ccb128c24d819f0356305a0acc42b057a05646d7810107860c8c116823300a631a417286650646005c145809f04ea067c24e879d8a6214a413c466588fa05ec2bcc19102cd10ae0d68101057a127401f852f011a0fdc2038dbb046608b424e847d033a14bc251803f02020c8c15e82e102b236bc04683f718a6354c21580bb020a315466389f682b308b408082bd08f2126c24e8323007e05ec6c88d8306ea2c443f0805707e62e5c06881210209040615e8c4711f604043488c9d0946126c298852908f619940ac85790a320efc2858d89173515e63328caa82b314a429881690af2362c0ac8d77028e020c4098105080e01a436ac1af017d199608081ad094515e66de88131aee005a080c2bd11f6371c6e286650a320efc3ce8bd30a1601442bc81011b6e02dc22b846c8af3371c15e88fb1b8a0efc28c879d17a6362428581950af22dfc072828b028e09d408280af0182270c6b686d51a621ec236ac8c90daa299445387f694cb1064508c40d10d5270e4e48ad11782299450889c300320434607479d9b8e37145bf83bf0a321e742038dc900e60c9c23d849d02d209846b6c75f1ada1e226e4c14708da2d44082812700ae13f46e4479d857a2d446238327002a11ec12a849d0a6a05a43ce4dc98a96029405f81af093a14c45ff479d8a6e15543ce878896df2dbc2aa481390262c7c6934dc79b8a32aa5e9c47703322f4c6df4dc5835a37026e1c12d05c9370624e85310a522ffa6dfc549097136f63a085a30e911d56663881a8e931d243aa4c178a6214a460b4d87849e038a67ecd87108d2dbe67e8b6e9b7702340a3841f08da041421983f6922b31fc48a4db781fa0c9c182843e9b631dfc264874295830cd448e4aa583b20bba53ec4f509c929ee594863493872aa456081db139119963328d5b0ee626f66238db50871268e4d18aa51386)))) (q (q (ReplayFast.packedGroup 6 0x259662c89638cea30ba4b0c12501bd25361d6811e9253108c688489197a6327209dc05d027522166e08184902b25644af84ef12b907561d681d48c6700c40f241ed83da0aec4fd450989d2138c10785088bd300ac5c7429f950e0a7c547418982a606222efc19f0a31148e29184928bbb0c641f64411912a21dc208886a8b8b2f2c274413b827617aa2dec4cd099622522d7c10b0271036e06d80e1024e10e22d5c011002a2d5419545a98742116c1ff833b0bba10722d3c2cf1039164e1ce85c48acb0a4424fc08f07ee112629983d707b22e9a1d9c06701b90e4e6678534829b053467d8393099e13244a0439399f625342458cfb12510d0e00a81cd03a6083c2824341803a0164074859301910c361eb8812860f13d45b742e389f22fb2137c4190aad082e1258d8683b3009c0f881db05c5070661f830709c501960328b80837f103464041bd86de13a20d8c03b072d0636298852904ed047e10a811e80170174005418b84de17a42c48a2482e708245fb414f872200fa0a6c633110a21f444840b98a0614241d984e8812f0da46044093872600fa026c38f0789002e0fb8576800337644f5809312fe013400083a900ae259c005897d0a1e07bc0b980b912ca12a40a7818b169616a40ec85bd12d617ac10689708127013400083a900ae05cc10c80b912ca084c107821512d225ac4b882ed13d6259c0d9814d031a06f41378092800302e44b2804d12ea06c4000897f075a015c109820f042a25a44b589710be216a42de8d031bc100064f58967012e00020d8c97d009a12ac253896912fe084c5c9413d88f21282056c4df13f5002e04b8968800325a40a78975196a16ac2d78b450baa002c000897b07fe10146ed400b874612b41a18341001602b4000897a815b338c4b080af12f20d4c4be403784122e4a003c1fd038100061d5804d000233144bc4001875600044ba80b912ca01344be835300ae375c4b6805d000e09f4109820f12e225a44b5810d05da12ac2f885ab0b52167c2de813d16ca00da003c97d12ea25fc253896d009a015c0f780070416068c0cb896b03da259c0ec86da800f25f44ba897f094e0e8c05c896512da01744b489eb000e06cc0858093815a2582000c97d000206fc4b0400197aa0c044b9804d061211244bc835519660ed402b81ef061a02e44b28093017e06bc0d88297053633ac24f896d102a21fc42982ed12e2103413e800112fd11261cb8c0a800302e44b2810b035206bc4b4896700022e12026cdd912fa014c22483c908b20134287897f0aca025c4b481f312de025c4b4805300a206bc4b3814f0316129428445658172259402e809712d207cc08380530b56167c5f5813d12f20bb44b78971015a04b44b0897b08020002224c50d009b025c4b4897d13d6259c0a78219036602e44b2805d03e6008c0838053017a02b44bc8961089216f42f58971024a04b44b1897b005210042bb8001009a0e740c5897512ee12941d74449812e25a40f980530b52062c25284ab069a25d20eac5170791073e0ea82bb039d063e0b181d4809b013404b896909560e840c7897b025604b44b0826f12e105ce02e80b912c9026e1ff8ce70892177c2e84097835225ba000c5a70b562e1c2b28b450136025c137800100ca31ac4b78971035e0494637896700ae25ac103817312d937864f589669bbf04340fa85729bbb2b3c59645b58b6a005a6edc961015e25e205cc0b912dd37664b68dd7836225ba6eac20f0766137c2854beb817a25ba33ac38f0ce927ae0d7896e931b2fac0c541bf815a25ba0b9c15103b205cc5ca81be908716ec09dc2ed021a04ea417c98d13d5201e4218807059e1f42401c7cb10820b3c4014659905e196403c872e91d323a44a14dd3824a01c26e8c5451b1713d46c54dcf828a11b26c8cd911a19373624788529b971ecc3fb82cf10611fee3fd87bb059e20d26c8cd9108ca34426e4cda51b8f13e428c4d918a560eac22784550ef2049c6c846b98d721fa25d3c86504d52dd6032856d0ad215bc2c3858d0b3e2dd45d380c69b8b31441974dc1802a0caa141c283188936f61678c7e99b305a466c4da188ea36826dbc47509de36860dd84da93e302a413a499f933e27c26c9cda1093934262968d0899d7259c247897299b308c40f64c0f81d204e25f3c54916d7066425c853104ed2d5e0cc82311b252ce600983db045710fc1158438847f11f40be8c4280eb08fc03a825c8133018404c45238a46096a2eec5cb0bb92ae61ca803c951b045c6cc4a7d842a146252dc4fd172528ce54d8a3304de2b52525c16f1941292619283f4948f07f40fc81f1151928ee20f83fc8e170184085870a93fb11fc53e498d947627f44c64a4389ea302251fc20f172528ee076898c945b2b342558a8e944b07fc0c74a1f96ae073c15c8c3f030927ee10781d493f30ea41a6499d850a06640d94991932203ac073899c932326440768a3e93e327c44ba49ef93de03a44fc49f193f603a44f8498d9332039c4c649fd81d628ea4f9c9fd12fa03a44f945bf81da03ac521413f80b203b466b8be7027d04ee09d859f0b7d27fe032809693930e6c2b949898a020724272495582c60732183c30706511dce0b18b568b63043450f456385fe0e6c19e43f18a7a14ec3c9425580a60f12001c059000508be06180da8457049c06d42298056) (ReplayFast.packedGroup 6 0x52a16dc47705bd052e59c86488117063c04587b109e62c844538643167230a41fb408b831e052c2a6809d0ec20f04427816901160b6c32e8db11a7a217426488ea8cbb153432e84c9083219e216dc18f0ec20b6a427c18f02960f040ac47618a92327423b819911220c8435d40e993ca29740748a748cff2c7c3af42d987ce0f441e7876107a20f3c696867e850f213c46d408b89e60a04121818316621274135847b01160c9a0a5c18f09e6153404e828b050e0b643d88b21167231a400b809f00e2052c2038a2a8297052c05f4a2b83360b6a16cc54d05b121c6438866310aa28ac39e475788321d5a23ec23319550fe63d8849b0a5e11f41fc4bfd864a316c5244bfb802e30c45c9c32109350b660cd873105b50a1e1198c4905b20a1a4f8c7b1064a334424d847d1671066e0c78c9d17ba27c423b854917261ec435d819b05bd2e4e2a483270602068c65d49f1831e327423b83211025063e4f8818f174d27164fc8041138910ce15e843293e3063c5b4486390c62152458c5391b5a149c12e8407079a22c2498c4cf12610b6e321855485b30b6416d8b92850f08cc16d828705ee2e4c10989f0974f22045b5c4c912892da626084cf11112d9667a83b10f8d2aa600a81cc92ab14c44aa84e490e7308427346518ca221ca117cc4d045e33d23e3c3d50b7b08ac033843e8823031459342df9642354216ec2dd05be015a1edc3db07ba0dec6a9843c868b2c841fb83f5063e2ce2125c455024e10fa0c7c24b031e101c1a283b794ca10421a2c28b033215241278d38831f16f455483b7033215241458345031e107c05d80af016e1f1c13d8ba709fa35541e08411186a01e45848b6495530a1411981990a92093c1a282db09020b645fe80568497092c528c743099e1dea208c85d099e238a1dbc5bd0a9a0edc2088a2f8836133c28f43b7868a0a2c2a685490332063c21280b7015e09ec684897f18d10d1614581990a922e645b58275174e0edc05084fd00ad092e14581990a92093c67f418f8516066454b8549049e362c1368481102636fc25a8345159e13f45fd824b031e35545178aa916d229426b7c12d00ad33fe121848119fd358e03380e09a730c341fa848110260c046df45bd95ce133c2de408b8116005a573c94f09a216f62a685bc849f093c57348b9917224ca67fcdbf159e204a616c27311292ed627a8c4884e71e7c1398881057e1d0c160898f9b721b822b2c149185909ce13985a71a721e7c3f4881d0cd62c8c20382f1176a1594073898f0e85218667f865a90a721844294d39942234d2139c2c304e515061bb84e284e71e7c139843308222c8a139c79f0fd2220442e881d0a8209ca1f8c5bd07e12846508885c8b7b22042de88928cbb197432d478d829a2b522d3cd070b4e1e323edcd8d0aa9169e68385a70fb5341e3f482cf0f3d058e0b181d29a071cf46dc86da99f71ce45ae8736985f027c6174ceb883e1592673c31300e61b421f8c3f10aa530ce04782828cd301c400b430d8a5e0c32219cdbb12d2023420f814707fa11b41ca843316111976334840d0cb92d6e03c8b5a8fbf1f7c3f348fb82de148a150cc330aa509ce12082cf0a7a23ec6a382a104e5218e6a3886290c310344304821904221aa5c1c36f037a139c23f8b829097216c425887e8c7b18f40b78660998b05e443284851479033e067808299830c7c1fa4cb58a660fea592c183183d2a961678aa516352c2663e81049303260451a493b87aa2c9243ac875099a24ea379c81516111b5e37984130dad328e27184e9041e25520c7c20d031d32261de80568abf151c2af495b901613343f346378c6e25246c2895a990327340768a6898d72f7419544318a6a0c3e21883b1061d26ee0158027005a26ea621cb2107f52df601283a316f90fe659c83f8985f037c038482987a620a251ec53514430f741ed80169437121c0e284e48b6316c4088810b022e28f22d8c5b10212044c51045b18b62286a60dcb1909c9303e4248899063222ca604c05307912fde221886a8ee31dc461e4bed80ee30ba514c419082e1b5a511c10f0232288a011c021004628a2041c08302091b9e20984190dcd28265768d63153528160008a0503b628225f5c769081a1d7a5e9c02b004e26e25d9c9891766337a5d3c52d0a6212d22bcc1c5090e15e25c7c41f1ade0fda5c0c2c90d6526861188181183e146416481811a7603c45c0451b899e146a2dfc5bf1342039c4ca4b85830208c4251851901e2307c5c0cab903d92de600980908a0314046044b6f96a202425b2c66b099e1a822f3caa30bce2ad249bc2cf176917c6061822a83ff07fc0fd8a868b1334e449b418f8a5a14cc0c742a1976a0a844bd85890be12d8e298852d0a66058c0ae89fb0969150e2a187d89673021c00b497d821225f21b5c36b16712d560088d7693130e6c6604201890626220adc15b04010f1e1d383c696970ffc6734a2581ce322216dc28705b508a6013822893ff048c5b1406b849e01aa4f5c545096925fe180830b07f525f602c8c0e92f704444ff414382860bda4bcc2bd0592368a026c3a7009925de0928c6e92eb083c26f8c1a92e7016c5bc803292e314ac683496f881a2d4a28dc5510a36328a4b6c4c11105157e210855e92d715145ee81a1197525a620f8c2692cf11dc62147038a8a11dc5ee87030d75)) (q (ReplayFast.packedGroup 6 0x136c16d8819199a0ae428e42db857e021a12cc1ed031e03e4237854d029a021c36d82db04b2212216dc18f01f207b4043854d029a060c251832510c5063e04382c5010e0b1c26880f9099207b4386854d029a021c35284d10992063c45d8259871a0c4c598418f89a2022c26487cf0306128c19286a311cd03e6043814b07f2063c07c8ceb010d063e07c808706ca1ec466785e081f3021c07c814b8306127429885e081f303e426484cf03da23744598419062a0f9c1e7890881f30f041b2808709e62fec12485e0810f096404380f903da063c26d808b0a9a0edc1f840f981f2021c12c81ed0e7a130439d84f316421ec40a580f9010e33ea07cc08704b207b42a680f9013a0b6c2068239111211d4458440d81161e5c260879881f303e44d0808707f307b444484c111010b6e0f6896d10f503e607c825905b60ede342852f1b250e261e683f685b7096407c87b109e62c840a5808b010e19fa07cc0f9098207b45d340f9810e09640f6808b0f32220c36d866304720b6c07c88490712101c12e8073189e21b41fc835d06261d321c4c08703da022c591879881f3022c0f6808707120b6a043c4c909a207b404580870f9e14f42aa84131221021e12c80870866096404381ed06ca1ec407c83b7080e13cc58843b78f62132404584f3002e02245aa8c4306262c8c3e687a50d9a1ef21b2c4c9099e07b41db4087810e2e141b243b781161f146bc8930810f09641b286d706ca13240f68389010e0d5420d86930e020e34456408784b20d940f68b23010d0e264f88258810f1ec4264808b0c9a1f3436084f3002e021c4f887a500620e341c4831306ba31343de436583da133c5b5425986ca09641db84c511250ede0f6888884b30964164836504b22e1404584fa86cb09640f684cf09a213241b2894111ce060420c84a30626239c1f383cf12210d9612c81ed0592132426783b706ca2e1446e43b78992133c5c2877686cb2e1420c84c9099e366c34d425986ca0af412c42db8f32340c43c4259876e0b6c20682db076e153c045885d04b21bb43698d450cc10ede16d81ed076e36b439e43b786ca0af416d81ed011636b43cc88551a8a198a16dc36503da134426483b708320d5420d82db11ce23541e082bd11320e3433c43b7899207b404583b70e3d0f8618a8c0e876f13241b281ed01160edc59187ae876f2c8c15e83b686cb0d9436a83e1081b1cd4206873687c307b41f084db0a3a08e43ab8d3f08de0b0c32584c50c86222c37a88188c97220c36d86f5102d11be33184c50ccd0f862a7808b0a9a09cc04e885d04b3192c0b484a3093a0c4c2378d2907c2096429346d586ca1bda28ec6dd098a1f8a26dc08b0f3213143cd436586ca07b404584d10992147420c83550eb20b6c3f987af11ce23941e08899071a19e437a82c310590d960f6808b0a9a1b543ae8cef0e821d243ef836509b61bd4161874a8deb08e46de44db837615343a0808b0e9208e4430887118fe34fc2628475059e216426d86f50e951d7636a86f796461bda3abc855098a216237bc1ed011636b43cc46f589da312236ac1ed09921d5c28ec4c903da022c36a871f099207b40458b230f5e2c7c28e86e782d20c4c25146d58992133c045868796461f121dbcd9b0c9907b61db86d503d919fe3ca8b5d0f2507b604581ed076e13ee2a682bb04e50ede27d8bdd030607b41db84fb17ba05a434386d70cfd1a1e045879e8d071f1c62746818b461d0a33fc5a319f513ee27d83b719d607b4440808b03da1a043cf44fb83da022c2a6827309f619fc44082b903da1a063708db914a119fe04587b489f719fc0f6c4cf09a207b427d868108261b5448544fb89f607b426884cf076e1a04209890b0d0607b41db84cf09a21a04209890b0d6e0d5445286f7071a1a1a341c9690f620f6432e44fb83da134427d868189a207b40458a8289f7104c20d890283db1a0436a83b70d021a0c15d82c103da05dc590808b099e107c0a583f5060206bc40182e1159a0d4c3ed41ed876e08c428c84fb0782107c21986e7002a00f40f646e7868e1b9c3b78bc914f11b9e0f68b3915720ff2341c6810daa1b9a340c3b70d021a0c36bc7b109e60b7a340c683076e11dc077877d0836104c2a68c9d0626027436b8681071a2282373ca2f0dcd1a0e1db86e70d0610cc5174683899e1b9c2098355145e1bd41e084cf11460e3434146e79646133c045883c876f213c42e83b7109e1d72325cd3d0b46192a33fc08b1a690ede1db86d5076e2f740c1867f0a9a0edc4278bdd02d23274189809d01161cc41e0879108261b9c33b838d112d19fe1db8bdd03060edc5ee884f02d219fa427ca65076e3274189851c8f231e442d18734900b288406a843e876f0edc3be47e58826106446347db85c2200c568477d81161f6a39fc4cf09a2253a38dc31511691b4e3768db90da6351431646ed8e36192c3cb87911b661afa36ec80509921f92321c4c9098a1b7216dc6d309921bb2129c47719760c0435d419b86460b6a0c7c18f098a094a0c7c73f09921df2045c08b09a21314321818f03360c8c45388888337063c04584c509a23274444408b8116066c26488928337022c0cd89568ecb25bc3b246438c86213c268885c8c87213c262819b0c86308c489484f811623c40458d4712351d86180849a8cbb13cc00b42df9642) (q (ReplayFast.packedGroup 6 0x58600b87af0a0217840b04501862e0c6444f43e399d60a1a1e8c47f0a0231dc2744287857e0ae416283d102d209a40bc81830c9618dc33387e30f021ca43cd828707c6101c2b0472985c2140c394479b850e0c643cd47e3964236023cac5030f2918de16283d10306192c15c82bf076e05a4616881712be2544266863714ae1f8a40bc2c507a2060c32582b902f20afc134816918860c4c400c3b712a218de24b878d0c6d1f6e40081bb0e111e36639871a8c970f2c1e8826303060b1416382b90c961e345f287cf865614a41a1479b9126347c444478d807635b23c0c5a71006372c18c87808c970ae41e881790796192c0c1826902d20afc5908c4307ee0c4c39f84210f191df61b78c3d100a300239fc4210f9d192e0c18179057e0ae417082c50cce11fc61686dd06de192c39883eb0e7e1e8a325c17904d20e3c62144eb8692121427545898652030c3f084850fb50f461e583d104d614c4325879b07a209ac11b83cb081a1624281852d05720afc1db82e10efa156c379480b872e30245bb477d8b4e33f43be8d4b1015162615c82bf076e0b143338bdd185a257c4a88cfd099a146c65485890ced1e6e1e8826b07960b1412243eb99fa200c3da8cca87a30afc15c82e10f36023c40b83b70a060f441498731084a205467e8b0487a31e6c40b82b9011e01cc1e582bf058a0b1c40c831306560dac14383eb07a20f3c47c88f71aae23d240cc3cb058a0b1c01d8d95072d205e04783cb05720b141638085179600ec6b68343002e13cc195480b8b4e200c33b8dca900f33f4379479b857e0ae4333808f05c21cc42128bdd185a01cc403437f8456036c3cd422f86fe174c1178d1c8f1b0b843c648098f422b2a0eecaad150a07744e747d38fa630ec0d944d989b22572403c5dd15a10b9e02a82e68fef130c4ac47f38e6210945788ab10fe30c6433f47eb9932329c4a94729929e1ca456b44af88e212ba33fc8ed0cfe1fd23f1c31911d90fb60c1813c87c70fb41f183e68e5b12141a1c3430e591f7e3ff883b059e1f0a3edc50900aa02e23eac4850edd1f3e12c87ce8fa7082411a47cf892e200a143c2870f651f361d081d88e1b1c3449a47c78992133c46e46878992133c34347c59006372c2d388070efa0c6464c45e38632178a3dec14d102a140c58546f3829a1bca3d1c4250e62113c3808b008bbb200c6e587b50bb91e863d087a311c11a9e26784c30f421a9a387c031139d1a9e4e788bd0e1e00c4353471b876e33f438d47b599fa10646e545e38bc60faa394c72912951c6e40087c91292090438d47af80260ddc36aca2104551b4e36989511a6e23ca342caf115621b543d087a30d091b7627486dd09c515464158a7f0aa11e966988ab68f470c5418c88b68f430c5c18c889c8f271fe448a86f88e37200463f87088a371e4c37741618a361c6c0b08ca511c5146e267851b0cee227a3cdc701089e296450b89d501d61aca39fcd8d0e7e15423cccab51592076c4eb42599006096467e479785c61b6a315cbc113a6268c31547958d362b5a3c9c8ed18fe1fd23c8c503076e33f440a8ad68f03200c3be8496848b09143a5cccf06861d2a3bec8070986200a1a4c34919620ebc02a88728eef27f452184f514f51dbe69284e28ebb1f8469281c08eb30ddc115475780a208d2275c34d1b3a13aa1f4c5e307d11d2e298872d199d1d0624b89508e7b0dac00b473b92be25744a8887d14ad02e60e680b885471f54357892b0546202a39bc11914a51cd64ae88c311e634044a8472d86da13a2394c4ef12891c7e394843a8e37237c64189208e1b249422189128e0324fc497844312391bde38d88de8da71b4c3e946f587560f12376c519077a08545e78dd300ad020603080811b311bae24184b702ce083c5db44eb968613aa374c6e9095212ac57046e99526129c54e44eb98f213aa05cc0b909c90a0e14187a28dbb083c0e646db9796139236bca771352077454346d591da0c5445f46d38d56202415189268cf319e41e446c18a922e62352c3a907911a8e4378bf710ed1a6e67c88928d270c941e546858fe206ec375467f83761bba33cc055171119de18c8d430921199e2a282948aab0f542aa8303087d198e65285508cc31cb42a9465b883e2ff2326c2911895192e124824709420c8400b46439196104c42c46418cee19e419a865a8bc31f94429423f847e2c8452443f98f020fe22aac3d51aca33d216dc53b05b5153e1a5830b07e90fc62a683f084e7153413945438a76150a28ec47b172513ee1eb888e89b7055c50f4447853602fa0ecc05b03b1044e0898b7486670454223401b80360cca262c05d1bbd026e1d0809a88eb01744214415882a33bc514841b0dd10dee3e3837b00a631745b2446f93f612da117c053045d04a615f8129076d0a0e18c87a084ef0c6418b87ea8253090c2a48281033209ec09480a7050504a614085490332093c1218277090209ec0948865159e0ae45bd84bc887b28442098419119d1036299888f199d0fe64148826876f021c1b24389810e155a1b2cd8d0aa50b6e0438552850f23bc3fb8831199a1bc212ec52b0ede2c8212cc4c1100d07b614384170c81035e06b843e80ef01dc21e418f89fa12da07ccb2304ba101c039825b091a0e242934087810e0b1404382c701f20964262864301f2063c0f680871116) (ReplayFast.packedGroup 6 0x158417083491b221dbc6e483ed169e0674272823704b206f41a186a3002e2bcc50b8afb15422acc583805f003e0bec255818884b321dc42e88811042213211bc50d0076145c1e880bb015e2ddc1c18107004608041a88aca840328545368a3513a226042c1402395fa2ad44eb8ac900461f3458341dd82c202dc2b04161857e0ae41628201050e0b1c1db816104b20b841248951185a077411b81691b3e1b4c1b5832b0fe508de16282b904d608dc28d8d4d0f25080615f82b9058a006c143816104b2092461681dd05c21ddc1a4836704c60fb4212873104022bc21b3c74b04d50a0e1a1801684930fac616416182960d9c15c8287185a092414382bf057230b41b380b70162029c16282c70076006c039826902c209940ee838305c20d241f68397193e358c141851909be1cc43154283834e145c14182010e920d3c4c04367858a0b1c01d82bf0572006c143807304d205840ee82e10eee0d9c1db895106fe31ac1b587a286ff22541cb835709b21fcc2768daf0a3109261db895111e6256418c8c9a82c333f41db8777183e05820eec2bf050e006c15c82e1058a0b1c1fd8259065e30b41f5803b082a0f4413585330a5a09240b183b706fe1e840ee424987f6006c1e8826b04920ae4162840c882b0ae4162801b07f6096415f8287185a0fac19782e10eee32ac1db871b1b5e1fca1fdc2c7050e0afc00d82b905c20b140398269010a010c0ac832f185a02dc1fd816107c610361e18055074e13dc61085c487f730b419782e10eee32ac1db8daf19fa1e8434281dd83ba10521f1c3b70e361e8435387ea86930ebc1a483e1802a1f521bfc2e1076e1c6c47986a70ced0a1e00d837f07260f04143439388421582143c08f07c6152c15f82b9058e0dfc206826b02f205a405682c500760964616831309f60e0c1ef82e1089221941c983f700be122420380bb0e7e0a1c3be844f0d0e0f821f1c08f06fe02b400d82bf05720b1c206826b035a0e3c28c8179058a00ec27d838307be0b843bb84fd076e33f4224886519120fdc02f88050176113c1f0c701142e29c452089d486ff006c0478259058a0b1c15c82bf07c22f24061844919d60fdc210837f0eee152c2da85310eb90dfe061804305c20edc1178cfd06fd0f8604780ac87a306b465542879432275c5208a7284ef1c3426186a084b3060c24e853104d509163d087c709920f820d8c18307820cba0b0cdcb19fa058420b87de82c3372c12c866319f9006e15f82b905c20a1c00d81610b4e06c4122879505260b1415c827708461574295852d07ee0fb2122c1b10572058400d82c5185a060c12283b7111a1a6c44386df1b421f9a0d8c1b10ac20a1c21181b1857205845988c2c82c30afc15c801b0362060c0b083e30ac20afc15c801b0362060c143816108460f8a0b0c3d10362098c0c1817904d2006c14382bf05720b1416384eb07da05842b082bf057206c41628179003613ac0c1826307a20fb4163828704d2108c0b0c16905c205840a681f383e628621f6cbe50f9e0cba0f9cafd15ea00ec1a781a3035a275c5818aa31592009c02d80bb015e11940f98a73146e2c1c0308405021633921f1c503076e0b8440343d1850e06c4134817905472c8432441b1850e31940d8427785260b1415c808f04ed0a0e5778af7150a273c52a8a9f14d600942f641b180360afc15c82e103621e44122cc1f048a0b1415c8277865e1cb41954245803609dc047826a8363006c15f82b905c20b140d883b70a06205467e86f30d22074c3d241b1848a006c16282b9057e0fb40a6827704d606c41a4801509d509de16282b9057e14c412380b91b4a1f4c60d81b283630b8403985dd15ea2bf41a780b71605006e15c866700360d9c616401b857e006c1db8667058a0ae413b8169030606c4189878d12b906c615f82b9058e0b14333801b04ee05a40c183e305460a0c0d842a3876e1e84400428384ee0afc15c82c50cce006c0b4818307c60d5c1db895d12a220043f88c1484ef0afc33382b900360edc67e8bdd04ee0a0c1978313058e0ae4195836b12ba254465384cd05450a0e141866704ee0afc15c801b076e33f41708bdd0cce0b14163803b072e2022141c01b050609ac1d3852d0a622d0c2594283858a0b1c1ab827717ba199c15c801b076e01cc13283a7010a0f145a1828306d6005c0c986ea850725744a88c150bc619fa13bc287011e09ac2998648848b023c65a826a815b11241fd401b8cce0ae4162847f164a30b41f1801b07a209141a1832b034602b415f82b90cce2c940b4816104ed02b615f82b905c2199c5928c2d07c6006c0bc82c507a22d0c163816902c200ec26a84a5035a18d4056828306a22b32141c7990bcd09161d383c482c3200c67e87b5099e154200dc2c5003609ac122816084ef0b84565420196060d4457c416185720b1400d826b02c211fc59484e509fe0f120b0c2b9058a11fc299852d19462d0c25c401b964a0f8c15f82b90cce30b423f82e1058a0b1c03985dd02c20e0c1a1832b010a005c1008193046a00ec05380b1016e327c1cb8d6315a216c45a18acd069e2a144e78a9f00362b120b0c2bf0572199c5928c2d07c601cc2ee82e1065e2b2c16382b9057e199c5928c2d00e60214132847f0f4205840c98167036a09dc37b84d10bc2363a13bc31704ee0c641418b1b103d))))) (q (q (q (ReplayFast.packedGroup 6 0x6c03882bf02c20b141218281025202140ee8d63078200ec3988425089e1c0405880e90d65052e00d807102c20a041628c4502f2068c132411f82c2006c03882810565027e560889480e304a4038809f029605840948071058a0afc1218281031a074c40a8503029a34c455d40b996ce098a04fc16903061cea038c01b057e0584162828100e202145e580b90686219408f407182c20a04162801b188a05e4038836f0dba14a40c4407182c20a04622824300e214bc2948bcb037a30ba038c1610502311400d8243058a02e41a18865013e01c20dec0a31ba609fa0a0c67b0d12318c34b40df919a234457488d8815b1fd43fc8c630ff9006e16382b90035008e60380a30e3d006e148801b0cde04a406f829100360b140218023015a08040a0808503e607240b481791b3e06f436a41c983e60504042812900460a4400d80df015a090c15f81c903220654143822f04f2301c1888a3c845f06540c88201065e1ef429585bd002e0dc428581a70a310726148801b0252037c01180ad04020cbc0f987bd02820afc0ec852b04c6072412c41f382820214094829100360b1406f8023015a07cc0b4817906fe091c27c8c77049107ce0a080850522006c06f82bf048607720a0c1290522006c16280df004602b41008043057e31140b4817906fe05046cf8293037a288421f822b180e0a0c13a81c9845a29f20dec3af045e06f20a0c01b188a05e412182bf03e628845df809f028214a43ce881b049d050600d8c4503e6027c0d1801b028209d427c82a909c902b612181830c9a02141bb836b17fd008e06f82910036090c04780ad0c9a008a0dec8b70d3e1c244868943069221fc01883351371037e148801b0cde037c09481bd039205a40c18734839304a40e48159037b023c0de41c992a2230c44a8d2312b106f6148801b0cde037c148801b188a060c09481c902d206f4100c7a110950726148801b01be3114094818302f205a46218313037b08bc4a840df81be09a4148801b0cde0a441628b2504d6037c09481bd010a2f2c0e4876f06ae22543d089510fee0d9a0e4c2bf003602145e582430322059c0e480a7016e09d461b8dc31b9e1de20dec2910036037c16282bf010a2f2c05c811f840206f2070c45d127d037e15f82910036090c06f852f0a522f2c04f824f13ee2efa06fc3970522006c622817904860b143b780df195a2cba06fc29100360b146228179072e1dbc121852b01c2004c5df837900a6037a070c29100360b146228179072e1dbc0948b2504d619bc43283730346038402182771b92073436d88950f421e5c1e880a1023d0f4620380bb000232fc33d439784d60a4400d8b25188a19bc0b4812906ff05343a088e918c22542135c08f015902e60c88195017102b6148801b058a2c946228179015a09ac2c44377986212821b5c52b0a5212842de876b0fc10d9e64c838711790d263ed894880470f540118c4c800326444f78000845f1254639847112a506c616786c882530a440d8822f0252006c187c5490332362a159c08f188a05e427d82431642219404f81a3035a1bb413a4293832a2d842ef428794420962038c97100e2258413a4283813e093c21589c284f705e40d1827b04cb099404f824f138609d4294812505660b8c272427b810a0992135c329018609aa08fc0bf023e09d20a0c2c702f20afc5108259028207ca13bcbc7065a09ae3f087d484cb2f2c14141dd9796077429585bd06ee005c0c8816703920964131c0a704e909666aa8dc30875092600b83770b89091e5e58541002d091620988fc846f022c2a941b1852208dc0d88407093d08de0d88161052208bc09481990a9211fc0358243011607644328acf046e12f4276851083b3090c0ec8c44846f219c321418d832206cc3ab8daf173a06340b3422f82c2022c5c54201832a36940d941f382f228843ac886483bb28f40c88c2b02cd0766053827a837b08d40d941b182c2022c2ab418986de05e436e8243198a288404f879d187a1dcc5c141618522006a0aec15d08dd057e1fb805f8a5622ba011c22f0be1006e0a5801b00be319414382bf05720b8416282c7185a09240b0803b07820cbc1f182bf0572006c02f8c65185a0b1c162828707820cbc12482e102c227e42a5850d02be09a40d681a30a3213e45a7802303e60914577835315e1008e197803b080e02ec0578c0b00461a1c3538245116e1a7c387870882bf062428c81b309f22c640ce8011048e057c17185c504d60c3c05b8dce83130b1415c822d0a2e0624135853312a906261328085016e02c42368bcb0862138a0b0c2bf05720b1400d828700be31941248c2d05c21ddc1db81610362367c1e087a10311058615c82c7057e0b8400d828700be319461682c504921ddc1db803b02c209ac5b183c1076e30b417087a1065e06266988aac82c302dc05883c108da1e841978cf3139e2bc463d8689081619ea02fc2bf058e05842b0840700be21dc3358cc91039017e15c801b02c2156c29681dd04d60b1402f8d9f057e0b1c3338293050e1f142b0850d05c200ec1e881ad034602ec05783830a3231e41d682010a1600940288c0100460d44565832b06060dac601899b0b6209dc5598aff13aa2b1c1cd81d880472c1c511802280bf006c0b0855b0a5a07741358179057e0ae416382c50cce0a4c14387c50a52) (ReplayFast.packedGroup 6 0x3662075c01d1402006401383a1004a1164031811501d6040c54b846b14be01644be8c05174a166c0eb81ef0b1e03245e68427053a06e45978aa9150d040e00e8a0100c60e841ff8333084e11445488b4b0a262e8a07ec27d15320074500894d075a297c4bb805d021e291407384290272089451240a787fe10140da8a96803b007400980a7165a2a4a058ca97011b0d5454d401d814e2a4c04680b7003a006c1628090814f02dc54b808d15220d3c053408d811a278c54980b7152e029e0538291144d02364f18a93016e019e1498a9680cb2ae44d4401d803a040c4d4401d838200745488065016e2a5c0728459014e02c4513808d14be16bc2ce858701fa2a4c1808067052a0aca07ec0a7144e03940e0845900ca02c452f85af0b3a161c05b8a97080625ec07e8a4481ef2a740fb8a8a803b070400e806580b2044200ec01d016e2a5a00ec01d014e289a00ec06508062a4c0e0801d01ca116407b80350ade167c2d78111828e297a07bc38516862a52032c1c10586007407280f70ba215bc163803515260e0c1c28a95166e109c07e8a450222019207bc0e5038211645a2859f12f616bc52280f714bd0b1e17d834f003a11645a5833f0676337c54c84a500960e8c54a8469153a297c60281d702e62a2c0ed8dd5150d070605b81c1152e344439840678be6019c180865c852b10045ea8a9883830a540e08a9117ae314c05b8a9915262a5c1a783ff10d5070614a8bd707e61de45f983c316ee0eb40e08a9b0ac212dc374808712b10a5605b82951526278c162c3f50a5614cc6ee4295816e066c54b82c51522316414a42c5814e0e3c54a80b114be02dc54b838307be289c149840305fe16a466f8bb31532174421383ab08a62d1409382b392f6291214acb2d15260d3c435840307fe289c54c812b16650a4e1a98a9a8523100c435428783ae076c0ef8a8702ae29da141ca8b14be2a3c17b8656843703b45b8871c836f042c0dac0af144d01ae142806a82d706040b04023836a008c217404f8ade0e7401680590eaa013c09b816b036e086c0f041a78662069c0d686e915022a6c2d68aec8503109c227424d849a1af213fc5530a7621aa13dc16904f32c742a94219853608620bec17d002d079e12882b481ab0e9c6da847917f2079c65783031b8a372467a8b7701aa19720f3c47903ce37245de41e7874e2fe4657844d0ef1074615e81d0839b0af46cf4157857a055c0e681e71b8e367a13bc169092909d60b7801b0e4109ce21e866484d72a4c1d08a9884d3107c16f8b2106460fd2132c93b0766192209ec1690279098e4ae8d31118a256212cc4f317f5093e23c80ee80d7066423b854900d636fc3b0865c849b1bbc03c86388493197c42f873916b62142123c369075a21ca0bbc24d02ed090e370816f0e8505de0bb8578845f027c4ac421988422cfa100c05100a6142a0f9ca570f0507660ec87371439076608881151461072e28284e50396005a0e2c01b0389071e4d984ad13bd07161b284cf09160fc40e283b7038e0c1c1b284cf0f3e263c3a141c796d20d920e2c365099e122c139419f81b2005a0c1caaf148613d40cf863481f32f240c240e182c2038407c808b09ba243a07cc16101c203e4422862f110103e60b0890f01c3006c07c818301c2022c0e285570542339c6ac41c5811613743a34183803603e4070808b0542060c0e28d5900f2154c29d8896838b1d146a38746830718fc33686ad1ab103e600d80f901c2022c1508d59062601cc0c186d10aad060e04582a106362d7a07cc0e10116353c2a940e181c2006c0c181c509961d3c26587a70ce2071c44d8a7f01f1071e62088a4838b08040c1c01b0306132c53f81c5038e03e426587d6838f132c3c341c589960714478831b0d6235144b787b8838b1d6c18d876483070584150831707e103e611c80f881c305840708183099e13041db801b109227f4139878f0e66071c6dc86e48307133c1db801b02c207144fe8a43155e09cc3a181b5038e0d5c10c8182838b13040e281f3057607643e841f3899e058413941c580361dfa0c1c387091e168c0f086be81c3006c0f982bb01c2060c3a940e18576006c02081c501c1080653787aa83e70edc0f98231155e19820f9c3b70eee19820eec471115507666dc8710838b29bc36381c50ca50726119899c838b05bc01889a4837b0a6c1c9419b87ae33020c8c4fb0cd1063610684da831304241a04143852e050a0c1ca4b0dc9037e23b83230306037c0cd418387aa35420b0cbdd02c105e66bd865082cf2684165416181422e2a0a5c683189e3164181837a828315240cc82530d2904a637a8506823f10fc2e9843a81d3107c2838683175d03863918552817302e420d872a81bf071450d8bdf09fe0de205cc76308261ce2056c14505c5028660f8086810b227401886ee80e300ec405402386ae2f7a00dc2b900360afc1488161048615240cc87270d82093c05082e50902085425a401b803605842a3829480370ae4163802304d2008c03980e9023e01c40b082c504860a04094801b01c21cc40568141010a037c39e819103b214a405c816681bf0fa406f40e18782006a011c0e9023e006c03882bf02c2090c1408129188a05e414983c10e62038439e8a2100460a0c13a822d0dd9038638080e081d301c40b08281058a006c13d814b023e)) (q (ReplayFast.packedGroup 6 0x2a4c17f8a9b06a609f45f88a9d192a291c3748a8b18ce143c278402180422a6a025c5eb098a16e2017c0691532012c549806d005e2a42036c06d153101a60348a9880db02bc513800b152a012c549839b003a28041d5846507860e0c1ca89a900b201ba034c00b152a012c54982ff073601b419e846500d2017454581d5034d01a61d5800b152a012c549839b05fe1194034859b0b0a00745008025005a06dc2ba81ef015e289c030809500ae2d040938a8f148a0b545c6406f81da03ac027406d80162a540258a9305fe0e6c2e6846500d317640058a9507560f0c1c1828106c1012e00e804a80b7092c227404b876a11941a38be112fe3234212400b9686012c52f800b0192026a026c4df1655012e05d800a805f0d4454d401999c610142c585d517dd002e00589a90722081c005ca97003a280400c804b14be0164076802f1532002c522843508a22a441f2804d144e1c2c22c8cc2809b10d460b82bd13fd002e0258a5f005e2a6400e8a0101da2a5c08e812b001615fc0e0400b8b3a002a025cb43003a04245498a970152289c1a78a9b15260bec00e8a0107ca00940988019004e0184201804d1532048402d8cb91a0a012c374808117b2345c11e8a8702a2096a02dc3e50ba21684230841c809b344c5a38b4a805f00745008a9700b2043c076845b027206e42ce8a910b9e2d2c08a400388b2075c017801d1402013436b81b3040a01a411a82eb0292297c001813f0b560e0c38a8c1f00b501a610283c100d2016e1978bc90545013602d8c6500362a6c0eb81ad02b62a2c0ed8a870a322a742878459009a06342718a8f010e04ec08886ae80b711640eb801d14020eb402d81ad1516076c5438975041e2a5402b80fd028a2a3c52f82ed027e04ec1c1850d0789016e1d6845903ae00bc00e8a010dae06cc5d8851702e609540a282eb070604fc52f403993c62a4a019c03900662a6a01cca7703be2a2c01786d7040a00e41e0806d086605641974039840a075c11a82c30cd500ce00e8a010032008453b8a9d00662a2c01780390dae08140eb8a7700b601b60eb801b0c7a01a660f869c807300745008019004229dc54e8033151600e4118822d00d218b40fe805b150d00e600e8a0100321a941e5804d15261ba41c18a950ac6303401c4069803629dc00e8a01003208c4116862d00b62a1c034848b183e05d433a8c9480d3090c36c405b83a2307c15e897918420e3c5e4403383be07dc2878972804300745008019035a2a2c0108a9d03ee143c4b98893050e19aa010c1ad1516016c00e8a0100320eb40108569006600d40eb81db07062a1c1e283c312ea055c1078459152a015c07e8145050500861d681ad1516016c013801d00fa029c0c080c107920f0c12c838f064201a4037806d152a289c3768021068e2a3c54981f5022e2722060c0c1075a2a2c02d801d1402006422c80c700ae3504091812514be0bdc1418a27151e013c17680cd0e16304c40840c788b2083c10a8a87151e076c31684750221029e1d6801d018e278c4358a93014e2a640938455192e115a063c01b065e2f0c195838f002a0c140c282bb0592036a03ec58d075a06b4545805b02d200745008019018e075c019857100fa159c286822703e207ac54340c7803a280452280630b1a172c1d681ad1516016c00d8169003200bc07c8383071e00d42b6857f0bca33541ef807d020e221203ec01d1402006452280630ada15fc03e856f0b3e0f2422c897d14be2cf40548b9103b2031a083c48b0a1a134c0438c5705c60a7408340f98036056c1d681ad003a03e41e1817b04d2311c1938dc506022a5421f8a9319be029c54c8b3504fa04141414107820e031a075c021003a280400c80350976044c0f78d6f151d013e00e8a0101da006451380610216003c075857f00fe0f7c027838319ae2fa42b484590812175c54b8425173e26245498c8d13f1013e513800f02160074500813103122a441c2804f17d10626513801d13c602fc5498c0b151103ae007801d140203b402c856d0b3a335c2d78383009f11645eb8c5315c5003e085801d1402018401080ed00b20064016871d043616142c38b4508b215ac2be859d19ae01fc03e8383070a0f7c548832718a60be454c804f001d03261c18357071e0e440648a91135215b42b7856b004e01642c3859f031229145a180ea83130074500806312fa062458b897b036903ae0758127086a2eb2075ca93004a00745008a9904d6043c05385751b3207bc513812316ed026e54983a701d6302c1e18a990136081e63e89a881d72a4c0988a45074e007460583c3153203ac4d48b090079070600e8a0101ce018c54b8ba3021306e454840c9803a28041c1839119ae26a2005cb77074e00745008591179a002c5458bb1040e0a7a005c01d1402018c08485910192109c5bb81c1153a040c547820d00162a4c1848b4d18da11fc1a5400b821200a401283a30015070610482151516040c54741b98606338208ec131003a34ca08acb431525040e02e8bb881370e9c22c810314be11ac08e8d4103de026c08c80a9144d026e54b8027074e007408a805b151600dc5d8809b15220c0c2288675071e313c5cd832c822b0ffc1d080250aee20942e78427169611445484103804e0e84012801d1402043c02c80ed174a04e40f7859d16ee161c0918a27080a) (q (ReplayFast.packedGroup 6 0x1af418a8d2c8097012c04386ab0d1a19cc31c835d138e2a9c0ed8abe80972aac56189cd192631d40fc8972808b119401c8baf009602742b0855917a206ac022404b80722ebc096812700961194279801b134234bc03280630402018428c8cdb059614c415a406189e600e41e089a11a5e006c01e8127025a04ac16582b50a62018424d406389e600e44d08d2f0096006c3d88baf024e04b40314065878200e44d084f31a5e012c232801b007a2f7464e8baf024e04b409581af00c21ec4031c1e7059501865b780be809708cc5d7812d028501161008518807b11ac234803d129a00f41df8d210a3100f61e08039077e012c0228147029200f400d84f3134234bc16586c31a82357441f403d828a0efc01e8bbb0a3100f60a28a5b00720f040258061007200f2022c0390782012c031804500ca32740d0825280cb018401c828b007b0edc01e4063816605140a382f5008a099c1e080d50a5614b4294843907ee126c66d8b510a32037451f82b503020b2a030c46b1a21011602284230ab1011600d8044809f14fc48e404580720f04234846b008a012e4b289bc808b051c0228145078209940ac4045807205845ee8147007a11a41df83c100ee0f6c21d403d88d211ac1e083a5125e2574461835d13f224741178b0f15b22c3420080ab147100e61e080390a3211e460f8aaf01aa13a462b8d4905520ab4158803d0a6a011449482e30a9602b4097404588f203542748c1f18ae0ab401c8aaf1a9200f429a851905c60ae415e849b08d211946c8812b0a9609a45b7828b017d00f65908c468073035428b8c3e806f1ba4504403385ba1b0a017c02d0736012a010c2750f91007e012804a803b211c49f81350d65006600a81848017055410985de8013148c0f94007945a2b52001c00314be02ec00389e3001200745008a9715220f9454d856106aa006c1fe885b010e022c5fc81c519ed002600e8a01152e2a441f2800b152a0bf400f80070006297c07280a9028e289c5eb8061070601fc2c085c915360d5418e40078006297c0548a930006297c5138007080602ec54b4007800e289c0058a951526002466f800314be02ec033400f87723622004c01d140201840058a9505fe0e6c2e685d10bb22d141b1809919c625ec546826d15322914547827d18223252003ca2707062a4c0018a5f00122a6408c8006801311a462940078006297c05d8a9708060074500800b152a36642c585d50526337a001c00900062a44003810f00162a5400e8a010066003c4d4838519ae00842b684430b0e1c740da400f801e00640174033805e002c54a8003152200745008007073a00cc4d4800f0033002c00c403385fa0e1466b883306c10066596830b002603fc00c402f80162a540018a9105fa001c00e8a01148a10a451285970bb6164c1c18385040d00861c28be88033036c15d803a801f2a4c00480031522002c54a8007073a007450080af144e2a6c0308351003100260058a9500062a44003801d14022a5c0048a4500d2003c046886a801f048c220800b07fe315454983a9165a0d3418585b30872082a004c06301ce10a45d18cd31449000e0018a27003a280400380210e3a161c2ce802f001201142d7845900162a5400789a9072a2dfc1e583c304620eb407b4009800e000c5138021003a2804030800b152a0e74087802d00121702010c4050071000e01c80af152e0a4c0018a97015e0084098800b152a013c4d48395031221aa010c003152e001c0058a95003a28040318429144a16442c380af144e338c01c4003805e001c087845b000604e4004c059001226a2001c59b0ad60024098801d080e2804003802f08b602fc4d48755000604140918021003a28043aa802f14ee00cc46b80371515000e001865e805f007450080e501da0192003ca99005e002c54a800707362a4c01e8a97003a28045ed8a9107ca01a40958be1165a2cfc0098cb31536216c04580a480d3007409880be807b2a5c5ed808d1521001e0178a97000e2a6401e806d152100f60178a97011a001e0038a9d00d22a3c0178a990262007403e8081007a07fc0378d16810300bc54c802515262a5c00e8a0117b62cb45488cb307ca184203eca99005e04c400e805d151600dc037c12b017d00f654c8007153a0ee40348a8f021a002c54a802d003a28042ba857b0ae615ac2b38599007a26a403780e501ce00ec52281d7024e015c10485bb151501be086800b152a00b42b98599174a040c22c81d5151500f6086801d140203b43aa8103026e075c54582eb02e5001e0348a8f021a2a640058a95005a007450084ed0406001c548803d13520164076806f17b62a4c01282ff16fa0e7c0d3859902062a2a037c007152200bc54b8a9900db2f6c1498a92807b001c548800996fe0b2455c4007805e2a5c00e8a0106260f94003800907fa1842004c02f0161001e0178a97011a00bc54b8069151e007450083e50626001c02e8a8b153606b453b84a307fa3732003c00b152a00b4086820305fa007450083e5003e15dc2ba839f0afe171c5c38599063a0e0c1c289a9007a00fc07281d702062e8c545800903d2001c5434069953201a413e8a9c80d301a454c812d075631bc0178a8700162a5426b84ed003a280454b8a9107ca2a6c1aa83fd09ce215a034ca99025a0eac6378a87005e2a5c0058a9517b6) (ReplayFast.packedGroup 6 0x12441b402b808624bc3df85a5123e0104014802b11a60c4c0698050809b2494021892f0536006c3b68041047200a44698421009a23f2028ccc90d1d013619a8adb13da0202024c043125e317c21088fd1a9a234a023c8fd053606f42ad88d30a520f3c6b040438082010c04589008087155c020c407048a3444497403982f609a2015c02911a600ac3df855f007224ba015c26d00560714497402b805206f44694029805600a4437831900361db40b786fd1a22101c1648d2d0d1d00ae0158029925e00a445481bf11f900ae00d866f0eda168c3df40298052247c0e2808b1ad500a61e0802900361db2014c92d10de0c64266849702de1bf41648da70d1d009e258819c803f2bac2558adc800b00140158027003e01045d485fc804f009c00286090a7a154c265861e803f007c0f180278c120014014862119da187c0138043000900a63128041000a00a418385fd004e36e4021861e805708dc29d86168053006c014802b008e17fc3008241054d011e68c860a80830014043806d0aad00b60458278800b001400fc09b0c1d0016020802d000a011c60c85fa800b011c00d8005003e02543ba401f803e0a6c0238041009a01240de8d110ab636e446d84070a5234b46af861a809b306402040498cde181a023c929003d00b601682bb0c15010600285f8805b3464013c01b0c09007e053809b0c1a00142fb8029004e03cc60c80730c3a325c3098c2501310016314809b12520af400f828d000a00a40168027138e03fc527401f8c16183c01489370c1100160028cc30cde182c30782e10c120b3c014829b14990016002802900560a943054005803e001407f80bf008d007e00282c9004e2ca40268d71003e0744055805101a210dc0b185470a8a02941d7862101fe02c40208047135612b44e840478c1e182c1678608808327644f08985080a1fea00fc2c9018213840268b2913d62ca41d7801e800b0b24063804d0592031c5948029004e00140e681d302ca27ac31083af008e0104256814f130d011e0e981650052009c4cb8093094202e2020c1d302ca00a401680270056264c04984a10165001606382c9165200a40138005040a08d40208621029e02a2002c4d5000a14641e34005800a01240238029004e261c4cb899513162f8c254898c818f08a4060c2c9029d02fe013802b051e26da05cc02d005602ce30f8c150c4502c64d889e7095a2772055cd671ae6038a054c987132e12a44ca40a78c3200a4016842f07a6185204dc2b70135007e31080270056007c05489a7135a375425389b4803f18840538027005626fc6ea801e8153009c25484ab13c2137c5e940a7805a009c4ed89ae8137006c3058d190c09026600d8602812f133c1374095983217d2047cabd159a0bb4531408d8a862472042c3d5175d02061a58947196501de25f84c31125018e1618507175e018c6cb814a80db0edc03b806d010e0b6c040816102d209e43b4808f02fe0a8a040c077080e021c48b890f194e295c189816907fa30cc0398d590ed101de16d801b00ee021c4648beb0bc2233c65383e51ab101de00d807717d501b60f6806d00e6006c0438d59017101b620380870dfe02040bc806d10d2329a040c01b0dfe1dd403bc08700ed01fe1ec83d702fa058203ec881083601b203bc27b02c101be00d878680db147c4404069972a039c5a4404189ea0102027c539009d019e008880480cb13fc04b4063858603a2030c32501bd010e29e85a302d2010a02ec79f009719bc022c895011609fa021c0a10aa501062a281a51ba100f60b786b48073133c150403385362b52018c5450ab632744b583010e05008636281b10d9d007e0e389e8802b193c07a401380421b12007c0310782010c00f843f0872112c226804b007a003c62a8033002a004c23d87b10456126c15c82af012216d45dd851908ca2ef427e84470a9500ce01883c10086007c21c844b089a10fc025803d0072006c27989a117761464232827d0066197406c8159059606bc17b4033833e052a00fcd5b003d003e1e080310086003c01883c1007a00e41198c49050a36d417b827d0871003e01883c10086012c007803d0072006c27989a10cde01146978041077e36d401982dd0872035c06c84651776017418980170f622de403080630cb20a2c3328bc080c7199450240618d7a1bbc1268d2880bb30c424d404b806200e41e083bf013a36ac021843908ca15640d7856080870f54623400f801e153404e401f878200e468d400f803e32740258039078200c424d847b062234ec00d865d01b20b2c1198c49137a003c2b2401f8782058424c804b0072021c018803d0a1a2d441938c4718a20c0408f843901b6113422582bb05620aac1db804313760a2c5dd8a6915ca2b7c56a8ac30736007a025c03107aa35fc018803907821554191804b006201741e0803908ca052a02ec0310072258a025c0d90cb9002e337800a808b006c0b34031808a0f0401e8031093a128c29885291afa2ffa018c045078200f40d681a3035e0604632803f08da02dc20f80af008a00f4236840709e600e4697801b07820df42868003013a26ec025805d0062021c6408a1280bb29844db80ed140500c60fc8153006227044cc89cb138e260c02e810f073a1fbc20285ef094a2712018c08500c200c40ed875100f2281a030c6df0dc6)))) (q (q (ReplayFast.packedGroup 6 0x8606989e304ba004c0068ab906261de45f98c010042001c0618bc90fc2290c03b81cf0106011e239801b027e336424a4021801a04e2009c021001a006c0698313064a0e3c1de83c1000e290c041847313c6097402d8077092a011c15d80b307a6004c0334047811a011c04c852707a602ca010c0d3061a008418f8c69033215244f18813096e120427e8c8901462db2010c1990a92278c1298d09018633c2006c01b01a6017c0c381970332064c590800d0a6e032c1818a4301060b2416182bd013a001c23980d501320e64010400d81a6017c0c98199032e006c06582bd0019032e04e8329002e0e540658c8880bf034c02f89e3013a001c069831319d212dc041851708e6309c05e8277036504fe23984950d9a042a045c093071a022a069c1bd027e034c349814c827f006c0de8067022a0c4c09f809d000e11c4164864500fd04fe0de8139026d04ee15d80b8827302541898325134202fc1c6807e81e3026412d40e185ce0f2206ec01f07ed034e4948115026e0124007832501c2003c024831304d203c40698433071a037209bc1150102001a098c0b1088602ca071c01b01c6039e021849081c7038c47d80e680170d4c005412f86a2002a095c3350015049e207800a824b13340054029887600a2091c43f005104861b78028823f0dd401440cd819a00a208ec3dd0051009e1098026813b000c04e40d7883e0d12050c01b00cd026611d823901410086052823b0132008413840d581aa035c0498ccd01b1042e071816f01cd03be05880c716b20252043c44117da042a017c0ef005e021a08cc45d016103460688028822f23ec0034015826a0052003c00712a1011e00380468073001c01c4013800e004a046c007011900860038020803b001c00e4115800e2562089c007045d04460038262821f001c3c2409f800e027a085c0070e0104260038874820f001c4ad4103800e2e0207fc007102903f60038cfc81f3001c32c40f7800e189a07ac007123103ce00387f881df001c48240ed800e1f72075c007107103a600387a881cf001c37140e3800e1d42070c0071181037e003869681bb001c35740d9800e1cba06bc0070e490356003872081a7001c38b40cf800e1c12064c0070d9d031e00388468183001c4af40bf800e230a05cc007101902ce003891c8163001c49f40ab800e1f62054c00711e5029e00387ec814b001c36440a1800e1e2a04dc0070fe9026600386c4812f001c32a4095800e1aca049c0070d79022e0038646810f001c3444083800e2572040c4c3001500c6018800a80ff001c38c4067800e1e22016cb970051007e1ea8028800f00b4003801f087a05840b48b1f00cd007e016801e80cf00b4033801b1a4d01f6626802880ef10e4014406d843a0bba033c01b17d5018618a800a80bb102c005404b954a2e42009c01302de123441186f8808f1dd4323872515d21d9a01cc78904762032003c04b13e2001c1e5804b0072058402540078096003c023800b000e0e240258c1f0306002c025800f008e001c6634047809605ac02583b708f2307c077804700960edc2a68c1f030611e427987b1164209445d54053801e11f200fc01f00160e2c04b87b28097071400fc00b00ba012c00f843300a5017636587b680a7002c3f2863a80a30154123404d8a0e04ac20f8297190d012e03e8b228093131c005404582de1652021c3170015010618c800a8063103c231402f826a1182008c4870022286c0e582ca803f09b40e28a6f003e2b9c1e088b8803f09b40e280e102d2006c2d1877a8017002c687888900961e7c017881d003e006c3a182c9057619ac3f48d0700d23212017c2c1003f002c00f8003112600c4370822100961e7c017866b057a1ae200fc88100160104370866f003d010600d87428063207401882bf0e8500c640e86e10062002c020888100ba010c645404180ee0772018c00b18be108c1c08299080e0afc2528c8b04660b0c624852b01760eb412482f7195611746c487710d4500be0058631125221da00fcdb90f3d002e00f8895008a002a00fc895005a225400d879f14de02840b4868080170714440400788320102001c01b0006003c60080310006364400382011891001e0018121025a049c02984f31342003c6c88d2f000e147412c81e7089e019c16583910105001e00783c280070a6c001855b0a521eb2001c9a1001e006c3378d11080e02dc6558cd10536343405d80af0a3a00c4596852b0a5a14a412c849d09361bb4005831316fe0e3c17b8439000e000c02482ca8007033c001400785ee023c41883f907cd000e17b800f0a1a0094001802f003e1a8c38683350ff6001a024cd111a1a14ac0078cab0a52126c1c78439053602ec05b852d0062096437682f7062614745968cd1080e006c15e82d91062236c0478641026a299c351870d066a233a00fcad314ce28c400f818a805f282c50389f5141e00bc506404781aa360a021c5291b2500b60458557087a006c04582370a761da401686fb0086243c2ab806d080e0b24650816901c205dc1a24043846e14e4045853b1226155c036840700c201fc1fa402d811608dc29d8a4b005a243a020c41b11b500b60b08169005900160028b728057120c35d4023818a008c60e402990de0104021892f0052011c4914029808624bc01582190052234a015c04d0056) (q (ReplayFast.packedGroup 6 0x1e1a023c00b000e02940538107008632f2008c0670592002c01e8007002a025403a80f7017e02e4060804317220144012806d00f605b40b882d3003e0d641c3400b8012002c00880b30162004e00e80308023028400983c10016004400380c1024a0aec01e81d7009e025403d80b307a6011c21680b8808f046c003852302da0f4c22280f7017203146b482d1008e10bc1af85e8809f0aec00cc03d012a014405c40138022005400d80670576007c01280b88023006c033801101060f0403f800702de0054009801904c1004600a80d7001600240088015083e066c1dd834700fe001c27683c1009e23ec092825d0185013e0028007022a04dc02784ae801701640504005800a0b2400282bd017201fc04d80a0800b006c00480c7012a002c033800500a6002415d8b9100a205a407e8b570225014e09d800a800b002c15d803d0036019c04a80b9000e002419880b3018201b402882cd01fa0b4c1458be70009014603482f0807b00240634025971e0052005c0090016031c010c01b012a001c01e80c0800b009408a887d06720cdc002400b8016001c05f809500fe00ac0218020805701fc06980068043001c06a802117ea0452010ca4306ae1d32005c021001600ac03f8009019500ae0058009078203ba005c00b0042001c02d80a0801700841988007024a002c097802b003601bc087859480570f0409b801b0056014c02884f50b6d014e00d8137155e014600a8087023100ae004802a804300840058007024a002406083c1003a118c058404785a20b4c00380c1000b148c0b6817100f601d400240218662002415d809f022a0084015c2cd01fa0a2c5f340218662027c08a801500422b540d480bd016a057a010c0090576001c17082110332149417284b708fe040404188ff16ad0066039813880130b0415b80190012029400d805f0125006600c8051176a002400c80630029006600c80a1002a002401080510d6e042200cc015025200260598009026200ac0584009856e002400c8051003600541608053008e020c033809900ca0c4c1928013000d019600a807d00e6097c0b48967019d011e032804680a700641e54009856e0022015c12708b9002600c83cb00a201ac160800700fe014400c800908fe1cb440940098036019c0b780091722041a00cc0510036005416080530d6e022c2a481c90332006401581848117014c0288015056e1adc00380970036019c0b780f080a701445da82c300360b040298007012e02fc02180d502de022a04bc2c100fd014606c8015058201444f881370036001c0418067012e295a042c9f10029018e283841f04660adc2b2812d00c5016e47d807e80a3036404283c1002a036416082b700a2011c059811502560a0409880c906960a5c56e4047803e048402d8046810b0364042801501920d2c1278b3b026e0054023813102262c4a023c121008d021600a865b0109036600a80d902520f2c06cc053000e04dc08a84710582038a064c4850192138c1d6850905820adc1f040c9802a0f5c1818d7f05820db408a801b0796356c0038471026e036c24980430215011e00f8076802b028400a809504ae011a054c0ff022100561618014806b2e442d1803480f7088c09982f2802b005403d8094807b019c01e807e80f7006c023c0a90166019c1398b5a802b006c033801500b211e40238713172101661648007012e2e4402340158592020c00d8047002a01fc0dd806700b2031c07a8b1480b3020c6db8114808f0af405c4035821a09840f081e500f607ec02c803505ae170c2b4403980922b7a00ac0c10072005405480b316a6102405840398152006c033800f000e005401c8da7172202540b782c900fd00e600a80b91b4e0af404a40158036005406c803901920aec076804701f22d22023c01500720b240644039802a006c06c831300720af40768047172100e600d8015106203e441a8c63028603aa00ac0a1002a0b2400d80390029033e003809782de01fa01cc07f057a0c4c01c804782d205bc2518006807300e412d4015808e02a4067831300fe006c04b8067002a0252067c1430151025e00d877501be033c6d98d3d1b52001a023c0a90576006c0338147008e025c63180f2808f006c0338b490036011a0a3c2bb0036019c0a380471691051e3ff8143801e0104003413f8386085a00ac079002904e61898a3a811b05a40b7808c81d3095c074810b0b45042665b800681eb05a40b78bdd000d011e02380a881b7001c653808319322ed408a40d598e6020a04dc35b000d025e04b80790135034e0b780a08197030463880c68187203c3c340a38442049428a408d983e001a042c01b00ce008400382c1196e01fa02fcb490043324401082c30036011a026c04116a5011e033807901290086054850700e619240268084802711cc24a8ca7024a043a006c00d00420c94069832300260f141d483ad096e064c16f4021800e049400680c08027004c00683c88027034c1d483ad096e00340238021015e004a023c0d307520eb425b800d07e600861e581930689004e06983a9075a30e425b83ab074e0034349800707de049408483cb00ee03d40c987c103210036009800d1572006c069831313c60974010800f000e030c5e487e11486020c02382bb027e048c03b8bc5032e063a023ca430106036c0ae80470245) (ReplayFast.packedGroup 5 0x4418401380020b82008c0011081003e210800480130a6c0024007800a001c0018933001202046878934801300140048007000624cc00d87750cde1f0c6dc82bb0e0d002600080050cde1f7c1708032800f006c49e800f000e03943ba893d11b60024008831300c20b243838c9d126a0124000893d10760884638821f09de337449c813d0069004646d890700ba2d4a004c8db000e1dd449e89330082049424b816f05921c1a003c7750d32002400380791a560174483400f800a10844838219053624d4007812b0071003e4a3854e801306f400240078002233c003800911b5002e33780048013049c6648830800f24a40024001800a0a6415b8005000202ec62f4001800a002c00482c1191a000c1618c5f080e001c05b803b046619bc28c82f718f2085417480010d4219f4026868a800300044cf812f0b7e27ca005c00500120b04001801b000e37040c28233191619bc29080270a310026005800505860f2c604800f072a0e3c004867905ee2cec35283c903aa300c02a8d0b0ab614a43d682c30036001c5e18dc10122067401b882f0d51003e1e582c3079201541608070801b156c002400b99220012004c2890009001e1c08005801202c400d80050016001c00a82bb012a02e4033841f047e02fc0028015004a0f3400f84110046020a005c2c9000d002600382c90012116400980b2800f006c00480c700160014006800f000e02fc03f809501820884008400d800e02cc0588095024e3322003c015000e007c002800d06463452006c015000e007c005801901ba0034068802d02460ec4233803f0209006600a8089001b19740024007800a001c007809d02620034002809d001e00ba003c00b00fe03041108007000a02fc15e8095002318cc373838c801b001400780b1012a049c22f400b810a0012003c07f000a02e4003800f016604c404e83d3085a0252003c0b9000a019c0258b91015605a40a0808d0151001600580070012001405980bf0162049c021801b00ce118c015801c800b0054050800d0022001400f8024801b00540048019004203f409b830d001a35fa002c0b307a6011400580050206020c00880c5164e02fa008c00b000a001c04184730042039c0534005802201140108019001203f4166803d000a08c418783bf069a0a2c0478145046202b402b8195027d011601080090036005421982ca80330054219801880571654164802a8033008400d801900cd008600d8067000e008415d800b008e03a40218044808f001c0108015022e04dc186880e80430aec03f401180220aec15e80210079004600d8011009e011c0158b90809f00f400380930146))) (q (ReplayFast.packedGroup 3 0x3c00e840700221f2c02687b28023007c0088019000e004c4718db90de200c409a82c90cf9004e00a812b0046004c00d89f915bd006e0248d7480270064008801f000e318c03c83cf047200540958023001a14ac01386a100360094647894b004200a403b82bd01f6033408f80131776023a00dc281000a27e456e4019803a101c00d877b001e1d7c0268768802b008c00e8407128a003c475804d1225004600c801d080e0044007804d0029009e00e84070099007e00f801c804b2d0c5f08076800b110c003400180020382001c0030009008e646800480433644002401f8846001200ec561000900660008834802b) (q (ReplayFast.packedGroup 2 0x3c001801f1742003c006817b0002007c001801d080e0f2c6048c0116ee147400b80070022001422e4011823a01da006c00f093a14a400640018046244c00780030f76246c0078003003e01242798ba100020674519400f80320074008890f001e233c3dd8041003a101c6dc86fb059234b43454011803a) (ReplayFast.packedGroup 0 0x900160004057801c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19980 : (runProg 6 (evenMask 217) (s19980,get4 s19980 0) p19980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h68 h69 h76 h84 h94 h104 h107 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s19980 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1148 7),(R Z7097 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2196,Z4259⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5697 u63 63) u100 100) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1422 84),(R (R Z7529 u28 28) u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2547 121),(R Z5022 u107 107)⟩,⟨⟨(R u94 Z690 94),(R Z5798 u107 107),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u65 Z1689 65),Z7791,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2864,Z5293⟩,⟨⟨(R u84 Z903 84),Z6901,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1923 u69 69),Z3420,Z5413⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5602,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1197,Z7193,Z1197,Z1197⟩,(R u76 Z2284 76),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u76 Z525 76),(R Z5718 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7602,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R Z2611 u118 118) u122 122),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u71 Z740 71),Z5825,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1744,(R u57 Z2945 57),Z5325⟩,⟨⟨(R u84 Z998 84),(R Z6944 u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u7 Z1995 7),Z3489,Z5454⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5642 u63 63) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u57 Z1248 57),Z7300,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2401,Z4946⟩,⟨⟨Z599,Z5750,Z599,Z599⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z7693 u28 28),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2668,Z5217⟩,⟨⟨(R u76 Z785 76),Z5854,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1790,(R u57 Z3033 57),(R Z5361 u100 100)⟩,⟨⟨Z1046,(R Z6982 u28 28),Z1046,Z1046⟩,(R u104 Z2070 104),Z3550,Z5492⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5674 u100 100) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7424 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z4996 u100 100)⟩,⟨⟨(R Z650 u69 69),Z5777,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1601 u127 127),(R Z7753 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2764,(R (R (R Z5257 u63 63) u100 100) u127 127)⟩,⟨⟨(R u65 Z853 65),Z6884,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1893,(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z5382 u107 107)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z7021,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2140,Z3752,(R Z5525 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5582,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1165 71),Z7124,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2243,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z473,(R (R (R Z5701 u63 63) u100 100) u127 127),Z473,Z473⟩,⟨Z1427,Z7572,Z1427,Z1427⟩,Z2556,(R Z5027 u107 107)⟩,⟨⟨(R u7 Z707 7),(R Z5802 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z7796 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2876 u127 127),Z5301⟩,⟨⟨(R Z938 u20 20),Z6920,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3427,(R (R Z5417 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5609,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1207 u20 20),(R Z7225 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2310,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R Z5731 u63 63) u127 127),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u94 Z1475 94),(R Z7648 u28 28),(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2620,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),(R (R Z5834 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1761 u66 66) u100 100),(R u121 Z2955 121),Z5341⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),(R Z6961 u28 28),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,(R u104 (R u71 Z2010 71) 104),Z3501,Z5462⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z5658 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1271 121),Z7328,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2426 u63 63),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z621,(R Z5757 u107 107),Z621,Z621⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z7703 u116 116),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2674,Z5233⟩,⟨⟨(R u76 Z803 76),Z5858,(R u76 Z803 76),(R u76 Z803 76)⟩,(R (R Z1814 u67 67) u100 100),(R u121 Z3059 121),Z5366⟩,⟨⟨Z1062,(R Z6997 u28 28),Z1062,Z1062⟩,(R u104 (R (R Z2081 u72 72) u100 100) 104),Z3641,Z5497⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z5678 u100 100) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1331 94),(R (R Z7451 u28 28) u116 116),(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R u104 Z2489 104),(R Z5000 u100 100)⟩,⟨⟨Z654,Z5781,Z654,Z654⟩,⟨(R Z1605 u127 127),(R Z7765 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R Z2770 u118 118) u125 125),Z5270⟩,⟨⟨Z864,Z6888,Z864,Z864⟩,Z1900,Z3372,(R (R (R Z5389 u63 63) u107 107) u127 127)⟩,⟨⟨Z1105,(R Z7036 u116 116),Z1105,Z1105⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3823,(R (R (R Z5531 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5590 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),(R Z7133 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2248,(R Z4473 u100 100)⟩,⟨⟨(R Z491 u66 66),(R Z5705 u100 100),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z7589 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z5036⟩,⟨⟨(R u7 Z716 7),(R Z5808 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z7827,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R u84 Z945 84),Z6924,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u104 Z1954 104),Z3445,(R Z5444 u100 100)⟩⟩,⟨⟨⟨Z267,(R (R Z5616 u63 63) u127 127),Z267,Z267⟩,⟨(R u84 Z1221 84),(R Z7254 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2332,Z4927⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z5736,(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u94 Z1481 94),Z7656,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2657,(R (R Z5055 u63 63) u127 127)⟩,⟨⟨Z758,Z5838,Z758,Z758⟩,Z1765,(R u121 Z2962 121),(R (R Z5351 u63 63) u127 127)⟩,⟨⟨(R u84 (R u68 Z1013 68) 84),Z6968,(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,(R u71 Z2018 71),Z3517,Z5471⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5665 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z7358 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2450 u107 107) u127 127),Z4964⟩,⟨⟨Z632,Z5766,Z632,Z632⟩,⟨Z1555,(R Z7737 u28 28),Z1555,Z1555⟩,Z2683,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5862 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1821,(R (R (R Z3092 u58 58) u64 64) u188 188),Z5371⟩,⟨⟨(R Z1073 u69 69),Z7002,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u57 Z2089 57),Z3647,(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨Z436,(R Z5688 u100 100),Z436,Z436⟩,⟨(R (R Z1363 u28 28) u155 155),Z7458,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u57 Z2509 57),Z5009⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5787 u63 63) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7772,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2848,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨Z884,Z6892,Z884,Z884⟩,Z1908,Z3378,Z5399⟩,⟨⟨(R u7 Z1132 7),Z7061,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2171,Z3866,Z5545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5595 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,(R Z7143 u116 116),Z1182,Z1182⟩,Z2256,Z4643⟩,⟨⟨(R Z517 u12 12),Z5712,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u84 Z1438 84),(R Z7594 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2596,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z5814 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1726,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R u84 Z952 84),(R Z6936 u28 28),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1977,Z3469,(R Z5449 u100 100)⟩⟩,⟨⟨⟨Z272,Z5636,Z272,Z272⟩,⟨(R u57 Z1239 57),Z7272,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2342 u110 110) u125 125),Z4935⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R (R Z5742 u63 63) u127 127),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7672,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R Z2663 u116 116),Z5202⟩,⟨⟨(R Z780 u12 12),(R (R Z5849 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1782,(R u57 Z3020 57),(R Z5356 u100 100)⟩,⟨⟨Z1025,Z6975,Z1025,Z1025⟩,(R u71 Z2023 71),Z3545,(R Z5478 u107 107)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5669 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1296,Z7367,Z1296,Z1296⟩,Z2454,Z4989⟩,⟨⟨Z644,Z5772,Z644,Z644⟩,⟨Z1584,(R Z7748 u28 28),Z1584,Z1584⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5252 u100 100)⟩,⟨⟨(R u65 Z845 65),(R (R Z5868 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1873,(R (R (R Z3118 u116 116) u122 122) u128 128),Z5377⟩,⟨⟨Z1077,Z7008,Z1077,Z1077⟩,(R u121 Z2119 121),Z3663,(R (R Z5508 u63 63) u127 127)⟩⟩,⟨⟨⟨Z459,(R Z5693 u100 100),Z459,Z459⟩,⟨Z1390,(R Z7502 u28 28),Z1390,Z1390⟩,(R u121 Z2538 121),Z5016⟩,⟨⟨Z680,(R Z5793 u107 107),Z680,Z680⟩,⟨Z1659,Z7778,Z1659,Z1659⟩,Z2855,(R Z5283 u107 107)⟩,⟨⟨(R u84 Z892 84),Z6897,(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z1919 u69 69),Z3386,Z5406⟩,⟨⟨(R u7 Z1141 7),Z7074,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2186 u122 122),(R (R Z4119 u63 63) u127 127),(R Z5557 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5576 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1149 7),(R Z7108 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2198,Z4307⟩,⟨⟨(R u76 Z467 76),(R Z5698 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1423 76),(R Z7530 u28 28),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u121 Z2548 121),(R Z5023 u107 107)⟩,⟨⟨(R u94 Z695 94),(R Z5799 u107 107),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1692 65),(R Z7792 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2872 u127 127),Z5294⟩,⟨⟨(R u84 Z905 84),(R Z6907 u28 28),(R u84 Z905 84),(R u84 Z905 84)⟩,Z1924,Z3422,(R (R Z5414 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5606,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1202,(R Z7200 u116 116),Z1202,Z1202⟩,(R u76 Z2287 76),(R (R Z4719 u63 63) u127 127)⟩,⟨⟨Z531,(R Z5719 u107 107),Z531,Z531⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7603 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z5047⟩,⟨⟨(R u71 Z742 71),(R (R Z5827 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1746,(R u57 Z2946 57),(R (R Z5326 u63 63) u127 127)⟩,⟨⟨(R u84 (R u68 Z999 68) 84),Z6955,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,(R u7 Z1996 7),Z3491,Z5458⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z5646 u63 63) u127 127),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u121 Z1265 121),(R Z7305 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2402,Z4947⟩,⟨⟨Z606,(R (R Z5752 u63 63) u127 127),Z606,Z606⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R Z7695 u28 28) u116 116),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,Z2669,Z5218⟩,⟨⟨(R u76 Z790 76),Z5855,(R u76 Z790 76),(R u76 Z790 76)⟩,Z1791,(R u57 Z3034 57),(R (R (R Z5362 u63 63) u100 100) u127 127)⟩,⟨⟨Z1053,Z6988,Z1053,Z1053⟩,(R u104 (R (R Z2078 u72 72) u100 100) 104),Z3606,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5675 u100 100) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1319 94),(R Z7446 u28 28),(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z4997 u100 100)⟩,⟨⟨(R Z651 u69 69),(R (R Z5778 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1602 u127 127),(R Z7755 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R (R Z2766 u118 118) u125 125),Z5266⟩,⟨⟨(R u65 Z854 65),Z6885,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1894,Z3319,(R Z5383 u107 107)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z7025 u116 116),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2145,Z3754,(R Z5527 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5584,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1167 71),(R Z7128 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2244,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z476,(R Z5702 u100 100),Z476,Z476⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z7578 u28 28),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2560,(R (R (R Z5028 u63 63) u107 107) u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z5804 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R Z7817 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2877 u127 127),(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R Z940 u20 20),Z6921,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3430,Z5429⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5610,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1213 84),Z7232,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4924⟩,⟨⟨(R u76 Z578 76),Z5732,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u94 Z1476 94),(R (R Z7650 u28 28) u116 116),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2623,Z5052⟩,⟨⟨(R u71 Z749 71),Z5835,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1762 u66 66) u100 100),(R u121 Z2956 121),(R Z5343 u107 107)⟩,⟨⟨(R u84 Z1007 84),Z6962,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u104 (R u71 Z2012 71) 104),Z3503,(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5661 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),(R Z7333 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2429,(R Z4954 u100 100)⟩,⟨⟨Z626,(R Z5758 u107 107),Z626,Z626⟩,⟨(R u94 Z1547 94),(R Z7733 u28 28),(R u94 Z1547 94),(R u94 Z1547 94)⟩,Z2677,Z5241⟩,⟨⟨(R Z808 u72 72),(R (R Z5859 u63 63) u127 127),(R Z808 u72 72),(R Z808 u72 72)⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R Z3069 u107 107) u127 127),Z5367⟩,⟨⟨Z1067,(R Z6998 u28 28),Z1067,Z1067⟩,(R u104 (R (R Z2082 u72 72) u100 100) 104),Z3642,(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1338 u122 122),Z7453,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u104 Z2498 104),(R (R (R Z5001 u63 63) u100 100) u127 127)⟩,⟨⟨Z657,(R (R Z5782 u63 63) u127 127),Z657,Z657⟩,⟨Z1606,(R (R Z7766 u28 28) u116 116),Z1606,Z1606⟩,(R Z2771 u125 125),Z5271⟩,⟨⟨Z869,Z6889,Z869,Z869⟩,Z1902,Z3373,Z5395⟩,⟨⟨(R u94 Z1107 94),(R Z7058 u28 28),(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3824,Z5532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5591 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1174 71),(R (R Z7135 u28 28) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2250,Z4583⟩,⟨⟨Z493,(R (R (R Z5706 u63 63) u100 100) u127 127),Z493,Z493⟩,⟨(R u84 Z1435 84),(R Z7590 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z5037⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z7830 u116 116),Z1712,Z1712⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5308⟩,⟨⟨(R u84 Z947 84),Z6925,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1957,Z3446,(R (R Z5445 u100 100) u107 107)⟩⟩,⟨⟨⟨Z268,(R Z5617 u107 107),Z268,Z268⟩,⟨(R u84 Z1226 84),(R (R Z7255 u28 28) u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2334,Z4931⟩,⟨⟨(R u76 Z584 76),Z5738,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1487,Z7657,Z1487,Z1487⟩,(R Z2660 u116 116),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z772,(R (R Z5842 u63 63) u127 127),Z772,Z772⟩,Z1771,(R u121 Z2963 121),(R Z5352 u100 100)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z6969 u116 116),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u71 Z2019 71),Z3519,(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5666 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z7359 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2451 u127 127),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z635,(R (R Z5767 u63 63) u127 127),Z635,Z635⟩,⟨Z1556,(R Z7738 u28 28),Z1556,Z1556⟩,(R Z2692 u20 20),(R Z5248 u100 100)⟩,⟨⟨(R u1 Z823 1),Z5864,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1826,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z5372 u63 63) u127 127)⟩,⟨⟨(R Z1074 u69 69),Z7005,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u57 Z2095 57),Z3649,Z5504⟩⟩,⟨⟨⟨Z440,(R Z5689 u100 100),Z440,Z440⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z7459 u116 116),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u57 Z2512 57),Z5010⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5788 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7773,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2850 u63 63),(R Z5278 u107 107)⟩,⟨⟨(R Z885 u20 20),Z6893,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1909,Z3382,Z5401⟩,⟨⟨(R u7 Z1135 7),(R Z7066 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2177,Z3868,Z5546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5596 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,Z7173,Z1184,Z1184⟩,Z2259,Z4651⟩,⟨⟨(R Z518 u12 12),Z5714,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z7595 u28 28) u116 116),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z5042⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1729,(R u57 Z2939 57),(R Z5315 u100 100)⟩,⟨⟨Z958,Z6937,Z958,Z958⟩,(R u7 Z1990 7),Z3470,(R Z5451 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R (R Z5637 u63 63) u127 127),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u57 Z1242 57),(R Z7297 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2344 u110 110) u125 125),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z5744,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z7687 u116 116),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R Z2664 u116 116),Z5204⟩,⟨⟨Z782,Z5850,Z782,Z782⟩,Z1787,(R u57 Z3021 57),(R Z5357 u100 100)⟩,⟨⟨Z1032,Z6976,Z1032,Z1032⟩,(R u104 Z2058 104),Z3546,(R (R (R Z5480 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5670 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7387,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2461,(R Z4992 u100 100)⟩,⟨⟨(R Z646 u69 69),(R (R Z5773 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1585,(R Z7750 u28 28),Z1585,Z1585⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5253 u100 100)⟩,⟨⟨(R u65 Z847 65),Z5869,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1876,(R (R (R Z3119 u116 116) u122 122) u128 128),Z5379⟩,⟨⟨Z1079,Z7016,Z1079,Z1079⟩,(R u121 Z2126 121),Z3670,(R Z5509 u100 100)⟩⟩,⟨⟨⟨Z460,(R Z5694 u100 100),Z460,Z460⟩,⟨Z1391,Z7508,Z1391,Z1391⟩,(R u121 Z2541 121),Z5019⟩,⟨⟨(R u94 Z681 94),(R Z5794 u107 107),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u1 Z1663 1),Z7779,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2857,(R (R (R Z5284 u63 63) u107 107) u127 127)⟩,⟨⟨(R u84 Z894 84),Z6898,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1920 u69 69),Z3388,(R (R Z5407 u63 63) u127 127)⟩,⟨⟨(R u7 Z1143 7),Z7075,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2187 u110 110) u122 122),Z4227,(R (R (R Z5558 u63 63) u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5578,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1158 71),Z7114,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2207,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u76 Z469 76),(R Z5699 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1425 84),Z7531,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u121 Z2550 121),(R Z5025 u107 107)⟩,⟨⟨(R Z700 u110 110),(R Z5800 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1694 65),Z7793,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2873 u127 127),Z5296⟩,⟨⟨(R Z915 u66 66),Z6916,(R Z915 u66 66),(R Z915 u66 66)⟩,Z1931,Z3424,Z5415⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5607 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1203 u20 20),(R Z7205 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2289 u100 100) u107 107),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5722 u107 107),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7639,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2613,Z5048⟩,⟨⟨(R u71 Z745 71),(R (R Z5831 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1755,(R u57 Z2947 57),Z5338⟩,⟨⟨(R u84 Z1001 84),(R Z6957 u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1997 7),Z3498,Z5459⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5649 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1268 121),(R Z7322 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2412,Z4948⟩,⟨⟨Z609,(R Z5754 u107 107),Z609,Z609⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7697,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2671,Z5220⟩,⟨⟨(R u76 Z791 76),(R (R Z5856 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,Z1803,(R u121 Z3046 121),Z5363⟩,⟨⟨Z1056,(R Z6994 u28 28),Z1056,Z1056⟩,(R u104 (R (R Z2079 u72 72) u100 100) 104),Z3613,Z5494⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5676 u100 100) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1320 94),(R Z7449 u28 28),(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u104 Z2485 104),(R Z4998 u100 100)⟩,⟨⟨Z652,Z5779,Z652,Z652⟩,⟨(R Z1603 u127 127),(R (R Z7757 u28 28) u116 116),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),Z6886,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1895,Z3323,(R Z5387 u107 107)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z7031,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2151,Z3756,(R Z5529 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5586 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1169 71),(R Z7130 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2245,Z4463⟩,⟨⟨(R u76 Z479 76),(R Z5703 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1429 84),Z7587,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2564,Z5034⟩,⟨⟨(R u7 Z713 7),(R Z5805 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z7819,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2878,Z5304⟩,⟨⟨(R Z941 u20 20),(R Z6922 u28 28),(R Z941 u20 20),(R Z941 u20 20)⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3441,(R Z5431 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5612,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1215 84),(R Z7251 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4925 u100 100)⟩,⟨⟨(R u76 (R u68 Z580 68) 76),Z5733,(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u94 Z1478 94),Z7652,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2632,(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),(R (R Z5836 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1763 u66 66),(R u121 Z2957 121),Z5348⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),Z6964,(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,(R u104 (R u71 Z2013 71) 104),Z3505,Z5466⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R Z7353 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2431,Z4961⟩,⟨⟨Z629,(R Z5759 u107 107),Z629,Z629⟩,⟨Z1553,(R Z7734 u28 28),Z1553,Z1553⟩,Z2678,Z5243⟩,⟨⟨Z811,Z5860,Z811,Z811⟩,(R (R (R Z1816 u67 67) u100 100) u107 107),Z3071,Z5369⟩,⟨⟨(R Z1070 u69 69),(R (R Z6999 u28 28) u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2083,Z3644,Z5499⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5682 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z7454,Z1341,Z1341⟩,(R (R Z2503 u110 110) u128 128),Z5002⟩,⟨⟨Z663,Z5784,Z663,Z663⟩,⟨Z1614,(R (R Z7768 u28 28) u116 116),Z1614,Z1614⟩,Z2825,Z5272⟩,⟨⟨Z873,Z6890,Z873,Z873⟩,Z1903,Z3375,(R (R Z5396 u63 63) u127 127)⟩,⟨⟨(R Z1125 u118 118),Z7059,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3825,Z5540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5592 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1175 71),Z7138,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2253,(R Z4615 u107 107)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5707 u63 63) u100 100) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1436 76),(R Z7591 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z5038⟩,⟨⟨(R u7 Z720 7),(R Z5812 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1723,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R Z5309 u63 63) u127 127)⟩,⟨⟨(R u84 Z948 84),(R Z6930 u116 116),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u104 Z1963 104),Z3447,(R Z5447 u100 100)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5624 u63 63) u107 107) u127 127),Z269,Z269⟩,⟨(R Z1232 u72 72),Z7258,(R Z1232 u72 72),(R Z1232 u72 72)⟩,Z2336,Z4932⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z5740,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R Z1499 u125 125),(R Z7658 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2661 u116 116),Z5195⟩,⟨⟨Z774,(R (R Z5846 u63 63) u127 127),Z774,Z774⟩,Z1773,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5353 u100 100)⟩,⟨⟨Z1023,Z6970,Z1023,Z1023⟩,(R u71 Z2021 71),Z3521,(R Z5474 u107 107)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5667 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1282,Z7362,Z1282,Z1282⟩,(R (R Z2452 u107 107) u127 127),Z4977⟩,⟨⟨Z638,Z5769,Z638,Z638⟩,⟨Z1558,(R (R Z7739 u28 28) u116 116),Z1558,Z1558⟩,Z2719,(R (R Z5249 u100 100) u107 107)⟩,⟨⟨(R u65 Z840 65),Z5866,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1832,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5373 u107 107)⟩,⟨⟨(R Z1075 u69 69),Z7006,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u121 Z2115 121),Z3651,Z5506⟩⟩,⟨⟨⟨Z446,(R Z5691 u100 100),Z446,Z446⟩,⟨Z1388,Z7483,Z1388,Z1388⟩,(R u57 Z2518 57),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5790 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1644 94),(R Z7774 u116 116),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2852,(R Z5279 u107 107)⟩,⟨⟨(R Z887 u20 20),Z6894,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1911,Z3384,(R (R Z5402 u63 63) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R Z7072 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2183 u110 110) u122 122),Z4059,Z5549⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1191,(R Z7178 u28 28),Z1191,Z1191⟩,(R Z2264 u12 12),Z4667⟩,⟨⟨(R u76 Z520 76),Z5715,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1447,(R Z7596 u28 28),Z1447,Z1447⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z5043⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1734,(R u57 Z2940 57),Z5321⟩,⟨⟨(R Z969 u67 67),Z6938,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u7 Z1992 7),Z3471,(R Z5452 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z5639,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u57 Z1244 57),Z7298,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2345 u110 110) u125 125),(R Z4940 u100 100)⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z5745,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z7690 u28 28),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2665,Z5206⟩,⟨⟨(R Z783 u12 12),(R (R Z5851 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1788,(R u57 Z3022 57),(R Z5358 u100 100)⟩,⟨⟨Z1038,Z6978,Z1038,Z1038⟩,(R u104 Z2059 104),Z3547,Z5483⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7392,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z4993 u100 100) u107 107)⟩,⟨⟨(R Z647 u69 69),Z5774,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1590,(R Z7751 u28 28),Z1590,Z1590⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5255 u100 100)⟩,⟨⟨(R u65 Z849 65),(R (R Z5871 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1879,(R (R Z3120 u122 122) u128 128),Z5380⟩,⟨⟨Z1082,Z7019,Z1082,Z1082⟩,(R u121 Z2128 121),Z3725,Z5519⟩⟩,⟨⟨⟨(R Z461 u12 12),(R Z5695 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1392,Z7518,Z1392,Z1392⟩,(R u121 Z2542 121),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u94 Z684 94),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u1 Z1666 1),(R Z7780 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2858,(R (R Z5291 u63 63) u127 127)⟩,⟨⟨Z897,(R Z6899 u116 116),Z897,Z897⟩,(R Z1921 u69 69),Z3413,Z5409⟩,⟨⟨(R u7 Z1145 7),(R Z7080 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2188 u110 110) u122 122),(R (R Z4251 u63 63) u127 127),Z5570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5580 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1163 71),(R Z7118 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2242,Z4343⟩,⟨⟨(R u76 Z470 76),(R Z5700 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1426 76),(R Z7568 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u121 Z2551 121),(R Z5026 u107 107)⟩,⟨⟨Z705,(R (R (R Z5801 u63 63) u107 107) u127 127),Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z7794 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2875 u127 127),(R (R Z5297 u63 63) u127 127)⟩,⟨⟨Z917,Z6919,Z917,Z917⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3425,(R (R Z5416 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5608 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u20 20),(R Z7217 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2295,(R (R Z4729 u63 63) u127 127)⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z5723 u107 107),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7646 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2619,Z5049⟩,⟨⟨(R u71 Z746 71),Z5833,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1760 u66 66) u100 100),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5340 u100 100)⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),Z6959,(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,(R u104 (R u71 Z2007 71) 104),Z3500,Z5461⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5652 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1270 121),Z7325,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2423,Z4950⟩,⟨⟨Z620,(R Z5755 u107 107),Z620,Z620⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7702,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2672,(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R u76 Z797 76),Z5857,(R u76 Z797 76),(R u76 Z797 76)⟩,(R (R (R Z1813 u67 67) u100 100) u107 107),(R u121 Z3048 121),(R Z5364 u107 107)⟩,⟨⟨Z1058,(R Z6995 u28 28),Z1058,Z1058⟩,(R u104 (R Z2080 u72 72) 104),Z3635,Z5495⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z5677 u100 100) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1325 94),(R Z7450 u28 28),(R u94 Z1325 94),(R u94 Z1325 94)⟩,Z2487,(R Z4999 u100 100)⟩,⟨⟨Z653,Z5780,Z653,Z653⟩,⟨(R Z1604 u127 127),(R Z7763 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2769 u118 118) u125 125),(R Z5268 u107 107)⟩,⟨⟨Z859,Z6887,Z859,Z859⟩,Z1899,Z3326,(R Z5388 u107 107)⟩,⟨⟨Z1103,Z7035,Z1103,Z1103⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3795,(R Z5530 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5588 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1171 71),(R Z7131 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2247,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u76 Z482 76),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u76 Z1430 76),(R Z7588 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2576,(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z7820,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2885,Z5305⟩,⟨⟨(R Z942 u20 20),Z6923,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u104 Z1951 104),Z3443,(R Z5443 u100 100)⟩⟩,⟨⟨⟨Z247,Z5615,Z247,Z247⟩,⟨(R u84 Z1219 84),(R Z7253 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4926⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z5734,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u94 Z1479 94),Z7654,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R Z2634 u179 179),Z5054⟩,⟨⟨Z754,(R (R Z5837 u63 63) u127 127),Z754,Z754⟩,(R (R Z1764 u66 66) u100 100),(R u121 Z2961 121),Z5350⟩,⟨⟨(R u84 (R u68 Z1010 68) 84),Z6965,(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,(R u71 Z2016 71),Z3506,Z5468⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5663 u100 100) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z7356 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2448 u107 107) u127 127),Z4962⟩,⟨⟨Z631,(R (R (R Z5760 u63 63) u107 107) u127 127),Z631,Z631⟩,⟨Z1554,(R Z7735 u28 28),Z1554,Z1554⟩,Z2680,Z5245⟩,⟨⟨(R u1 Z814 1),(R (R Z5861 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1820,Z3079,Z5370⟩,⟨⟨(R Z1072 u69 69),Z7001,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u57 Z2086 57),Z3645,Z5500⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z7457,Z1358,Z1358⟩,Z2507,Z5008⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5785 u63 63) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7769,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2826,Z5275⟩,⟨⟨Z882,(R Z6891 u28 28),Z882,Z882⟩,Z1905,Z3376,Z5398⟩,⟨⟨Z1129,Z7060,Z1129,Z1129⟩,Z2164,Z3854,Z5544⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z5593 u100 100),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1177,Z7142,Z1177,Z1177⟩,Z2254,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R Z515 u12 12),(R Z5708 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z7593 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z5040⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1724,(R u104 Z2914 104),Z5310⟩,⟨⟨(R u84 Z950 84),Z6931,(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R Z1975 u110 110) u118 118),Z3449,(R Z5448 u100 100)⟩⟩,⟨⟨⟨Z270,(R (R Z5631 u63 63) u127 127),Z270,Z270⟩,⟨Z1235,(R Z7263 u116 116),Z1235,Z1235⟩,Z2339,Z4933⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z5741,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7659,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R Z2662 u116 116),Z5201⟩,⟨⟨(R Z779 u12 12),Z5848,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1779,Z3018,(R (R Z5354 u100 100) u107 107)⟩,⟨⟨Z1024,(R Z6972 u28 28),Z1024,Z1024⟩,(R u71 Z2022 71),Z3525,(R Z5475 u107 107)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R Z5668 u100 100),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72)⟩,⟨Z1288,Z7366,Z1288,Z1288⟩,(R (R Z2453 u107 107) u127 127),(R Z4979 u100 100)⟩,⟨⟨Z641,Z5770,Z641,Z641⟩,⟨(R Z1579 u63 63),(R Z7740 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2735,(R Z5251 u100 100)⟩,⟨⟨(R u65 Z843 65),(R (R Z5867 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1871,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5375⟩,⟨⟨Z1076,(R Z7007 u116 116),Z1076,Z1076⟩,(R u121 Z2117 121),Z3661,(R (R Z5507 u63 63) u127 127)⟩⟩,⟨⟨⟨Z450,(R (R (R Z5692 u63 63) u100 100) u127 127),Z450,Z450⟩,⟨Z1389,(R Z7491 u28 28),Z1389,Z1389⟩,(R u121 Z2535 121),(R Z5012 u107 107)⟩,⟨⟨Z679,(R Z5791 u107 107),Z679,Z679⟩,⟨(R Z1657 u128 128),Z7775,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2854,(R Z5282 u107 107)⟩,⟨⟨(R u84 Z891 84),Z6895,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1914,Z3385,Z5403⟩,⟨⟨(R u7 Z1139 7),Z7073,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2185 u110 110) u122 122),Z4115,(R (R Z5550 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1196,Z7179,Z1196,Z1196⟩,(R u76 Z2281 76),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u76 Z522 76),(R (R Z5716 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1461,Z7597,Z1461,Z1461⟩,(R (R Z2610 u116 116) u122 122),Z5045⟩,⟨⟨(R u71 Z739 71),(R (R Z5822 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1743,(R u57 Z2941 57),Z5322⟩,⟨⟨(R u84 Z997 84),Z6939,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1993 7),Z3472,(R (R (R Z5453 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z5641,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u57 Z1245 57),Z7299,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2346 u110 110) u125 125),Z4941⟩,⟨⟨(R u76 Z595 76),Z5748,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z7691 u28 28),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,Z2667,(R Z5210 u100 100)⟩,⟨⟨(R Z784 u12 12),(R (R Z5852 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,Z1789,(R u57 Z3032 57),(R Z5360 u100 100)⟩,⟨⟨Z1044,(R Z6980 u116 116),Z1044,Z1044⟩,(R u104 Z2064 104),Z3548,(R (R Z5487 u63 63) u127 127)⟩⟩,⟨⟨⟨Z387,(R (R Z5673 u100 100) u107 107),Z387,Z387⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7413 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4995 u100 100)⟩,⟨⟨(R Z649 u69 69),Z5776,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1591,(R (R Z7752 u28 28) u116 116),Z1591,Z1591⟩,Z2761,(R Z5256 u100 100)⟩,⟨⟨(R u65 Z851 65),(R (R Z5872 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1888,(R (R Z3121 u116 116) u122 122),(R (R Z5381 u63 63) u127 127)⟩,⟨⟨Z1088,(R Z7020 u116 116),Z1088,Z1088⟩,Z2136,Z3729,(R Z5522 u100 100)⟩⟩,⟨⟨⟨(R Z462 u12 12),(R Z5696 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1393,(R Z7525 u28 28),Z1393,Z1393⟩,(R u121 Z2544 121),(R Z5021 u107 107)⟩,⟨⟨(R u94 Z686 94),(R Z5796 u107 107),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u1 Z1672 1),Z7784,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2863,Z5292⟩,⟨⟨Z899,Z6900,Z899,Z899⟩,(R Z1922 u69 69),Z3415,(R (R Z5411 u63 63) u127 127)⟩,⟨⟨(R u7 Z1146 7),Z7088,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2194,Z4255,(R (R Z5571 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19980 ok19980)
