import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s27649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117656804573212) (lf 57349) (lf 57349)) (node (lf 123708011454609) (lf 123153758814236) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736546106338197510) (lf 119860995244116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438291535) (lf 5903651739295679725588) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13490135177) (lf 1008922873824018516) (lf 13490135177) (lf 13490135177)) (node (lf 1908901) (lf 1008916279774150708) (lf 1908901) (lf 1908901)) (node (lf 1513262256791060496) (lf 134699301781512) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1720444884026638398) (lf 936853182003937342) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14027202705) (lf 963870386016665654) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 963870384271835190) (lf 11879702701) (lf 11879702701)) (node (lf 1549304248486510676) (lf 1103509462792863776) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3260715)) (node (node (lf 10805780629) (lf 918833285130780700) (lf 10805780629) (lf 10805780629)) (node (lf 105565801316524) (lf 8486421113790339317824) (lf 105565801316524) (lf 105565801316524)) (node (lf 1876195) (lf 1103509466014089296) (lf 1876195) (lf 1876195)) (lf 3211615))) (node (node (node (lf 1597573) (lf 12080021515) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 11543199788) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 9150566962934502342742) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007219) (lf 693636811892932630) (lf 2007219) (lf 2007219))) (node (node (lf 112711552868493) (lf 15301640199) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 8412697181293080428596) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 134699570216972) (lf 6107619411) (lf 6107619411)) (lf 3178761)) (node (node (lf 12013756563) (lf 963875883574804544) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856932) (lf 109964048203834) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101305051) (lf 1103486373450989606) (lf 15101305051) (lf 15101305051)) (lf 3424567)) (node (node (lf 981871590588432522) (lf 12214255644) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356162593) (lf 125357211287616) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778560549) (lf 5903633718300100444168) (lf 6778560549) (lf 6778560549)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 12214951990) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 11543756844) (lf 15369347237) (lf 15369347237)) (node (lf 44535388872717) (lf 125358956118106) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 792718202718519322) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 13423018012) (lf 1302673) (lf 1302673)) (node (lf 846773498580123788) (lf 109963377066038) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1531272257522516036) (lf 134700107235348) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195157)) (node (node (lf 117110136283269) (lf 963886878691082324) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388647) (lf 1008918473160097850) (lf 12282388647) (lf 12282388647)) (node (lf 105784551419033653416149022) (lf 134701986136112) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567)) (node (node (lf 6375612447) (lf 1008911876090232860) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 1117010368754810966) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 909801897425715208) (lf 131407277777063) (lf 131407277777063)) (lf 3219847))) (node (node (node (lf 1105927) (lf 954868683179196480) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 1008905279020417076) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 1117018060370149476) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161192) (lf 909815091565248544) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288473613) (lf 94568201568300) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 105565330604086) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 1103489671180615706) (lf 52232641372183) (lf 52232641372183)) (lf 3178785)) (node (node (lf 100615985504407) (lf 15033630816) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482905) (lf 125352782102586) (lf 1482905) (lf 1482905)) (node (lf 53332690018385) (lf 1103492972534120516) (lf 53332690018385) (lf 53332690018385)) (lf 3244369)) (node (node (lf 14966841503) (lf 1026937269984591900) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342661) (lf 117661435084876) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241481) (lf 8781316788803793485836) (lf 15638241481) (lf 15638241481)) (lf 116558434197588)))) (node (node (node (node (lf 548869) (lf 125353386082332) (lf 548869) (lf 548869)) (node (lf 1008911880453079184) (lf 125352782102556) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035269) (lf 123159530176596) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911055) (lf 720657310145576980) (lf 16040911055) (lf 16040911055))) (node (node (lf 352267) (lf 981902375571374166) (lf 352267) (lf 352267)) (node (lf 15637815433) (lf 112162266251316) (lf 15637815433) (lf 15637815433)) (node (lf 123709085556937) (lf 1103503963624030216) (lf 123709085556937) (lf 123709085556937)) (node (lf 3162371) (lf 999906875724726340) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 100065759707190) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 8412724203990356328502) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224275530) (lf 1103478676735262756) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211569)) (node (node (lf 1269787) (lf 1026919677798285340) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 8043735284817523802176) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 134706147213400) (lf 15504007363) (lf 15504007363)) (lf 3408225))) (node (node (node (lf 1204363) (lf 98965107228724) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 13423181868) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 1008923972731666518) (lf 13758980291) (lf 13758980291)) (node (lf 1859795) (lf 747680007421476886) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 125353386295396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 981883683269722164) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1103509461450686476) (lf 14698586323) (lf 14698586323)) (lf 3293449)) (node (node (lf 29139004465171) (lf 1116998270905679936) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170901) (lf 981890277923356730) (lf 12148170901) (lf 12148170901)) (node (lf 15101305037) (lf 1103496269055787046) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 18143888236565) (lf 13422247964) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 136352327729216) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099005867797004484) (lf 693629115311538184) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3359091))) (node (node (node (lf 4630814725) (lf 105562176487482) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 7822239241346715402292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 14630764634) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 8191237158922709663770) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 123155503644700) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 981884780365168694) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1103473178237517846) (lf 117112149942421) (lf 117112149942421)) (lf 3227927)) (node (node (lf 7822230218758660702340) (lf 14228324436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282290327) (lf 14227767354) (lf 12282290327) (lf 12282290327)) (node (lf 123710025195679) (lf 1103503966308384816) (lf 123710025195679) (lf 123710025195679)) (lf 3162439)) (node (node (lf 4228112407) (lf 105561572507676) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 119860190232666) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 6051198665889813790732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408255))) (node (node (node (lf 581639) (lf 105562176995392) (lf 581639) (lf 581639)) (node (lf 11208532105) (lf 900825490670485556) (lf 11208532105) (lf 11208532105)) (node (lf 7449731143) (lf 16644030584) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284712) (lf 855775194571587622) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3288604689) (lf 954862087250280500) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 109963377623094) (lf 16040452267) (lf 16040452267)) (node (lf 135254830145746) (lf 1103509462390210586) (lf 135254830145746) (lf 135254830145746)) (lf 3326241)) (node (node (lf 118209782210711) (lf 125354527146084) (lf 118209782210711) (lf 118209782210711)) (node (lf 2039961) (lf 136347898544186) (lf 2039961) (lf 2039961)) (node (lf 1585320401457315920) (lf 134703730999366) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424597)) (node (node (lf 53330676293663) (lf 981902372551442460) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377247941) (lf 123158993305676) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040878251) (lf 7010483400919983849484) (lf 16040878251) (lf 16040878251)) (lf 123155503964256)))) (node (node (node (node (lf 548875) (lf 136348502523932) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 136347898544156) (lf 2885984291) (lf 2885984291)) (node (lf 114362699776136) (lf 9150611997831264501844) (lf 114362699776136) (lf 114362699776136)) (node (lf 974931) (lf 7010555462912068419604) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 14362402902) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 8265096207105371308084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008921229322191048) (lf 1103466580496564236) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3252619)) (node (node (lf 5570224147) (lf 116558433779770) (lf 5570224147) (lf 5570224147)) (node (lf 3557187619) (lf 125356540198966) (lf 3557187619) (lf 3557187619)) (node (lf 122610379350171) (lf 1103492970386636836) (lf 122610379350171) (lf 122610379350171)) (lf 3326257)) (node (node (lf 50029725442067) (lf 100059450884124) (lf 50029725442067) (lf 50029725442067)) (node (lf 96111964126363120197550110) (lf 117660629778496) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069)) (lf 3539297))) (node (node (node (lf 1597603) (lf 918834388602028086) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 9150539918246993887276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698504387) (lf 1035945570495938646) (lf 14698504387) (lf 14698504387)) (node (lf 2040053) (lf 909809594007109654) (lf 2040053) (lf 2040053))) (node (node (lf 385041) (lf 16643981323) (lf 385041) (lf 385041)) (node (lf 103915460059301) (lf 125356405981236) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134467) (lf 1103472078591655956) (lf 14430134467) (lf 14430134467)) (lf 3244301)) (node (node (lf 46731190509573) (lf 119860190445658) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 105561572507706) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 1103512761730449446) (lf 53332690034775) (lf 53332690034775)) (lf 3244351)) (node (node (lf 1279039888305635348) (lf 125351036928028) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953460897) (lf 963886881912307796) (lf 12953460897) (lf 12953460897)) (node (lf 1892455) (lf 6272631650169745866760) (lf 1892455) (lf 1892455)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 112155286781963) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 9150404814656219037748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990906280989769868) (lf 1026943868799320160) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130775) (lf 747685504979615776) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695879) (lf 136349643374620) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 1116992771199549494) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 134700241453078) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195163)) (node (node (lf 47832446984211) (lf 1026938372986011734) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499317) (lf 117656200593466) (lf 1499317) (lf 1499317)) (node (lf 122610245099679) (lf 134702925660222) (lf 122610245099679) (lf 122610245099679)) (lf 3293511)) (node (node (lf 10805829783) (lf 123158724870172) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342723) (lf 1035953272043389028) (lf 112713432342723) (lf 112713432342723)) (node (lf 1908841) (lf 7010429357724455305228) (lf 1908841) (lf 1908841)) (lf 9059926027))) (node (node (node (lf 1122313) (lf 136352864723064) (lf 1122313) (lf 1122313)) (node (lf 15637815463) (lf 8043645206227906461748) (lf 15637815463) (lf 15637815463)) (node (lf 16040730831) (lf 1103466580228128776) (lf 16040730831) (lf 16040730831)) (node (lf 2007261) (lf 855777393594843178) (lf 2007261) (lf 2007261))) (node (node (lf 10805715085) (lf 1026919681288339508) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8043735279319965663286) (lf 1450033) (lf 1450033)) (node (lf 135254830145686) (lf 1103478676466827296) (lf 135254830145686) (lf 135254830145686)) (lf 3211559)) (node (node (lf 7896026205551489900678) (lf 819749693805658140) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 32439015923739) (lf 13423345728) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025113761) (lf 134705744511046) (lf 123710025113761) (lf 123710025113761)) (lf 3277145)) (node (node (lf 53330676293649) (lf 117656200593436) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172896167502018) (lf 1026932873683042380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15973761194) (lf 747674509863337996) (lf 15973761194) (lf 15973761194)) (lf 98965106622492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790093561856052) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 7084369473998944649260) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249731208) (lf 1117009264277127252) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1666396739890462770) (lf 882786896731209748) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 80999653353768227677749252) (lf 119855828156506) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 8043744285419708792884) (lf 11611234467) (lf 11611234467)) (node (lf 1008921229187940496) (lf 1103475376589717516) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3449251)) (node (node (lf 14161191059) (lf 136349643374650) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1035927978309894198) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867162) (lf 1103509463061299236) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506485)) (node (node (lf 85232590831888008332066826) (lf 954863182198259740) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935485086) (lf 9150566950839874437184) (lf 105565935485086) (lf 105565935485086)) (node (lf 6778806309) (lf 630578720528236552) (lf 6778806309) (lf 6778806309)) (lf 3309929))) (node (node (node (lf 1409359877) (lf 1026920779659116598) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 125355869110316) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921869) (lf 8412724223781565628506) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 720660608680460314) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 98966247473180) (lf 647215) (lf 647215)) (node (lf 103915728511117) (lf 136351522422836) (lf 103915728511117) (lf 103915728511117)) (node (lf 8043744303020015894674) (lf 1103489670777962516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260687)) (node (node (lf 117108257235091) (lf 136352864862328) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578662) (lf 1638458) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 1103503965905731626) (lf 69825498701903) (lf 69825498701903)) (lf 3408193)) (node (node (lf 1302559) (lf 918839882200645660) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1117009269243183188) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 765686709349597192) (lf 57731273252903) (lf 57731273252903)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 475147) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 918833285130829876) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 1117015861346893920) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 882793493800976416) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842271574581133446) (lf 1008900884732313644) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 7822284278442500816950) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 1103472078994309146) (lf 52232775721031) (lf 52232775721031)) (lf 3391773)) (node (node (lf 10256777044239291965446) (lf 14630977626) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499289) (lf 119855223881786) (lf 1499289) (lf 1499289)) (node (lf 1008928926708908190) (lf 1103503967247908926) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244363)) (node (node (lf 12819095707) (lf 13690830876) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 16644636792) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257893) (lf 7674512144379207122956) (lf 15638257893) (lf 15638257893)) (lf 98966248185908))) (node (node (node (lf 145136608681990) (lf 13690830859) (lf 145136608681990) (lf 145136608681990)) (node (lf 1450149) (lf 864790092957876276) (lf 1450149) (lf 1450149)) (node (lf 1712209) (lf 1103475376321282056) (lf 1712209) (lf 1712209)) (node (lf 69826438225983) (lf 882809986475393086) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456905) (lf 100065759150134) (lf 11879456905) (lf 11879456905)) (node (lf 1369121227842879504) (lf 954863185017077814) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526963769431) (lf 1103492970118201376) (lf 66526963769431) (lf 66526963769431)) (lf 3326247)) (node (node (lf 10268893333) (lf 819754091852234780) (lf 10268893333) (lf 10268893333)) (node (lf 1414162721943142426) (lf 7896125303430559924288) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214564843680) (lf 1103503968053215306) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3440987)) (node (node (lf 10625756967207516225552) (lf 14630469660) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172895966150788) (lf 1117004866230616140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827469) (lf 76971720097804) (lf 827469) (lf 827469)) (lf 13422878748))))) (node (node (node (node (node (lf 90117) (lf 119852807454727) (lf 90117) (lf 90117)) (node (lf 864779649745617040) (lf 1035953265466703900) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12027736550504384708614) (lf 9150566961834990714964) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 69826438291503) (lf 7010456383720266088468) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7379382255801213173892) (lf 14228185172) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637717129) (lf 13423247412) (lf 15637717129) (lf 15637717129)) (node (lf 114912858317001) (lf 1103492968507588616) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018081) (lf 999903577189843006) (lf 17249018081) (lf 17249018081))) (node (node (lf 7674638256168252833928) (lf 981884784526180406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460909) (lf 119858981978166) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 1103512761327796256) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 10268876937) (lf 954862082686615580) (lf 10268876937) (lf 10268876937)) (node (lf 35738356244535) (lf 112163071557696) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 1103512764549021776) (lf 15369789635) (lf 15369789635)) (lf 3277151))) (node (node (node (lf 1204359) (lf 12080734260) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 94566456180780) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 8412724221582542372950) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 720658409657204758) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835717) (lf 15301927012) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288703019) (lf 8486484157588052852788) (lf 3288703019) (lf 3288703019)) (node (lf 5839151171) (lf 1103492968776024076) (lf 5839151171) (lf 5839151171)) (lf 3211529)) (node (node (lf 14161240211) (lf 981890282084319296) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856916) (lf 918839882200645690) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832853205) (lf 1103489671985922086) (lf 14832853205) (lf 14832853205)) (lf 3473719)) (node (node (lf 119857371897994) (lf 1116992771199516700) (lf 119857371897994) (lf 119857371897994)) (node (lf 175926223028272) (lf 9150611986836148224064) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134550210374361710628) (lf 675614715594063880) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3309935))) (node (node (node (lf 4630618117) (lf 1116992772206690358) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 819754092120686644) (lf 15369412773) (lf 15369412773)) (node (lf 5436448781) (lf 1026940570264436826) (lf 5436448781) (lf 5436448781)) (node (lf 8523800679) (lf 7231979445490303877146) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433745) (lf 112160387203100) (lf 1433745) (lf 1433745)) (node (lf 846771849111306380) (lf 918834384642457654) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531272257522515988) (lf 1103509461987557396) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227925)) (node (node (lf 810731505810817156) (lf 981901277200597076) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388631) (lf 13690830906) (lf 12282388631) (lf 12282388631)) (node (lf 105785658228184424395685918) (lf 1103492971191943216) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178821)) (node (node (lf 2080595991) (lf 1026926274868150300) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 117661166977110) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 5534689831825006821388) (lf 131407143526567) (lf 131407143526567)) (lf 3416479))) (node (node (node (lf 73735) (lf 963875882433953856) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 1026919677798334516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 136354877866086) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 792723700276658212) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214731785) (lf 98966247522356) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 9150449851752004452406) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 134700509741082) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211553)) (node (node (lf 118208171548823) (lf 1117015863091724384) (lf 118208171548823) (lf 118208171548823)) (node (lf 2039989) (lf 15435874362) (lf 2039989) (lf 2039989)) (node (lf 53332690018337) (lf 134703328460868) (lf 53332690018337) (lf 53332690018337)) (lf 3342673)) (node (node (lf 8191210140627843104918) (lf 14227767324) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 119860458373196) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712016073) (lf 675616915825278988) (lf 16712016073) (lf 16712016073)) (lf 116558434230356)))) (node (node (node (node (lf 286727) (lf 125353654517788) (lf 286727) (lf 286727)) (node (lf 8265006124671624741008) (lf 15435874332) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 114912455598217) (lf 9150593983432754987092) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911023) (lf 738671708655091732) (lf 16040911023) (lf 16040911023))) (node (node (lf 614411) (lf 1008923973335646294) (lf 614411) (lf 614411)) (node (lf 1908873) (lf 9150503893848021368884) (lf 1908873) (lf 1908873)) (node (lf 114912724066449) (lf 1103509461182251016) (lf 114912724066449) (lf 114912724066449)) (node (lf 3187075) (lf 1071964470836396100) (lf 3187075) (lf 3187075))) (node (node (lf 5570207763) (lf 105563317338170) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 1103486373316771876) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244337)) (node (node (lf 32437673631771) (lf 12080021532) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823350956087) (lf 116561118134336) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 1103509466953613406) (lf 15504007331) (lf 15504007331)) (lf 3440993))) (node (node (node (lf 1597579) (lf 100064618299446) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 112161729380396) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698520779) (lf 125358687682646) (lf 14698520779) (lf 14698520779)) (node (lf 1859763) (lf 792716003695263766) (lf 1859763) (lf 1859763))) (node (node (lf 918828891648401546) (lf 15435874315) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288703013) (lf 123157382692916) (lf 3288703013) (lf 3288703013)) (node (lf 14295916739) (lf 1103512759985618956) (lf 14295916739) (lf 14295916739)) (lf 3326217)) (node (node (lf 46731190509587) (lf 105563317846080) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685058197) (lf 1026926274868150330) (lf 12685058197) (lf 12685058197)) (node (lf 14832804045) (lf 134701315194918) (lf 14832804045) (lf 14832804045)) (lf 3440955)) (node (node (lf 18143888236557) (lf 112155286781980) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575601) (lf 12885934144) (lf 12953575601) (lf 12953575601)) (node (lf 1099005867797004452) (lf 7674566185375712411656) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391859))) (node (node (node (lf 9463472261) (lf 105562444922938) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 8043600170231632674868) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 1117012562812010586) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798647) (lf 84668301492250) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 125354526933020) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 1026920777309962294) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 1103478675795738646) (lf 121510330671253) (lf 121510330671253)) (lf 3277079)) (node (node (lf 954862087049461892) (lf 1117009266021957716) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642742935) (lf 1117009263874179130) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025162959) (lf 1103509463866605616) (lf 123710025162959) (lf 123710025162959)) (lf 3211591)) (node (node (lf 6375596055) (lf 112163608428572) (lf 6375596055) (lf 6375596055)) (node (lf 11953868503918561476612) (lf 15034024032) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1071984270166999206) (lf 6124985642184786214924) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3441023))) (node (node (node (lf 1122439) (lf 117661167050838) (lf 1122439) (lf 1122439)) (node (lf 15637733541) (lf 7527136372163099492404) (lf 15637733541) (lf 15637733541)) (node (lf 7449862223) (lf 1103458883646619656) (lf 7449862223) (lf 7449862223)) (node (lf 2105589) (lf 999890383050162214) (lf 2105589) (lf 2105589))) (node (node (lf 5436088337) (lf 963869286505037876) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 8412634131997808754742) (lf 12819226791) (lf 12819226791)) (node (lf 122060220809366) (lf 1103512760925143066) (lf 122060220809366) (lf 122060220809366)) (lf 3195173)) (node (node (lf 6715326495144419672198) (lf 15436284006) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1116998272919437464) (lf 963880284305670208) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1585320401457315872) (lf 134704133701702) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490133)) (node (node (lf 35736342732817) (lf 1008923970718318620) (lf 35736342732817) (lf 35736342732817)) (node (lf 117111747289221) (lf 9150593979034708475980) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040681643) (lf 720652912099065868) (lf 16040681643) (lf 16040681643)) (lf 1245319)))) (node (node (node (node (lf 286739) (lf 9060728860) (lf 286739) (lf 286739)) (node (lf 6644080675) (lf 98967589650476) (lf 6644080675) (lf 6644080675)) (node (lf 1044949476249731208) (lf 126458065109076) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 974899) (lf 792714904183635988) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 1117010364392734806) (lf 1663115) (lf 1663115)) (node (lf 10994466657705893576714) (lf 116560312827956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 941365585509941392) (lf 1103469879031496716) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260675)) (node (node (lf 10134659219) (lf 123155503644730) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 9150611981338590085174) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 1103496268921569316) (lf 122610245066907) (lf 122610245066907)) (lf 3375413)) (node (node (lf 50031738724379) (lf 864791188308672540) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144030826654) (lf 963875881829974080) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258211) (lf 6051162634893771505672) (lf 7047258211) (lf 7047258211)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 954863185621057590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 117659287601196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8043708269824413548682) (lf 136353804124246) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 8191291199919214952470) (lf 2007269) (lf 2007269))) (node (node (lf 647185) (lf 16644137080) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 9150611980239078457396) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1103473178103300116) (lf 14430134419) (lf 14430134419)) (lf 3162383)) (node (node (lf 46732801187861) (lf 123158725328992) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 117661166649402) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034767) (lf 134701583482922) (lf 53332690034767) (lf 53332690034767)) (lf 3309887)) (node (node (lf 1279039888305635340) (lf 475164) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602264933595480224) (lf 1008922878186094676) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029942616163) (lf 6493992579054663139336) (lf 61029942616163) (lf 61029942616163)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 112159514787898) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 819754096684089396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 990904631520952460) (lf 126458870415456) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130743) (lf 765699903489130528) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433759) (lf 10201579548) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 100064014319670) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 1103503964563554326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244315)) (node (node (lf 47832447049751) (lf 14362542166) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282405017) (lf 1026940568519524410) (lf 12282405017) (lf 12282405017)) (node (lf 1008928926708973774) (lf 1103492972131467326) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3342663)) (node (node (lf 12819112095) (lf 1638428) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 15302459492) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 7231790286609372577804) (lf 66527500755045) (lf 66527500755045)) (lf 10201653276))) (node (node (node (lf 1188959098322862084) (lf 13422878846) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1368201) (lf 8265006135112823734324) (lf 1368201) (lf 1368201)) (node (lf 14966972619) (lf 1103469878763061256) (lf 14966972619) (lf 14966972619)) (node (lf 2007229) (lf 855780692129726512) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 12080840756) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 8412670160794827784246) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951382) (lf 1103486373048336416) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227943)) (node (node (lf 7896026205551422750854) (lf 109962705862684) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814629418) (lf 1117002671636545600) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1153045214564942032) (lf 134706147213382) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342681)) (node (node (lf 10625612834976808796176) (lf 1008926169741606940) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7822338331541218279556) (lf 126457528238156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15973564586) (lf 765688908372852748) (lf 15973564586) (lf 15973564586)) (lf 100059182235655)))) (node (node (node (node (lf 1106053) (lf 963869285364187188) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 100067101294636) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 8412697199984778100822) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 81369766608916) (lf 2023669) (lf 2023669))) (node (node (lf 81000833945388945089052676) (lf 15033491552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 117659824472116) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 1103478675124649996) (lf 1728595) (lf 1728595)) (lf 3514795)) (node (node (lf 10403111059) (lf 10201579578) (lf 10403111059) (lf 10403111059)) (node (lf 819754100241744018) (lf 136351656640566) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 999920078253801626) (lf 1103512761596231716) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522869)) (node (node (lf 85232590957989897410068490) (lf 981884780365135900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144030826654) (lf 981890280339488832) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258181) (lf 7010429355525432049672) (lf 7047258181) (lf 7047258181)) (lf 3342697))) (node (node (node (lf 2483101701) (lf 12214255623) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 9150611975841031946284) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167996997) (lf 8486511200076538052698) (lf 5167996997) (lf 5167996997)) (node (lf 8523817079) (lf 738675007189975066) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 100065759117340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 12080627764) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 134700107087892) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 117110136283283) (lf 13423018110) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578646) (lf 13422805050) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451415) (lf 1103509463463952426) (lf 69825364451415) (lf 69825364451415)) (lf 3440961)) (node (node (lf 2214846491) (lf 954868679756480540) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 116561655349332) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 792708307113869320) (lf 61029808365607) (lf 61029808365607)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 9060728890) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 954862082686664756) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 126459138850916) (lf 5436465223) (lf 5436465223)) (node (lf 1117028512710705334) (lf 8191237162221244547104) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1187857) (lf 1026915283241828396) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 7896071254737473241142) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 1103473178505953306) (lf 52232775720983) (lf 52232775720983)) (lf 3440925)) (node (node (lf 84023517546408279781031942) (lf 1117012564556841050) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2039991) (lf 15033172026) (lf 2039991) (lf 2039991)) (node (lf 1008928926440472734) (lf 1103509464806129726) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293515)) (node (node (lf 14966579355) (lf 1117004865827602460) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 1638526) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712016103) (lf 666609716570521612) (lf 16712016103) (lf 16712016103)) (lf 100065759780918))) (node (node (node (lf 10268778629) (lf 1117004866834595916) (lf 10268778629) (lf 10268778629)) (node (lf 11879620745) (lf 954873084245606452) (lf 11879620745) (lf 11879620745)) (node (lf 12396644407632502292496) (lf 1103478674856214536) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1720444884563640414) (lf 104459510792254) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14026940553) (lf 864791194214334518) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 8412679167994082541622) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769429) (lf 1103496268653133856) (lf 66526963769429) (lf 66526963769429)) (lf 3162411)) (node (node (lf 88520954929289) (lf 98959939239964) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559221) (lf 8043699256020504772672) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214430625952) (lf 1103509465611436106) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3490139)) (node (node (lf 123705863954585) (lf 1117012562409111580) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167501956) (lf 8412679184486756958292) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 827437) (lf 909804096448970764) (lf 827437) (lf 827437)) (lf 112159246352412))))) (node (node (node (node (node (lf 155653) (lf 119852807454731) (lf 155653) (lf 155653)) (node (lf 1008894837821472912) (lf 15301640220) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027736550504854511622) (lf 981901275455766612) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1648378493358686254) (lf 693635712381304852) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 106507) (lf 1117009264881107028) (lf 106507) (lf 106507)) (node (lf 1450121) (lf 1117002670831239220) (lf 1450121) (lf 1450121)) (node (lf 123709085573325) (lf 1103496267042521096) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248821441) (lf 1044939574134636606) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 12215058486) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 9150566945342316298294) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905947) (lf 1103473179177041956) (lf 52232909905947) (lf 52232909905947)) (lf 3326251)) (node (node (lf 10805780617) (lf 981883680853491740) (lf 10805780617) (lf 10805780617)) (node (lf 35738356244527) (lf 9150503900445091135552) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789603) (lf 134705073340504) (lf 15369789603) (lf 15369789603)) (lf 3318163))) (node (node (node (lf 1335431) (lf 1116991671687872519) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 105564659515436) (lf 15235113123) (lf 15235113123)) (node (lf 13893214411) (lf 123159664394326) (lf 13893214411) (lf 13893214411)) (node (lf 2023635) (lf 8191075027137100775446) (lf 2023635) (lf 2023635))) (node (node (lf 774698310208405636) (lf 15301640203) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 24741897609229) (lf 119858847760436) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 1103496267310956556) (lf 6107586627) (lf 6107586627)) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 1026926278358106176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 954868679756480570) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853197) (lf 134701315047462) (lf 14832853197) (lf 14832853197)) (lf 3522871)) (node (node (lf 119857170497674) (lf 100064014286876) (lf 119857170497674) (lf 119857170497674)) (node (lf 175926223028256) (lf 1026926276613275712) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474425541) (lf 675614716802023432) (lf 128108474425541) (lf 128108474425541)) (lf 3342703))) (node (node (node (lf 2483200005) (lf 100064618856502) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 7084369478396991160372) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082885) (lf 126458467762266) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800663) (lf 7453340374375221149722) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695889) (lf 116558433779740) (lf 1695889) (lf 1695889)) (node (lf 846773498580074636) (lf 954863182198292534) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531270608053633044) (lf 1103512760522489876) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162391)) (node (node (lf 954846693886673028) (lf 1008922874964869204) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819292327) (lf 1117004865827602490) (lf 12819292327) (lf 12819292327)) (node (lf 105785658223678075989245982) (lf 1103496269726875696) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195205)) (node (node (lf 4228112411) (lf 12885426204) (lf 4228112411) (lf 4228112411)) (node (lf 1017928978064244931) (lf 1035947774485250138) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135805726941351) (lf 5682263784414951669772) (lf 135805726941351) (lf 135805726941351)) (lf 3359103))) (node (node (node (lf 188423) (lf 1026926277217255488) (lf 188423) (lf 188423)) (node (lf 11879637157) (lf 12080070708) (lf 11879637157) (lf 11879637157)) (node (lf 7449731147) (lf 15436071014) (lf 7449731147) (lf 7449731147)) (node (lf 206716307046488) (lf 855774095059959844) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 3288473609) (lf 864790094702706740) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 864791192469504054) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 1103492969715548186) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244321)) (node (node (lf 118209782161559) (lf 123155503890528) (lf 118209782161559) (lf 118209782161559)) (node (lf 1581209) (lf 16643981370) (lf 1581209) (lf 1581209)) (node (lf 53332689952801) (lf 1103509465208782916) (lf 53332689952801) (lf 53332689952801)) (lf 3375445)) (node (node (lf 1318945) (lf 1117009263874179100) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 981896877409255500) (lf 117111478853765) (lf 117111478853765)) (node (lf 1117020816129425608) (lf 7010456379322219577356) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 117657945825366)))) (node (node (node (node (lf 155659) (lf 1105948) (lf 155659) (lf 155659)) (node (lf 1008911880453030032) (lf 16643981340) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128106595131529) (lf 1008922873220038740) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407076245678) (lf 747678907909849108) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155211) (lf 1026938371845161046) (lf 1155211) (lf 1155211)) (node (lf 1044931881714614408) (lf 918833288486420532) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 123709085556881) (lf 1103512759717183496) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195139) (lf 122052099637318) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 13423018042) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 9150593966940080570422) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224209946) (lf 1103489671851704356) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260721)) (node (node (lf 50029859676187) (lf 1116991671687872540) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823350956063) (lf 9150539929242110165056) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859779) (lf 1103512765488545886) (lf 1859779) (lf 1859779)) (lf 3490145))) (node (node (node (lf 1335443) (lf 864791193073483830) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 9150503889449974857772) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198019) (lf 9150611998930776129622) (lf 13893198019) (lf 13893198019)) (node (lf 1728691) (lf 855766398478565398) (lf 1728691) (lf 1728691))) (node (node (lf 918828891447050372) (lf 1117019160485757030) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292645) (lf 1008905281033994292) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 1103464382010146836) (lf 14295916691) (lf 14295916691)) (lf 3178765)) (node (node (lf 46732801122323) (lf 116561655562324) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148056213) (lf 12885426234) (lf 12148056213) (lf 12148056213)) (node (lf 1008927827197329612) (lf 1103503965637296166) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3506491)) (node (node (lf 15944730714125) (lf 116553870163996) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575585) (lf 1116998269160849472) (lf 12953575585) (lf 12953575585)) (node (lf 1099004218327990436) (lf 720650713075810312) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424627))) (node (node (node (lf 10000343173) (lf 13422911546) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 8264961099116549947444) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724033677) (lf 125359358771296) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 909811793030365210) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 126454038577180) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 1035927976698921014) (lf 4228259887) (lf 4228259887)) (node (lf 1098999269653364932) (lf 1103486372377247766) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3293463)) (node (node (lf 954862087250813060) (lf 116558434123860) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802505322647) (lf 116556688949306) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025162911) (lf 1103512762401538096) (lf 123710025162911) (lf 123710025162911)) (lf 3227975)) (node (node (lf 6375858207) (lf 116561655005212) (lf 6375858207) (lf 6375858207)) (node (lf 11953940561512599404548) (lf 1117015866312949856) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108013067185963174) (lf 6272559594774731063308) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3506559))) (node (node (node (lf 1237127) (lf 1638535) (lf 1237127) (lf 1237127)) (node (lf 1450151) (lf 7822284277342989189172) (lf 1450151) (lf 1450151)) (node (lf 14027448523) (lf 1103463281693196296) (lf 14027448523) (lf 14027448523)) (node (lf 2105565) (lf 999890383050309670) (lf 2105565) (lf 2105565))) (node (node (lf 5436219409) (lf 981883685014552628) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 112162400469046) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 1103472079396962336) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227941)) (node (node (lf 7895918115861830975622) (lf 16644243576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576115739) (lf 981894682815184960) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401457250336) (lf 16442392646) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3539285)) (node (node (lf 53328528777233) (lf 1026938369496236060) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 125358016593996) (lf 125907840311429) (lf 125907840311429)) (node (lf 15235375275) (lf 8191075021639542636556) (lf 15235375275) (lf 15235375275)) (lf 1245195)))) (node (node (node (node (lf 548883) (lf 11543085063) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 9150395803058917769260) (lf 2886000675) (lf 2886000675)) (node (lf 127556839309448) (lf 136353669906516) (lf 127556839309448) (lf 127556839309448)) (node (lf 811059) (lf 855765298966937620) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 117656804900950) (lf 1155085) (lf 1155085)) (node (lf 10994520702000933650442) (lf 9150539922645040398388) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1008921229322190992) (lf 1103472078054785036) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293443)) (node (node (lf 10403094675) (lf 125354526933050) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1026920779055136822) (lf 12148170899) (lf 12148170899)) (node (lf 122610245001371) (lf 134701180977188) (lf 122610245001371) (lf 122610245001371)) (lf 3391797)) (node (node (lf 50031738740763) (lf 109963377033244) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935550638) (lf 8412697187890150195264) (lf 105565935550638) (lf 105565935550638)) (node (lf 57731139264549) (lf 6272523563778688778248) (lf 57731139264549) (lf 57731139264549)) (lf 3457383))) (node (node (node (lf 1089541) (lf 963870384875814966) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 119858310889516) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 14362329174) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 999881586957287446) (lf 2007253) (lf 2007253))) (node (node (lf 385055) (lf 1032203) (lf 385055) (lf 385055)) (node (lf 103915460059277) (lf 1026919679543509044) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569923) (lf 1103478675661520916) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 46732801122309) (lf 126457260212326) (lf 46732801122309) (lf 46732801122309)) (node (lf 65425170161703) (lf 123158724870202) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701915) (lf 1103496269324222506) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)) (node (node (lf 1279038238836817932) (lf 8456192028) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 1026937276695609428) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 738665111585325064) (lf 61029942616135) (lf 61029942616135)) (lf 3408249))) (node (node (node (lf 11074117765) (lf 125353654517818) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 864790088797077556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990906280989720716) (lf 136354475212896) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781975) (lf 792721501253402656) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695903) (lf 954857689203769388) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 900825490804703286) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653250196) (lf 1103509462121775126) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277083)) (node (node (lf 10256632915856606773254) (lf 117657945751638) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581239) (lf 14630469690) (lf 1581239) (lf 1581239)) (node (lf 8265145767599913156766) (lf 1103496270666399806) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162443)) (node (node (lf 14966595743) (lf 136352864600092) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 1117018065336205412) (lf 125907571876035) (lf 125907571876035)) (node (lf 197919140266084) (lf 666609715362562060) (lf 197919140266084) (lf 197919140266084)) (lf 10201686044))) (node (node (node (lf 1188959098322862084) (lf 963882479503720524) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1908903) (lf 105565196386356) (lf 1908903) (lf 1908903)) (node (lf 16040714443) (lf 1103472077786349576) (lf 16040714443) (lf 16040714443)) (node (lf 1810621) (lf 882802289893998640) (lf 1810621) (lf 1810621))) (node (node (lf 14026940557) (lf 1116991673835913268) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605713) (lf 116560447045686) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348821) (lf 1103489671583268896) (lf 53332287348821) (lf 53332287348821)) (lf 3260711)) (node (node (lf 88520954929301) (lf 11543085084) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814629402) (lf 109964048711744) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1013431976714698912) (lf 1103496271471706186) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359067)) (node (node (lf 10625756950164884652048) (lf 1026940568519524380) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412634141899923931268) (lf 136353133035596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15168258218) (lf 792710506137124876) (lf 15168258218) (lf 15168258218)) (lf 100064618266652)))) (node (node (node (node (lf 1204357) (lf 12080021511) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 819749698637578284) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 8486484176279750525014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 909808494495481876) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 15033171979) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 963869284760207412) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 1103486371706159116) (lf 5839167571) (lf 5839167571)) (lf 3547567)) (node (node (lf 12013723795) (lf 918839887301017664) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 12214845494) (lf 1482805) (lf 1482805)) (node (lf 990912328639266970) (lf 1103475378334548006) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359031)) (node (node (lf 120407194820755) (lf 1008906378532012060) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015575691422) (lf 123158187999296) (lf 105015575691422) (lf 105015575691422)) (node (lf 7047258149) (lf 666607517547266056) (lf 7047258149) (lf 7047258149)) (lf 3162479))) (node (node (node (lf 4630585349) (lf 12214919222) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 126455380754476) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 123159932829786) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 747682206444732442) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 10201022492) (lf 1187979) (lf 1187979)) (node (lf 846773498580123812) (lf 1116991672091082804) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48933972369429) (lf 1103492969312894996) (lf 48933972369429) (lf 48933972369429)) (lf 3326223)) (node (node (lf 117108257235077) (lf 13691453516) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512780695877238806) (lf 963882476215304250) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451407) (lf 1103486374122078256) (lf 69825364451407) (lf 69825364451407)) (lf 3506497)) (node (node (lf 2214846487) (lf 963875879145439260) (lf 2214846487) (lf 2214846487)) (node (lf 6644392003) (lf 1008923977697722454) (lf 6644392003) (lf 6644392003)) (node (lf 61029808136231) (lf 855758701897170952) (lf 61029808136231) (lf 61029808136231)) (lf 3539321))) (node (node (node (lf 13221798021) (lf 109964048785472) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 963869282075623476) (lf 12282355879) (lf 12282355879)) (node (lf 6376005711) (lf 136354743648356) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 87966836375584) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 11543969836) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 8043645207327418089526) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 1103478676064174106) (lf 48934106488855) (lf 48934106488855)) (lf 3490077)) (node (node (lf 100615582834835) (lf 119856969007194) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711606425) (lf 1117015860944044090) (lf 16711606425) (lf 16711606425)) (node (lf 1004422578034032798) (lf 1103512763341062206) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342667)) (node (node (lf 12819095703) (lf 981901273039798300) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 116561923440716) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257865) (lf 8191020978444014092300) (lf 15638257865) (lf 15638257865)) (lf 105563317919808))) (node (node (node (lf 13490004101) (lf 112159246762060) (lf 13490004101) (lf 13490004101)) (node (lf 15637815461) (lf 963880283500363828) (lf 15637815461) (lf 15637815461)) (node (lf 1513254010252525584) (lf 1103486371437723656) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1720444884563640382) (lf 999903577189695550) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879587985) (lf 109963377836086) (lf 11879587985) (lf 11879587985)) (node (lf 1369129474381430800) (lf 117659958689846) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1549291054346977364) (lf 134700912541728) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3195179)) (node (node (lf 10805780631) (lf 864790088797028380) (lf 10805780631) (lf 10805780631)) (node (lf 12953559213) (lf 8265060184905422045248) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 134704133767248) (lf 1859683) (lf 1859683)) (lf 3539291)) (node (node (lf 123705863905425) (lf 119855223881756) (lf 123705863905425) (lf 123705863905425)) (node (lf 56630687948871) (lf 117661971955796) (lf 56630687948871) (lf 56630687948871)) (node (lf 630829) (lf 7010438369321756573716) (lf 630829) (lf 630829)) (lf 112159514787868))))) (node (node (node (node (node (lf 286725) (lf 123151744991239) (lf 286725) (lf 286725)) (node (lf 1008911880453079192) (lf 1117018059967332380) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217821735768159698950) (lf 8412724220483030745172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538181550126) (lf 7010483405318030360596) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 221195) (lf 116557293273172) (lf 221195) (lf 221195)) (node (lf 1908913) (lf 8265060178308352278580) (lf 1908913) (lf 1908913)) (node (lf 123709085573321) (lf 134699301928968) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303889002688) (lf 1071961172301512766) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1543675923) (lf 1116992773347541046) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 981884782781349942) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 1103475378200330276) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 720660063086346376) (lf 1008905279020367900) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356244511) (lf 918839885556187200) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892579) (lf 134705744511064) (lf 1892579) (lf 1892579)) (lf 3342687))) (node (node (node (lf 1597575) (lf 1116991672695062580) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1035937877001551916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 9150593984532266614870) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 738672808166719510) (lf 2023603) (lf 2023603))) (node (node (lf 918813498284261508) (lf 1117018060974129252) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3020251173) (lf 9150566944242804670516) (lf 3020251173) (lf 3020251173)) (node (lf 14430150867) (lf 134699570364428) (lf 14430150867) (lf 14430150867)) (lf 3260681)) (node (node (lf 1220629) (lf 12886147136) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 963875879145439290) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101305045) (lf 1103492970520854566) (lf 15101305045) (lf 15101305045)) (lf 3359035)) (node (node (lf 981871590588432522) (lf 105557411708956) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1441187619047604256) (lf 126456722931776) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108474179749) (lf 5903651732698609958920) (lf 128108474179749) (lf 128108474179749)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 100064887291958) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 7527091336166825705524) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 136354072559706) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800631) (lf 855768597501820954) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302667) (lf 117657945423900) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 963870381587251254) (lf 1433647) (lf 1433647)) (node (lf 1531272257522401300) (lf 1103469879702585366) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211543)) (node (node (lf 954862087250813074) (lf 1026937273474383956) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819292311) (lf 112158642372666) (lf 12819292311) (lf 12819292311)) (node (lf 123710025195735) (lf 134701986283568) (lf 123710025195735) (lf 123710025195735)) (lf 3227973)) (node (node (lf 6375596059) (lf 1116998268757737500) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 14631370842) (lf 1613893) (lf 1613893)) (node (lf 1108016365787996386) (lf 5903624713299868942348) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3383707))) (node (node (node (lf 319495) (lf 1116998269764829248) (lf 319495) (lf 319495)) (node (lf 1368229) (lf 98964502691892) (lf 1368229) (lf 1368229)) (node (lf 6375989319) (lf 1117019159881777254) (lf 6375989319) (lf 6375989319)) (node (lf 16712130793) (lf 765703202024013862) (lf 16712130793) (lf 16712130793))) (node (node (lf 5435957257) (lf 918833290231250996) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 13423263798) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068439) (lf 1103503964831989786) (lf 135804653068439) (lf 135804653068439)) (lf 3277089)) (node (node (lf 118209782145171) (lf 15302066276) (lf 118209782145171) (lf 118209782145171)) (node (lf 2040001) (lf 1032250) (lf 2040001) (lf 2040001)) (node (lf 53332287299617) (lf 1103512763743715396) (lf 53332287299617) (lf 53332287299617)) (lf 3391829)) (node (node (lf 35736342749213) (lf 116556688949276) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907571875973) (lf 8412724216084984234060) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040878283) (lf 693631314334793740) (lf 16040878283) (lf 16040878283)) (lf 119856969080922)))) (node (node (node (node (lf 286731) (lf 229387) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 1032220) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035209) (lf 125358553464916) (lf 128107132035209) (lf 128107132035209)) (node (lf 974947) (lf 765693306419363860) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 1035945571099918422) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 8043735278220454035508) (lf 1400875) (lf 1400875)) (node (lf 123709085524113) (lf 1103463281961631756) (lf 123709085524113) (lf 123709085524113)) (lf 3227907)) (node (node (lf 3422740499) (lf 112160387203130) (lf 3422740499) (lf 3422740499)) (node (lf 3959857203) (lf 8486529194683838267446) (lf 3959857203) (lf 3959857203)) (node (lf 1558295504352788506) (lf 134701180829732) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 32437539397651) (lf 98964502642716) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823216705591) (lf 954868682575216704) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 1103512766159634536) (lf 1859747) (lf 1859747)) (lf 3514795))) (node (node (node (lf 1597587) (lf 109963377696822) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 116559775957036) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698537163) (lf 1026938371241181270) (lf 14698537163) (lf 14698537163)) (node (lf 1108019663920054450) (lf 882787996242837526) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 253969) (lf 16644104312) (lf 253969) (lf 253969)) (node (lf 103915728511147) (lf 8486529193584326639668) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698602707) (lf 1103469879568367636) (lf 14698602707) (lf 14698602707)) (lf 3195149)) (node (node (lf 29139004465157) (lf 117661167190102) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 1116998268757737530) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 1103509463195516966) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 18143888187405) (lf 117653516009500) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 13691846732) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867796758692) (lf 8191075019440519381000) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3539315))) (node (node (node (lf 11074084997) (lf 112155286781959) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 100067638165556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990906280989769924) (lf 9150612004428334268512) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130791) (lf 738678305724858400) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433735) (lf 1245212) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 12214288438) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364884) (lf 1103496267982045206) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326231)) (node (node (lf 1237015) (lf 1008923974476496982) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 14362001466) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245099727) (lf 1103489673596534846) (lf 122610245099727) (lf 122610245099727)) (lf 3260743)) (node (node (lf 10805829787) (lf 117661166649372) (lf 10805829787) (lf 10805829787)) (node (lf 11953940565910645915652) (lf 123158725116000) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108016365787996326) (lf 6493920523659648335884) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3539327))) (node (node (node (lf 1368199) (lf 1638539) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 7896071253637961613364) (lf 11879637129) (lf 11879637129)) (node (lf 14966989007) (lf 1103464381204840456) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 792726998811541546) (lf 2105533) (lf 2105533))) (node (node (lf 9731940489) (lf 1008905282778824756) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 918834387998048310) (lf 16040583343) (lf 16040583343)) (node (lf 135254360342678) (lf 1103473178908606496) (lf 135254360342678) (lf 135254360342678)) (lf 3162407)) (node (node (lf 7896026202252887867526) (lf 1245310) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576050203) (lf 1008916280579457088) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401054597152) (lf 134705073340486) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359063)) (node (node (lf 53330676293661) (lf 14362001436) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 9150611993433217990732) (lf 125908377182341) (lf 125908377182341)) (node (lf 15973761226) (lf 738667310608580620) (lf 15973761226) (lf 15973761226)) (lf 10201653374)))) (node (node (node (node (lf 548899) (lf 819754097288069172) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 819749694074175532) (lf 3422871587) (lf 3422871587)) (node (lf 127557309112456) (lf 14228111444) (lf 127557309112456) (lf 127557309112456)) (node (lf 679987) (lf 8191210134026410508308) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 14630871130) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218878664867) (lf 954862085505450036) (lf 96218878664867) (lf 96218878664867)) (node (lf 1008921229322158224) (lf 1103473177566429196) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3318163)) (node (node (lf 12013707411) (lf 1245242) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 126456051843126) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867210) (lf 1103503965503078436) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424565)) (node (node (lf 85231410240267290920763402) (lf 918834384642424860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935550622) (lf 119859653066816) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778806341) (lf 6493884492663606050824) (lf 6778806341) (lf 6778806341)) (lf 3228009))) (node (node (node (lf 872488965) (lf 981884783385329718) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 123156845821996) (lf 15369281699) (lf 15369281699)) (node (lf 5436448843) (lf 1117010363788755030) (lf 5436448843) (lf 5436448843)) (node (lf 2007221) (lf 7010483408616565243930) (lf 2007221) (lf 2007221))) (node (node (lf 647199) (lf 136348502573176) (lf 647199) (lf 647199)) (node (lf 103915728511141) (lf 126455917625396) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 1103486372243030036) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 10182981046450943836164) (lf 1638552) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437260579116744491030) (lf 125357748158522) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825498701911) (lf 134701583630378) (lf 69825498701911) (lf 69825498701911)) (lf 3375425)) (node (node (lf 1279039888305586188) (lf 109964048203804) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 14228717652) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 6494019600652427411464) (lf 61029942616103) (lf 61029942616103)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 475143) (lf 13221601413) (lf 13221601413)) (node (lf 11745419427) (lf 109963242848308) (lf 11745419427) (lf 11745419427)) (node (lf 1695823) (lf 15033417824) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 855771896036704288) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695919) (lf 963864888458526764) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 7527136373262611120182) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 1103469879971020826) (lf 1761367) (lf 1761367)) (lf 3375389)) (node (node (lf 10256777031044682629126) (lf 1008926173499752538) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953510041) (lf 1117012562409111610) (lf 12953510041) (lf 12953510041)) (node (lf 1008928926708973726) (lf 134702925807678) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195211)) (node (node (lf 10671579287) (lf 1026932871938015260) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 15436677222) (lf 117111747289283) (lf 117111747289283)) (node (lf 197920146923622) (lf 7453151215494289850380) (lf 197920146923622) (lf 197920146923622)) (lf 98966248153140))) (node (node (node (lf 145136138895364) (lf 13691314252) (lf 145136138895364) (lf 145136138895364)) (node (lf 15637733513) (lf 9150449850652492824628) (lf 15637733513) (lf 15637733513)) (node (lf 16040845519) (lf 1103473177297993736) (lf 16040845519) (lf 16040845519)) (node (lf 140753864720572) (lf 909823887658270768) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10805715081) (lf 98966248079412) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 9150539923744552026166) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882133) (lf 134700912394272) (lf 66526426882133) (lf 66526426882133)) (lf 3309863)) (node (node (lf 84122774184073) (lf 1116987273641295900) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814563866) (lf 7822338327135587500096) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1153045214564941984) (lf 134703731114058) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391835)) (node (node (lf 10625756967207516225564) (lf 1035947767908483100) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412670170696942895236) (lf 13691240524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130857051963562) (lf 855760900920426508) (lf 130857051963562) (lf 130857051963562)) (lf 100059182235659)))) (node (node (node (node (lf 1335429) (lf 12080701492) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 954857684640153644) (lf 15235063971) (lf 15235063971)) (node (lf 12175202411205714526218) (lf 119861129461846) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007251) (lf 936830092259754004) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017453136398098442) (lf 123154363039840) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 8265123228703135580212) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1103489670241091596) (lf 6107603027) (lf 6107603027)) (lf 3383707)) (node (node (lf 14161207443) (lf 954868684320047168) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 1116992771602710582) (lf 29140480991253) (lf 29140480991253)) (node (lf 999919527894007962) (lf 1103478676869480486) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408183)) (node (node (lf 86871821664394) (lf 1026920777309929500) (lf 86871821664394) (lf 86871821664394)) (node (lf 1581121) (lf 9150593972437638709312) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 5682272789415183171592) (lf 57731139018789) (lf 57731139018789)) (lf 3244399))) (node (node (node (lf 1409392645) (lf 12214255627) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 136350985551916) (lf 11611185285) (lf 11611185285)) (node (lf 5167996941) (lf 9150593986731289870426) (lf 5167996941) (lf 5167996941)) (node (lf 8121147479) (lf 765696604954247194) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 105563317338140) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 864791188308705334) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 1103496267847827476) (lf 48933972254741) (lf 48933972254741)) (lf 3178773)) (node (node (lf 117110136316053) (lf 112160387612748) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544503480342) (lf 981896874993221690) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364451359) (lf 1103489672657010736) (lf 69825364451359) (lf 69825364451359)) (lf 3522881)) (node (node (lf 4228128799) (lf 981890277923356700) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 14362935382) (lf 13624713411) (lf 13624713411)) (node (lf 108203214755541699262988326) (lf 882780299661443080) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 918839886160166976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 981883680853540916) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 15301853284) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264484952) (lf 999887084515278880) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214731789) (lf 1116987275789402156) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 8412580088802280210486) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470487) (lf 1103486372645683226) (lf 52232641470487) (lf 52232641470487)) (lf 3522845)) (node (node (lf 118207768879251) (lf 1026943870544150624) (lf 118207768879251) (lf 118207768879251)) (node (lf 1581237) (lf 15301640250) (lf 1581237) (lf 1581237)) (node (lf 1843297) (lf 134703328313412) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 14966579351) (lf 1008922871206674460) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 9150539935839179931724) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712016101) (lf 8559955859918876213260) (lf 16712016101) (lf 16712016101)) (lf 13423018119))) (node (node (node (lf 13490069641) (lf 963886877550231636) (lf 13490069641) (lf 13490069641)) (node (lf 1351817) (lf 981894682009878580) (lf 1351817) (lf 1351817)) (node (lf 1513262256791076880) (lf 1103489669972656136) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1720444884563509310) (lf 909831584239665214) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14027071633) (lf 954863186761908278) (lf 14027071633) (lf 14027071633)) (node (lf 1369129474381414416) (lf 9150548930943806783542) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12691900407449987498068) (lf 1103503965234642976) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3244331)) (node (node (lf 10268893321) (lf 109963242799132) (lf 10268893321) (lf 10268893321)) (node (lf 12685058221) (lf 8412634137495366893632) (lf 12685058221) (lf 12685058221)) (node (lf 6913040483) (lf 1103503968455868496) (lf 6913040483) (lf 6913040483)) (lf 3162463)) (node (node (lf 123708011454617) (lf 15033171996) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027664488512300269574) (lf 963886876946251860) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 675621313871790100) (lf 1957999) (lf 1957999)) (lf 116557292929052))))))
set_option maxRecDepth 524288 in
private def p27649 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d7639a875c8def021407082a90082026234ac0190d2a1bda804c10702a9401e01783f8a00b023c0ed8ff8a00701bc0e8834902d540060e880d89fff00c41fc4ea780a23a9a7fec29f1eb53fee2af81f88d733d8c127c067049d02ee35c80ba9ff304047fbc46f01b13d2e7a5809c9feb26441c589a69fe70e840f94ff181123df27f7c7490d413fb60be834e9fd705f41014fe9840615da7f3c0051fcb018c0394fe38d423ef27d0cfa103f13f861dd84209e9f3d3c05d4f5185a23caa3a5c74b0eaf1f043ab474d81220b7406c45458cf2151203ac06300e91ade05d8f5102ad1ace05d86b30d6e1efc3d886a10e9a01d603a83fe9fbf01bc16f80d880f301e47c081f89fb707140438fda80eb002403a4fdd86663ce27edc10d1fb30ccc7be4fd786620e727eac03701393f4e7bf86fe9fa3039423086909f9f116403183bb08013f3603184008ebf1d7c23e4f319e6202ea35ec6bd01753f2e03181569f931594755469180c61a427e3c6b301753cb6796824e8f571f0c3d586189eeb018c7ba4fc586de0e427e1cf7f0e153f0679380789f7f038c7dec06300f13eee07182cb1e713ee61d082fc9eb3159423f4f3980c63d643c286f7049a004c0038f389eb3018c35486cd1eb13d3e7a782529f6f1b2436946b5803202ec35a868c8e071e1438147478f621d1a7c3c1131f0d1d4e39a87529e973d2c05d4eab817611fc75586b29f6b3e741d44fb39f0207ca7d8cf7f0d613ebe086815485230dbc1484fad894214c42854fab8a6231427d4c2e107313e9e04482909f4b0e241d14fa38f921ca63e187289f431b243724f9f8f421c027cec7b70e751a563c286948d371a6c3b54f9b893215aa7ccc63b0cc13bfe3e487778f861dda393ceff0e4d1ede3dc87b68d771aec05d47678f861d9a7cbc30f06453c1e1d18f070e4d3e5678783209f27191429b867e9f230c3c1904f8f83b20e727c6c313071e0dd27c5c0f11e491f163e387c51e251b0636087c10d453e2623880d88d2f03bc34b4f8780da07741a3816a9ef70c3c7bd4f85852602ec35a86fc8df71efc37d4f838f621bca7c0c6e51eff1ec43524f7d80ca02ec7a8815a9ef70c8477983749ef31f1c3934f778186080a7bac03b00e53dce1ac83949ee33c3c3304f6f8dfa3d5417c4f119e221982357c7c10d5d3d7e0448067042a3d7c14986f11edb1f0437e4f4f9e9e1bca7b5c0671ebd3da604680f501493d2e35987bf0d591bbe07082a905f11a5e046804b01491a2e37786f70d161a5c35087511e953d9e35b80ba8d2302ec35986b70d161a44350874d1e973d2c03a4f658f621d327b1c6f70f0a1d427b0c70f05f13d7e10a824e9ebb0eec27084069eb702ec359868b0e0e0be27acc073000a05527abc09905ee1abc7aac7c10e113d4e049846d01b13d367a680ba8d931ec43644f518d923d3e3d886b69e9b1ae476281548e1f1a5c3874f4b80121002792c08d1e491b163df86c49e93019401d80e31e8f01cc793c0bb1e4e1a827a2c7a10da93d0e1a2839c9e6b3cd43774f418386055279fc7bf0ddd3cf61d583988da31f0436847498f7e1d2235ac7c10d693cc679886ba9e77044c0b546cb8d961e8437a4f3982aa01cc79bc6c51e6b1efc3504f338f821b02798c24d1e5f1a5c37b4f2d8dee02ec34b86ba8347023c0d14f2b842a0932794c2f701761c1c793c7bf0d653c9602980a49d3f18ec33e8e9b0cbd069e04781a6872f18ec74f4395872e034c1ca47258c6a0f7429584cc8d3b1a743924ef39de61c9a791c4c31e431dac331869b8d361eea78fcf010d3f1a7c3e24f1d86ea185c2854f1b888615b278cc19303613c5e3b5830f0d361c641914f15824e061a789c63b0cfd3ba677487269e230c8c787c7b50e2b1f0c38a4f0d8f6a198a34cc7b70d321cec1d1469f8d3e1ecc3314f0b8c2e0c8a784c63b0cc53c1e34f87369e0b1da42614f03893e142a780c6470cfd3bfe34f873707493bf61d2833b1df71cdc38ec7c70e393be60f783a49def053c0c347178e2e0e9434c873a9deb1f14779c7c70e253bc618683229ddf020420b4eed8a4a19da3d6c7ad0c311da63dc87689dd71d943bac7c70ee93ba63e387b29dcf1a64390833a8edf1f1c3b74ee58db63b8e3dc87169dc30b9c14d4edf8a4a10ac2274edd8cbe3b6e2b484998f6e1ee43c544918922031424c45a98c6616a276cc64707160ce276bc49d09813b5600e802f07e53b4e10d82b105353b460ba811302852fce5fa85d317e5000600380010596093c767c2f91d9b1bbc3df87069d97030406285589d930df433b4ec78e9e3b163d086ca9d8707542ac4ec181960344019421f843a087c3174ebf81ee07440bd82029d7b11dc06c4ebb8a52114275cc6230c5213b275bc5350ad91dfe3df877e9d6b14a422a420d817e03341044207841a03041034eb38ae211bc24b4eb181a60822757c0fd06113ab623d87491d571efc3af4ea585c61832278c4f10c4a13aa2abc093077e3a922a9c55701aa154a754c1d50ae211bc2ac4ea780d603ec20580829d4b111423684329d47088414d47938f861e4a750c487091e036274fc6611d3b19f474dc7b31d331f1c3e241a18246068274bce97181213dc6124e9789f213ec5fe4e958c82198a749c4ab095a00ca748c31307060dca747c22105ca098a5b7c4a10a112dae5b584f916dd) (q (ReplayFast.packedGroup 6 0x434625484cc9da70ba476950cf81ea12521fdc5df0cd10fc61f8802107f502a607a80a8a19b015c22490cb877e0fca864c5350ad5431e29184a9099d43162159070a18712743b384c0a18312a4269437787120dda85dc5250c7616042158517217617ba279c65909e542fe25384d0a17b0f8c26a50bb8bfe14bc33d50b9861a0e2c19d50b7894e133a1bdc37b0ced42d61f485aca167163c01950b18e5642be7718f96a15b14bc28c4f2389ee3c8a855c5810bdd42a6292842b0a2d429e32c816509d942961f185a8a14714d4286441981021062782cf050ef1428617383988f171e243c587670f6e130c3088662a13f427c19145838b0a160c019509f8c26198a84ec4a90a2d426e3198676a1333e741d25097826606d284acf790dad424e2c085aaa1230c3c1bc4085810e02140d9c1ef0365423e7d68779211b1edc331508b893e143a7c7c2e71f1d422603387511eca3cbc7b3800f049d421e04680f101b14216292851ca107015c053500381fe400a840c3bb20f141fe0ea80ff1fed1efe03284e10f7e3b1c0ad507d835e026283dc5870bdd41e620090779fde3f92025c04b014d3ebe08d8faea0eb153c25785168a27075c08d819e8343144c0d045798b6a18122bac5790cda15d2818c099206207d2039c3a1037e01ca839c35902e53f4607282d1042a3f42838c4af0a42151c28b506f822a073c0cf506d833e068c0918516a0d70a7c7b750698d423f92798c08700ce0b5c0e28f30875f07441d7820aa017163c8055067842a0b441b782950dfe3e0c1998f50a0cb034c10150639e6a093a7cfc3331f3e1b2c12650478666411a830c4a70999417e2fe809aa0bb083c7ba8f350499416e03681dd01b141662b8820aa0af1d8c23f505582f2050a828c1d120a1414e0ef816aa0a30ec47f5504f85c60c22826cefb0745412e1d58392a09316042d4504780ce1ec43668f2f1ea140060369000a08b037401b8fe4a08714ac33b504186de07140cb503f85c207847fc4ebd83c23af27aec21105263d74119503d83ea1b9c00c503b8c1a40e62c385f4a06f129c3925035876e0ffa7d9c1dd00da3eca819c3311ea140c635786e2a05f093c00b8400a05b11dc8044ebd85de3af2815c5810be93e062b38fbd1f0207d2814c30f06e5409e29584cea04b0c8438a87390745408e2b381f4a0433b1400c501f818603041cc501d83ca061a80dc4e102b51d7e3c7875ea03312fc09b4fb983c23ee280bc1571f6e066280ac5f50b02163c1245013842a3cfc126833107253f4615080371fa140467bf8fe4a01f18dc318836aa01b1a4c389500985de1832801c57104113f8608c87249fb71b147a04fd5873e0e4a7e9c0f5089a02a27e8cfcb05253f3679b8fe49f973f4c7f24f6f859208447b782929f8f0f0c1e0862e9f773f9479b8f409f730bbc1cd4f6383a6080a7afc71d0e253d7637686fe9eab038402082a91ea93d661298f579ec6100203cc06300f13d560428f569e9702147a54f2d80ce3cb27a7c0671e9d3d260458fd08d1701a43454b73837a3d22148c08905212dae22e8f588f8f0b347dc47c381163f822a2c46b0a891f0616b8fda8f7f118c7ae47b996d62dca3d8c1bd20111ebe0de8fca8f5b06f47dd47a988b63f323d3c0851fa91e961688f5e80ef018c03b4197810e065a126c06704990276042809c852702241494199810e06620cdc0870335100e0348402880301a42004099810a026220fc08b083d0ffe03483fe880f01a4203440580d21012128c06704a10956033825484a7019c129415b80ca056a0abc06502ad0566032815882ab01940aa441d8116107204dc0850135027e042809e852b022414a4421811610823d1c6311ea91e860be90028f3b1ee43d647218f721c8236cc7c30db11a3e3d8868e8f2f1ec43cb46ed8f621bb2361c7b10d851e3e3df8fc68d131efc34447558f7e1e723a0c7bf0ea91cfe3a0873e8e5f1d04397471b8e821c6a36fc7410dbd1e363c7878c8ef71e3c3bd476b8f1e1daa36ec78f0db91e563d387948d271f1c34947358e6a1e923cdc7350f351e1e39a87868ee71cd43b947638e6a1d8a3c2c7850f451e663c287988f071e843c147718f421dc2373c7a10dcd1a363e0868c8e8b1f043a246eb8f821baa30cc7af0c311a4e3d4861880331a4c00c468f8d1e0062346c68d00311a26344801880e7038c031807287230dbc0e282d307213d460338f509e8304340328f409dc302447704ed381223b4a759c0ff1d6510ce0498432815b023405640a9811a02a22d5c6330b550cbe31b832e84c701bc131429b81220a6a751c0911d4519a63188668899f18d4267416b80da05aa0b8c06d02e105ce0368172810701ac04140a7811a029a052c08d014902ae04680aa82df01b40b7416d80da05b22d7c6330b5d16b631985ac89ab18d426a44d18c6a1342266c6350999134e31a84d28343023c0d0419f811e067a0d2c08f03493e1e0bc8f869d1f01bc7474fb385de3e2279dc06d03a205f40b540739f6601ca0bac1d100da05d479d40798ace01e2805c58d00651a9635287b10e160bf27e2c2a305f53ebe03681d102f605aa7aac6510cd10bee16680e905f51bf67aa86fc9f3f071403383331f5d0bee1d082fa9e5715642ad8733895e147236acf9f0da91cc63c287328de70b5c03381c51f8a3cac37987b10e61) (ReplayFast.packedGroup 6 0x414607e90508f6301943d847a781ba1e9a0d0c1db03413a8e1728ea2a41716f43455209810e0224848520788ee0ba406c52058d66000c00890faa40703943454073807201ca900c3b7080547fe07a80aaa0f30a7c17d468ba0f21a2a8efc1e10ab145ce10a91729c0f381c7234855a3be215471c4c678a4e133a5eac6490c7e19146334bd197aa440c5e850f7806e43da8fec6cb02b147ee10782d70499012e077804a82ef01340898177028947e62548518a3ef076c0a651f58b1600ca8f9c0fb081e020a87bc0dd21ee3f927c7c3471f1d47c623985150ab147be2c684290bdd47b601c90f0a3d7086413151e98bfa11f2755c2cd01da3aaa8f3c0570149222e1028ec904052206445888109f221fa445c4fb09ee222a8f2c495082146b62bf85d3235a19828c0c5bd230102660d780988ddb1ac43768232a3c7127c260469f8d3e19ea8eac28723a9069e28a81a6a23b06f407486b68e073e9c381911ca3c3033c05f8365061112e625c862ea3bf06bc0d48de6a3bb01b427880d1019a431c2ac51db8c4a18b41a751d98396475e270815681330aa404c51d584f216aa8e9c1c9234d47460d780df0135473e87f8892a39b18a426951cb80de472632a85cca38f0ccc3d651c5855202723c3c5410f0e1b3a8e1c3311e9d4706107824ca37f18fc33151bd83de15ba7f3c0e505961e3c35b86a11fcd46ee10a8f2c9ed70b447b5511f8cb2447a8dcc7c51f3146de1548f5aa36b19048d9cf711de146c63da91af8e2a3bc28d6c6930f654076035806d203946ae314862309dd46a640881ef10cd469e16b8fdca34b19543f445cf8e2a0c9a2e5c5cf0c46172a8d1c52b216d46860088406a33f1b140aa519d8c7619ea8cdc42b0bdd46661079184a32f0e24789441d8776107288ac1c3222946560668023034d464e38b8f96a0f3005c0039078a3231d1435150258d421d241ff47db8fb611e41b487df00d6178c20b500d861a4092741c6510fd139f680683209cd73f0c17c47dba3261f6a719c0d1019a01b42ad91910ab11fa603682248fb70d9c03787e91cda01b471a80cf019a0da41ad87db06660e6c74147e9a32a01b47358e3306d21f7c3f484f50fc2034405f806b0bc610541ee84949cd70d9c8ca84dd06d20d6c066806f1cd6033c3ed8333073639f28cac06d09e20da43f2519381a20334036855b0ab219448c8c4af09dd463e12a86cb02b546361c58f0123170e8c8c4c73f0f9d461e38a832280eb1a9c3a780748bdb17ac2f685c6a30b0b2c796468b8d16093a77ec1c3038a3bf28c1c20f23030b64127517f880202e4127447b88f640443b0517d8e8e1d628bdc44922f30efc219475b883e18143c2875aa2ef070c086815aa2eb01940e586baa2e70b4412a51718392056a8b7c525084641d280bc1c3021a06a480b516d87de01642d6516b8ae643fc750516981fe15da8b2d1650e5923c647888cb0266251a3ebc7d30fc204cc3eb516780da05b401480d8a2cb1dec28551638c7a197a8b0c4a722bf19643174ec98d0a3b2289ec6110c2644f28aec1d321e5456e31d865e9da716048158ed30bdd45662158452a19716ac2d4805d2195455e32c84e8862b0c5409d832ea2ab14d428443e787aa0f9c0195007803a401a8a9c38b074902b602b80aca073024c0489038a2a30f8c20a5063a0c63f928a7c3bb0d694536244857aa29717fc33e51498bba10528a3c1e503614516191871b0f7a198a8a1c65509dd450629390b6a27f0e3c1cb51378f6a1c547c847e3893e130a3ecc093011e148c89b47d58faa1f6409987e2a27b130c191913b8e361db289cc08d01220b0289bc4a90a3944d60468091058544c60468091226138de1bf8e36a267032c0648093012240ec2f9513184f20b02840c461210138de11e82c29bd337a471b51238c8244c2703ce15035a37da6f4d1211c0e06b46f44ee79dce1f2a71bd1231c6d44be897833aa2630cec331912f8d3a1ef21bdc63706f544b629a850aa25700dc7f28fb10f4d44a6320831306463d7c19d51278c820c4c1c18efca24b1e743e551239c0606bc6f25121835206ac6e84855835a37aa429c8530bf2215288fc165044b129c27742238446089431747898eee1e242b5511d81120b2435d511b88c20eec203874b8e961082344c067041e1a2288cc465077616f420351178b7a101288ac10d0d6d444e04584630f1d444616b81cd1ecd443e0ec819ea21b190c33e510b81fa44260ea80d8855b0b74156910784360a6a1b8c3710f55013e0278082a20b17ec62f51038ba62f4a880cc5d0bf628fa3e2c7c50f6543fe03684f0a1fb426474a50fba0ee0ffa77fceff0a1543e607f80f11bb10cfe22d907708090cde19b8613067d1c1639a87049eef0eb40e98f77073543de7d880989f9b04340e18fcd02ad43d607384590d6d40660239018a1e7024417380d8a1e303947f246c1897e1b047f250ef820e04346e250ed85c20e6a360c6c1026d3ede1dc868d0d451ade03286b6832f070c0cb8fb702ad43ae02e80328dfb0b2417b86fd1f4d43a61648211053e0a4a873c4690b6a1002872c1d7023605ca871c1d905ce0e4a870cee30e753c7e1c78f1ea1bf11dc75250dd893a13d426150db893a13d47c984c30ed21f2a86cc5270999435e2578518829b04540cf4147829a00740a350d5878e1302869c4a90e49))) (q (q (ReplayFast.packedGroup 6 0x493a9a9c6250c4e04929a8c26d069d4d3e12c8226a69b1b44351534b8b8a18ba1f9c52f0aed009e00d802707e54cae1c488f8984f161411d85aa8293016c0a44c21984e308461f52d9a6562eb2618c65925b12f565ea8c30a4bf0e2492f8f90a693151c86b5347853e0e8a9a2c5470aed4d0e1ed84ab09a54d06309867ea67f0a7c814533381264cca99ec38b0712285a99dc38906e93a2e991915e9d133a2433c8e8aa2bf12bc8af4f2b9e56146a99cc2dd05c617c299bc1d702d94cd60eb811b02d54cce1df8032a663041c0ab47178e2e0c82969c0c125a54cbe2ff85f08a0b1ca43d5850506e94cb672083a11c7142e632390b8a22b138488a532b96d20e0c58f532987120e92993c10d22394c7e94d8f5f217144be31d912f1e114c4e989931ea5930e245604933a59224ca992c11f0c5d493e32c924ea6470c5c9914fd380ae3f4a991c31900654c8649684fb12653a7631d8e9c8d3f18ec34f4fe780ce3f9a98fcb2f071e2b8a610c5371841227e44f88990a622252983d30712514c7632c84b3063218ba98dc52f246d2b1e1c4838b158d4c4693693110cf94c661c48372a62f0e0c48d520580d2481298acb25071e2b62989c38b26230e24568530f95f22d347488b8e89e705a42794b9f973214d45cf530d8e421f2a08bc117023218ba57fc63b15fd082e06280d504154c2e091862ea6133e441c49268986318f46185237a46e4672983c91f09ee248246bc8d509ee235a982c31f09894c0e32a85c8a60313bc82984e8a5ff18ec31f8c34a5fb18ec3208b1ca5f7174c55b437b8d0a0dea97cc38b07454bde244841895ff19143238afea5eb462433e52d3818a1572246c48d090a03628fac4f912a12fee27c8bfa8b131954317858923e9162e2c592d2a5e713dc61452f194d640dc53452438c76490a846cf93211a1f2a847c4f9211d4bbe2ee85cca5db020420a52eb8eea3c0a381c2c90e054ba607682cf1eb53c363208f0c929f13dc4a752e7a276131296bd2d70e2539f61868e7c9dff1914250853b1dfe19fa972c5350a6e307a971cc491f5a30d2970d20f1dea4a6a96fd0e10645122e241848aa5bb178c3d152db818a156a74ece9d0cc5423e31f908ea5b312c431752d78eea142a96ac4790a5e15a2969c25b0b994b46186833a9e43190479091e29db73b6c3315253803e00c41f9512d893e44b290bc24b179b0c343208338978305d42754a7b9502485c53d442388de108c2274bbd977a2f049298bb8977b2ecc5e684f717792c6631d86410c7a2c62967c585046e16b2966c5d90cb54b2e27c8a7ca59313e449752c7818a155287ac08b21e94b162c28226a587035c2aa52c18bc216a28c5d18b0cf94afe29d919ca57b049c8a252bb85564a6a868c52321a13c3e7878326a57307bc2b54c1b8a6a306a95bc26f0b95309e29d8535184d49260f79248984714ec61152b58a4612a426690c7077e016c1fa52b3824e3bc2958c585046e16aa34cc6990cc140361c5900ca4e349c42744f0d861a1eac78652af83de495a584c4fb16114ab6328862ea557186c30e85c68f331e643a852a98a6e19ea325c30d0c961a4a953d29b05560e8a952c4af22ad4a3632b928ca547041c88e4f959f2a3a528a3c6dd228d4a2631e9288a54317fc936529f83fe15da94ec22d25370c34190529989ee13ec611529789f64a56099925ca5270154053529185e20af2947c4fb24b94a3613085cca4bb44f492e52578716495a945c18921ad4a262e986609e173c2c2625287989e13d4616528587923b5a941c6550b8d4a062e891b8a4ff090415e4f95861a3e5293ecf9706460c34565523f86fa48fa928d2510cc53c3e7878664a4f7184433f4c1b8a6e306a93cc72b211b18ec8465277822a050a837d06f0aed49d61c190fc8917122c06c527383ca0e92938c6290b8d3ed67da8662a4df0594278526d8c8e0e2c33e526b8266499267fccff205149a67799028a4cf0e247cc8ee9205149967cb8f0f1f3148de91b87caa4c712cc019526189f62f2a92fcef50cf94976331921b8f6a1c543b3921aa4b7185c26152599f2a199292bc7171de1495609988d2a4a713e45d852518b9e1ed2927c4b30c5d493609988bea49703b43af524987523e743304f23893a3c8a923c4fb098d49168488ef31f21490e3e28662a48314dc2b5523f86060b12791c1331e4548f62ec85aa9e4718fc79151b1a3623a5291dc3ed2473091c2d652378f6e3e6291aca0d02663052919c1cf01b148c67718ef0a45f04cc464522d848216b2915c3891ef548a612085aea44f09042d5522583de06c2911c081030d48860f78ba8978313ec27a8bc0a43f13e44a0521d871e3e3467fcfa30cf915962b285610ace33fa90dcf0b0985486631d864114a5159667e85651b09485e27d8a84a42b13ec47a447b81ce11ea3adc4650eb53c7e3238f1ea063037c8184f8181ce3e0203cc0e700f10266074809880eb039c03a521381da0bf2888c06722210cfe073833e8f7f072c3df457988d215e27cfc2d71f3d0ebe07e83aea38b01048e251598a4a45628b0c63522c1445e234911697af174c5eb4197821a065a83ec03f20f90a46169829096d703ac5b547c781d21f1a908c4610f8515160e68544a3e3076c8f841a783b6069a8eed14123b9474601f91d0a41f0e2c780520d81ea029a801c1d52005) (ReplayFast.packedGroup 6 0x3b9a853c4a7214d3c8627d8f20a39f450429391af80b613328d4c38f06260dca767c2a901c23b3a054c0530151462608a81190a3145a616b82529eb316e416b8f58a24b11a49054f079d220e0c78350cf8a561352846d18922a5419e8b48572835b06b466b81af192106b60d681a9192541566ed8e05035638227abc4691ead408e234820f1eaf0edc7ab501d842a11a47ab46ed80820aa437691c4a0371b9c3864ff7821a055a7e1c58126723fe27d6c22305353e867e182f69e2b0b5c3c74ee782264152746c3bb08c21002743c0c101aa124a712c01d1c4939b618983749cd7076c0cf4e3583be05c237ec211053e1bf2712c02f07e924866e88dc31b8a372c8338dcc91b306f47d0815491af03ac81148d582364cda456c5b723061be43cd85d4914f4224200889b8022225600b8f2c912724840f788c68ad311ac22f85688c0f11ac303433d80ca019c19e44a38d921a3c2519330911f10ac842416f822605ba446c0e51cd63f92444ced70d3646fa442c49d1e1a16547ca488180ba3ffc124487f80ba0922341c6830f4521f627c908c90f704fc2684871883617fc14785f290d7449433f48698c5a189c276486791b213ec46a478191ae237a2a0c54103321b443c048658bfe3a7a431c5812479218625984ee90bf0174999485d888e433a421c4f726d63c2241ac647263d20c61659202905b191c7738f00905303b423e40198772012400c482780c63d1a40cc0ed05f211f4408c7630e2120262339034900303ec03581e11fed1ffe04882e501b11fee23083bb07fd1fe608481bb03311fc608d81a68d8300e436047ef8396406a3f3c3b7097e0f2a3f2c0f508da111c053802108651f862f090928fbb17843edc581244d1f4e2c085f08fa33eb439c46578a4647e2329cf972276437231cc5991eb9126620a84110ba211e433084990ad908368d787c880c301849bb86510fb6226c036806b041a18e40c387e48c730184011801b06d2050a030c06126ee226c06880cd0c7213e427d865310c6218442e90ff206e156442f90d107c617e443246539136018431c84f911024ddc106889b00c218e427d80d1019a008c00d865921fe1564329814323ba1f82329d0ff0a5e01b403580230036061c0a590d10cae194c417903707c620c232bc873206e21f2329c06f00d60e2c907918d23721f3c17885d10e7e0a343f8822925c118e69bb889b235218e2327cef51f2d18e641393770c720184408820d0c9e224c44d80d1019a01b4453855b1c4a137472f464f8cb2210c45b925710e204cc442439ba3124ca2030c39b26ee018432780d109ae03342ad87db116e226c31c806f00da3a347368e350cae1f343c692b910210e6e9bb80610c72193c3ed80d1019e033403788930cb2195442188ad116e0e6c1c58e7b1cd216f43068e868c9f4ddc03086391136033c066806f0a5e1f448e786530c9e19441cd887b111e22541c58e7b1cd2199c2dc8e848fa3018444d84d7114e0da444d84d70fc918e644d88670fb6194431c4061a6ee01843ee852f113643fc31cc8630a6e21a2030c7dd0a5e226c31c86230c4a206433187b50e2a1d9c03087d326e61f9c29887d1253621ac114887f23c60f1c2d085ad11191f9e03087dd113620643f387d30c724ddc036806b1e2a20da3f3c7e70a6a1fba3e9c6591111018640c87dd1136018429185250c72198c3da87670fa64a5c44147d38a5e188c03687ff0ff21fec27888011dae0f1c1e492c1101106ce1c188a880c3018444d81ef0fa6226c3ee88190c7201840f781b3061a4514093901c903701b403581868367226c29781b30a6e204a0d9c1b30fa301b4278883480c301843ee41b38cb22002030c6391136198c3de873f07521eec3c6856f01da01841d282cd039a1174312852f0f6a1b643e8851903121d7c406844303651f4604287d090331f7440c88288fe33be43f848198a5e226c036853709e2206a3eec7dd06b218e433187b31d3220644168829241e205a416c819113618e433187bb0f1a4ae43ee937700da01ac10687f5030e0c3495e48198fba4ddc31c806d00d620644168f15861a083478a91448fbb226c9bb86390fba198c3dd878d25721f4a959c469041e3d5a8f2c41b0bdd3eb639488a8913f064c7d6487582663bc2435c86b0e4a21d444f92b309a12206435862501a202fc03588810e4a21d48f2889f90d60f8c44f48a9861e0dd244fc5f9111921f61f1887d0bf222a2271c49d09c5195e31c867f0cf60ccc2de88430cae22b2444c89b113e14dc29a88888fcb1fbc29b87e4914f22dc29b889290f720d429b884490e3194406880cd10e240dc87f887b0ab243441f185f9114d20e629584cc906320c42fc8838a6f3052c0c3537786ca1faa9bac133098d4dce29790fea6e301b4277536f861e1a4a834c03b0d1241a29b6c5230ced4dae86187b48d2b083c34a91fa813300fc04c407588b601d2909c2cf2425471607091c4a0fb037c83e53498a424d227a6c0651e993bf60dd8efca0270b448094f578b7a3d5c8c05369837a4cc287dc0751d8a1ebc00a800521f54d9e293857aa6cb04cc7cb536381fe3e229b0cf191dcb3b947cb5099a132198296fc2e32215456e96f93288f8b1f148ad535f8a6a3c029aecda91c8e38f48d38e20a6b702340498452a6b3023c049851ca6af059c2775355a646)) (q (ReplayFast.packedGroup 6 0x100c69180b9002e093a19aca030c6618d46b28d71097e1f9c2fc8bb4835b011c0d683350c6a18cc1f8844d088a10d403b86a10d461d243578c9123a232920d6c6350c660fc421a8335035a433423d8d7e835b19c40d68450866b186c31a86370c3e05f42778bb114fa04cc4e741ad824e19c430d866b0c6218d431b861f030e15ec53d8bbd13aa0cd427484fb0fe206b44e64335976604cc4e8409b80e60cd404d8c750c6618c45018c8b0bca16c413a828718ee31ec165820f049e1be43a98c7f2402320204dc33518ea01cc31986311406322c2f285b10c6a0fc421a8275050e31dc63d82cb041e093c37886f90d5e1d4c8e28c6b00ae026c6404335940602b61408c8a813718cc31a9201080631fc1da83f6808f280c31986310c6a001c01c803f008e01146458c7f18d631d42f290cd04d609f42d88c81190631dc63d846105961ae420240738102026c4f0828100e600e40228c7480e702044a08127030e44cc04d89e104ea0a0414380ad00e61044319863500ae36ac1fc8d7f066a159c6b58c85271a3fbc03b43358102250409381872266026c4f0827505020a1c0568073082236ac338866b0af618cc62685f917d107ce604856519ba33ea039c0f5081201cc02381f280e731fc67a8d231a7e357c07182cb224a01cc6b38fb31a9d07ce25f81f3190233dc03b80e30d461b043a28015079617e41e741f3897e03d41db81f3086a111c1e58cdb0e8601dc3a487fb190507ce19a807718e631dc63a8c7b041e3d5c0748c8d1f6611c463e8495037e0e842af81f309fa1dcc37443358d421a9c3a48771206a13f422b855f092902b604081271282026c4f08287050209d41ac8187226602b407a840918e233dc67a8cf119de31cc67684bf008e0394165820f1eae417403b8d030d421a9c7d987490ee233cc40484fd0a020cd424c4c718352336421a851318e1336e35086a30e921d1466d8d5f0ff6358266dc4bf0fce0f2c1dc8d6898e333846388ce3008e1f9c8c8807699b303d433991ff014e0a7415e80350a26338466d8cd9041e339403b8c7099cb1a8435487490e1e3e043fd8ce50bd63d5c67540ad810225041ac809b13c21774140828704ea18cc33986350822015c6bf81a91b56420c05683f90186031414e82bd076a3ab401c80770d421aa43a4870f271a3e066a08ce305f6438c6a84ead98ee31d464092b30c1a32326d5cd7f086a112423d8c7b190a320c6408dab0ace116c75687fa88f700e403b86a10e923e043fd8d6b0ace116423d4f819ad235d42b3845b08f535fe02b86330c6a33dc639803900ee1a843a487fb271a335c67c4cdd8ac6159c6bf4cd788920fe24f0c08101df105420b80ef0c971134841409b8102250450189e1007201dc32586a10e92026c6bd87fb1ae1026e50180811282278401c80770d461abc35087490c960a04143809b192206bc652ccf70ff633e204dc0390c6a026c25f89e28137329464880dd0135324665187fb1941026e04d86f71921329668887fb1949324669f8d4308121fec21c8d6a93c319cc6458c7318d60a0414381af18ea0b1463d82a912e9192e040812712820d640c3864b13c206b46484ca59942343c37b8d40992300e403b86a30d5e324465049e18c36187c4f0464b9282049c0408359030e186c30f864b13c343943f884e88c9725040d6803900ee1a8c50186af13c2192c25f8c911952327c649840903763e046524c918072037482f90f693c3335c6748c9105020a1c83e8cd905523372325c03900ee1a9c3b886a31e661a843a48a030c6618d431b850123f2260c4f081370c82198400a810b0f66100c2bf864a956718cc318863715654e363fd83b5077e0ffc22d8d74a71707249985389810210424a0c9410c36187c0be84ee977319c43358a8583f615342bb49d58c6218d431b8bb9150a04cc4ea53878c8242629c2c28b030d280e50193850c6e2a0c09989d2a70b18d45db4a03928217445018aaf27022ff29c1c54b22d54e06319937d92ce174c4b5537189f625825fec63112d92abe9b886330c3a186c31a861f0b8e173427784e904c20bb40ef847702d644cc00e802f01b201fc20b841509160fe2501c5d10c3a186c9be8a0304be1732501c63117fa318c319863727024e0c557813314054e0e9c0863725f604cc5054bfd97fa174c9c093830c6628129c1c6330c6e04cc558537d92824df45fe53818c6618d49bfcc0f0ba6304a9bec5d101024dc430d86350c3e13bc274841702ca058c8998ea106ca4df44ff84fb13c54df6297814f0c6e4df427d813315554df631a863715ea2e2c5498c17061a0e2c416537b8c36187c274846f082d2ace5598133140d4dc630d861f26e12ff63188a0d0c6218d431b8c1502662ae24a0c9410c6e2a6c09989ee928318d45fe40ef81ea03bc20b48eb8ce219ac24781fd0af5231e31a863711d6231c0998940a5230e0c74883a3051e4a429bbd08526e747dc28b536d81ca3dd29b5c127216d4d5629583e909994cde9aa8032a5bf11dc96f531f851a02041b54da380c6368a6d5c0e51b550c4618883229b5703a40768daa9b4701940348da29b43070c0dd8da0a57b0b2405d4f5587420b347aa4fa19f423dd291ec16509dd482e31a936ca40714d48ce4edd8c7e14c476e51f9918a0d644cc517d8772107c8be83cca3bb129c85b84cd00b6) (ReplayFast.packedGroup 6 0x37441a590e49e6b3cd47f240f9820237640b08dd501fa371c07c8d91037a022403181011bb2036c87d84e11eea37743508f7f0f1e273c16a8dd1205a3782846c3ab1f713f56164829f1faa3e82782c4d709c23c127d7c1cb038e07046e18dc51b8e3ebc7bbcf771b2141f61758c8f005a048483e862f249e1954131507d805a0bac2e1834504c541ce3a483451d1e37542d884049f9311747e4506384ce3722118c06b0de21bd47b686eb1d8a05640ab8333000a04348778dd1011e09fc0ec90f31b9203646e682e10462373a82fc27f1b91415600a801702ae1b2c12747518e9e1d447628f2f02ae004c127503b80d603e406c501d9bba38dc6ee874902ba036c1ff801100123f941a483471efe372c8888dd0939f02241698f6682bb05f40ae8dd902c3116c6ea415d82ca05740b0901d01f6273a80ec16100da0cc40bf8d910692372c6ea80b30172115c23084691bae378404980d905d2373410a8fff849a3f7679a8fbc9f670d246e54fa79f8e43aa7c7c3491b853e061a58dca9eaf077c0b6417b841e0b2c22d806901da11dc23a8ddd1bae022c0bd8dc703823d9c7b28f5682f7022c22d806902f61d447b28f2f1ece09340e581c70662370c7d78dc482f70eec0bd84010b72377a7bbcdcf01da00ec7f286a10e921d546f0847708ea37746eb8f579c6e1fea798c03b21013c160b98dc28fe3119c3f88ddc82f70eec23087fb080205ec6f085bd04ee372a0bdc4d71e0a3cac6e181d102f53cae26e8dda82f703dc0bd816d11aa05c48b3801d1b8a0cc417182ef05d20bb48f98dcf1ba237346e58dd901da08547984f0588ee3aae71b8ddc9cfb039c7f24561a26603dc035845b00d23c1400880170776375c7958e7d08ea3d5c2dc8dcb05da03640dc81d503a637746e885611d563ba27abc0f700d6116c20284d709ba13646e18ddd03a205ec46a916725be3af46e282ed1b9e37440e28dcb01da4612782cf051e5737842bc8ee89e0b03dc22d8e7d08020ffc2dc84d709ba13646e58dc31bba0bb40e8817b08ee459a73ed13301ee01ac22d87511eca3cbc3b08f05050a373c73e8eac9e0b3d943b0845b08ee37742b08ead1dd30a146e74ead81da11fa73ec5611bba075406c82c705d20bb46e68dcb042a16e41274e6b853e0be23ccc5b50e86439c3cc85d49c6f13646ed470585aa0a4c38286049b6f019c35e8f2d0eba005c2104db3811246ea6d8cdcd21c637123cfc79f1b5703b46cbc2d922491e9614f87a490030784237806b01f643cc1778ebd012640ea3f8c46108b6375c6ec809310011e7e13f8d908007000c00790628f2f3f746e14707a05a37440e281c91b8a1fc46e14579859e16d422d85790f3e18122bcc2cf01da15e417c85b50f2e17ec2ea4579859e15e438347559b9e0b3c07691251b96099c6e78d971bbe0b3c0768dc900763f9435085798eaa15e26cbc2cf01da44946cac2751b950e4e1c98dc71e7605f408d8dc5038a3ddc6e84393837206ec0df8dc51ba24cd46ca8dcb05d60d941c94d95a1ca3e3c6e68dd5266a05fc6c884d71b2a3784177839c9b2b407488b800920ed364e8c08dd49aff16f41db8469080d08c6108829f04623e9c6b5d0b1115135869908938918b231446484fb11a12c5658a8ba507062d82595cd0315be0e3c5954d0387160e245654ceba67a28741c18a22921323ec98b892a91f723ec4844ce5a6264b62671cc7b074231f24e0c4fb14e613ec09989c0945b2e344e3813314ed237e2fc8a2c90cf219c46f4b5196a22532670c0e51f753376762801899b703a48354cd9837a13740ac4cd788b6159c23f4ca59ae216f46974c9181ba44aa638c05302952ed602b86330c6a2ed25dec05b02952ed61df8cd6976718cc31a801f1ffd2ec65d885b70b7235ca5d8cd310b6a34925c9c04718d914460ed8511034523ee99588fa96a3495447b48cb893e3c1428440cb8ab2032c06c48c3919617e44614aaf87164b2253ecaf9169a0e0c5c74a0396a22c041c18b9293c307bc78c49d58c8239f24e7d073030d130e24e84f70985273674a8ee91d21250604680911c6d215642a9054919b14ac1f4935a918f0f8c83047e78a4e42f23e8d08d241d032e06580c70126023c79547938c4e18ac2e34771861e456a280c461229d063e0c5818f0d690a9628082a51b260a7c6cb42a585420a946d947439b92167c6e946e98ab6148428e46c1812602442fa46b9835607d22d1c66d0f4514066ca8db1055236da27ec52b07d2473485a44bd805e12d48428e6b0a2d12660488093205511ee1f7923881e70b0c07980a687ef0e2497a9328876b0e243e89328866b4bec558425181ce03946a24217841e085c190409b841e0942039c6411ee24a6a023c047013601ca0d6c61b0c3e15440b484ec8137280c02388c7013618d40998948813718d431b863311e218c446288d1118222e425f84bd013623342bf863d0cc246b43da831f0f26168a04dc5dd155d01ee338866b27060362039c63711e5011e1b28a03008e01cc03d809b0c6a18cc1fb83bf05160a140c2827302fe35c46bd8d4b1a0234bc66a808b08c20b2c951409b808e280c04d828b1ac9026e0398635097e2eda023c073013606b402386330c6201dc35086a30e923cfc3a283350bca09d414082870b620ed46928d0f1a820fc610783cf8596093a1dad201080a)))) (q (q (q (ReplayFast.packedGroup 6 0x371c87c910b0ea909960168c8f058e3f9c7fe8de104ca098c8588dc3023a047c2e150b19baa02d408290b121d73cac0ab50b1858e00b47f3826504c616c46ea80b90d9e1d4c7958404a077376407d8f319f7a3642132cfe704da373c16690b084bf375413182650b62097c6e48f311b213ff67f382cf1ff53b1e0ad8ec70ff5170e2e1934a9fcf372c79ec2cb1b9e0b5c6e882c700263cf27e4c1cd07263e061a38dd09d5707047e44e8780ca019c7c08dc299b311a46ea400d839201940eb86a1001a1e3c16b82cd1ff6372a66bc03b04ca3722513c5b90516377a400cdcb041e37548c086f90ea6445c75582311bb2376c0eb8dcb1baa083c8c086f90ec6095466b8dc68f830b8c7c4479981c63f923a1c5ff050e172a24bc6f91e7e1d4c3508401001201da12fc289256d094e0448ffc846303ec2378dd504aa371c03580130516377c89980d9050a373c074823110020bb41748dd11b9637340df83a10b723dac37a86e703f2157c24b42319bbe37546f085b51b9e01ac07d80132266036416382310ffe09a412f8dcd057e372414f8a268463377c6ea8de10b6a11a412a8dc71b9e03a46e585cb114e24d40de817f1b850776797917283af039c075903a8027004c6ea41718bd6375a027cfe500121002009c0131bb2116c0278dc303ae371404381b90f32372c03381d11b8e03ac0ee8dd105ae3d9c7b281df1bba03540698ddb09b2101488b85b10c1a3782027cddb0026376422d87991b9613740278dc702e2073c0e98d911b8a374407387c0809f004c6ec80eb009e1b3c3b18cd6809f1e646e58cd9229e43aa009c04f1b9e004c1428d90809f3f9c6ef80131b2209546e387991b9606e416580e9009e102c6ed8dd51ba616e41db88a704a6119c37c8ddd0ea6077c20184dd1b85013e118804e81070ccc8fd404f81aa030424b8e870a521e646e582cb1fce377c0098d911d4e020c02787430b5e00d46e4820f217a093c37886eb04660a7c6e684530bd6172c62d42318f32372c0098d911fce377c13f8dc9041e09546e380e90596019c0dc80d5018205fc6ed8dc321de1c2c3e38dd103b207846e28ddd010e136c7b3823104a63752877c7991b960b2c7c1824f217b16e46ea4fe780263e7e1458d90802737540098dd103b2371404381d31b8e038c0f08ddd03ba370c8778f9f1bbe1e646e581b908ce13848ec8fe71d8a373c3538f752309004e7cf8ddf002642f46e181d11b8e038c0ef8ddd03720e848ad81f90ac6376a8add0bd1b8607446e380e303ae371404381df1bba1e646e582d700ce06e437091670f1d42f63cc8dcb06660b5c7cf8ddf22ee42f46e380e3238e41748ad518584fa37228bbc6cd1e5e1e646e583331f3e377c0dc91a723f603948adcdc904fa373a7cfc7991b96456c0718dc703a2073c0e98dc31b8a374419990bd1f3e3b1400386a700ed456e8ad87991b9606e46ea85b9114e0b5c6e8914f1e6e3ef28adc0b322b637748b3c4671ba9456e3cc8dcb0372077c0f08dc3234e3742129c0b90f32372c2dc846704a637740ef81e11b8643ae1998dd08f333fec3cc906381d2039481dcdc704aa36423ccd03b037209cc1338d911b92018c87590630d523774387915b1ba20b348898dd70f32370c0e88dc7074241e48958dcd0bd637823ccc27322b6418c6ee903b0d8a1e646e381cf21de47646ea515ba0761b146ea914f837207740ec81e11b8643bc8eb8ddca0771a84875903aa2570b3c17e50eb9ff6438e0728fbca17b07440e78dc31e823712858c3451ba1418e0f081d50f32371a3c1c7830e9d41662708404a07709cc6c84ffb84da373a7acc2751bbd3b366c88dd107420b3407182671b9200ec7d0829f1b9a3a3c6ea85b10bd642046eb47999b22038c6e8826d1b9e1f1c38582671efe3dd46e440f9817202c4163806f22660eec3cc85b11d1e098c8f58dcd005a3724164803b1b9e3f94350874907fe135c4908dc309c203e475e8ddc924307740b947998162420401d90628de703f4800456184e2373a13bcdd3076e1e62137c26f04ee373c2bc8dde84ab09cc0b8cddb04aa372c1458ddf226603dc0358ecd1ba615846ec84711baa0edc0b88dcd22ba0ba46e8907f200237746e1846706663d620b8cdcb0516377c6ea85b904aa15846ec8ecd1ba644cc07b806b1242034c1778dd1030a3fec7b58dc30df21d4c90084d709b205c446a8ddd0662371482c839f0de53fee1998f510df21d4c26e920092430a3c2389363200224822b0c28b0ac2377a490c1d3039e248212ac2551d9b06146ed828b1bbe3a9c6ec85618ac2375212ac28b1bbe372c6f0827f1b921d0c4564013850e373a007c1c900ca0ccc0078f671efa3e0c0098254801f0034007918e9cd703b416382eb05ce372c6e6879f1b923dac7668e6a8f530b1c16f82e11b96374410a833304aa1b2c8bb40bd9b860d2c6e840159baa036c06280c1018602f400a8d9101f603dc81d8dd91b8e373c164829f05f21c443b18cd71bb5005606d803b1fca1a8435480150e1e373c19fc2c91cd500560808dd902c203f46e381011bb2036c06280c10d8a1d2401d85b10112323c6ea833f0f5239f426b80150d4e1b9c85880b505a60b546e88de10b86171485e8dc309c205546ee83311f72156c1cf8ffaa17b0d2c0b9811d264942c60318b730f1e370c0dd81bf1b8a) (ReplayFast.packedGroup 6 0x41400980d705de0ba46e88dcd06660dbc12f86e90336119c2818ddd10c21572138c1251b96013c6e181c31baa09942de846904e20d346e7906306320ccc2838dd0869b09c46ea81251b9616f40278dc305ba373479587a884e337540928dcb0b7a013c6e1801304e20d3483182611b9e147e199904b1ba10d366ea8469024a372c0278dc30386021c03282650d763cbc28f8dcf069a46046c88007800e3d1a28fc04f1b8604946e58dd508d2070c132808700ca1aec79785bd04f2460c6e443199baa11a40278dc30386099404381251b9616f47a742719baa11a40928dcb0b7a013c6e181c3010e09941988f4f04c337540278dc3020a008c014801301b6075c06c8dd908de11b46ee87bf1bad04966ea804f1b8604140118029005a004c130812501b6075c8318dd91b9e0b7c7ef87c11ff2098c2368de11bba0cc41388dd71bbe16d43df412583120984092804f1b86070c0438dd504ca0c646f0827504e6377c6c885b50d210c66043804f1b86070c132818904c204946ea8105005a0bb413183310da504966ea804f004600a4016801308ae11a42338de11bba0bb413180d90632049425b84b325a509860c4804f04c209d428f426184c237640c485e705d61bc40278dc30386375408280230052004c23880d920761a8436290ea84c309841368dcf0312179c17586f10b62013c6e181c3010e3754032826508b61d2c35d86bd1bc21c3c3a9905905fa37741cf8fb88de3013c83185451b9e09c428f45e78bce3d62374cdd5009e370c04381c3020a0994369cf2b1ef9179e0c48dd5009e370c01180290026174428f82ed0a8a179c22b845b01b2376487c903b020203ec6e386a11b9e1b147a083311d99179e02781890ba2147c17685450b62013c6e181c3010e375413282730d22364228fd3530f26171c31481248a0f0b841738dcf1b9a418c6d944e784e6372a243c04f1b86008c0148013207e04046e88fdf0666372a1d7c2651d1e3734044882685133f94003824c8007000c7a7427b8d9645ca134c26d1b95097e3698f83042a046e199824c809f3754027825f1bc20bb46e5826905d2373410a826505c6373c12785b91bbe0bbc6e88f510662046c6e2836f20c60a046e482bf053e33ac37e4269809e097c6f082ed1b96046c6e282ef1ba20ba46e6836f042a099444a425f84d21bc4027825f1b9e0b7c6e582dd04f509a608d8dc5009e097c6e782e11ba20b746e6836f05be372c10a82650dd1097e6ea82891b9609a46c880630236371402782eb1ba2418c12f80c3010e099400984690d761c3c1d7839f07423fac6e343afa0c644aa134c11b1b8a013c1448dcb05d637441728dcd06de374412a8dc70742418c37e82691b910d3683185bd2332417a144ccd920c6097c033811b1b8a021c132878284f7373410a8d9284bf013c061811b1b8a09940118029015e071c0dd81c51bba371c6e88ebd04aa0bac6f08d911b9644946ea404f9baa013c6f080290046004c13d80d901b6097c6e5811b1b8a09942de84690512371c0dd88a68513036c08fc255224a3642027c27b0c1a323c009811d023e013c6e882891bae16c41a68dd48513179c144862e869b00a4011801304f6036406d825f1b96046c6e2826508c2229c0dd8dc704aa1a2c6c84289869a0e7213dc4e7009e374412f8dcb0236371408f81d70a8a37646f0846f08da37546ee851f1bae16f4283827b1b2203940718dcf1b8e376c26c8743183a2f140af8487075d09ee6e281d71bb211b46eb846f1bba141c6f082551b8e03a46e7827b0512172a13dc2551b8e03a46e78dcb03ae37646ea85bd13ee07b413d8c3b1b92121c40044e7809e374427383470725139e08d8dc5010e099422b825f1b96019c35e875d09ce378422b808704ca019c3c1c6bb0f0a37542de860489cf115c23b84751baa37743c18dd6809f097c6e58067023637140438265038a013c2a284e708ae11dc23a86bd1baa37746eb875d0f07141c3e144e7809e151408d8dc5038a097c6e58087023e04741328013191e1e0c2d88dd51fce373427385eb1bba375c23385071b6d3f9e132821506de3dac44ac6f10dd33db414a44e78bd217ac31786550dd2139c2ae47838c1a013a303c5eb1b99151601180290026036c0eb80d908e23762027c11b1b8a097c6e580230052004c6f0804f01b6075c06c8dd908de11b46ea8ddd1bae141c71b91190f061512027cde1023637140e2825f1b96019c043826519b23d9c7b2804f09ae37542de8895080d013e08d8dc5010e09940e2825f1b96019c66c86bb0f0a013c6ee86070b7a3752303c67904ca181a027ccd91baa097c6e585bd00ce046c6e2808704ca07147b38f7f1eca3f9c71a817f009e36427f3c25f1b9616f408d8dc5010e09940e291c284bf0d2412f474b88d209bc6c8875504e21a442da8dde84bf3754647811f023a00b413185c31bc216c408d8dc504ca3f9c1398d910e9642c40e38ddd08e611bc6eb8dd904be1d523a5c46903ae3764236846f1bae37741dd85070e961002858cc8f0b8609cc6c88de108d216c404386909fcf323c08f811d005a098c2e18de1004600a400980d91fce364413780fb1bb13f9e01480230026036406d8c8f023e047401682630b86378423485b10236371404382651fce1a427fec26b1b913f9e0148023002603640e381bb1bba)) (q (ReplayFast.packedGroup 6 0xbbc1748dd11f8a37320b5c0ff20c611c410582651b9a1a8437d825f02d6372a132c2551e61097e00780131e7e3d441988f3b1b860ccc6e882ef075a404a105c2551b2203fc238809105d240046e18dd51bb613747de8fef0ff605c20b5c01300de1ffc1358dcd21d23722059c2871bbd02c60718dc702fa44cc8318dcf03ae3764009807104c2375406d806d0f8237842da8ff901c6371c37985d1001e05b40b58265041619642748ea10c52171c49a40af9baa370c7958dc32266418c6e781d71bb2004c03882611baa02cc05780b104be37747fc806f1b9616e482a87510801097e6e1807104c23754059827b04be416403785b91b9509ee3a787531d8a1aac8ec800500ed09968318dcf01c60ec46e342619b22418c6e780b305c60b7c16e8de11b9637342db8f6b092e375212fc01301b6075c6ec913320c6373c3e08de101b2375423690e70776375a100c0631d1e47ac6e68dc901120b4c01d8f4682b71bec100815b1b99080623285610116003c83182011d1e0d2c7438dc30f1e070c118d10f1b8908063a485b11baa0eec200415b8ac243a47fe41258382444a027c1010f8100466e38d91016602dc05c804f00de00446e58dcf024a374484683311e71049605980b700de047e8d38dca809f013c009812505c63fe2027c093009d0046008801300de047c6e541259b8e36446e780b3016e04946e5815b1ba20e8476683310402157c46c81f9000a1b947bf879884030cc46e383a1016e115c0098c8f0ab6156410084d71b8a05643668731072237342f4834122bd056e6e38d91024a056c6e54201a3e2013a0adc01300223d0a092c0110026047e3d691c706620e746e8404f9bae11846ea401185da0bbc6e591c71ba1003e0098029004600bc0278dc31baa04946e2800f08ae11a4233846108b637846ee8dd71bb214542198ea923e2371c246848905da0b8c1778dcb1b9e374411891c71b21003e0928dc5009e370c1328105004600a400980111bba09ec007811f1bc20d3423b80d902b6376487c90051b8e44746e7415b801e00446ee826104f608046e58dd5009e370c132815b1b8e06f487d819b144e36420adc00f0022377413082551b22056c0eec7530d563ef20adcdd50402372c0148023023e37840088ddd25be373c12a8d91106216c40278dc304ca019413d800f04c20d3435987fb0e0e375a08fc00f002237746ea82011b9616f4130827b009e370c132819b037a047c6e3400f84f608046e58dd5009e370c132825f02b60a0c6f085bd001e374417082e71b9e37347358f6b1bb21be43a991191afe375c2ab8dd282b7035c13d82011b9600446ee8dd5009e370c08280af03ae418c6ec8dcf090e0b8c16e815b1bc2373436685bd03b90a0e13d82011b96013c6e18265020a0bbc1748dd11b9a07241998ff084bf09ec1008dcb002237740928dc5009e370c13281050a2a375c045825f050637841778dd103923f62141c1251b8a00446ee85151bae140c13d82011b9637542de911a84bf035c13d80111bba013c6e18105015e075c8318dd91b9e121c0ad86c70eae097a138cf9f1bbd09be1418d9084bf04946e28dd50a0614549088dd68403013c6e18dd51e56080416f8dcf20c6013c6e182eb1ba207241728dcd0112099412f4201802237740928dc5024604840278dc304ca04140118029005a004c647826104f609bc6f085c3069a11dc13180d906623df40de81c91b8e374483e855b04020e62137c27104de36446ea826d0ea909ee6ea804f1e56370a137c26f1ba909c60088ddd04c237540278dc3004600a40098dd920fe11bc6e380d9037a03ec6c88f2b1baa09949024261804600a400980db03ae03642378dd8802309c46ea8105009e370c3f786cf0ea609846e581cb09c209941368dcf07fe418c0088f7c84e309846e5804f1b86072c6ea84e104ca0cc41368dcf20c609cc1338d911b9200ec7f286ab075e209c3a985b1234109862038dcf1baa15146f085bd04f6013c6e1801304e20984198851e84f737540278dc3020a0b741708dcd1ba20ccc13d87ee8a8b101c6e7804f1b86072c6ea84e104ca04141718545069a1ada283c5bd0335101e8318271809e370c0e58dd509c209940cd85bd1bc209c41a6c089011605c46e64271809e370c13281cb1baa138412fc1050d6d066e844889b080d049612f8dd1005209c46e7819b0046004c831850701b204946e5804f1baa370c1a6845b0fe243e46c88dc71fae1eb21a6c25f1ba209c46e7819b00263f5c04381251b96013c6e181c304e2373c831834d0b6209947a7425f84e2373c0928dcb009e370c199825e84e309c46f081251b96013c6e181c3010e37541328105004600a400982e30a8a141c06c81011bb2116c88a8f4d1bba0cc4199908d1ba1141e1388de1009e370c0e180871baa0194132845708ea11dc35e8dd71bba1d4c1dd84e107fd0d360278dc3024a372c1a683331ba20cc46e7819b00260e721a6cdcf033604946e58dd5009e370c01180290026097c6e8834d08ae116c3f880d921f236443d68dc6869b373c12f8dd120c609c46f0804f1b86070c0438dd504ca04147be84e1063340b46ee425f8336418c0928dcb0dd237540278dc3004600a4009845708b603646ec80fb21f236448e38dc68337418c1388de1024a372c027818926a6370c0e18dd504ca) (ReplayFast.packedGroup 6 0x6f406d80fb017a3642004c0031b86001c06d80fb1b2237440e4811f1ff6001c06d80fb1b22000c6e18dd10392047c00480031b8637440e480fb1b22018c00380db002e1e3c350809b1ba602bc01a803b1b9202ce10c8007018602fc07d8d91001e098c2d893331bae3d246ea40af8006370c6e881c901f63644031800701b6005c7a3409b81f6364401e800701b603ec7f28d90801337440048017810e37140078013033d002619880031b86072400380db01f636440318f670d92000c6e1800f00263d040cf8dc48007001c00483070136372c00b8f3f00060cc47a88dcd000e00241568dc923f6407c6e8409b8692000e00482691baa005c3a48007001204046ec800309ae036c07d8d9108b6445c3fd8de11bae17ac6e682d10726481200bc6a1002900266ea8dcf0012372c165800309ae005435087491e7e026c067824f002e100a04dc00309ae005435087491b9e00246e582cb01f6001c79f800f1bb2040c22d83ff002e09341988f3a802b03ec6c8800701b63ef2004cdd5000e036c07d8d911fc6000c6e784d7000e036c07d8d910e92099c3fd8ddb1b92375c7ba81610b6210142348de1002a181a001c00f002605cc7d980031baa003c009817302da001c06d80c501f6364400480cf020607f47de86a10ab64072004c0031b9e0b2c07d8d911baa003c009817302da057400380db0d15000e007801302e63e040038dd5001e004c0b9816d02ba0cc406d80fb1b2200246e582d720ba372400185b90135000e00380db01f6364416b80fd1b8e06fc001409b84fa377a004c00f00260d240b940079baa003c009809b016e001c00484d702da05740b9409b815e372c0598dd9019e026c16580fb1b22418c34540cf8b7a033a004c00700da056c23080091bad056e0598dd9013602bc6e582cb20c6066c28380cf8b7205ac6f04009816637640098f530166376404d80af1b960b2c07d8d9120c644946f0816b05d216e46e68f6b0df23cfc3a986a10806002487840078166376404d80af1b960b2c07d8d9120c6004c6e180070b62033c6f0816b08e21744899868b08ce377400885711e56056c6e88ebd0ab646ac8e5415b866645a437a8f3f1d8a1a848b8800521e1033e07d8d91013602bc6e582cb20c64492003c09b015e372c16580fb1b22418c03180cf1bc216f423488ab000e3cb2067c0b31bb2026c0578dcb059603ec6c8906302d616e47a48dd70bd637347ee8f6a8167026c0578dcb059603ec6c89063002636ac0bd845b1bc21a2c2d880b31b9a024417480d900da370c06781710179033e0e4815b1ba102ce0578dcb01f6364404d82cb08b6418c34585b11b5637840bd82150166374417780cf02b6370c82d808f012637146eb83bb04ca1bfc3ac8295032a10820adc1cb0631033e0578dcb0112116c07d8d9101360b2c83180bd80c63f02059c0af1b960854044845b01f6364404d82cb20c6018c7e080fb1b22026c0578dcb0596418c7ff81c91b86026c8318331072502c6387833e815f02bc1728dcd0136418c133906b1b9102be0378013016237647a98dd71baa02c46ec806f002602bc6ee846f22660362057c461011602c46ec806f0136418c07d8d91015e377c0b58de1059e02cc413803b1ff902ce07d8d91039a37440ad8fe2815f026c83180fb1b22004c89980d908e237842da82cf015e3d22058c06f013603ec6c8801304ea377c89980d9016237542bc8de1040211dc23a82631bba375c19880bd1f1e138476387fb000a1d4c3558e7c8163377c6ea85b101f6364404d90630af2378423a81dc815f3f240e58dc28137373c0598269217a03ec6c880b100de372c03680af019e0cc413c8dc9013600ec79a40cf8162075c06780132095075e07d8d9100de372c03680af1ba20b5c12f40b184d2075c6f0913301f6364400982d9016203641308dd508d21a2a058c2d901f6364422b80b10d163752058c0fb1b2202c405741d7a26603ec6c88013009e0b8c6ec80d903ae11d46ea81dd9bae3f3c3a986ab1e6203ee77481dd1bb203ec89982551b8e01ac0098dd504de09c46f0847101b20bb417482ef1b9637346e88f6b1f061c2c83c905e84e337540ee8dd90516377c13f8dc904ee102c139880084df03ec1458ddf226601ac00985b90b6a372c6f082ed1f110776273828b1bbe07746ea82538596116c2dc8ead0ec23d947c1902e83bb09546e385671bb505ee6ea8dcb03ba37240bd8de11b5615e413841dd859601a40eb8457001e004c3cf8de108ea11dc6eb8ddd01160eec0ee88a70d761e3c7b385b91e5e1a847b28ddf07fe3c14198828904dd07760e08dc704aa38dc6c881dd0ff505ee178817b1eed08061788de108ee377403481d708ae08641108dc91b9a0b241298faf017b072c0e680bc82c3099c6e486a90e1e003c13d8dd10402370c1a487a102c206fc6e342018d4209ec6e882671b921aa438786c503920584198815909ba37520b0c0db0186080474781611b9a43e483c8dc684f7030c1338dc901b6004c1a28e8f1faa3732135c00f0026135c26e8dc3069605ca132d0631efe3ef212fcdc303921e5a105c5810b5905c62f5808b1bad05ae6ef8d951bbe02cc6e7816b1b8e418c009806705960a2c1408d911b92083c82e8f7506621a843548f3f0e1e093c10587c70b6237448168fd51bba373409281708417))) (q (q (ReplayFast.packedGroup 6 0x431a2d5cc55244228322d3c6e9004e0fee2578675099a0f6c2d285a707de19bc37a837f01564d641be867323ba13ac3a18e8b06d609d42d78299044e189c27740ab895e194483090b707de3b9c27740278dd2009c337865107f5009e37480270b5602ac3ee8b388b570dfc55c8a9309f62aac9a485470e0d02ae01386e906fa19d433780ab141a30545d4813318d21dc40f281ef268a3152055c37d015613ec37e852f0a8e2e744ff8c57026615ae327919681571f745db40278dd210d4281837d0ad61d640138c1517162d242d5830f0ba2199460b92590f6a1ecc3de92650e523a6439f80aa804f15ac0138b65252a26ca013c75917b21d642b586e90bf210d41be8675053a090443185810b56174418784af0b5a3b54929802704e24ccc01a929524b227145058a0f0c7a0e24933869905923d72055c30f267602ac0e3c1a9265102ae187838926763e948cb81c701551d663ee86e88ad70dfc55c86e906fe1f742b58a928eaf0e2492147559f1a293a2b5c6e906fe160421a837d0cea16ac2e886650f6a1ecc3dd87290ece3a643c682410b5a0f1c260861714ea299455d856b25164cea2b5c52f0a8e1d542b58a6903de25fa3aaca6114e6465c55645ab8b0216ac8658ed28ea328145588c0f252a31723a7c1ef0ee11d2e5958b148dd30df41bf85f90dd21bf42a38a0517422ac462f8c0f189a07bc94b813324ae3174588835d12cd1d0e0308e328e63489484a86f08e0f144c27846e98cde19d486386f50dfa14bc37446fd8cea1bee25790d70a2613aa37ad3490a8e41ba378c38911511ba62fc837f06fa431c09386e9189a2814863812706fe0df45d086f115611bce2c78e8a8de307bc3b88b5e8dd317e45d28b611412314455a81ef1f2e1c6436e878d1e3606da365ce6d06e615843658f6a84e309c428e46d582420692369c6410c762c02326caff0c9a2c7a35ccc21189516be09c813d00650dbe0dd85ae85af149c1b7411b85ae046a0acc1bd02b112f632292a8884f109c25e46b388be20a220ec4610839121e34284868203040482746a58b024b0234ac46d10b91a4626c88088d1706a43fc45e78cba179a325c5232139192625391ce8c3303d4325460f8a4e1352303c45f25d117a607290808bcf18ec5ea4393872624e22e3c5292299108e29284228b871e1c99845af81be1ae22bcc143028e016c868456183863fda2acc0e1236d07660ec90f28a8b14a424483df089d147e39083388a2b3e6c8df4507827a0f94268450187a61332273c65524e113862f092288507178414144978482124e85a862926a91236293857286df429c8a084a706dd121e293929e88e73e74994446583260e2413e445786fa0c0c93f4421a0ce124c2b9440b826606c2203cc490326283a202cc4b03262842201c1c1037e1f121d7cb8f026627221d5c5f50bde0e76174860c872724b427b892e872302247c2436f978215da1a6c4ef02264c021a0c24b1db10cfe1878324863f0bac13143198a5e195a183cefb06710b9e18987aa85c712bc85442e18ece4c143d540ab863e4cec0849029267602ac87442df8afa183c8a585f085bb005c16cc629111d0b0e41687c90f9e1c54394873f1f2e4ca480b933a855b44dc7844295971a0d7448f428987123e4a02ac57f0c92186200ac581002e082c8ac805505660052141c3df0b5d09f6789827b8f921ca43bb8f1c84ef38547098dff1b3a38248e38e0c84e3067c0d281db0a2d09be061906484d70e0c1c78b7484d303a41d0836f0df9099673e845b2049098683b87fa84bf022c2804255a6e61cca127c053241909360788053014d08c65638ada843314d43c4850a840317d4161847522f507766108c5883af4a6c77a926c835f19b422a419b8cde19d4542417b8c7631220b8c02f0042050a0b6c09308e644220b5c4891d6905865f185f9188105762988c3482b730f49728c48823f25b408f894f1289047e27d921e81f70b446d940f9894e4d52067c1331e2e131a05ec3dd219d02de31190a4816b10c42f740b38676136c78040afa3523e3414980ab8daa0662052c3c71085026e0f0855a802f10ac2fa4015814a03d476f40138482218a008c8fb12120e2c1c7890a801f06bc7aa400d86661a52004cbd117ae2f62003c60d08ea17d2002c4470155000e00280111b96000c6e882cd1ff5000e0088dcb04da000c19880111b9603ec6c88009000a001c6e78103059e0b246f08dcd1baa05ac74780f90ba217142f68dd68007000c6e180fb1b22001400380db001e00346e782cd1ba23ef488786a11fb63712006c00d1ba200446e580031b8603ec6c8800701b6003c8878dc519ae3eea006c007020237640088dcb0006370c07d8d91000a02e405a80db19ae3f94350800d233d004679e80048013001400380fd1b9e0b346e882c91b9a0b2c6e580b91baa0054350907304d6376a002c0051baa000c6e1800701f6116c23484671bb243e46f080111bb9001600280031b86070c6e28009001e443a002c0090026372c04d80171b9e000c6e1800701b603ec6c880631e8e00d4002803d00763d346e98dc9066202ca04dc00f010e08c2009c00701b6026c6e78013073e1a9400a40138012001c06180130731026e00480031b86001c06d80fb1b2203f46e381bd1e720cc41d580170112021c6d840178006370c00380fd1b8e) (ReplayFast.packedGroup 6 0x135c14e818f035606ec1b790310dca00fc01b86c90ac2097e12f81790306369212fcdff02fe36720c7c57109ae157c04a8189031e1584711817f02f236b442a90f6831f02540c486c7031e1abc0c1828504fe215472a86f71c9d036e067802506fe0df433a829d23ba1ebc2ab866f05ae15c48a0855f0306036a094c38f1325036e30c84a709ae036c8a1911f072a04a40c785611b4a388c0d590f6831f1b2476286e50d4e0dbc8228dac825303c46d18deb1bc637ec6cc8df71bf2158407184610d92474c4e78df11d1e37ca06dc61923ee38e47268de71b52037c01b8da909ae098472540cf86fa0dfc06d80ce81e307140e18e2c81b719d48a086490286044c2538792819f033c467802506fe19d4337829d028e1e242a6854b034603c403681291c0a386c043806901b615ec42a8e090fca0ad415d82b90c3206ec70e8e0f1c16384c70c846107760b24108804901d2063c38140db80d2068c702806d06fa19d4339829d04de15c44458ebf210e0e6470f80db01fa3674703800308b6384c01b81c5059a1e8c7a584411c3904a60d1837f028e0df40d982770326392c094826f210e193c1cc8e0682530dfc0d9827703261f540d1814706fa19d4337857b10aa1f9415a82bb057203d406c82c71c7239347208e3f1c7603a4022821100d204a447288e903ce04ac12f412980d204cc094891f03ce097a13bc943026623b2078c0250f1215340d1837f028e233c1be86750cde03c480f83992142080c177857b10aa1f942f940f1804a1e242a681a30a960dfc0a380cf119e0df433a86730cde0a7413b857b1116036c07b80f101fa381c3d3864f83660e2432788e4836706cc47147a79c0a37fc7098e1f1b3a000c0e28065059a00dc3d18e1d08823d2c22d8e1a888310d422091791c3109de01281a306fe051c7548855011a1f9415a82bb0572186407a827701b21e9c17685f28f4f1e9c0068e391c42391c71f90471c79003604381a90212388c72b8e611c9e396472880650772011400647a79c12381470a82699c16383c1348e1284ef051c035806f0fae09da067c37d0cea19bc06785770f0f1e1c3cb40cf919e009426b837f0cea19bc14e854d0346033c2bd891b0f5225740c987a70f5e051c5a88e048f5f129c86c47a78aae3a9c30c8e4d1b5221546f3805b028604140898e210f5e1b1c357843f0f4d1ea648d80cf004a15340d188cf1c721e860c9895c819f00942a687a1119e0dfc1be86750ce6222c07880cf12351e8e22184591e95033e2a6826f073215c40d1892b03ca1e8c0a38b511c3e000c9b08c05019e110c1e38eb517c91e8e0f284a70c9245040938ed10f46391c0c987830eb2312a3d1d141024e0e0c9b08b07044b196411247a186fe23da3cfc4a70eb11e5e8338fe88f271d64112865906d51e2633786730cea419c2bb888b0f0f074427843f383ca0fca0cac0e903291e0e1d287390e761c543db909e8ec33c5c3f1419586ea0dcc0ca82112079073e33a86730cde419c2bb81cf11151d7652a8f8d14891bf677186fc8eab465c7d186f08e871bf41c48707a6824cea37eca2d1f2e29da04ec0df01391bee1c18e6c8deb0e241c189a4804f07bc9944025804a1964257923d004d0d0e1a184ee804f009c49e80250cb212bc2778513111d1bce93c86f08b8711ac2e1447388e63c22374cee50815193e099891e89d716042ef9226858726d45a6929716d106ce45e81331221040e5a489b302662992065c38306260b0c90740ab8a8e1bea012c025004e0dfc1be867501562eac5fb8b1d095e43144478c1718ae283c5b38abb031207bc09981b3212a06c2055c4af01562cb45c18ae1071e223c85481890a5e3e347d18f00815702ac29786fa815702ac3e487150e52032c215810287f74da407482cb052f3d84366410395da2f744ec88751511032e257851d20e206240658a6516922b3c4d98b5b02664aba065c6f10ea902ae9078aed159e0e2433f86810856190c2ff907b162d0096257867506fe1d641fd80ab22de19d421384af26b20dfc1be866f06d642dc32784cd0dea477412a81830302009411a8449088a13ac2a880cb02060afc14b80d88af3028c0a143fb86fe1d0a055c6750e0e431c093866f0dea41841f283d30dfa1e8c055802706fe0df42bc864f004a009c257867526b20dfc1be867307f61d743748b4713562c8c5a092af0de62b0a374c0270eba0df43748b7f13ae2fc43b881ef17cd1ba67cb87131d32009401384af0cea4d641be86730b1e0a6474585f10dd217fc2ce8bf70c7619f492f838f15ad1d761bf837d151a26045358a59150e18ec0f783f70b1e0a649974579a18e049c2bc91890a5e0fec473893f121e3e5c3898e99232e2472383c0ab0cea4ad4257825504e2389426946fd804e0dfc1be86750cde174425790c70dea049c3a1875907f61bf438347598ca21d3e8ee84ee8e87431c2578659223e13bc08985788e0f2e1c535926516451bf637e8a8d1302291c52c8a87071207bc9c346fd8dd22d1c5a08ac3255e26aa374c30f24ca3c443208aee87f72a2c4ed8b45170a2fac3a78bf8815719d41bf866f21a20f6c05590b70c9e0fec61340ab8cea0dfc055837d0ce6431c2bc8581263a0daa065c301060a032a327c4af26b242dc37a85af00c301843f440278dd2009c3ed45a7a1060afa013c0270b4e)) (q (ReplayFast.packedGroup 6 0x23444ad8193093e459437842d79172036c47642d38c9245040a1811304490ae61ac8916856f160c1584291894e1d3a134cb430bf22d7a0e8c16909e101c61be807103a209a415c866f0ce619d41bf80250f3e4504093864905220c8c389871b1ef21ef416982d7056e271a16bc3230e361ef438c86dd0e261dd47cc89c917363c640c981e50aee14bc28586111e210b4e5988f99165d0ae6185830d061e458455f42b797322eb40c988a926260ac698e911f02850a46038837d05222dc481b8ba1052b17e45c142918ba2489c134d1330b1e01c431187e90f5e0f0c8a0864904d200ca137c17b1e2109a608991aa83a30dfc1be8a7481cf13c42bb817d03a21e5a038c0e70cea19bc2bb837d00e21e1a12fc19302661ba20fbc1930266380a038c0e70cea19bc03841918c1641ea073c02506fe0df429780e70322248a0d5d2dd16d9064648f88bf0322242a0cbd2dd1641064624f819682cb064c0fb40e786fa2eac1be8025172e06440b2865901ce126c27740e781ce0dfc0c8835d0a5e0df40d58b8d14da26ec31d830f0326142c3bc877d0ef61e7439787cd0afa42448ce823f851e4cba0d5c0e706fe0df429789c5032f29d40c981aa83230094297837f06fa06441b4819683fb064c24f81f7a5ae3e5a0e1c193093e063a0cbc37f06fa0a7407389c503862b740cb8ad883870e3c0e18b8d01b62e220e1c647071e065c538867f026608320d5c50b026642bc3bc4197893e064c28587790efa3b8c36f872f1f1a1d7484888a915c60c3c099909705a618ec192879d008218e20c8cae513922cc453c8b9b171e0ebc24f81930a1648c43bc418fa2ca39b20c6cabf10ea2952073c37d1659036e0c9827c819f028c1f0816a80eb0a5453b8b99145a1d82006c00d06b2033a01fc37f0205003606786750cde00342bd81fd03ca15cc2a5852f004a066c0d184d706fe0df41ca818102fa06148a0803f01b6039c7028d9d1bfe387c2b08ec500ea386a073c0e70fa203c6521899102662b12073ca67136a04cc5a640db8a5e135c06d80e701be0e0c7238e811c5a36f42b08ec500ea39ea073c3892652391c7408e2d1b7a1ce439b8087021203c407387291d321a0433f845f0c261adc16a837281bf294c4d2813315f1036e7028e1502520e241c18193160d00fe0d180db007e037c4c98a4515ba2b64099876081bf0e3c7238e811c2a36f401c80e7071e0c4c7e6882c81b7068c59289a71092212c52a8b29026603647028d9d1bfe387c46582c70322063487a403f973629e45c783af0ec100660948ff4801b033c1ac8025019e066c0d1800d00320ae46f382b71c7601042af837d053a0e54723803f1c7206fc81880df10aa05e40c1826d26b900fe067837d007d00660678359019e00940cd81a3001a39042af837d072a391c00c932d007f400c01f401989ae0a7416680191c7206040be81851c0a38846d491ed1e6e4e2a00cc1bf0031023611a823f00650036067866f0cea0034038c577007f05f4278401981d20bdc80d81f8801b00fc2b8854b0a9a021c06d80cf0abe00941bf800d00c600640388deb1c121f9415a82bb057231c430c8e611ca6393c72a81051cb2084401d8fb726d901c62af80cf0a9a152c2b8803f001a006426b81bb01c6063c0388de30ac21b343648ec51e5e1b9435381f9011a37d415b8f751bdd02361be936d074237bc6fb82b104ce0e546f990331be101c62b880cf001a01c401f855f0a9a152c00c818f030e018c06d802509ae0dfc1be829d011a1f9415a82bb057231c430c80f50046041406c82c70356065c7b98063010e38b473f8e711cca39e42b083b9042200ec81041ab810e39bc7318e771cea38ac1088cdd0ac1065e07181bb074207e47d086e51c4e1b242b0418f86fa05940bc83950006385415a82bb057209a200cc071004a0df409381090072061c036816522660e540c780e30032404437241298dea04a44e4418f810e397472b81c51bd6018c3f282b505760ae430c80f501b20b1c7308e531c9e395472c83b908c2084407286b4803306ec0d480e303e9003601f8571019e157c26b81ab003200347628561031d00662af80cf0ae200fc0d58109010e009426b837d0dca1b8c37086c90da2158400c81a9032e05940bf83951b3236f415a90411b71065e6d28de30fca0aec30c8e311c4e38bc1dc80450d1209cc714400d8abe033c2b8803f035600340c7c019037606a40fa80e9031e05fc6f182b91c5500666d6817f1c4500363808109024e00fc2b8854d010e033c2af802509ae0df4032814f0386061c12f826f0fca0aec15c861906b209cc1ca800d032e07dc7308e4f003239620fbc1f503ee03a437a8e7284df06241be829d1bd621540fa80e91bea0abc6f982911f5237da12fc1c3024e06242af825f1bd621540fa80e91bea0abc15b8df3042237ba12fc127029e061c0e1855f06fa1f9415a82bb057218641ac8273072a003412f8e4f06de398a12fc211041e399a0d5c02509ae097c2b086c91d8a1b940d5826f0306366415a82bb1b7208446da426f80060ad415d8e0f0422382a0d5c1ab04be070c0868065010e0b5c0c18e0904de0dbe07481f485af36643f282bb0c3237046da80191b7d09be043818910aa1f9415d86191c3a382c00c8e188357063c0c180030572384a0c7cd99057236ea01fc0cf0abe) (ReplayFast.packedGroup 6 0xfdc9c387d108d616cc382418f8cde19d40939141025a0e0c0e789fd13ce127c20381b3031d073e26b8127228204d43208383052204cc0e9871f0e721ed40c98bcd074619847bd824b05e21744114931f177504d61c186750cde04d40e7898f15522a5c0c981c31cda14bc39485770e7249ca0e7c5d10c820e0c2af81570e523a44736828f0262260c4c2849f12fe0dc42be8593131216a481587d307aa0f7c0cdc475086504c618986411dfa064c0d483f70fa2170c893412d824e45041c1866f0cea0e5426b896d0336068c0968abd154e26344128a950c8e04c40c981c3097e3e34297853f0a7a390c39787290ae615dc2ab86190f9e1ce40f28e451bca4c441d3843f01c20b3c7a5412d825a30640998a10825b0e0c1898647025a4ca41da87d10e721cdc13e87291d3227ec7488505051e0b7a096c3830626157c0f285770a5e483c8c6882d0f9203a40de93690e521b2473686e504fa07d2068c0df00e2039c1c183130cde19d401a80f1004a135c1bf80d1025a0c8c38987151d321c747bc87391d2239b490484050c8e1dc4988920f21723e9423582d5264d04b655e8aa7131a064c7c6872d0e5e1b743e781cf07e6483a068c0df00e2039c1c180250cde19d407880d109ae0dfc14e810d025a2aec0ab87291cda07dc0f281d1224e14bc0a784f083ef44cc1c1831309ae15dc2bd852f0a9a3a840e8918d105a0b1c0748195852e15820abc6750cde1ce43e483a507e6465a09ac64107064e1c33081e50f6a1ecc2bb87291d3214bc7369197131e064c554412d853a135c03880df01ce04341bf8a82821b19041c1831322520c8c38987150e3a3de439c8bcd1cda0e941d182cb1dfa0434074829702ad039e096807101be039c297837f16ce2994106920e81cf0df4337867501cd04b61bf81272282040a06fc07106fe00d41be802501a203c4567866f0cea037c1c481f70a5e04d4096856b13462c140c983250de104b61c481350abe049c8a0812c826b292c4bc80db14a104b6096813305722bdc0d48754825b0c3c1c4899b0fee1fcc4d189990c76465c24f812d026a1f243e587cf0f3a1c5439487770e7e0c8428493291f4a0ef40ca41f78cde19d42bb81e503ee049c8a08a4f13420ae60998af103260ed20fbc3890ee2292c4bc8a5103263c6431d86d71d321dd47bc867d06ea0ddc2ff8617051e143c20d85f281bf2c1c4d28a53108e037c0c9830f1f2e1c4c38c87751ef21b741ba9091036206d414781e50aee0044297850b0a1a127c20d843f14fa2bbc32491410f5e04e42fa83d7216503c601a802506fe0df433a866f01e207dc5698b07134a294c0c980df1f2e0ae438c91470aed037e093914101bd0ae62978a53061e269458381931f2e1c4c3ba8f790a160dd424d849f0eb229f20fbc0f100e200941bf81f706d223dc1c182b91f2e1c4c7bc82d31cd90ae6093914116a10a4618987150e520c8c7368127032645040e941f796ce03c61be86750cde03c40d9c52f01cd03c6328837f0cea0a44038865d001a157c01284d706fe03c41c5920f0c8e1f448c687c901d21c5439481b306263e344168efd0ac21b3c36487730dca13fc0fa81c326ca2a920d9d20f0f921c541b481b31de2238a078c03500e203c41c4836911f103c601a8071004a0dfc07881f706d2051a078c0f10572292c4bc8a490326127c285877d0ef61cbc3e6870685730c3c15c899915e2064c99d83258e5a1cbc3bd87cf24f6142a15cc13306d222ea0fbc03506fa0e54038802506fe19d43378e170a9a068c70181f71592290c4c88ac5093e0ae438987370eca0c9c1d284c50b4207948908acb0af61f9415a902a85733a643ba86810cfe14242ff8643083641ec56641f780e200d4012837f03ee266c4bc8f970e261c6438a8e990eea1dac39c86810cfe3e943218999059e127c28484c5077210ec3ad41f7806a0df41ca80251c2e15340d18e0303260da448140d1806a01c4012837f06fa19bc00d8023232a43fc1ca852f01a23a0c0a582b9064a1fd44158817106e20cc1c481f6864b008c00d8e83029643fc297806d00d61f440f2818725ba1f7a15cc85b108a221c40988990706070a068c3250cde0df401a806d23560094035802300360dfc33a836b057215ec0c3814b0f5e155c06883aa857300d41be837f06d643fc297806b00e200940f2900303020dbc8a084170ba20ae442d8845116e0e0c9c342b98fa220ac99482b903a10c9687f852f00da46ac037806b0046006c01a807106fe19548d285cd02960c940c381e50bba0dbe41787d110e50c961bf865500da46ac03785cd06fa00d42ed836a85af153427942d38f42234a15cc7390e6e1c543948e99232e1d0c506827d8326300c0998aa683fb0e947ce8f98806b0d6401a41d3980a04cc55441d187121dc41d287390e6e1b6474c8f13039f2a9c78c898c806b0ae4012837f06fa19d433782d3006a07440e7852f11a625744a681fd11ed07461bf8b50806b0dfc012807105720d6c169803512da074429783891e261f3c39f9329119e09dc0d4827c83a30df433a866f039f07443cb4035857201c41c4837f06fa00941ad82d3028e196419886750cde0b5c297857721fe073c3cb80c702d2074c27988691c0637f41a784b3096209cc13682590066366c708803519c10b5e1c4832505ae23d2192c56b1296))))) (q (q (q (ReplayFast.packedGroup 6 0x2302096cf970e2a1ce438c86dd004e27845e48675118e40dc0b040f180e200fc00580db1f2e1c6436e8041004a04b44f080f0825b00fc0388041251e278a078d28f1f2e1c5439c89dd004e301206dc04100e200fc1be80db251e2dc45c58071007e002c7cb871b0f7a00941be837f0cea19cc83083e5216e40dc09680f10262447c49241318bf24a245c08587056104b67cb87190dba1c4c3ba830f06fa19048a2829513862e545bf81931e3206d42b1843f0a1903c656f85f915ad036e012837d008201c4005803f0cea036c4638b7081b74a3c7cb87131ef21dd41878b891376064c0984041801a0df45ce8071007e002c7cb87131ef2003401289ff0082064c61e40418de2315a005c00d16b6036c020803f00e2002c27d8b48801749744d681ef0015036e0208071007e0df49478b2480830df4596867501b626a481b88c7135617e44d8400b80160ea47da87390c26461a005c0410016494431d8b66801707bc3c182cd0b3a03c4331861306461c6436e878d036206dc04292b90ade071422e84430ab2002c37640f18f6a1eec36c87150f1a06dc188856f08861bb2020c1ef0f060b3414e86651e1e1ed43dd86d90f1a06c40db92b90ade071402080e108ba110c42b8f4a81b703c433a90b706fe04b409c800d00c2129c266805b00e200fc33980db1df21ce439d87150f6e3bc419183270c2619842ce813515820adc59b4135918e447c93e412d921a40dc4638123921e17e448a40f18cea213481b88c710a5036e88f80db01bf2abc59d40db8cea40dc4638268816f17e45a14071807e0034012837f06fa19d406f807114c2295452f80b714b6295c81b88c714b217e453140b783de13ec3c580f080e30dfc0068aab0246037c012837f06fa197401f807114e207bc06d80b70a5e074455440b7894e429c5258383224e4e1c1d2814f0ba21cec2768a7f0f6e195405b8aa325122a8206dc0df004a0dfc1be807114e207bc006818f08e62aa2038c12301be0034012837f06fa00fc0c9807103de04b406d8a6d09f61f8c7758f0281b70df41bf803f001a037c091802500e204b40f780db223e29141c78a7881b70df41bf80df01b629e2096c1ef026901c60c98f190db61b5c36f86dd0ed21dd43c8873d021201c4536812d026b14d453c412d8a1a15b421b92f080e3064c01383a507520e0c1c3838500e214bc096407180e2429c529412d8a1a15b4045843708b203b440e875e8247037c006802506fe0df401f88e311da23bc4728193244a1b7439e802711ed01160228e00821313ec3f140df801a0dfc33a898701be13ec4bf8983206e231c09a40df86fe00344c3897b06fa25f426b829d01be25e41c183131d2a43f489187b50f7a07c4394873f1d2239b41d182c90329037e1bf8359117101160d2812302ad00fe06f8109004a0dfc022812d007e09dc4c2412d86fe042406f804511d100fe1bf800d02120114477803f0cba0df490a88e5025a23da022c3590089063e54f84fb151d01c654b838900e2036a022c109008a0dfc4bc80df14920094525837d001a291452681ef007e064c27d849f0432294a0abc1a303b613ca09bd3230066163c8b04135931217e44c0413186f204d4098850c826b106c147902a826314d45c74109821201141be81310266264c1ac88be8263037c1be8b8b0213042409380450cea42dc0998af50212049c33a90b702660d644a441098212049c33a90b7008a04c427d91f8826300340938675216e01144ce89df06b248ba084c03f061e0034012829d021204c44038a01071218ec23987571e1214f415686f303761ed43de87290a0a1cfc1b982131f4a0b240748390826300fc012800d021204b45074109861e200c40289f313fa0e2423987571e1214e437981e903e21ed43de810903321ca439f8f4506e64af47d2412d8a6a1d5a01fc1270cea42dc01f40f1a192299a022c675024e42dc1bf80450205039e09389a714aa04cc85b8b24808b00341be8045024e0dfc33a80e7216e27045c540e7804a0df4022864106fe039c07889bf12fa127c7ca8f0d0cc608a42cc857d0f6a270c3b390d50b5903c60998a7481cf0df40228b8b01bf19d49b540d18aae17ba022c3130c82135c14e8383008a3a5487e91230f6a1ecc9b487290e3a1b1c0688e90808b0e0c1898641024e003426b837f0cea0a7485b80e70e523a4473680df062619041c180e70e5239b477e81091d221c5432e81a9118a03c419d87210e760e8c07482c905f21c2c384870d0d861b4437390190d1607d47908983026e011494d40f18352079408480890e2a049c032814f26d2405c0c386c71e661bac040901914f64a6c022821104661a3409b8599094a0b82073c3830626190438f873906720cec1d283fb0745037e1d291270e76158439086c701a30ce4065cf6d015f0b4410a829280e32a4429a8a8e806b40ac0cd87d2801b009426b837f06fa0a742af800d00e200d407880df01ce0c4c1c180d1024e45040968641026a063c0ab87150e524a6c7488e6d0422042477e81310366032c2a080b9015d06ce1c181570e5239b4084871525363a4410880450c820c4c0e781d30fa206cc28241d38cea19bc0f28577026e14bc35f882d0d8a4da20e7c38302ae1c5494d87291d22084432086750cde127c25f82e1036607942bb852f19b646320d9c6410706) (q (ReplayFast.packedGroup 6 0x3c42219c38f062618ec331912f0f6a1ecc394871d110a04de3658bcc81f70e3c189863b026e3a5493a87b50f661ef478f81c10e521c7439f846b23520ce47d280e901f5102e1c78bda880b0d8449b426b8c12182c06c40df81be2b5406f826b1641037e06f8383155e2ba21f9c4a707e50ffe1b784ce87f70c0418280d88523030c7584203818a0354101401b80360a420ccc01b0331023e00d808e842b006c10a4277803609da12fc01b04bd086600d8218831f006c0c7408d803602321fbc01b0b5d076600d81d882db006c0b643f3803616221f3c01b1ea50f5600d8fa68787006c42f404f8036013a03dc01b00f50ef600d8582876b006c7e143af80364cca1d4c01b1d150e9e00d93228733006c245439180360f9a1c3c01b22b90e1600d874c86f7006c8854377803643ca1bac01b20fd0dce00d8ebc81b3006c06c437180363a82019c01b00650dbe00d8e9286bb41b428d412d832604b21a5cbaf0bf22f4a192c01b20150c461eb8838860f09340a18fe1028d0ba61db83ca80371fac1b2801a85ab14a41bd41ed89f23b720c3c1ed1e99052e197862d18cd033629190c0817f3cfc35090f080df116c1ff406d8a0610ca035c383268e3a4200dc7eb06b2006c436402389f2145200dc2d511060b5400d8023050201ac20a83dd05d1008e140888300d6454200dc06f00da01ac011801b017e03341b085e1051a478427083e326f1033617480bf00da01ac1b080cd0ba2061c03580230036052c1ee8414819b0d841b4883d060e049c0664307817e206a066c81f236a22ba05fc0cd017e06041048307017a1f9c174430785aa220a174c8a30bf221da16fc3df0d490b561b0883d05aa0b7c32082e90ba219843da87151de2207a174c4bb0036008c0a5806b00da061c20b841520060f1c27882d311210b7e4068133103d0b561b488ae85a713dc44442d187c61a92163d19b0c5242a2161c4f71dad0aee51c85fd17d90ae675285f0856f17bc2fa82e91f59023e04792328563313c6168c1121b6318214bc1931dfd0a4e31f86d285233a4c269427d871e2cb213bcc31266d097e2d784d0842b12dc10a4219a28612c49314215896a00ca109c45f08fd08362bd81d50ae507de2c08191075507d62c0922c83a7074c5b841f1a6ca303a0e9cbd917b62a0c9338b3883a33a5c62a8c3309ea30520e7cabb252e305a0ddc37d06fe28344e28a0f1366499c4c540db8d164d3406d41b59b42369c0de8d9e8367163c14c85f083633a3c2f841ab89ee252208dc1c9066647f408d41a19d724c0a0ccc091240d04a626d856080030b2c07280011119006600c81291369065e6118c50831f16342c785ae831b3b7c96a90a8826f3a5474d926c826b0d2c18f4131919e04cc47940f191fe241c27b890081cf117c92540db80721e6204ec1a123ee1444267407588a2479c227407180e22fbc2fe8a3a80e317ec46f40618bf617e451540458532163c9a740438532089a012c4ad0285003625685788017010c0058a0d001a002c012804300ea063c0228b5d0cea01c46058131024e0182038cc3f032604cc9b287130e323de436e80da808b0094021800b188e010c005804503262d92022c18f008a04cc25d807503de002c012804308161b6c36b8ee30ed21dd4038912d058603c419f4071a6ca2d5a022c07503de002c0128043008a300c5a581930016010c03a8b4b00e2063a022c07500160094021818f0cea011404e81ef01ce064c58290b70706049c8c940e7a16e049c398812d163d0276022807500160094021818f0cea447c4ad936b02690116021800b123219d485b81270086002c03a818f223e04da021c075031e0034012837f06fa19d43cf8043013a01140734157860e0e92022c369040e051c337836925ba07bc0ab818d0266243447e8193008906361b4894882af07bc0ab81b11221055e12f890c81cf0da4467409d8cde009496e83691261010e012800d06fe01d40c7829d00860da44ab40438cea1e7c02183691225010e02183691191010e02183691289010e0c984d7093e04cc12f936503ce1c4c38c87751ef21b743b5908b0a161bc484b84c508c610f4021809d0a861dfc3564075801a0df45ce802506fa002c337807503562e6203ac00b06fa2ea433a837d06fe01d43cf8b8a80eb0df40c7866f00ea039c3288669032e055c2f189b682af064c12f93650ac64bac38940e78976002c006802506fe0df459789c70326055c78186fd0ef101d60c7800b004a0dfc1be84bb0cea039c0c6835d00ea2cba0c6c18d0eda1c6c9268f971215063692687e281cf12ec0738761033228b2073c9a701ce063489d87e2833304cc1b488be831f0dfc1be818f03320da4472419986fe063c0068025033229945558aa503de064c479835d0082293a0d8c193008106661bf898a832b29c44be819314a9063e1bf800b1571055e5cf8bac826f2b449578b68826b3b944f04131987e064c0968b0d223e2582096cef11de61bea078c49f1e06422c262853308761684024917c81b71bc49128c5880e30ed460c4061a16e302a020c3830e4e1bea01fc2b5057616b486685f4801701c4005803f001a009426b837f0cea0a7402080db021a03c40968131118e418485b9037026a04dc03088c2826f202c2fc87fc826b265c2fc899e80c301841e983e5027204da098c995223e) (ReplayFast.packedGroup 6 0x40481c80438086121a225c4890d0e410a169c76b065604dc1b0836306be18dc39b85cb00b60fe4244844b0d0e19da118c6bf04620b4c672476b826e177420b45f7835625b22e5d149026d17161bf82c4875f0aa451f40438b0e096c0214101875e040414643af8b0e096c75185c5075e17da080c1010b951d963b288d0826f0d8c09b4769989a1b7e2fd8a368a73050436f43098b1e14e212bd3390611089e0038257044d1cb612188628a7314e419240f181e23392258c4b125591b4e9718c568187030c062860c846308c4501451f8c8e19f428f87ca846308c41c78ac7164d070e39681c281e703cc15e459f9cca39e42cf8e848d734dfc60a45398122032435c42539d0a39cc7348e8104a639ea078d30701e20e2c29c41e38da631a20b7c16f034a154c0f146df86de1b7a3b2c96303de24a23b0c93d0bf2259a3afc5f915d91d663ac88dc8eb73eac62141c3982a2c6c5068c4703862d92315c5fb1621189e315862725dd1ae62c6873d1d82183215dcbf50bf23172030c061057514c62fd8c5c83bb30840ee86b90a6230da14dc29b0e851d662fd89668eab2c64330417582ea13ba3a7d1790755114e29584528e9b09ac2e54743800e17c239ec5f10be6024c1924737805e00840a247319dae28ca102c0c301a60812396cc33188e14ec634415d841e1bb41e7415b82ba309462b853b02b50576972815d02b51c9e9308bb68e1b4b4c2ba4707810212242084703940a064c62041c78de2071c7cb470196122bca37ecbe913b23be41c58bf68def2d2427b8b4e8db70e0c37d81a9270d08e646683e926aa4b3c1f5414b8c1e1b6c11c814a8deb08ec2d646eb851e46a2042c89d010a203a098c131129108ce37582328833178420c46f38bba4a32109c0ed0425193631f864c88771f6421d44278a4a109a059c6450165128e08884a28ddb0b2c7674201840217c2073c2cf01cd1ba601e82608dcb14949bb46e381ca3e821dac49907691b8602d83f88dbf1b6c86c43938cba24cc63383928db70f941e9848706de319a36bd1f512bd106624484188da7317c2e98c648da32e842e98ba683ff1a140ff85c6835706ac4a9441987be1062367cb0b09f62bd2366ca0b0ba628122c5c0a51622174c58b44c38266130a1e8c3650a150f061e092fa8433195489985d125da162c1e883e10066057c10c46cb981e13dc61546c9955613ec54946c38c7e190457d46bf969229f41c493148d6b0c3456746a5814a2bd2346c2cb1119078e1ca820703c51a2e2cf88ac8d030f9402c84d48a03133c28083f6832f306c0cb46758c8218f458746699f224a6c56545c38b8613ec9794541a53215020cac1950eb916562ca82bc8783304c1e08c528caf197409b456d8ada431a327c5fd11b919262038b6687e718d41f9463987ee42da316c63b0cf908568f18aa4833b08540ce908486830d944b341a1861a08b494e81d725c220d438985ff0a5e053c38e83410341188e0898f568c33034c9614611822e0512228c0a108a10d161a2828c891712cc2d940a5891617442c09227209202941f483e30bb728a42fe8bae895b12b42ed42b78bfa2a22052c48b0ba241242c09227014a28bc5db83df0bfa2f72052c48b0ba216049139049056e184424585d120921604913861907be182c05290488c33122c2e89049078e210c5df461197b629041ef85fd17ed182e51985fd17c10ade15b848a8c134dc44a443c1a52e282a15bc6590c6644cc2e88581212641241de92272562176c1e183c1056d176e1228237006516a606180d709290ef6319858126390e4689985d107220ef42d445c3981a13e45ff45b38cb24d5a2d7c9730bfa272a2cad2930581162629b92b88847108c2ad4209818a035410445839e121ef439f87b50e520e24156933f1f4910f621e89508877431c21d90d08af302541604197832e30e22b6c4a90a4609c408a851c8ad712bc2a884f28ab3030496d45578c6a18ba2a6c635095218ba02fc3e500bd150e86187c88a832fec60344878282121a1ebc52b07d6133c26683d707ed0fae29584ab06de0fdc1f584d48a7f156c0ed851c8a7b46bc267453992aa13dc4a644d383c20362245c48b09a6174c1ac896a8a2b127427b91bf0a2a1ed20d2c115034914ce29d91968a2b1c541878f910b2a1eaa288c49b18cd14361e984148a17258427c89528a0b17ec4ba44ff8bf62902269c5d10b0e4a32262c547254905962508164894b0f44227448b86b2259a243c13b0065118e1b783f718cd10f627b894688770f4c1fb44339f2243847d2440b8a6e13e434f40238a6e008a202c115028909ee1c7935f0a6a064c13d4137826e2f621a5c53b094210ca12ac38f1d323de4780852f1cda062432b4137826e10142058b3917b62b9c1c78bd31506274c21e8b7108862f1c2548523126e10ec5e5887d177e09541a5443b8a4612a421d4443871e064c220c59d1ef510f649b8441087a2f1a220c1930b3a48aa12ad0b70856095221dc487013a10ec28e443f8a4e3b2221ec4a90a46431c09c8271087710ac95a443390d61654970440b95ce2ce409b840b17b6274c7cc91b90f6a14bc3948e6d0312064c32b8bc6826f2f645db8b39080a2f6c5e98ae706260e3c21d8a832206274c21981331de213dc89487130e3a3de409b443b967210145ed8ae7062618ec4e98a830266))) (q (q (ReplayFast.packedGroup 6 0xfe0c98aa4806b00d42d7858110c600fc053800b0b02082c1ef83d924761264243803301be160410583df10c6002c84984b90346112485583ab0bfe11dc1cb84f102be24ea01fc20b006a0f7c1f4825310c6082c01a83e90b5e0f1c849858109722c6432f87b50e521d9c053803f0016080414780b50346112485585ff1d3a02aa05ac20b0b5e1ecc74c87b50ece00d41f483c700221afc00c91e326ea14e42648a4a814f10ac8cd8525075611dc06a835c807f12e44318b190cba197c3da87670e52082c01a83df07d216bc1e385810462029c01f8449040242ac14785ff1d3e02ae29c91e3261d029e2c0820b0b5e0f1c431803507d2197411883950cb612e458c865f0f6a1d9c1ec923b093218cc8ea80a7057e00cc147811705a6381c36a930a814f082c1ef83e90b020a64243803f057d00d605585af006a002c10590930b02218c3f092531daa029c14940ab8b0216bc10580350016424c32e8863015602d43a740ab8a4602aa05ac00b037500d605a80350fc2094a05ac20b07b60f8c2c085af08f600d48498499002218cc32e88630cb602d4138874e816b035c3a1829906de3b043178117023a0e4c63385ca806b00442d787dd04160abc92982950c6600d425785811daa0c6c31786550016424c053c1a300af015c05380c301690abe2d78295001600d432e80110416160424c847b07b6148c07982990c720daa14ac20b0b5e197400887dd052a494c76a831b078e160425c863310c6196c332862f0f6a126c3b384c1176d0a5601a820b0b0216bc32e80110c66218c32d82718a9a09c408b90c684e3148c254831b04e20a640d9842f01863a942d340358b5e160410580350016424c43182938e9e06ee062908303470a1c1624035841616bc32e80110fba424c2c08633006a494c76a831b0bb20a5201ac20b07b600d4149820b0b5e12e432e90930fba160423d83db053206ec147865f0f6a1ca43de873f093200cc31988630e9e196c15780c5022e420c0d182c483771264019836f0b0218cc32e8c67259a045a0d1c3950cba1d3c06a82090346037c6f481ba855f16bc147801104160f8c17882af06da0e8c59c902914e90db62d7801104160f8c59c864f0b8a0db4313464f938a26849488b388c4f2ce41bc819316064a445cb45afa12617642d740aba41602ac34346118c222f822edcbf70bfa29022d7c20b002212e42ed85af07be2c6433087b50e2a189c4e98a8310ea2b9a313c6610f6a1c5431345af8bb62c6400884b90fc219843da8715080a0dfc2d788751505176e10583e30b0242d42ed4627982e28bc57a8a9317160e2c94d82ab0d3118965f185fd1469184620285fd0e61172e10493848b3f106c2cf45c5a1220de41898a4e8b5b13ec4b2459f8bfe42aa29cc7bd0e7e1ed43948b0716b24a445cd42958cb60a52282c8650fa513268f1838f07161304594849b217512e62e89092890f0a64100414ba2021da40a584fb181d11561cc841688970304963440597ba17f4517437f943617f4576436386e215ea1b0d287182101060f7804086bf149c9a14351989e281c0f78ba285a70b4c76b91e313d10cb62e8904885bb0b7451f432b87da16b2194c29b01ae1d3a192ca3117be025c4f24315853203ca127c24d049e15ea16ec5fd17e90b4e4cc89ad139a26ea163c64f12790a567e384b8816b1cf40488325016a00ca129cbb709ee2efa121c4a908561b94863423d88ee0eaa113c4791dbd07f67b4844e838714142fd8193146905be2fd8a1a82971b7c2fd84fb145d05065af85fb144104de37d81371d2100461a880108277161c9414137851e062416e401186c60d844b6836112de0d7c008872d1632090c84985d10cc21ed43948361124e05bc1cb85ff0fa60a3c48b8e91120900a68b7842b07550046008813706be0d8c31b813b005244041bf81410d0e410c15d414192820dfc11e8315028100a6008836106be00a411e837f038505060a58329028214e419281b30532089a0e1c96f053a25ac493816f12ce174c9448397237207f43da87bd0c02180c48b81c10e521cfc1d1929101d220ec41f8f5a828b28942fd8ba082770d8c1b0896d00520dfc11e836300220d7c58c813b03c619843da87bd0e521cfc5b38bab25222c7209dc011163200a41b0835f12d604ec9be86610f6a1ef4394873f028905be1c4838b159d05161bf823d06c205149488904828b0d8448b413b8da22b845968b8b1742198489f838f062615fc3d985ff23721a4c14a852f093e0b1c5cb41018bf6174c51e40f18bf62372021c05b00a605aa008c029047a04dc2ee801104da09cc07785c4802300a411e801106fe0cbc313813680530d843ac4011826e04040088363065a0ca4195804300960a14014404386be18dc1ee852b0896113c22a90390852010c34b401182020a141968011009600a62e28060802304dc080807d06c2051401486370b0e184432a8625080a09cc03f85dd06be223c008848902de1d32008c63706c2161c09b810100fa18443128405111e0514014865504e60a1403f85dd06be0d8c00883c70e9a0e54118816f0abe03c412940118c6e0d842c38137020201f43088625080a223c32a832d0bba0d8c1af801101e303c40d581c280230e544b380110b3d0406194832d0b0e04dc2ee835f0c6e1dac169813b028245241e984c90c5e) (ReplayFast.packedGroup 6 0xdbc280893c81cf00b410e83f317c2039c5fb412f8622008c11480730ebd048e18786b48047029c011804117d9039e1c58232808300440538023008207c407380a506522814097863f0cc21ed438a877702462d7c7cb8127189a227c8638160825f008c0538c2a81cf029c01181f101ce2d7c02080a50046029c12a8a05156a30bc187863f1e22198409387b5218e319c39487771886126c31481930a1e0de420d828f0be9039e31d81f1014a198402080e70046029c097825904d206ac1884269814e008c5af42598f663a643da8729131227b44d886f10a66465c0c4831913e9095601180a7024507c600881f084673a6438e80b283e304bc0738041014e008c62f80a70046340c588831104d230ac0f887031dfe31020f8d0c704aa049c389927c83571ed43de87150e521cfc0e3412f814e008c02081238cba1b2c3a840418022010208bc7cf24d9010607381230652029c011812f0bfa010462f80a50046029c0f8404189ae008c0538117189a2c445af8041021904be0919141024e029c01180e70bfa0c4409780a518be49945af412fa282049c26b8023014e2c4408682688247048c05280a700460ca40d58c5e8247039c2fe8122808304bc0f7830d0c820e0c020912702ae1c5c0c59331041e08cc36341238046029c26b81170622303c5888133021a2d7a08bc023014e2812073c36d014e008c5d040d180160e02011c01104b217ec06884570bf2100c052836d1f3211243da87b30f761ef438a87291d321e3439f84870046148c07381c71705039e31d8b23109e21445a08b3f03de492477c92031d6e0e340734023814a3e643de873f0f6a1ddc3948715022e008c0e3926516fa2dec093889f216e2de208bc0a50046045c9324023814e2c8c5a081ef0246008c59e4123a23e048a243c48714d5034606882588947128c7cb40d18bf2115c20180a51f321ef439f87b50e521c541b680d11f321ed438a87b30c7629ac591926509473e4409385990a224dba22bc01108ad121e543802714b1115e2fc845717ed11ce09983270b423c2a22bc403014a3e643de873f0f6a1ca438a85fb0bf20db422480d116ee29ac9358b2288933e643de873f0f6a1c544dc89ab13023e9499492671f2203a47b7443f8e3e1c542ce929a880700442fc840315120db45c18aed10f20964186838b0b3a164c7ca81d7201a4b8441a871713aa136c167846b0222447209dc8751e461c4c5f08e9902764a845fb44038bf200443af86410cc21ed43de87150e521cfc12c836d01a22e0a1dec3650ec10db61b280a70ec10ca6053831181562ac2183c6310961031e00e80c685a7135c32642c789560c4215bc011263d019603284a2833b18fc28a40eb81d63aaa063c0c703390a6e029830683ef035c0fb425f8372155212cc5f917ed080e394902883e33e643d98e990f6a1ddc3948715189a09a47cb8127218e05843819203212221c485141d393b208c45ee41ab9f321ed438a826903e228120cfc635087d02ae2fc8a88814f218c01a40858bfe479202bc4a704bd00d602b82c7006a004425c865d0932082c2c083ef07c60f6c1d391610bce19843da87b30f7a1c543948e990e7e067c042836d0f72029c055408580ae082c1f18bdb033e00d42c080570932082c1ed83ef074e45842f384b9058e19843de873f0f761e343da87290db20f8c00881ab053a2ce45b88085040611cc1c48fa5061e100c74f80e9059e2aac40e85691eb506ae2f386610f761e343058a290bfa2fa45c1858913b1067e02b820b07c624dc1638011006a015c24c820b07b60fbc1d384b907c6118c12c92c5051e19740e940d196862a240e389d8814f029c27c8b35038e2742053cb332652071c8cb856313d5015e05380570bce12e416386610f7a1cfc3da87290e2a004460b8b8b13c62a4c0e38b48814f029c02b84b9002213dc2f386610f6a1c5454d8b4f26ca27ba053c0570bce12e433087b50ece1ca40d5819f058e004425c820b078e130476b8617014e03441018c2913e24a5c54e41ab858e004402b85e7097219843da87670e52082c1e38c1717160adc4f18a9308e61bc40d49264833f015c2f384b9058e19843da87670022082c1e38ed70bce19843da80a7186a1d9c394819f0356130406885210312126c856875684074c641c4828f0a0906ae2608ed70c2e4cec068419fa3c63b5c54c823113d103464d7823114b9029e53782311379015e068865d006a0b1c02b80a681a300d4163820b0b020d64262874f0406152c2ba847101a1015e1de85810416126400586330d0e426c29684af22be0c5c02b9157058a15ac2a783fa814f004422480a704160f1c25c87e10cba358433287b50ece0b4c20240a78fc2160410584b908923b5492983c705360ca4069819f269206ac053444986b200d2053c5e70cbe1ed43b380a687271924369436d979e13e45e1435d894e42dc29e85b302850b4e09884c6858f0d5401a42b796923b5c5a742af881215ca14acc4923c6305a149cb5523c62d2210ac215152509c615b8a12846304cc89e921b0cbd08065e383c7093e04cc97388748377049c77b41a3945e21d44ba40df9e2246cc1878ace80973bc4191925b15e900d601a80df247e012c181801308ae3a3c14685e106ca24da08bc127218d037e01a80b586ca0b1a055d2cb1501029e2028ed70c21)) (q (ReplayFast.packedGroup 6 0x9220d0c19d020643620cfc4cd07b60fda0cec5850de9040e314847b06dd007e869843b0952007c10f8102832b11c41d541918a4e118c1b783db099901d62448529091a083403a855c831b0b1c24984ad26a9062e2c0919a82df28c4099897682d705ac19f8229058a0af404a828f036e4254814416b8e261c647bc86dd205206dc1478578828b0eec1324045862e01120a0c303220104ee21683d3078901d60628425090a01d2012c0bd0086009209bd02707ea1342097c5430979045e5fc83c91831043628e85548207088c0794045846a0112080c52b03fa114a07dd0a92336005c447855903b60662078d0a90856031a012c725004a02f2006c01107ba1c9405e816b0e0e0032073c58704d64a0a06fc24904364052063c23d0bdd02be7d8904480cb16b44a6404b895e063200cc011003100fe29583eb0a01006601f80df0c8201942c886570096039c00c81010b0e040c057810d0706031c2038440818f174c2e8844301f625640788c1f033a13e460080c7187904365aa89170432164c2ce8b4f09422752057c5872336005c2ff828f021a3a44057872b21a63b8c43a8c16821b2d9c1c58e9d122e086486986f682072cb45d58443071e2e5c8cd80170bfe0a3c67f41018096006401f80df00ca174c07385910da22d8c080813708561cac2b68ee310ea304a06fc06501be293a00cc03f00ca037c18686410b22195c02580e700321b3450789b3138a161c05789f901e20d2c4f740f18ba2135c10c9037034204c408640af826e02bc8cd40df8b22195c2e8804b01ce162c5708b1d159e0e24482821915fa067443e86a51616031e1ee92f6807f039c02580650ba2293c320898b018e4bec53a8a65007e2aec55283830e5e11940c98eff0f9e14bc54d867d0bfe139a063c42b25f629d401f8abb20f602be39785ff022d00fe53a8a65026e00fc37d40658096031c14e80df01e2190418691b50cc21ed43d987bd0e523a6438e873f0206019436d8b670c820cf497c926d22a6483c76c80e9059611ac0f388591eb5019632086610f6a1ecc38e91b500e608ac1178b2d17561ca4904830d0c820e3c09d91a91f1a2f3419d857d015e062c3d580650dfd040e02586410cc21ef439f87b50e5201cc00c89c5074a0e8c07489b320d63a42078c0df01e226845678b1d03563e62078c04b15c1037e02580e7243219843da8729149e037c0788a650df600fc4c540df94f229543ae80df0276062416c40c78096039c06386610f6a1ef438a87290e7e040c2fd812f236a28940a0897510ea1b6c50f81a9144505062c88137028104be50e89711432071c50b41038096031c33087b50e52039c2c88a4f0206037c53281c30df5040e394814501e304dc53240df832a29e2063c63b0c8205ba025c01125fa039c02580df0b22195c07880c7020640dc2a9815b025e31243248c57211e30d2097c5910cae40dc1ee83d10d3e490c2cd85ff1d1104062e992fb18ca2c5c6228b630886282a063c0e70096037c2c891330cae03c408080c70202164432b80e7025e3a5c10c8608825f198c3da859b0b3a1d9c14a8215055a0a4a063c5870a4a04bc2158427032241ec00b82990066031c135839908a104062e983c081e30df414e839f086a157c2948685033e07fc2448677028e04c465f8303196a03b417f88110901037e06f804b0b22039c0788657020640dc2a9815b07ba164405e81a50b3605040e18e4881e303c40e78a0e81e3012c07385910cae03c40d18e97043204020e7c1cf18ad068e78487b50bf61c5450981a31435037e07385910cae07fc078404b8022012c10e837d0462039c295819f15764bf458e8b6701be198403981270f6a08a42cc87290eee0b9c85b830309360e4c15e888f051e06242e242318462012c60b92fd141e04cc06f423180962aea10ec04b09fd05be2fd8a1c825f028c1f09158810b480c0429154809700440254103885612a481b83dd0c96223c0ed8422809705bc07381030a56012c0978f990f6a1ca438a863b03520df410e8073061a3bc41148599024e1eac18182bd051e46a45aa84a1216e2d3a10ec98b154a2aac13d8a6483533e643da85fb01ce14ac38a863b142628d4039830d1de2166409387ab216e1284519416f8206012c09780e702de14ac7cc87b31d321ed43bb8b031082268458592030bfe24148f781b30c722bf444f8ace8207012c0978f990f761e343da87770ece1ca438a821d03520df408480731de208a418182bd0dd6040a084c98b154a2a4c0848aaa8097039c7cc87b50e5210ac02584a90c96223c2978189246e17fc2f9828f0b8a0d9448b404b825e08740738f990f6a1d9c38a82310c5212bc09d8e9714ca040c02542319f321ed4394888f03123e345ad89b314ca4a5c5a4421d9342293c57a86cf046106a67cc87b50e2a17ec0d18a12821313ec084912d03524322097c0e70a5204bc764819f05aa0a741818365028e04c46618cb504ea0a2c1408cb318da32c401d868c83e3466c85485ff263504ee7cc87b50e5244fc11f91a8825f039c16a85fb1f321ed438a87b30c76286c50981a309462882073c5910022008c11485f90622039c0978aed25361c5439c86fd170504be2fc83651279039e18885f9004608a432e812f0ba244cc1de8bf315da27645c186571f2a0c3494d813b0e262f74293868101ce) (ReplayFast.packedGroup 6 0x4c09dc8b106d21fb209cc229248904be1218aaa818712640fb8315006502361a885f913b62e140f78bea80af11c42f7401f80ae0f8c00f90370ec1015e02b827f00b70a0420a4057a0c219b496e90370046138415d401f803e42fc09c84a710f643443d78507206e016400581831dce450c02d818f011a082c079829900ae0c6c09d850d060e13c476584950429023600f90bf030604e404682810a19016e89c82792269007e2538507206e0f4c1b2801f0a4e148c265805b018613c491182091d85030e0af91330065016e2c78166803f0f4c2538507206e42dc09c812f003e10ec019809100b5007e1e99037001618d414c81b30bea016c217801f0caa030a0b3c29900b717c40cd85f480b3016432c84a70685016602c91610b1a163c32c800b094e18d485f9027044a059c02d9135004600cc1f2835b17b1016e89883d480b345842458581025e129c02d805910720d6c0d24249828e132c1ae405189aa01441ff413795fe0b4c61b404d89aa013408c401d894e4c0400e84ee823b019c78a402f8bf22c4200ec11d096600bc00e90bf0aae169409b400d87ba003200ac011030d0036307800d0029090e7cb8b5a844f129c1a642239f222d6a10ad3890bc907d6008836a83e3029433041c39dc61edc94d82530cc1046608c84d4835f190496841a1837e0a4a0c6c3e3034104ee255813a800b03d4002418b919a06320c3c013157104be2c38308825721ac3e48597218504862d190b682131904806838b0452042205fc03b017e06da01ac229024e218c01a410989721a62078c0a51f3103367788ab4802b0f7481b848921b200540d784a91e4a3e2c38640ab98d20e245d44075814a09a46314041886a0102025c1190c5245b2021d15909520334174888e8053190c8c54015a1a601d2009c04b002606a400b80290385004e01480150096010c0fa824100260f1c05384b9156e03c48b1869b042900a620d8abb0c76299400a8aa500862a4c4c5819321161de43be87b70e5e19847c68318802f0a0c05340158096005405580a6802b010c0848aab085603c4025818b0bfe160400b85250c662a4c4118abb002a0f1c1f683d9025e2a6c25783a900521ccc32a862f04460482084c04b0856151454140f18096010c36485450351012e08480f114ea2ac40258a9b00862a4c27b91bf0f6a1d9c9428a890f761e344c58249078e04ac5558227237904ae558804b1536010c54984f7237e1ed43b381a9131609241e38109250a2a242448ede82132ac40258a9b00862a4c27b91bf0f6a1d9c9428a890eee2a9410a83c703520cd4555852909120cec22740f19562012c54d8043152613dc8df87b50ece03c455590dd00320cc43dd878d0f661dbc31f849d1042262c0958abb0a6e102c43e924109c6139416d84690392061a078ca8300962a6c0218a9309ee2ac48df87b50ece4a1454481ff11e5012e558804b155603c40d485f91512006447981ff14ea49bc2978abb23720e2453240f1843a2ac2025c1f101e22ac42fc8a8900322adc94487bb0f1a1ed43bb87671576010c549804b078e491c1ab813081e32ac455b92890f761e343da87770ece010c54985f9151213ec2af865d15761a1c2fd8a130016012c1e38215095e03c430e8eec8097010c54984fb0abe012c08441f180862a4c27d8ab1003202942fc8665151207c41e387bb0f1a010c54984fb0b0e2aec042804b1549021624f808483e3010c54984fb1562006405286650f6a1d9c2fc8a89042a12bc2c381f1157502ae12082708087010c13880ab1562010c12c40ab8156010e02183170651010e1218aab00862a0a19dc41b16de14ec55d4043808602f2194c24315562a0c2958489017a10440408118862f0f74541424386522ac400c8243154a029418b86650f6a1ddc19a8a9b223e23ca19ac98b113e2992194c3e9065a2aec07c92ff15360fa433087b31d321ed43bb8015154a14ec25092bf0b3e142218cc0a5149d0c5e27c8a83206e2a6a174c05324ed0b9e19a8ab885b30394874803b1f950b567af8f90858f0e2c8c542c3823e361a156c06301c63c9c14442958a7e154a149c0e91fe50a2601e879884d7020408f426992ce174c4b641438d461d141744119828e050c08c84cc84cb330c33b42598482029a12ac0a52371094e11484b884930b0c9ba8a9a847f48d455c40c381863a942ca412182420c6a11ec8f1003225b2118d03904d508be1768e8f0e85087e23784d2843b029400c420d9636080600c8b1082df05bc50a41a993a6083410e8bd90352008c5d785f90bfa2f4c1208a28835308745ec81a9176e04cc1008937236a0d645734201843a2f640d480a515ce4bf410041a9843e2f4c1f4832d043e2f4c1f4852b043a2f64105822901f213545df81270c7e06a2115d2691f2d08065db8133043e2f4c10e8bd9236646c42e8872704a641248628200843f08745ec801917b602947cc87b503fa2edc2fd8a2910de24dc02283d6843b0da449b421b8c8e0ce49868f0084330e6c144420d80222a0a0fec7670e2a11ca0e3c73f0e361cbc0e341f7848e08ec019408b80d2022c2308f66836f0b2c8e0419783ba00640db8197185d073e10d80110491070e81581f7220d02163da87b30eee3a6404241b7832e1d6a0d5c4710c1900d627e803483533dc419341a580460aea0d1c02d003a)))) (q (q (q (ReplayFast.packedGroup 6 0xe840fc8b8b0abe13ec046400f9a2a321c6ab8d6d19fa039416681bf1fca0b4c354846908c21c3c6c48d7720f217ac69b4005800a34546438d5719fa0b341d0800f0dc6038c6534005808219cc33583b3009218d404c800518fe31cc25f8ce31715026602086730cd60ecc31a8d0d1a1633b425f83a117150016072804709ae0104339866b0766026467a8cf709ba0edc663827503be0014677409981ca3f94354870f0d461abc31a809901fa12fc0628b8b0742354207ecd4f193e0bec071c29d23fd031602384dd01ca135c31a83b7097e2e2c1d08ccd03be09d46908005817e0a4c198810502e5000e6588cb9197632dc6578c6d059a06fc1d082ad0dc6118414e82a9197a00140014087808219cc33583b300b634fc6a08c7b1a8e33c469e8d09076e038c14481bf0d421d2479f82751a3e083c8fd808322fe021c1988ccb07fa403c0238179196901260628c7f009231d2078c57106ea03c41b2829081f70d6400c40958c6a18c431980410ce602548e282c50d623dfc822814b190d036e319863101b610242f240db80b601046458d4b1a32356c6b880e50076034c1ba85710b523f9421a844d0d4632a435791c481a7322c01d80411a960b3433886330ce619ac31a8d01037e034c2308d7b176a0efc2228ca90dc2003c13240d3991601046a580e505a5016e02d82670c360a0430e805d0b9a034c06cc61d032a17ba04dc6710cd60bbc0f083630135035e65d85b91965035631886350bed016e02d81a881a718cc31a83bf088a0fe2020c0410351031601e803b1a1901061948040811f15041b0407b8c3618847f64041850e0102027c6350c6e04c2020c04f018a0a1413c863100f625b40698d011916023c0718fbf0abe1aac3b18041004612242408d8081a718c44b68633014a403c1818758818b013c1368631076207d407e861b0c4241447b1834e811f18c431a82c2810b322c6488ca8809f021406a80c501ae1874777804f07ce17ba042c3650c3a02144758257011e021433583fb03f6171c13c8022811f021447583650c6619ac318808f07f607ec2e382ba811f187412b4085811e0fec042807b0c66187430f806101f6056a042c08f0c6a01ec31980850ab60d6400c85411b0903061168ab2810b023c1fd8084811f0d641b2808104f20e5403d86330c6a023c00c85411aae18cc3a5408f811e01ec31a86330c6203040ea81db0aa633942818c7d1ab633cc66f8d0b01b6167415840c18c6233946ac408f8182034c03d86710c6618c430f852f01b21464047811b19ca356c6798d0b0b3a0d4208dd0a9004503663198631032d01ee03d861d0c360a1c13685cc80f70a1c03d40858c6618c4880407b8c6618c4042814109ae187403d8327050a322c01d933901b23a940d584751b0235c40a28d7a81b3021403d826d1a5e18c463183351b1d01ee03d8631010a318c19482f10c66186c30f800903c603641368279050a403c9bd8ea502360fec0b184ed0aa2477c9898d210b6e357208dc63118c618cc0f186430c6e0b9c51f811b0b6e34140b4c22d18b9046e68d822d0635036608d8301060a01ec194861b0c42187c15c80d902d206b427991df26a10ae6319863100120a149bd411b8c6618c4042910080f70ca431986310c3e046c00482b9201e0b5c18a8305060201ea18ac6330c62002430e93390ce219ac7578362857318c4319811b001218740408bb911d64dec1c282b88237135c33886730cd60c9c1368d2f041e0c541ac8bb91b0e43b40238d5b04ca046c0bc8cd4862b135c33886730cd6031c13280471b0d031e31a8637028d021604280c7062a18d4318863703e21ed40c3832b18250c56042863318b5031e31980a50032316a042c61d26721d0c194833d018e06a40528e8f176218cc31a863103c602949bf861d267219c4335860d21be11d406a907522d6310462680850629031e30e93390e86031c2f5833b1b1d031e30e861b0c3e031c274433d8c36187c2e9833d1b1e437c274433d8ba60cee1368ca4866b16f46b8432b83fa282a194c61d0d810c9e13c8d18863718cc3188ba316260b1c630431998ee32042de8c8c8207149c081431789be09f201ac073006a46d217bc0e105520bda122c0191899029e12280a6862b006433a86630cba1ae427d8c4c862328bc2fd8c0e8613004400940b786223e4405b4307804608a438a83111f222d7a111c5dd239100be0178aea83e304743aa41a184462aaa035c06b253502ee0df82cd03421b9c05d40a78656029a0e9c5fd03a504760f8863d014a3e6463280a51f32161c3798bda810f021c08e42ad810e0ab2075c08701d50b4e04388268527021c8344283810e181a13ec087223909c6043917484df021c3444259810e4442129c0870d6d090e04386bc8177021c05d423d810e1e3a112c0871ecd085604386ba8417021c3474209810e3d6a102c08716e5067e0438f28813711dc04d41038206067c26741f784fa2eaa0d2c72f235104ae1c783130c8e127429b8f9309ea04aa0cdc13304dd063e8268bcc82f7090400b416782660c9c0bd8f7082bf19ac33983b3201d04ee4b680a5047904e6323921c812f2a2c4c68097142903c61028374811308a401140878022057c09d80f1003204ec04380890352229442c8139002d03c60b3813b01e222d20b3c85900221ed4394920902bf) (ReplayFast.packedGroup 6 0xeba03dc0410ce60b1431886350c6e34446a18ca3197a0aa40b7407780b601dc6418bb5088a01ea024c2ed009101de00181a90ba203bc03b805b00f731d40208c7b18d60aa433982c50c6618d480386310c6e2ef4011816f18d901de64083bb08c2016c63a804118f610d42268c6b238a1ab43a0841e80af0bb40d540498c3a0b942f840058006174402d80988007015c04781a90006016c0248d871a2a10246b18087000a00ec0208d4721e21a843a48d6d076e3dfc07280630c36187c16580bf204609bc1988d89020a40b46c284e908ce2484112903502a63342024c08f0352000c02d80850122102402480d30116031403b80410e923cfc049807b01ca43c41f886a901623472049cd051ed6341a045c04101921a843a48f3f011634246878d05015e03946cb82ef1a35022e020808b00f7350468f8d3f076e01ea045c3f10116348c1db8e8d24021a442008d2709ae34b42348093013634c2069c05b0006023c042827501210326020879921e233c2062c0ff070d01de3508076815f343c68683b71d1a480434884011a22135c68b846901260dd404d8d1a812301046a58d1901ca00ec7f286a10d8a3cfc1f88d2f01060bac02086730442024407a82c51dc10246048821f20b607646c58cd5025233a2042c1a9015e016c2d88003082a34640208d4b0ce60d141468e8f063e0af469d8bb31fa60a7c21a8084815f18c431a80c503a2016c00181a9081216c4057861d0c36187c26b84ef008e032409a82210be103267c38cbb196232e465990231989031600181a9015e123c06281e106ee18742f840c58352123c00186710c3a19ac2bb83870be102be2d89008811f023c02bc61d08da015a047c1a91916102402d80030bba4024646827501b5023613a8c8a811701046a083f11a49000e001805b0352022c2ee8d18811706a4001808b0bba322a045c1a90006022c2ee8d70811700ec00181a90b62010430e861b011a10246a58d5b0b9a4aac07282cd01a60bb47f2808b01fe1a846c5874902da3a346bd408d800645240d4408b839a02ba043c5b10082361c6438d471ada102401d80e51ac63f941db86a10e923cfc20084691b121704695807b841e45fa002c2751a55000e001805b000a021c03d8d8b1ab607346458d19007601046a582cd01ca02bc6b8408385b234ea03dc66b0c36016c02086710c6618c430f85e509120abc274857700920234041808f1a2e35246b782cd011606e40e481c506e2334c67390e511aa097403d408b808235240728fe51efe0b4c04584691af236342f582d91a71023e02081cd011e34fc6af8d6301ca0b3423384d92409020e0208d3d0106039483b408f808207340478d471ada039416680af88ce0b4a047c1cd00c601040478fe50d421d243488d411a1e0b3405791131ae635a42f582d91a65023e02080e50152350412684d9008e32d2046c04118f631fc63e8c871902322416684d900d2119c34881cd008e3d941128c6d01c2093463540878c36000c02d86330c6218d430f8087092216a40d580c5081213a40468c7f18fa321c6448c8d011e19e42e18116811b016c2488409009216a40d580d90d2a02a47f286a10e92020c04682db04ea0322043c05b008219cc04382c50d2a0362062c0411916352c68c8d5b1b16363c072803b059a02be0e6846b05a5025605791c4810f187430d8003010e0eac34a84450c3e10d402d80410c6218d427480c501ba1d0c2f882ed012a07446a34095812a31d46838c951fa2341204ac09501c731ac16c8c9881bb01041ce8d4d1a36025465540c5809218742ff85f11d46031406d82cf0191036e63f8c8118ea408c63b40c981523f943508f7f0e92020c0648d6f1a4a11ac12c40c980c611a46cb823d039a34b2062c0411a7e350468490231a3d02a602080e501ba326a04cc041051902366b98d891ace1a446c64087890606a2041cd4f1aa2355c3488d58800b187404880c90e85000e30e86c108de016c02080db0092000c6b28c8b1a963464072800501fe3acc2b88495086a3f9435186af0e8a471465486951af60ee41e586710ce619ac31b8d87097e0994007c1810535001602080031a96322c02d8d1901ca036c0248d011fca1aa4387828d0082352c6ad907905f634ec14e8ea28007016c06d80490c6618c42f280f1010e003c0018489000a03947f286a10d461a9c3548f7f0e821abc373870f0132039421a80410ce619ac1d9846f238a0234166808319ea33dc649844719f21ba420e808b09ae140c12f408d88de19c430f8d4f1aa232742238d530dd2135c14a408381ca18cc31886350c6e06fc1d082fb03f22e2c27d8351045a29da002c631008218cc2f28489086a016c0248c7f18e631f46408c7501d2338c16681bf012a01a41db8c6b088e320c230808b033e1d1c2fd83cc8007016c0248087001e01040028003011a31fc6398c7d190231d46718069076e09d463b820f01521c2c7c1820b23f6020c082833118de05e482940a9859a0bec17b829d015231aa046c0e51fca1aa4387808d0133342c3e38cec811b03947f286a11e7e0104339866b07660234679827519de02fc0418331198e05e4807408d81ca3f9435386e70d421b140468d4f1aa20edc13a8d21017e0b2c1498331020a403c0bc8ccd040a05442b0846119be069c6a9408d81ca18cc3188635037e)) (q (ReplayFast.packedGroup 6 0x1c3c17c835900c603ac3e3805700bb18cc31540578082000c003825100920014000803705963ef4354870f05f2013c01dc6310c6e061c0208003000e09440248005000200dc1658fbd0d521c3c17c82fd06b218cc01d8229045a0a349408c5e807718c431b81870c664b840398c5f0ba601da01bc04104a234a4677803b00ae00f401b8d23192e2ed47de8d2b1a4e1aac2b3845920ad015e7f286a10d521aac362870f0ec61f1c5b58d211a5a015c1ac8fb91a620b3c22f8213242607a416940578c6218dc0c38635201e0cc41a38cc9037a1ec40ac896d1292055427b863f021e451201dccef0352010430e86730cd60e7c1b283b32266015c7f286a90d561c3c3b182fd24262dac05c8d311a5a11fc1b9902d0abe088c2ac40018082000c003825100920014319863100760e7c1aa8365075a0834000829d00ba348416682fd0e163dfc7f280578072015a02ec6330c6e0b2c17e870b1efe3dd47f28039018e32c465b81a306663cec65640018082094433886730cd60bfc3858f7f1eea3f9401c80570002031c658828101ae099202bc6350c6e015a01dc1e50082000c003825103520124002805d051a17442ee806f00763f94346888d0d5634a405c82cf05921d8c23e8d311a3a17ac21b8d26807718dc01c8037007632c40078c9480df0104128806f009e0b2c3188637030e18cc0f885fb0f6a1ef45d08c5f0e2a1cfc10b91531ffd01be1558d0480bb0a0400184170351015e0a38cb2809f18c43198530800f001c0d480030821001e024800700ba013c6358057000a31dc1658003190a03b4319863505f21c2438886af0ec601bc11a8075086a10e480383c3190501d63398041009e000c642804901da001c635805d00ae001463b82cb05f21c2435787110ec601bc16088190d66116464685eb190501be3188637030e18cc31a8881145e28fc21a809f252e120202bc633053a0a840e78c78809f001c056804f000632145da8c830092001463b82cb01da0be43858f65190216e4746404f976a001c02e86330c6e0a7406f4007800601240028c770596019c64280ed0c6218d46438c8108b6001c027805700b7135c2fb4057976a320c64381a90c6a18dc02387fb18da3d940a482e9001e089408981b4809f321c020800518ea31dc02480030ce2186c339866b0c6218d430f82c518d60aa437688670f0206dc2bd84d7066205d45c94007800a0104027831918ee320463a80490596001c5da85eb054a31ac63c80cb0e121bba003c3590006321422d8c870092001463b82cb00ce03b464183bb00ae011c0378c6d1eca06040bc80070449015e64386710cd6187c26b84dd09b231bc644817d21ca077c23b857b0219013e0028c8118ee31d41078049079e057437c8c6b0ea6015a024c0490006010463d80051a3e18d431b814706b2049c0208d4504a23ef435386e70ce218cc335863106ca05e40c08d47199633c42bd91d3037a01e446b856707463024555873903fa1c541a88ef10e0101260208cb50c6218d431b8049047e0d6400c86330c6218d431b8187181e04cc50240498082013c65a400798de06f46394005800a000c31986310c6e001c13a8d8105ce012402d81690082000c00286330c62001c13a8d8104ce19cc03d82bd1d1e0d6403a4007800a099c003829d1d460a7413a86330c62020c0249100810701046a58d19053e34ea003c27504ce010404580050c6618c40038e8f068a0d641a480750082000c12880631a9634646ad8cd500760b340e482831b1e17ac6bd845905a5001e13a8041000a19cc13382bd00f6001c045407b8c62012451f4007808218746a58d19011e363c1768006800b001404682750082000c041807b000a16c43398d811ae2021c1338084811f00ec16782ab1119020e001808b04b601ec00285b10c6618dc13a8d712556021c43f8d19007643c435087491d1a35ec2f58082811700140464087882606a2042c2c51a322ed401d90f11af63fbc7e7407b800a01046a585dd035101de03b85d70032175203bc79b0d56438a02dc2671a25001600281a880af2ed47468c82800b174420b8003800617440d480050829012630e80a5045e06c2002c05b0092015c0028d7680af01046a38d150ce62ed422282c5194e008c04240058092321c0208d4700b6345401d90f10d421d246b6800500060eec2f490e70b62015c6c440498092000c2e880ef035101260438bb300f601dc02d8003000a0124054808b0122343c64a8037011d02460208673058a18cc31a90071766012431886370076023c65082a9177a008c0b78cba811f18cc31885e90b62098c1ac82688117016c002804900823504684803b04c2420426e85b119960d24131408780f601dc02d80030352001402491330ba201043188635086a12242268455015206e40438d411a1200ec13084d703a1021e05480871a1e3254230803705a617a413082cf059a16c426c8d1b1a1640b468b4087807643c435086a30e821abc8e28ca108c20eec20f407b80ee016c020807b086a11142268d111a860254651407b800606a42e880ef0c6618d4803805b008219cc3188637058a2ef4011807b010e342464d8cb5064a025c060816e810f016c01180410ce60b1400280030ba2186c3188087192a25b407183590bda3a3a043c05b004618c431a8637010a08fc65840858c62) (ReplayFast.packedGroup 6 0xc402981188063396c01e84351bda41140a18e5e805700c40158190809305c41af40478a4a001a020d2f906fd00d600c8340804f0c341c58716801f0a9c8d44007800e311c1b48958800f25640038027023a003c4fc80350f6a31040fe8c00806b009c4fc800f180202940038167005308a400bc0170351009e0138035000e00a420c81a8801f2d540038041003204743da87151f220c3c0078c49172e1ef439f87b50e524ca47d28cdb263101060088aa513f201040238497008e009c01182470476225c0c88958808f189411c8958808300d408e87bd001e2e545a981c7189100e60748208804f30f40088aa516aa0c3c0078b9713f207bc6248027071208643b887390e2e307c09381330e5208a40688c01263242fc14782a7234628d40b083ef01e5003e1aa8367001e311c01ac0191881003e1b38c47000e003c014c02304522c0c03985d10fb61892007c007160627e4007832d07be06a2007c30d006a066c600400780222a92002c33100322e84198801918be19041c58007000a19841cb91b921321ecc3de846b03821c7439f83a3059e002607480090c090016008833100320012004c7350f0a090c1388067066d001e2d8838b0c8219740088007058e4be439d87b70e423e642db8bcd05cd001e0d4801107160cc400c86410cba22845028187000e198484c87b50f66079438a871d0011001e186838b0c82003c2db86030c022f340ab871f03d6079c38a8006801f06a41c5910d0f921f2c3e787150e421cfc1d281e50022002632e818712ce3bc40d780810375001e95d8208800b1d2c32e818716be048c0048b110cba061c5d0874b0c76001c8c58005031d001e32e874b1742061c5af8b110246001c450863b05e60bd400780050c5a497c3e4829f04050016125865d0e962e840c38b5f1622001c62d85870b0617442ff9303000a1c4c4568668801f147c0ab821b08d618140e087850429001e31d85d10cba06a400382f105ea003c01c906b05aa2f32004cb1111422e8400481a90082001e01483a30b6e001a020c63b0ba21974178800f059200e428f8157043611ac01dc0e90382082201cc5d1049616dc15b822924bd003e32e902926121cac1148721242e0ada004c63b18b6161c004800f205208ac4e6872b0e5e1ca439087cf0e722f340d7867d1e2602cc1d282cb020e00de235827c801f0a3c2f885ff24be1e9428f40098c76462c2198f07231a11ac1088704800f1cec3908bcc800b061c6158b11024608ca001cb8324da2fda000c1a90002020431a8637028e00040d480810c6218d4002805b0002001c00280030ce219cc3358047198a32e413f8273051632c4659868b04c9001e00081a9081a000c95580050ce2186c339866b0c6218d430f80810012135c277804702ee331465d82652702001a004c0010352020406a800580060004319861d0c3618c400780051b0e002413985c8801f00140018d89000218cc3188d871ada4aac2da8c6301024df2003c5b518c500161458000800718c4001800512d9000e00180390352000c000800704fe061431986310c6a18dc10e80370076003c09d8cc08077010433982c5008218cc6a38ca70552236a01bc00104fe3452001c0030002001c0c2861b0c6218d430f84e90bed000e0008007030a03dc2ff852f03aa00dc0019236806f01043398001000e09fc07b81d503320af40c2863312d20874470828b0105001e31a85ff0c6e001c2978037007648dc5a88005800a06a201dc1a9000e00040209133014a01fc1b9808102bd00e6000828b1b0d00de0d480070a5e18d42ff80010ce219cc335803b198200e401b804904ca48dc207857b00c901260ef80010ba244cc052938100fe039c71a4037807200ec66086330c6a187c01b9381043a450c21e403980760124000403780763304003852f0c6a17fc00086710c3619cc335861f04ca48dc207857b09de170a003c0070002186c30f81a9007600dc20784e90072013c6c58d871ae21364023404f807618d400086330c6218dc09d804982fe488a01cc0010c6218d41358cc0806f06a400386350bfe010431b8037007201246a38cfd1b0a35f4076845d0aca30245558133100e280405d8e9c809318d425f81f2807300ec00080811982186c31886350c3e13a408f4037807200da01dc0010c6a18dc0c18146807318d4000861b0c62187c274826a806f00043198d7d1ac615942068d87014a0912003c6710cd615da002c0810001000e11893808003000431b80410006001c1288049000a18d401b82cb00760e7c1b282fd0e163dfc7f280391f7e051c657403b8092000c0028007000200dc01d900f066202fc027805d00ae249a02ecced050234040528bfc80af0b2c03180eb07422ff412a896e809f0cc43188cfb1a261eb41408ccf1b020d1c0528d5507422ea201dc049000600140038001006e0b2c020825100c60d647de86a10d523dfc38782f900ba015c67d87c700de00ec027406f99f60b2c09281c11aea08942358d830bd60a8c69a40578092000c0028007000200dc165804104a23ef4354870f05f21aac3b1805700de11748f4406f86b2010412882cb1f7a1aa438782f900ba010412882cb1f7a1aa438782f905fa18cc3e89104809f010412882cb1f7a1aa4387804f05f1015e0208003000e09440248005000200dc1658fbd0d52))) (q (q (ReplayFast.packedGroup 6 0x2e8200cc049124d005e0248b9c802b01245964013800a23ca005c35b0001001e2ef8000800b0da400040038cce000600880050002002c009858108f6001c025818d0a4e00840018103005a08ec0d98299018617d4337806d00ee01fc210824f00e60afc1da933906f64d9a009c00500b5002e02b8005800a001e0248001003a008c0158042800b00540028001003a008c021853b000d00160008005000202742958011001600a403c807a801714bc0c380078092000400e8075024e0202002c079005200c2000c00100b606a400087dd00ad00060d48007006e0004002804300a6008c00980170032020c294801b004a0184005402b803200bc02080510431009601b800100f2011c00380430c8a014c002804b0036122401e80cf008a3aec0208019071200d401285ff0cfa1f240fe800306a6061a012c04b036617cc0278033051e0ad41598115065e0192009c0430046191424e8013008e01e4012801b09123aec020801901420c4c015907b0be6017414781a500a900ae18985ff24da04e43e481890f5601f42be8073033217d2012c023004a010a009c3310046004c012c02f02560062009c0230a52006c026801900170a5c01a40078022061c01b80530016009400b802b0a5201240098041003200d402f812d000d00ae011802f006e014c01280170022061c031830300320e3c005803500be09ec0b58047005601e401f807103ca01ec0a680030a26488a031c041006a017c9574025810a00440208037000a00040c3803503fa1ce403183a503ca01442448575003201bc0c98024800f00ac01a800500c21a1c012806f000d02161ab8002810700bc02180050022061c02f865280cb061c02f822a80c7018400c40598a5e14d401f404f80ca01ec0318032803f0c343238156803b06a400f800d00b60da402c90b70cda4b740908651009e007202cc3690ca2089c027c35b00b203e4027405980b2016a027c01106b6020c295804e810742dc830911f0491013e02c804e80eb00648a08043006a008c0308c67052e00a2036c47500d90196032807500f5020601a801902ca010a024c36706ca000a018c049006101fe0148049099d001e0c48519000d01f628d800680f7147400340798856001a03bc42f000d01d6218800680e7152400340718aa2001a037c547000d019625a800680c712dc00340498a46001a015c4af000d00860248021005500060008c5c80c30004055405f800208fa02ec00118c5016e00082dc80af000415d405380024402028c0010b55013e0008070809b0004672404b800222ca021c001186501060008ba8806b0004506402f80023152011c00118d100660008b64802f000458d400580023052001c96d0003000c00081a900860b4403040038022006401780230482000c08e83070f69000e001802f004609040028016805f010c00040298952001a001c355006a000416881a88003000c02580008007000c00c8966800700040258002802f0064017400386ca001400c804e8003013400081a905be02d2000c053009a0c240018f990f6a1c5400080292535000602980031f321ed438a804d0612014400b80410b02029c24c8229046e0c841858001006e182a028c05109ee0c2402980031f321ed43b384c3009a25d401b81d2800701340298309014a12e41148003144a286c40a81d7021220d401392e108d60b3c0e5803880070134052800300830dfc01bc2df0351000e0298051009a0cb41e38309014a12e4114863b108617f42e892b10b02029c0e1873b0f9606a416f839117060104001810522a620d497082cf006d014e0d4804d05be176a028c1a9009a0b7c202404d809a0c42009c5290025013602980510099014e184813300322812028c0610cba052c3ac81a9003207fc002804f86b22c42026d25d0611012e0bd81a8808b033c01e83a6808700340d4403f85c6001a00cc019002204743da8715007e164404480b6807f06a407d803f001a006408e87b50612173c38a8f970646185430b86130b420b845a4403f801a0c2418e8130807b12242948429094900c628b8006804b04cc6b54001800209da00dc0011d91004e0008676801b00440068369001a14ac1ee804d0bc61052006c011007a006c81b800d0062006436190d300261b5c00383dd0a56065c33187b50eee009201ec01307ba14ac266804b017900c64b680138026006c006803d00320f7405e813d0062040420d852b099a126c09390d3000e40dc0c581970a121de4771927c802700f405e813f002500f60c59101006314ac1ee935b007e003481b801b21a60f740ce80bd027e14ac26686290936049c14c81b30bea17fc20d8197000e00c409b85090ef61f3433d8c688063001c00c82010a121de43bd8ee30f9a467406640258dae257c76d8479089e106c5b789508037009408e87bb0f1a1ed438a80a50a560f749ad8011206e00c423c848906b2010c1aa803d000e0114027801107ba14ac09781a1024e08a400d80510146017a027c1ed1126142c2b7403d85a21d62018c03107ba14ac0088359023100c61ee807d0821009600883dd06b20094021835b206e0d641aa803d017a1d9410381dd006100f605e83590a560f749ad90370c32188c225803d099a10542088275043e476a01ec35900220f74295804c806300441ee852b009a0f7429584bb1b5e) (ReplayFast.packedGroup 4 0x19c00380010afe0c3430086030c860e2c01790b9029e00d4018852f0e721eac24d84df00660094276400f800e000418686010c06003c76c843f003d003e0d480010afe0c34321802b06721c7c3d58015004212740118029002e086c02c800e802b0034007c5f90039001e2fd80018002006c00085ff0fa60a3c00387131ef246a400a4007a53608a400390928003003c0038027061a1c4c771871d00023b62013d29b0452424a000c6430c06180400085bb004e42e41c5830d0e761f2c1d283a3241e070417a82ab064200ec389402787161c7c39087150e764a9a007c001061a003c76c803716bd003e30086030c8616ec007872b0e4200e485c400f8c86180c30080010b76009c0078b5e804f0c341908027106a4b84806871303820bd401dc6930222137c129403987160c34395872f0e523b8c3ce87cf0e723bc4085920f074a0c5c1d140378e3e1c8438a87290e7601aa018c3a500620e8a01ac7d100624632000c005006a000446e4035800a259a019c00512a500c60de8038805f1a7439087cf0e7619fc1d2803b0745007e2bf830d0716190c00f83390436070439187210f2a1cec2df83a300d200e2016c00b000a2412015c04903ed0006275800080531a0c00040258ca20002011c049172100860248b8a803b01245c1401b8092)) (q (ReplayFast.packedGroup 2 0x25bc098838b1de21c4c38a8e990e3a1ce4936920f21720e8c1d2800108d60b3c0e58008800706a4002800d05a21d82000c02d0002004400940018c02180c321830d000215fc003800f0ba2000c00a838b003e019c01790b9029e00d4018852f0e721eac24d84df09da00ca007c00f002b001400c400f801e) (ReplayFast.packedGroup 0 0x88003001600140098019120a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27649 : (runProg 6 (evenMask 217) (s27649,get4 s27649 0) p27649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h36 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4086 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z804,(R (R Z5041 u78 78) u127 127),Z804,Z804⟩,⟨(R Z1788 u36 36),(R (R Z5765 u56 56) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2842,Z7053,Z2842,Z2842⟩⟩,⟨⟨(R u84 Z187 84),Z4562,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5356 u36 36),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z6002 u99 99),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7787 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4804 u12 12),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),(R Z5480 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6342,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3522⟩,⟨⟨(R u92 Z584 92),(R Z4941 u78 78),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R (R Z1547 u78 78) u93 93),Z5603,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6682,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4303 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u53 53),Z5794,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2953 121),(R Z7184 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z289,(R (R Z4681 u56 56) u120 120),Z289,Z289⟩,⟨Z1079,Z5391,Z1079,Z1079⟩,⟨(R u57 Z2095 57),(R Z6074 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3351⟩,⟨⟨(R u65 Z430 65),(R Z4829 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5509 u36 36) u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),Z6414,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3575⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4963 u56 56) u78 78) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1614,(R (R Z5640 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u54 Z2579 54),Z6749,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4360 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1937,(R (R Z5825 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u57 Z3022 57),(R Z7349 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4739 u12 12) u36 36) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u118 118),(R (R Z5419 u36 36) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6154 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3413⟩,⟨⟨Z486,(R Z4859 u12 12),Z486,Z486⟩,⟨(R u92 Z1369 92),(R Z5535 u93 93),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2423,(R Z6506 u99 99),Z2423,Z2423⟩,Z3620⟩,⟨⟨(R u7 Z714 7),(R Z4984 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z5678 u36 36),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R Z6870 u108 108),Z2646,Z2646⟩,Z3868⟩⟩,⟨⟨⟨Z88,Z4430,Z88,Z88⟩,⟨(R u84 Z952 84),(R Z5333 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1990 7),(R Z5862 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7475 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4783 u12 12) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R (R Z5440 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z6262,Z2207,Z2207⟩,Z3469⟩,⟨⟨Z525,(R (R (R Z4886 u12 12) u56 56) u120 120),Z525,Z525⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5576 u93 93) u127 127),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2459,Z6606,Z2459,Z2459⟩,Z3691⟩,⟨⟨(R u71 Z751 71),(R Z5015 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1751,(R (R Z5722 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u84 Z2708 84),Z6900,(R u84 Z2708 84),(R u84 Z2708 84)⟩,(R Z4010 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4098 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z808 u78 78),(R (R Z5046 u78 78) u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1856,(R (R Z5771 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u117 Z2863 117),(R Z7078 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4590,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1015 84),(R (R Z5370 u56 56) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2067,Z6018,Z2067,Z2067⟩,⟨Z3317,(R Z7812 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4812 u12 12) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u120 120),Z5488,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6358,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3546⟩,⟨⟨Z599,(R Z4946 u78 78),Z599,Z599⟩,⟨Z1557,Z5609,Z1557,Z1557⟩,⟨(R u121 Z2547 121),(R Z6698 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4310 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R (R (R Z5255 u36 36) u56 56) u120 120),Z864,Z864⟩,⟨(R u117 Z1903 117),(R Z5801 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2961 121),(R Z7223 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,(R Z4690 u127 127),Z296,Z296⟩,⟨Z1088,(R Z5396 u127 127),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6094,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3357⟩,⟨⟨Z446,(R Z4836 u12 12),Z446,Z446⟩,⟨(R u92 Z1317 92),(R Z5513 u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u126 Z2388 126),Z6430,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3591⟩,⟨⟨Z653,(R (R (R Z4967 u36 36) u78 78) u93 93),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5650 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u118 118),(R Z6775 u108 108),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4370 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,Z5317,Z915,Z915⟩,⟨Z1957,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1957,Z1957⟩,⟨(R u57 Z3032 57),Z7374,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4744 u12 12) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z5423 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z6182,Z2171,Z2171⟩,Z3425⟩,⟨⟨Z490,(R (R (R Z4865 u12 12) u56 56) u120 120),Z490,Z490⟩,⟨(R u92 Z1375 92),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2431,Z6522,Z2431,Z2431⟩,Z3642⟩,⟨⟨(R u7 Z722 7),(R (R Z4990 u78 78) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R (R Z5686 u36 36) u127 127),Z1729,Z1729⟩,⟨Z2661,Z6887,Z2661,Z2661⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4466 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),(R Z5340 u36 36),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1996 7),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3118 u108 108),(R Z7601 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4789 u12 12),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R (R Z5453 u36 36) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6286,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3475⟩,⟨⟨Z538,(R (R Z4893 u12 12) u127 127),Z538,Z538⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5586 u93 93) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6630 u99 99),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3710⟩,⟨⟨Z768,(R Z5021 u78 78),Z768,Z768⟩,⟨Z1755,(R (R Z5735 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u117 Z2758 117),Z6937,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4022 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4114 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R (R Z5056 u78 78) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5777,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u57 Z2940 57),Z7119,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4610 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5375,Z1044,Z1044⟩,⟨(R Z2077 u120 120),Z6038,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3322⟩,⟨⟨(R u1 Z402 1),(R (R Z4816 u12 12) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1244 57),(R (R Z5496 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2325,Z6378,Z2325,Z2325⟩,Z3551⟩,⟨⟨Z606,(R (R Z4952 u78 78) u93 93),Z606,Z606⟩,⟨Z1574,(R (R Z5622 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2560,Z6713,Z2560,Z2560⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4326,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),Z5275,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1914 117),(R Z5810 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7279 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4723 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1107,(R (R Z5405 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u121 Z2123 121),Z6114,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3375⟩,⟨⟨Z458,(R (R Z4841 u12 12) u36 36),Z458,Z458⟩,⟨Z1341,(R (R Z5520 u93 93) u127 127),Z1341,Z1341⟩,⟨Z2402,Z6446,Z2402,Z2402⟩,Z3609⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4973 u78 78) u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u92 Z1649 92),(R Z5663 u36 36),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2613,Z6794,Z2613,Z2613⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4379 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),Z5325,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1974 u118 118),(R Z5842 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3047 121),(R Z7419 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4749 u12 12) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R Z5429 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u108 108),(R Z6218 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3443⟩,⟨⟨Z509,(R Z4870 u12 12),Z509,Z509⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5558 u93 93) u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2440,(R Z6574 u99 99),Z2440,Z2440⟩,Z3649⟩,⟨⟨(R u71 Z736 71),(R (R Z4995 u36 36) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1739,(R Z5693 u36 36),Z1739,Z1739⟩,⟨Z2666,Z6892,Z2666,Z2666⟩,(R Z3899 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4506 u36 36),Z141,Z141⟩,⟨(R u84 Z1003 84),Z5344,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2013 71),Z5966,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3205 126),(R Z7656 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4793 u12 12),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5465,Z1182,Z1182⟩,⟨(R (R Z2240 u99 99) u108 108),Z6306,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3500⟩,⟨⟨Z544,(R Z4922 u78 78),Z544,Z544⟩,⟨Z1464,(R (R (R Z5595 u36 36) u56 56) u120 120),Z1464,Z1464⟩,⟨Z2489,(R Z6646 u99 99),Z2489,Z2489⟩,Z3729⟩,⟨⟨Z778,(R (R Z5028 u78 78) u127 127),Z778,Z778⟩,⟨Z1759,(R Z5742 u127 127),Z1759,Z1759⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6967 u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z4058 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4262,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z5209,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1870 u108 108),(R Z5788 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7148 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z268,(R Z4646 u127 127),Z268,Z268⟩,⟨(R u117 Z1056 117),Z5382,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2082 u120 120),Z6054,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3333⟩,⟨⟨(R u65 Z422 65),(R (R Z4824 u12 12) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5502 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u125 125),Z6394,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3569⟩,⟨⟨Z621,(R Z4956 u78 78),Z621,Z621⟩,⟨(R (R Z1603 u93 93) u127 127),Z5630,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u54 Z2567 54),(R Z6727 u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4346,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,(R (R Z5300 u56 56) u120 120),Z895,Z895⟩,⟨Z1928,Z5817,Z1928,Z1928⟩,⟨Z3018,(R Z7303 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4735 u12 12) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1116,(R (R Z5415 u56 56) u120 120),Z1116,Z1116⟩,⟨Z2131,Z6138,Z2131,Z2131⟩,Z3386⟩,⟨⟨Z470,(R (R Z4847 u12 12) u36 36),Z470,Z470⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5529 u36 36) u56 56) u93 93) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,Z6482,Z2409,Z2409⟩,Z3615⟩,⟨⟨Z705,(R Z4980 u78 78),Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z5670 u36 36),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R Z6825 u108 108),Z2623,Z2623⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),(R Z5329 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),(R Z5852 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),(R Z7464 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4777 u12 12),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),Z5433,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z6238,Z2194,Z2194⟩,Z3452⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4880 u12 12) u56 56) u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5565 u93 93) u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2451 u127 127),Z6590,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3665⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R (R (R Z5705 u36 36) u56 56) u120 120),Z1744,Z1744⟩,⟨(R u84 Z2696 84),Z6896,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z3988 u12 12)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z4543 u56 56) u120 120),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5351 u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z2030,Z5982,Z2030,Z2030⟩,⟨Z3231,(R Z7772 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4799 u12 12) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5472 u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2248,Z6326,Z2248,Z2248⟩,Z3506⟩,⟨⟨(R u92 Z575 92),(R Z4937 u78 78),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5599,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2505 u108 108),Z6662,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3737⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5033 u56 56) u78 78) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1763,(R Z5752 u127 127),Z1763,Z1763⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7018 u99 99) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R (R Z4074 u36 36) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4089 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z805 u78 78),(R Z5042 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1789 u36 36),Z5766,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2843,Z7059,Z2843,Z2843⟩⟩,⟨⟨Z189,(R (R Z4578 u56 56) u120 120),Z189,Z189⟩,⟨(R u84 Z1012 84),(R (R (R Z5360 u36 36) u56 56) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2057,Z6006,Z2057,Z2057⟩,⟨(R u126 Z3302 126),(R Z7791 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z386,(R Z4805 u12 12),Z386,Z386⟩,⟨(R u84 Z1219 84),(R (R Z5485 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2295,Z6346,Z2295,Z2295⟩,Z3524⟩,⟨⟨(R u92 Z586 92),(R Z4942 u78 78),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1554,(R (R Z5605 u56 56) u120 120),Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z6686,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4304 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R Z5234 u93 93) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z5796,Z1899,Z1899⟩,⟨(R u121 Z2955 121),(R Z7198 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z292,(R (R Z4682 u56 56) u120 120),Z292,Z292⟩,⟨(R u54 Z1080 54),Z5392,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u57 Z2097 57),Z6078,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3352⟩,⟨⟨(R u65 Z431 65),(R Z4830 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5510 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),Z6418,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3577⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4964 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5641,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u58 58),(R Z6757 u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4362,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),(R Z5313 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u54 Z1940 54),(R Z5827 u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3029 57),Z7362,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4740 u12 12) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u118 118),(R Z5420 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6162,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3415⟩,⟨⟨(R Z487 u78 78),(R Z4860 u12 12),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u92 Z1370 92),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2426,Z6510,Z2426,Z2426⟩,Z3632⟩,⟨⟨(R u7 Z716 7),(R Z4985 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R (R Z5679 u36 36) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z6884,Z2652,Z2652⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4434,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R Z5334 u93 93),Z969,Z969⟩,⟨(R u7 Z1992 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7518 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4785 u12 12) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5441,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,(R Z6266 u99 99),Z2210,Z2210⟩,Z3470⟩,⟨⟨Z526,(R Z4887 u12 12),Z526,Z526⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2461,(R Z6614 u108 108),Z2461,Z2461⟩,Z3696⟩,⟨⟨Z754,(R (R (R Z5018 u56 56) u78 78) u120 120),Z754,Z754⟩,⟨Z1752,(R (R Z5729 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u84 Z2712 84),(R Z6913 u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩,(R Z4012 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4100 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z809,(R (R (R Z5048 u56 56) u78 78) u120 120),Z809,Z809⟩,⟨Z1857,Z5772,Z1857,Z1857⟩,⟨(R u117 Z2864 117),(R Z7091 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4594,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5371,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z2069,Z6022,Z2069,Z2069⟩,⟨Z3318,(R Z7814 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4813 u12 12) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R (R Z5491 u56 56) u120 120),Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),Z6366,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3547⟩,⟨⟨Z602,(R (R (R Z4949 u56 56) u78 78) u120 120),Z602,Z602⟩,⟨Z1560,(R (R Z5614 u56 56) u120 120),Z1560,Z1560⟩,⟨(R u121 Z2548 121),Z6702,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4314 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,(R (R Z5265 u56 56) u120 120),Z873,Z873⟩,⟨(R u117 Z1905 117),(R (R Z5804 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2962 121),(R Z7244 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4699 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u54 Z1089 54),(R (R Z5400 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2117 121),Z6098,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3359⟩,⟨⟨Z447,(R (R Z4837 u12 12) u127 127),Z447,Z447⟩,⟨(R u92 Z1326 92),(R Z5515 u93 93),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u126 Z2391 126),(R Z6434 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3593⟩,⟨⟨Z654,(R (R Z4968 u78 78) u93 93),Z654,Z654⟩,⟨(R u92 Z1637 92),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2608 u118 118),Z6788,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4372 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z5319,Z917,Z917⟩,⟨Z1961,(R Z5837 u127 127),Z1961,Z1961⟩,⟨(R u57 Z3033 57),(R (R Z7379 u99 99) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4745 u12 12) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z5425 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z6190,Z2180,Z2180⟩,Z3427⟩,⟨⟨(R Z491 u78 78),(R Z4866 u12 12),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1384,(R Z5549 u93 93),Z1384,Z1384⟩,⟨Z2432,Z6526,Z2432,Z2432⟩,Z3644⟩,⟨⟨(R u7 Z723 7),(R (R Z4991 u36 36) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u36 36),(R (R (R Z5690 u36 36) u56 56) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2662 u99 99),Z6888,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4478 u36 36),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1000 84),Z5341,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1997 7),Z5954,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3200 126),(R Z7615 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4790 u12 12),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5458,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6290,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3489⟩,⟨⟨Z540,(R (R (R Z4895 u12 12) u56 56) u120 120),Z540,Z540⟩,⟨(R u92 Z1443 92),(R Z5589 u36 36),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6634 u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3713⟩,⟨⟨Z772,(R Z5022 u78 78),Z772,Z772⟩,⟨Z1756,Z5736,Z1756,Z1756⟩,⟨(R u117 Z2761 117),(R Z6942 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R (R (R Z4038 u12 12) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4118 u78 78) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z821 1),(R (R Z5205 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1867 u99 99),(R (R Z5780 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u57 Z2941 57),(R Z7124 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4614,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5379 u56 56) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2079 u120 120),Z6042,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3323⟩,⟨⟨(R u65 Z415 65),(R (R Z4819 u12 12) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5497,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,Z6382,Z2334,Z2334⟩,Z3563⟩,⟨⟨Z609,(R Z4953 u78 78),Z609,Z609⟩,⟨(R Z1600 u93 93),(R Z5624 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u54 Z2561 54),Z6717,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4330,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R (R Z5282 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1919,(R (R Z5814 u56 56) u120 120),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7284,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4724 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,Z5406,Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6118,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3382⟩,⟨⟨Z459,(R (R Z4842 u12 12) u36 36),Z459,Z459⟩,⟨Z1358,(R (R Z5523 u36 36) u93 93),Z1358,Z1358⟩,⟨Z2403,(R Z6466 u99 99),Z2403,Z2403⟩,Z3611⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1656,(R Z5665 u36 36),Z1656,Z1656⟩,⟨Z2614,Z6795,Z2614,Z2614⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4380 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),(R Z5326 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1975 u118 118),(R (R Z5844 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3048 121),(R Z7430 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4750 u12 12) u78 78) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,Z6222,Z2187,Z2187⟩,Z3445⟩,⟨⟨Z512,(R (R (R Z4873 u12 12) u56 56) u120 120),Z512,Z512⟩,⟨(R u92 Z1423 92),(R Z5560 u93 93),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R Z2448 u127 127),Z6578,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3651⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z4999 u36 36) u56 56) u78 78) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,(R (R (R Z5695 u36 36) u56 56) u120 120),Z1740,Z1740⟩,⟨Z2668,Z6893,Z2668,Z2668⟩,(R (R Z3974 u12 12) u78 78)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4510 u36 36) u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5345,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u71 Z2018 71),Z5970,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3206 126),(R Z7701 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4796 u12 12) u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,Z5467,Z1184,Z1184⟩,⟨(R Z2241 u99 99),Z6314,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3501⟩,⟨⟨Z545,(R (R Z4925 u36 36) u78 78),Z545,Z545⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5596 u36 36),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2501 u108 108),(R Z6650 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3732⟩,⟨⟨(R Z779 u12 12),(R Z5029 u78 78),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1760,(R (R Z5744 u56 56) u120 120),Z1760,Z1760⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6978 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4061 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4278,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R Z5219 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5790,Z1871,Z1871⟩,⟨(R u121 Z2949 121),(R (R Z7154 u99 99) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z269,(R (R Z4662 u56 56) u120 120),Z269,Z269⟩,⟨(R Z1070 u93 93),(R (R Z5387 u56 56) u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,Z3337⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4825 u12 12) u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u93 93),(R (R Z5506 u56 56) u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2345 u125 125),Z6398,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3570⟩,⟨⟨Z625,(R Z4958 u78 78),Z625,Z625⟩,⟨(R Z1604 u127 127),(R Z5631 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u54 Z2572 54),Z6739,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4357 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z5301,Z897,Z897⟩,⟨(R u54 Z1930 54),Z5818,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z3019 57),(R Z7316 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4736 u12 12) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1119,Z1119⟩,⟨Z2136,(R Z6142 u99 99),Z2136,Z2136⟩,Z3388⟩,⟨⟨Z476,(R (R (R Z4848 u12 12) u36 36) u127 127),Z476,Z476⟩,⟨(R Z1364 u28 28),(R (R (R Z5531 u36 36) u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2413,Z6486,Z2413,Z2413⟩,Z3616⟩,⟨⟨(R u7 Z707 7),(R Z4981 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R (R Z5671 u36 36) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,(R Z6835 u108 108),Z2626,Z2626⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4418 u93 93) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),(R Z5330 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1984 7),(R (R Z5854 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3069 u127 127),Z7465,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z334,(R Z4778 u12 12),Z334,Z334⟩,⟨(R u7 Z1149 7),Z5434,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z6242,Z2196,Z2196⟩,Z3454⟩,⟨⟨Z519,(R Z4881 u12 12),Z519,Z519⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2452 u127 127),Z6594,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3668⟩,⟨⟨(R u71 Z746 71),(R Z5010 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R (R (R (R Z5706 u36 36) u56 56) u120 120) u127 127),Z1746,Z1746⟩,⟨(R u84 Z2701 84),(R Z6897 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z3990 u12 12)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4546,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1008 84),(R Z5353 u36 36),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2052 u36 36),Z5986,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7778 u99 99) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4800 u12 12),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1206 u56 56),Z5475,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2254,Z6330,Z2254,Z2254⟩,Z3517⟩,⟨⟨Z577,(R (R Z4938 u78 78) u93 93),Z577,Z577⟩,⟨(R u126 Z1539 126),Z5600,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2506 u108 108),Z6666,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3739⟩,⟨⟨Z791,(R Z5034 u78 78),Z791,Z791⟩,⟨Z1764,Z5755,Z1764,Z1764⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7023 u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4078 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4091 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u78 78),(R (R (R Z5044 u56 56) u78 78) u120 120),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1790 u36 36),(R Z5767 u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7064 u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4582,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5361 u36 36),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2058,Z6010,Z2058,Z2058⟩,⟨(R u126 Z3306 126),(R Z7792 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,(R (R (R Z4810 u12 12) u56 56) u120 120),Z387,Z387⟩,⟨(R u84 Z1220 84),Z5486,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2308,Z6350,Z2308,Z2308⟩,Z3525⟩,⟨⟨(R u92 Z589 92),(R Z4944 u78 78),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1555,Z5606,Z1555,Z1555⟩,⟨(R u121 Z2542 121),(R Z6690 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4305,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R Z5244 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1900 117),(R (R Z5799 u56 56) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2956 121),Z7199,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4683 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1082,(R (R Z5394 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u57 Z2100 57),Z6082,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3353⟩,⟨⟨Z436,(R Z4832 u12 12),Z436,Z436⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5511 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2382 126),(R Z6422 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3579⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4965 u78 78) u127 127),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5642 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2589,(R Z6760 u108 108),Z2589,Z2589⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4366 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z5314,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1951,(R (R Z5829 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u57 Z3030 57),Z7364,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4741 u12 12) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u118 118),(R Z5421 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6166,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R Z488 u78 78),(R Z4861 u12 12),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u92 Z1372 92),(R Z5540 u93 93),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2427,Z6514,Z2427,Z2427⟩,Z3633⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1706 u99 99),(R Z5682 u36 36),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2657,Z6885,Z2657,Z2657⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4446,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1993 7),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7535 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4786 u12 12),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5442 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,Z6270,Z2212,Z2212⟩,Z3471⟩,⟨⟨Z529,(R (R Z4888 u12 12) u127 127),Z529,Z529⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2463,Z6622,Z2463,Z2463⟩,Z3707⟩,⟨⟨Z758,(R Z5019 u78 78),Z758,Z758⟩,⟨Z1753,(R Z5731 u127 127),Z1753,Z1753⟩,⟨(R Z2713 u120 120),Z6923,(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4014 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4110 u56 56) u78 78) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z810 u78 78),(R (R (R Z5054 u56 56) u78 78) u120 120),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1860,(R Z5773 u127 127),Z1860,Z1860⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7103 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4598,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1019 84),(R Z5372 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2071,Z6026,Z2071,Z2071⟩,⟨Z3319,(R (R Z7827 u99 99) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4814 u12 12) u36 36) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5492,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6370,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3548⟩,⟨⟨Z603,(R Z4950 u78 78),Z603,Z603⟩,⟨Z1563,Z5615,Z1563,Z1563⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6706,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z5266,Z882,Z882⟩,⟨(R u117 Z1909 117),Z5805,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2963 121),(R Z7261 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4702,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1103,(R Z5402 u127 127),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z6102,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372⟩,⟨⟨Z450,(R (R Z4839 u12 12) u36 36),Z450,Z450⟩,⟨(R u92 Z1328 92),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2396 u78 78),Z6438,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3595⟩,⟨⟨Z657,(R (R Z4969 u78 78) u93 93),Z657,Z657⟩,⟨(R u92 Z1638 92),(R Z5652 u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2611 u118 118),(R Z6789 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4376 u36 36) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z5320,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1963,(R (R Z5840 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u57 Z3034 57),(R Z7384 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4746 u12 12) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R Z5426 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u108 108),Z6198,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3428⟩,⟨⟨(R Z492 u78 78),(R (R Z4867 u12 12) u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1386,(R (R Z5550 u93 93) u127 127),Z1386,Z1386⟩,⟨Z2434,Z6530,Z2434,Z2434⟩,Z3645⟩,⟨⟨(R u7 Z725 7),(R (R Z4992 u36 36) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u36 36),(R Z5691 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2663 u99 99),Z6889,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4502 u36 36) u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5342,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u71 Z2007 71),Z5958,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3202 126),(R Z7627 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4791 u12 12),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R (R Z5461 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2238 u108 108),Z6294,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3491⟩,⟨⟨Z541,(R (R (R Z4901 u12 12) u56 56) u120 120),Z541,Z541⟩,⟨Z1459,(R Z5590 u36 36),Z1459,Z1459⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6638 u99 99) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3715⟩,⟨⟨Z773,(R Z5023 u78 78),Z773,Z773⟩,⟨Z1757,(R (R Z5740 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u117 Z2764 117),Z6943,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R (R Z4039 u12 12) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4241 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z5206,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5786 u56 56) u120 120),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u57 Z2946 57),(R Z7141 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,(R Z4618 u127 127),Z247,Z247⟩,⟨(R Z1049 u53 53),Z5380,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2080 u120 120),Z6046,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3325⟩,⟨⟨(R u65 Z418 65),(R (R Z4820 u12 12) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5498 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2336,(R Z6386 u108 108),Z2336,Z2336⟩,Z3564⟩,⟨⟨Z615,(R (R Z4954 u36 36) u78 78),Z615,Z615⟩,⟨(R (R Z1601 u93 93) u127 127),Z5626,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2564,Z6719,Z2564,Z2564⟩,Z3789⟩⟩,⟨⟨⟨Z35,Z4334,Z35,Z35⟩,⟨(R u84 Z891 84),(R (R Z5289 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1924,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7287 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1110,(R Z5407 u127 127),Z1110,Z1110⟩,⟨(R u121 Z2126 121),Z6126,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨Z460,(R (R Z4844 u12 12) u36 36),Z460,Z460⟩,⟨Z1359,(R (R Z5525 u36 36) u93 93),Z1359,Z1359⟩,⟨Z2404,Z6474,Z2404,Z2404⟩,Z3613⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4978 u78 78) u93 93) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R Z5666 u36 36),Z1659,Z1659⟩,⟨Z2619,(R Z6802 u108 108),Z2619,Z2619⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4400 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R Z5327 u93 93),Z943,Z943⟩,⟨(R Z1976 u118 118),(R (R Z5850 u56 56) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3058 121),(R Z7440 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4774 u12 12),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z5431 u36 36),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2188 u108 108),Z6226,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3446⟩,⟨⟨(R Z514 u12 12),(R (R Z4875 u12 12) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2449,Z6582,Z2449,Z2449⟩,Z3661⟩,⟨⟨(R u71 Z740 71),(R (R Z5000 u36 36) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,(R Z5696 u36 36),Z1741,Z1741⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z6894 u99 99),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,(R (R Z3976 u12 12) u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4518,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5349 u56 56) u120 120),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u71 Z2019 71),Z5974,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3209 126),(R Z7708 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4797 u12 12),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1196,(R (R Z5470 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2243,Z6318,Z2243,Z2243⟩,Z3503⟩,⟨⟨Z573,(R (R (R Z4934 u56 56) u78 78) u120 120),Z573,Z573⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5597 u36 36) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2502 u108 108),Z6654,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3733⟩,⟨⟨(R Z780 u12 12),(R Z5030 u78 78),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1761,(R (R Z5750 u56 56) u120 120),Z1761,Z1761⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6988 u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4062 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4301 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z5221 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z5791,Z1893,Z1893⟩,⟨(R u121 Z2951 121),(R Z7159 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z270,(R (R Z4663 u56 56) u120 120),Z270,Z270⟩,⟨Z1076,(R Z5389 u127 127),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z6066,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3339⟩,⟨⟨(R u65 Z427 65),(R Z4827 u12 12),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1288,Z1288⟩,⟨(R Z2346 u125 125),Z6402,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3572⟩,⟨⟨Z638,(R Z4959 u78 78),Z638,Z638⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5635 u56 56) u120 120),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u54 Z2573 54),(R Z6744 u108 108),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4358 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),(R (R Z5304 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1931,(R (R Z5820 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z7328 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4737 u12 12) u78 78) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),(R Z5417 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2140,Z6146,Z2140,Z2140⟩,Z3390⟩,⟨⟨Z481,(R (R (R Z4856 u12 12) u56 56) u120 120),Z481,Z481⟩,⟨(R Z1365 u28 28),(R Z5533 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2415,Z6498,Z2415,Z2415⟩,Z3618⟩,⟨⟨(R u7 Z710 7),(R Z4982 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),(R Z5673 u36 36),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2632,(R Z6852 u108 108),Z2632,Z2632⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4422 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),(R Z5331 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1986 7),(R (R Z5860 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R (R Z7470 u99 99) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4781 u12 12) u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z5435,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z6250,Z2198,Z2198⟩,Z3456⟩,⟨⟨Z522,(R (R Z4882 u12 12) u127 127),Z522,Z522⟩,⟨(R u92 Z1430 92),(R Z5570 u93 93),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2453 u127 127),Z6598,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3670⟩,⟨⟨(R u71 Z748 71),(R Z5013 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1749,(R (R Z5714 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u84 Z2702 84),Z6898,(R u84 Z2702 84),(R u84 Z2702 84)⟩,(R Z3998 u12 12)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4550 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1009 84),(R Z5354 u36 36),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z2053 u36 36) u56 56),Z5994,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7779 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4801 u12 12) u36 36),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5478 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6334 u108 108),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3519⟩,⟨⟨(R u92 Z578 92),(R Z4939 u78 78),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u126 Z1541 126),Z5601,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,(R Z6674 u108 108),Z2507,Z2507⟩,Z3741⟩,⟨⟨Z802,(R (R Z5035 u78 78) u127 127),Z802,Z802⟩,⟨Z1782,(R (R Z5758 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7044,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4080 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4093 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z807 u78 78),(R Z5045 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1791,Z5768,Z1791,Z1791⟩,⟨(R Z2851 u53 53),Z7073,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4586 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5366,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z2061,(R Z6014 u108 108),Z2061,Z2061⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7793 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4811 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1225 84),(R Z5487 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2310,Z6354,Z2310,Z2310⟩,Z3545⟩,⟨⟨(R Z594 u108 108),(R Z4945 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1556,(R Z5607 u127 127),Z1556,Z1556⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6694 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R Z5253 u36 36),Z859,Z859⟩,⟨Z1902,Z5800,Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R Z7211 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4686,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u54 Z1083 54),Z5395,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2112 121),(R Z6086 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3355⟩,⟨⟨Z440,(R (R (R Z4835 u12 12) u56 56) u120 120),Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5512 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),Z6426,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3589⟩,⟨⟨(R Z651 u93 93),(R (R Z4966 u78 78) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5644 u56 56) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2602,Z6764,Z2602,Z2602⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4368 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,Z5316,Z909,Z909⟩,⟨Z1954,(R (R Z5835 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u57 Z3031 57),(R Z7366 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4742 u12 12) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R Z5422 u93 93),Z1129,Z1129⟩,⟨(R (R Z2162 u46 46) u58 58),Z6174,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R Z489 u78 78),(R Z4862 u12 12),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u92 Z1373 92),(R (R Z5541 u93 93) u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2428,(R Z6518 u108 108),Z2428,Z2428⟩,Z3635⟩,⟨⟨(R u7 Z720 7),(R Z4989 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R (R Z5684 u36 36) u56 56) u120 120),Z1712,Z1712⟩,⟨(R Z2660 u99 99),Z6886,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4462,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z5339 u93 93) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u7 Z1995 7),(R Z5868 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u92 Z3106 92),(R Z7574 u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4788 u12 12),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5451 u36 36) u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2234,Z6282,Z2234,Z2234⟩,Z3472⟩,⟨⟨Z535,(R (R (R Z4891 u12 12) u56 56) u120 120),Z535,Z535⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2472,Z6626,Z2472,Z2472⟩,Z3708⟩,⟨⟨Z761,(R (R Z5020 u78 78) u127 127),Z761,Z761⟩,⟨Z1754,Z5732,Z1754,Z1754⟩,⟨(R u117 Z2757 117),(R Z6928 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4018 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1863,(R (R Z5776 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u57 Z2939 57),(R Z7114 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4602,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5374,Z1023,Z1023⟩,⟨Z2074,Z6030,Z2074,Z2074⟩,Z3321⟩,⟨⟨(R u1 Z401 1),(R (R Z4815 u12 12) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1242 57),Z5494,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6374 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨Z605,(R (R Z4951 u78 78) u127 127),Z605,Z605⟩,⟨Z1566,(R Z5616 u127 127),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6710,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4322 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,(R (R Z5274 u56 56) u120 120),Z884,Z884⟩,⟨(R u117 Z1911 117),(R Z5806 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7268 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4722 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1104,Z5403,Z1104,Z1104⟩,⟨(R u121 Z2121 121),Z6110,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3373⟩,⟨⟨Z457,(R (R Z4840 u12 12) u36 36),Z457,Z457⟩,⟨Z1339,(R Z5519 u93 93),Z1339,Z1339⟩,⟨Z2401,Z6442,Z2401,Z2401⟩,Z3596⟩,⟨⟨Z663,(R (R Z4970 u78 78) u93 93),Z663,Z663⟩,⟨Z1640,(R (R (R Z5660 u36 36) u56 56) u120 120),Z1640,Z1640⟩,⟨(R Z2612 u118 118),Z6790,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4377 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R (R Z5324 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1971 u118 118),Z5841,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3046 121),(R Z7407 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4748 u12 12) u56 56) u78 78) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u108 108),Z6214,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3430⟩,⟨⟨Z493,(R Z4869 u12 12),Z493,Z493⟩,⟨Z1393,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1393,Z1393⟩,⟨Z2438,Z6570,Z2438,Z2438⟩,Z3647⟩,⟨⟨(R u71 Z733 71),(R (R Z4993 u36 36) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1736 u36 36),(R (R Z5692 u36 36) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2664 u99 99),Z6890,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4504 u36 36) u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z5343,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2012 71),Z5962,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),(R Z7639 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4792 u12 12),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5463 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6298,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3498⟩,⟨⟨Z543,(R (R (R (R Z4902 u12 12) u56 56) u120 120) u127 127),Z543,Z543⟩,⟨Z1461,(R Z5591 u36 36),Z1461,Z1461⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6642 u99 99),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3716⟩,⟨⟨Z774,(R (R (R Z5026 u56 56) u78 78) u120 120),Z774,Z774⟩,⟨Z1758,Z5741,Z1758,Z1758⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6955 u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,(R (R Z4046 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4254,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R Z5208 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u57 Z2947 57),Z7142,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z267,(R (R Z4640 u56 56) u120 120),Z267,Z267⟩,⟨Z1050,(R Z5381 u127 127),Z1050,Z1050⟩,⟨(R Z2081 u120 120),Z6050,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3326⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4823 u12 12) u56 56) u93 93) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R (R Z5500 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u125 125),Z6390,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3566⟩,⟨⟨Z620,(R Z4955 u78 78),Z620,Z620⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5629 u56 56) u120 120),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u54 Z2566 54),Z6720,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4338,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R (R Z5295 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u54 Z1927 54),(R Z5816 u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7298,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4730 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1113,(R (R Z5409 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u121 Z2128 121),Z6134,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z4846 u12 12) u36 36) u56 56) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1362 u28 28),(R (R Z5526 u36 36) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2407,(R Z6478 u108 108),Z2407,Z2407⟩,Z3614⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4979 u36 36) u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R (R Z5669 u36 36) u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6818,Z2620,Z2620⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4409 u56 56) u93 93) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z944 84),(R (R Z5328 u36 36) u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1977,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R Z7457 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4775 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z5432,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z6234,Z2189,Z2189⟩,Z3451⟩,⟨⟨(R Z515 u12 12),(R Z4876 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u92 Z1426 92),(R Z5564 u93 93),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2450 u127 127),(R Z6586 u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3663⟩,⟨⟨(R u71 Z742 71),(R Z5006 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R (R (R Z5699 u36 36) u56 56) u120 120),Z1743,Z1743⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z6895,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,(R Z3986 u12 12)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z4542 u56 56) u120 120),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1006 84),Z5350,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2023 71),Z5978,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7719 u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4798 u12 12) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),Z5471,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2245,(R Z6322 u99 99),Z2245,Z2245⟩,Z3505⟩,⟨⟨Z574,(R Z4935 u78 78),Z574,Z574⟩,⟨(R (R Z1471 u30 30) u61 61),Z5598,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2503 u108 108),(R Z6658 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3735⟩,⟨⟨(R Z781 u12 12),(R Z5031 u78 78),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1762,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1762,Z1762⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7005 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4063 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4302 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z5225 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u53 53),(R (R Z5793 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2952 121),(R Z7163 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z271,(R Z4670 u127 127),Z271,Z271⟩,⟨Z1077,Z5390,Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z6070,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3341⟩,⟨⟨(R u65 Z428 65),(R Z4828 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1296,(R Z5508 u127 127),Z1296,Z1296⟩,⟨(R Z2347 u125 125),Z6406,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3574⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4960 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1606,Z5636,Z1606,Z1606⟩,⟨Z2576,Z6748,Z2576,Z2576⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4359 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),(R (R Z5310 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u54 Z1934 54),Z5821,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3021 57),(R Z7339 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4738 u12 12) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),(R Z5418 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2151,Z6150,Z2151,Z2151⟩,Z3412⟩,⟨⟨Z482,(R (R Z4858 u12 12) u127 127),Z482,Z482⟩,⟨(R Z1366 u28 28),(R Z5534 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2417,Z6502,Z2417,Z2417⟩,Z3619⟩,⟨⟨(R u7 Z713 7),(R Z4983 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5677 u36 36) u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2637,(R Z6859 u108 108),Z2637,Z2637⟩,Z3866⟩⟩,⟨⟨⟨Z87,Z4426,Z87,Z87⟩,⟨(R u84 Z950 84),(R Z5332 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1987 7),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7471 u99 99),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4782 u12 12),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z5437,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2202,Z6258,Z2202,Z2202⟩,Z3458⟩,⟨⟨Z523,(R Z4883 u12 12),Z523,Z523⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2454,(R Z6602 u99 99),Z2454,Z2454⟩,Z3689⟩,⟨⟨(R u71 Z749 71),(R Z5014 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,Z5715,Z1750,Z1750⟩,⟨(R u84 Z2707 84),Z6899,(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R (R Z4002 u12 12) u36 36)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4554,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5355 u36 36),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R (R Z2055 u36 36) u56 56),Z5998,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7783 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4803 u12 12),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5479,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2265 u12 12),Z6338,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3521⟩,⟨⟨(R u92 Z580 92),(R (R Z4940 u36 36) u78 78),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u126 Z1544 126),Z5602,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2509 57),Z6678,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3750⟩,⟨⟨Z803,(R (R (R Z5039 u56 56) u78 78) u120 120),Z803,Z803⟩,⟨(R Z1787 u36 36),(R Z5760 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2825,(R Z7049 u108 108),Z2825,Z2825⟩,(R Z4082 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27649 ok27649)
