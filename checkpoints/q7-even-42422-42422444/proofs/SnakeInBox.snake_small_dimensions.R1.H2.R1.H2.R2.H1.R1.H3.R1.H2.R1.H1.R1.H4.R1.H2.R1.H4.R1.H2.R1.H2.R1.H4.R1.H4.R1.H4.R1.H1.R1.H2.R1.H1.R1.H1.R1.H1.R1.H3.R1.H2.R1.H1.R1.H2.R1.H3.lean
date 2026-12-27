import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s25395 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128654404042796) (lf 155653) (lf 155653)) (node (lf 10920688686960707141640) (lf 1130534359092019232) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7584096337) (lf 3293455)) (node (node (lf 7527046280383705464964) (lf 1035933474257109050) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 1130522267014070342) (lf 62125695672337) (lf 62125695672337)) (lf 52232909905947) (lf 3514795)) (node (node (lf 1499295) (lf 13691027532) (lf 1499295) (lf 1499295)) (node (lf 105015575691422) (lf 7010429357724455305228) (lf 105015575691422) (lf 105015575691422)) (lf 61029808365639) (lf 774704901707366428)) (node (node (lf 87046201075363972919820304) (lf 1130488177992351752) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979623499) (lf 972885277557686320) (lf 58829979623499) (lf 58829979623499)) (lf 132506990739664) (lf 105564391079976))) (node (node (node (lf 1597603) (lf 112162266251316) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 1130514568285077542) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14698586323) (lf 3457325)) (node (node (lf 1302667) (lf 1053962166686400570) (lf 1302667) (lf 1302667)) (node (lf 4094074901) (lf 1130534362850115672) (lf 4094074901) (lf 4094074901)) (lf 15101305037) (lf 3375473)) (node (node (lf 1269787) (lf 128657088397396) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 7010483408616565243930) (lf 5033730115) (lf 5033730115)) (lf 132506789404841) (lf 98966515908636)) (node (node (lf 11208532131) (lf 1130484879725854732) (lf 11208532131) (lf 11208532131)) (node (lf 8634058123378647646346) (lf 8781541996272953114686) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1126035161941164210) (lf 11275108392))) (node (node (node (lf 13221601413) (lf 126455917625396) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1130534359763107882) (lf 26941055082509) (lf 26941055082509)) (lf 990910679573217476) (lf 3547567)) (node (node (lf 5436088337) (lf 8486421113790339317824) (lf 5436088337) (lf 5436088337)) (node (lf 3691421737) (lf 7305658325498614562824) (lf 3691421737) (lf 3691421737)) (lf 1008928926708908190) (lf 3506557)) (node (node (lf 18143888236557) (lf 14630551642) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 127554355068964) (lf 55531042086981) (lf 55531042086981)) (lf 9224435015574619766954) (lf 117658213859356)) (node (node (lf 99517413531813) (lf 1130488178797658132) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132676) (lf 1044949475913236548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1900760) (lf 981879282807029804))) (node (node (node (lf 352267) (lf 8855401025763917086774) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 972881980969123902) (lf 3154468903) (lf 3154468903)) (lf 1777753) (lf 3424597)) (node (node (lf 1220629) (lf 1035933474257403968) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 8781505937789120135176) (lf 4362575925) (lf 4362575925)) (lf 1013431976714764496) (lf 119856096297018)) (node (node (lf 6375612447) (lf 16107044964) (lf 6375612447) (lf 6375612447)) (node (lf 5436399685) (lf 1044949473899970598) (lf 5436399685) (lf 5436399685)) (lf 13503516619794991923246) (lf 6715425583125804515368)) (node (node (lf 819750800968704162) (lf 1130522264061280282) (lf 819750800968704162) (lf 819750800968704162)) (lf 7449862223) (lf 3252619) (lf 7896161321232462676012)))) (node (node (node (node (lf 548883) (lf 954862082686664756) (lf 548883) (lf 548883)) (node (lf 128104447385737) (lf 137999715532836) (lf 128104447385737) (lf 128104447385737)) (lf 132506252353741) (lf 3440925)) (node (node (lf 253969) (lf 954875276826345530) (lf 253969) (lf 253969)) (node (lf 91882494582086001678942224) (lf 1130517869235929162) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12765696389844703002650) (lf 3457381)) (node (node (lf 117659959279762) (lf 8634040113371674230868) (lf 117659959279762) (lf 117659959279762)) (node (lf 35738356260897) (lf 7674701295563557027852) (lf 35738356260897) (lf 35738356260897)) (lf 61029808136231) (lf 774704904525938716)) (node (node (lf 15100813471) (lf 1130496974085505032) (lf 15100813471) (lf 15100813471)) (node (lf 99740291179273090748661770) (lf 127557845057584) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 811059) (lf 7896161319033439420456))) (node (node (node (lf 1409359877) (lf 8855392017465150701620) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 138004279902246) (lf 129204227498147) (lf 129204227498147)) (lf 14430134467) (lf 3244337)) (node (node (lf 1695903) (lf 15033172026) (lf 1695903) (lf 1695903)) (node (lf 12148162724) (lf 6051198663690790535176) (lf 12148162724) (lf 12148162724)) (lf 14832738461) (lf 3482023)) (node (node (lf 50031738707987) (lf 1008923970986836054) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 891800691847594016) (lf 14161584323) (lf 14161584323)) (lf 61030076801099) (lf 954848888547131420)) (node (node (lf 15235080355) (lf 1130494775330652172) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 1044949475510583358) (lf 44535388872717) (lf 44535388872717)) (lf 2023543) (lf 810742494819418156))) (node (node (node (lf 73735) (lf 12214288438) (lf 73735) (lf 73735)) (node (lf 11068316686594672459788) (lf 138002265882672) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 990910679573102740) (lf 3408201)) (node (node (lf 14026940557) (lf 8634031095177303195712) (lf 14026940557) (lf 14026940557)) (node (lf 33539064422427) (lf 7305676339897124077576) (lf 33539064422427) (lf 33539064422427)) (lf 53332690018385) (lf 774711504212951080)) (node (node (lf 88521223397525) (lf 8855491117547673960538) (lf 88521223397525) (lf 88521223397525)) (node (lf 954875284410613892) (lf 7969876235535350530084) (lf 954875284410613892) (lf 954875284410613892)) (lf 15906726061) (lf 1080949679992897564)) (node (node (lf 810740302977712260) (lf 1130517865612050452) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8707854107422429315212) (lf 1044949476047454278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007675) (lf 1080958476085575724))) (node (node (node (lf 1400971) (lf 1035927976699265078) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 1130534361105285182) (lf 7449468967) (lf 7449468967)) (lf 6510288981) (lf 3359063)) (node (node (lf 14295408787) (lf 128655746220096) (lf 14295408787) (lf 14295408787)) (node (lf 4094074909) (lf 8191237149027105013768) (lf 4094074909) (lf 4094074909)) (lf 1013430876934635680) (lf 14362001419)) (node (node (lf 1319071) (lf 131957099724906) (lf 1319071) (lf 1319071)) (node (lf 5436399625) (lf 7969849217236121141290) (lf 5436399625) (lf 5436399625)) (lf 1080995317913600174) (lf 819747495050919976)) (node (node (lf 1035927981531652258) (lf 1130493677161185312) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 16040730831) (lf 3482023) (lf 116559775957036)))) (node (node (node (node (lf 1204357) (lf 12080070708) (lf 1204357) (lf 1204357)) (node (lf 127554691580040) (lf 1130517866685792292) (lf 127554691580040) (lf 127554691580040)) (lf 1080978823360118928) (lf 3162407)) (node (node (lf 385055) (lf 116554944118842) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 1130534361910591562) (lf 3691421747) (lf 3691421747)) (lf 9224371956933029609626) (lf 3424615)) (node (node (lf 1319049) (lf 8634085149367948017748) (lf 1319049) (lf 1319049)) (node (lf 4362575905) (lf 7010483405318030360596) (lf 4362575905) (lf 4362575905)) (lf 131407277777063) (lf 810733698726395932)) (node (node (lf 12953329809) (lf 1130511267736879112) (lf 12953329809) (lf 12953329809)) (node (lf 129206509478091) (lf 7969876249829001691198) (lf 129206509478091) (lf 129206509478091)) (lf 2023635) (lf 8265105207707556298792))) (node (node (node (lf 2483134469) (lf 117659824472116) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981793255562) (lf 1130507971483648042) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1744981) (lf 3424565)) (node (node (lf 1140957193) (lf 1080990361923141690) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 6125057697579801018376) (lf 1499191) (lf 1499191)) (lf 105784551419033653416149022) (lf 3449251)) (node (node (lf 85232590957988797898440714) (lf 1053959967663226966) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15235342531) (lf 7305766425083811184672) (lf 15235342531) (lf 15235342531)) (lf 13355992209000575549482) (lf 1080949679992553500)) (node (node (lf 1351717) (lf 1130507969470382092) (lf 1351717) (lf 1351717)) (node (lf 121510062301387) (lf 1044957172092092478) (lf 121510062301387) (lf 121510062301387)) (lf 2023655) (lf 8043591158634331406380))) (node (node (node (lf 2751537157) (lf 7822338321638029361206) (lf 2751537157) (lf 2751537157)) (node (lf 129753983303820) (lf 16846225456) (lf 129753983303820) (lf 129753983303820)) (lf 65427317907527) (lf 3244363)) (node (node (lf 1204243) (lf 8486466149786613104704) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665770) (lf 972852292208689160) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1585320401457315920) (lf 94567328596012)) (node (node (lf 121506572181645) (lf 15033204832) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 882796790993518630) (lf 1630279) (lf 1630279)) (lf 1080994218401956012) (lf 126454307012636)) (node (node (lf 88858040197222780681601030) (lf 1130494776270176282) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 1044953874765119568) (lf 5436465223) (lf 5436465223)) (lf 2056429) (lf 8043645201829859950636))) (node (node (node (lf 80999653353768227677749252) (lf 126456051843126) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 972885279906660420) (lf 16040452267) (lf 16040452267)) (lf 15101272279) (lf 3359067)) (node (node (lf 14295474325) (lf 8634031101774372962380) (lf 14295474325) (lf 14295474325)) (node (lf 96111964126363120197550110) (lf 7969885227341442498568) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15504007363) (lf 1138788)) (node (node (lf 12819095707) (lf 16845283376) (lf 12819095707) (lf 12819095707)) (node (lf 5973254153) (lf 7969885246033140170794) (lf 5973254153) (lf 5973254153)) (lf 62129856716849) (lf 100066832859176)) (node (node (lf 22542605918217) (lf 1130507970812559392) (lf 22542605918217) (lf 22542605918217)) (lf 14966972615) (lf 3293449) (lf 8634058105779951190060)))) (node (node (node (node (lf 1335435) (lf 864790091213045812) (lf 1335435) (lf 1335435)) (node (lf 32438747488291) (lf 137999849750566) (lf 32438747488291) (lf 32438747488291)) (lf 5839167571) (lf 3408169)) (node (node (lf 1187979) (lf 1008923970718318650) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 127557308473424) (lf 12148170915) (lf 12148170915)) (lf 14832853205) (lf 3441003)) (node (node (lf 14563942549) (lf 14227898452) (lf 14563942549) (lf 14563942549)) (node (lf 12953567392) (lf 7305793440084505690132) (lf 12953567392) (lf 12953567392)) (lf 9076870068535266394278) (lf 8264952078723155656732)) (node (node (lf 2617548835) (lf 1130522262853320712) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 7674737351848366751806) (lf 129207314768067) (lf 129207314768067)) (lf 2056371) (lf 8855419032465845207080))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 1130517867088445482) (lf 26941055131661) (lf 26941055131661)) (lf 12544308434414017740820) (lf 3244351)) (node (node (lf 2214731785) (lf 16107044922) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 7674584199774221926408) (lf 105015642841255) (lf 105015642841255)) (lf 123710025195679) (lf 3391869)) (node (node (lf 981870491076804746) (lf 131955757547606) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1613893) (lf 1044949473497317408) (lf 1613893) (lf 1613893)) (lf 129207851638955) (lf 8265006121918684200988)) (node (node (lf 55528894341157) (lf 1130517865075179532) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 1044943978355015748) (lf 114912724033677) (lf 114912724033677)) (lf 16577798361) (lf 7896026213243641315372))) (node (node (node (lf 11342585993) (lf 954863183272247350) (lf 11342585993) (lf 11342585993)) (node (lf 3288719403) (lf 1130512370872401982) (lf 3288719403) (lf 3288719403)) (lf 14967054551) (lf 3490125)) (node (node (lf 1269907) (lf 8634058116775067467840) (lf 1269907) (lf 1269907)) (node (lf 4362575931) (lf 7674701293364533772296) (lf 4362575931) (lf 4362575931)) (lf 123710025179345) (lf 11543085063)) (node (node (lf 990879889489035404) (lf 131956428636256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 126457663250626) (lf 7305793449980110340134) (lf 126457663250626) (lf 126457663250626)) (lf 62129856929839) (lf 7084324435803647606824)) (node (node (lf 100617059377319) (lf 1130511268944838682) (lf 100617059377319) (lf 100617059377319)) (lf 6375989323) (lf 3187075) (lf 8855301941074556616748))) (node (node (node (lf 112711552868493) (lf 954868679756480570) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 1130534361507938372) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1777877) (lf 3375457)) (node (node (lf 99516339626117) (lf 1008918473428697164) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565935550638) (lf 8191291192222633558024) (lf 105565935550638) (lf 105565935550638)) (lf 1603345245797105700) (lf 6346436651858344083484)) (node (node (lf 14966841503) (lf 138003608412254) (lf 14966841503) (lf 14966841503)) (node (lf 1477229061658427400) (lf 999903577189630000) (lf 1477229061658427400) (lf 1477229061658427400)) (lf 132507192074449) (lf 11274764328)) (node (node (lf 3288670245) (lf 1130517866417356832) (lf 3288670245) (lf 3288670245)) (lf 1712209) (lf 3162383) (lf 123156845821996))))) (node (node (node (node (node (lf 286725) (lf 131952938975276) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 1130494776941264932) (lf 92919941079177) (lf 92919941079177)) (lf 101553901350691461298487312) (lf 3227925)) (node (node (lf 7527046286980976582794) (lf 1053947873035026490) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446953) (lf 1130525565549002822) (lf 62126769446953) (lf 62126769446953)) (lf 52232909840411) (lf 3375461)) (node (node (lf 1761439) (lf 8634112166567665778764) (lf 1761439) (lf 1761439)) (node (lf 1581121) (lf 7010456379322219577356) (lf 1581121) (lf 1581121)) (lf 61029808365607) (lf 7084324429206577840156)) (node (node (lf 10625756967207516225552) (lf 1130491476527284232) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 58829979639883) (lf 936857579513495600) (lf 58829979639883) (lf 58829979639883)) (lf 1007715) (lf 7822338313941447966760))) (node (node (node (lf 873787397950750852) (lf 7896161325630509187124) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90068884532267570048622602) (lf 1130517866820010022) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14295916739) (lf 3522861)) (node (node (lf 1433739) (lf 1080983764853276730) (lf 1433739) (lf 1433739)) (node (lf 3557072917) (lf 138004280361054) (lf 3557072917) (lf 3557072917)) (lf 15101304989) (lf 3408241)) (node (node (lf 32437673631771) (lf 131955623329876) (lf 32437673631771) (lf 32437673631771)) (node (lf 5033746499) (lf 1044926383350136858) (lf 5033746499) (lf 5033746499)) (lf 15638257833) (lf 100066027552796)) (node (node (lf 11476967587) (lf 1130488178260787212) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 1044946176975650878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 958565) (lf 126455112319016))) (node (node (node (lf 11074183301) (lf 128654940913716) (lf 11074183301) (lf 11074183301)) (node (lf 11068316686594672508964) (lf 138001460478000) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 990910679573217428) (lf 3227975)) (node (node (lf 5436219409) (lf 8265096213702441074752) (lf 5436219409) (lf 5436219409)) (node (lf 4362526761) (lf 7674593206973476683784) (lf 4362526761) (lf 4362526761)) (lf 1008928926440472734) (lf 3539325)) (node (node (lf 15944730714125) (lf 8634112174264247173210) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 7674701308757696561188) (lf 117111747289283) (lf 117111747289283)) (lf 9224444022773874507946) (lf 8486484144393913319452)) (node (node (lf 99517145063557) (lf 1130491477332590612) (lf 99517145063557) (lf 99517145063557)) (node (lf 8117504253868195217548) (lf 8191327254005001420868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056315) (lf 94564711350316))) (node (node (node (lf 614411) (lf 117659958689846) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 1130522266477199422) (lf 4228243499) (lf 4228243499)) (lf 53332287348821) (lf 3473749)) (node (node (lf 46732801187861) (lf 12885721152) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575917) (lf 7305793433487435923464) (lf 4362575917) (lf 4362575917)) (lf 1013431976714764448) (lf 123151745236999)) (node (node (lf 4228112411) (lf 8855491124144743727206) (lf 4228112411) (lf 4228112411)) (node (lf 5973270597) (lf 1044953871946547238) (lf 5973270597) (lf 5973270597)) (lf 132507192090799) (lf 7084360464600666636328)) (node (node (lf 1035923583082487970) (lf 1130525562596212762) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 14027448523) (lf 3285391) (lf 8265096202707324796972)))) (node (node (node (node (lf 548899) (lf 1008905279020417076) (lf 548899) (lf 548899)) (node (lf 92919873962120) (lf 1130507971080994852) (lf 92919873962120) (lf 92919873962120)) (lf 132505178579089) (lf 3178785)) (node (node (lf 647185) (lf 981896874993221690) (lf 647185) (lf 647185)) (node (lf 91882494649641645491191824) (lf 1130522267282505802) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 122610245066907) (lf 3506533)) (node (node (lf 1319061) (lf 117661971955796) (lf 1319061) (lf 1319061)) (node (lf 4362592305) (lf 7969849200743446724620) (lf 4362592305) (lf 4362592305)) (lf 13208400242012121219142) (lf 8486276978811053899804)) (node (node (lf 12953329821) (lf 137997836484616) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385855918090) (lf 7305793463174249873470) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 111830139851395718072385586) (lf 8265096200508301541416))) (node (node (node (lf 2483101701) (lf 116560312827956) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 1130534359494672422) (lf 783720904639398026) (lf 783720904639398026)) (lf 14698569923) (lf 3260721)) (node (node (lf 1695919) (lf 131948912345146) (lf 1695919) (lf 1695919)) (node (lf 12148162708) (lf 666607514862911496) (lf 12148162708) (lf 12148162708)) (lf 8265136760400524181660) (lf 3359091)) (node (node (lf 85231410240267290920763402) (lf 8486511197877514797142) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 972865486348222496) (lf 15235326147) (lf 15235326147)) (lf 61030076801067) (lf 981870486714007580)) (node (node (lf 12013887651) (lf 1130496974353940492) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104516) (lf 8781587032269226901566) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 7986798679) (lf 7084360466799689891884))) (node (node (node (lf 319495) (lf 7527136373262611120182) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 138002668585008) (lf 95119232770189) (lf 95119232770189)) (lf 1761367) (lf 3457353)) (node (node (lf 10805715081) (lf 8855392024062220468288) (lf 10805715081) (lf 10805715081)) (node (lf 34638576115739) (lf 882780298319101960) (lf 34638576115739) (lf 34638576115739)) (lf 53332690018337) (lf 981877087072370728)) (node (node (lf 88521223397517) (lf 128657491050586) (lf 88521223397517) (lf 88521223397517)) (node (lf 112163408068740) (lf 7674737337554715590692) (lf 112163408068740) (lf 112163408068740)) (lf 16175177933) (lf 10469802012)) (node (node (lf 810742502202318980) (lf 1130534358286712852) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8707854109071898083468) (lf 8191327255104513048646) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056427) (lf 11543199788))) (node (node (node (lf 1663115) (lf 1053942375477182518) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 1130512371275055172) (lf 7449600047) (lf 7449600047)) (lf 14564384981) (lf 3408215)) (node (node (lf 99516339626131) (lf 131954281152576) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009373) (lf 1044942874816839688) (lf 4094009373) (lf 4094009373)) (lf 6913040483) (lf 1053962166686400519)) (node (node (lf 12819112095) (lf 137998105485324) (lf 12819112095) (lf 12819112095)) (node (lf 5973270537) (lf 1044939578563608618) (lf 5973270537) (lf 5973270537)) (lf 1080995317645164718) (lf 7896026211044618059816)) (node (node (lf 1384489) (lf 1130494776672829472) (lf 1384489) (lf 1384489)) (lf 13893198023) (lf 3383707) (lf 8043744281021662281772)))) (node (node (node (node (lf 1335429) (lf 7527136372163099492404) (lf 1335429) (lf 1335429)) (node (lf 127554691563656) (lf 1130525563267301412) (lf 127554691563656) (lf 127554691563656)) (lf 1080987069898670224) (lf 3211559)) (node (node (lf 647199) (lf 1035944469373550650) (lf 647199) (lf 647199)) (node (lf 3959857203) (lf 972891876976427088) (lf 3959857203) (lf 3959857203)) (lf 9224362949183415074970) (lf 3457383)) (node (node (lf 1777825) (lf 123159530176596) (lf 1777825) (lf 1777825)) (node (lf 4362477601) (lf 738671705970737172) (lf 4362477601) (lf 4362477601)) (lf 128108608413863) (lf 7084360458003596869660)) (node (node (lf 15101075617) (lf 1130512367248523272) (lf 15101075617) (lf 15101075617)) (node (lf 120410282221763) (lf 8191237178713918963774) (lf 120410282221763) (lf 120410282221763)) (lf 2023603) (lf 117659019165736))) (node (node (node (lf 4630618117) (lf 119858847760436) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1130511270018580522) (lf 1417261) (lf 1417261)) (lf 46734814781461) (lf 3522869)) (node (node (lf 2214731789) (lf 15435874362) (lf 2214731789) (lf 2214731789)) (node (lf 4228309031) (lf 738665108900970504) (lf 4228309031) (lf 4228309031)) (lf 12913153249393756454942) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 1080981565830103126) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 7674701306558673305632) (lf 14161633475) (lf 14161633475)) (lf 130307900334283) (lf 10469457948)) (node (node (lf 29140078370853) (lf 1130511268005314572) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082829) (lf 1071984267414585406) (lf 114912724082829) (lf 114912724082829)) (lf 2023639) (lf 8264952087519248678956))) (node (node (node (lf 2751602697) (lf 918834386253217846) (lf 2751602697) (lf 2751602697)) (node (lf 1062944631225090188) (lf 138004682096688) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 103367511432038939215151174) (lf 3260747)) (node (node (lf 1812111379) (lf 8855401031261475225664) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 127552476020744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1585320401457315872) (lf 981879282806915079)) (node (node (lf 990879889489084564) (lf 8634112177562782056544) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6912925767) (lf 972868784883105830) (lf 6912925767) (lf 6912925767)) (lf 1957999) (lf 128653330300956)) (node (node (lf 88859811084653856798556166) (lf 1130496975293464602) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 1044957173836922968) (lf 6376005711) (lf 6376005711)) (lf 2056413) (lf 864785693166534700))) (node (node (node (lf 81000833945388945089052676) (lf 128655075131446) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 1130522266879852612) (lf 12819226791) (lf 12819226791)) (lf 1777879) (lf 3391835)) (node (node (lf 12147925125) (lf 8855392030659290234956) (lf 12147925125) (lf 12147925125)) (node (lf 11732417495893935505438) (lf 1044943974328483848) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15772442819) (lf 1053968763756265479)) (node (node (lf 14966579355) (lf 138001460928574) (lf 14966579355) (lf 14966579355)) (node (lf 5973352457) (lf 882809985133166640) (lf 5973352457) (lf 5973352457)) (lf 202317723713616) (lf 981877083783774248)) (node (node (lf 3288670247) (lf 1130511269347491872) (lf 3288670247) (lf 3288670247)) (lf 16040714439) (lf 3178765) (lf 119858310889516)))) (node (node (node (node (lf 1597579) (lf 8855301945472603127860) (lf 1597579) (lf 1597579)) (node (lf 58827831894059) (lf 1130507971215212582) (lf 58827831894059) (lf 58827831894059)) (lf 6107603027) (lf 3162411)) (node (node (lf 1302673) (lf 14362001466) (lf 1302673) (lf 1302673)) (node (lf 12148170899) (lf 138004280246352) (lf 12148170899) (lf 12148170899)) (lf 14832853197) (lf 3244399)) (node (node (lf 14563844233) (lf 8634112170965712289876) (lf 14563844233) (lf 14563844233)) (node (lf 12953567392) (lf 7969876226739257507860) (lf 12953567392) (lf 12953567392)) (lf 9076843046387410583718) (lf 810733701544968220)) (node (node (lf 2885984291) (lf 1130525561388253192) (lf 2885984291) (lf 2885984291)) (node (lf 8043708269824413548682) (lf 7969885257028256448574) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859795) (lf 119858042454056))) (node (node (node (lf 13221568645) (lf 1035926877187637300) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898341) (lf 1130522265135022122) (lf 33538124898341) (lf 33538124898341)) (lf 12544308436063486509076) (lf 3277119)) (node (node (lf 3288473609) (lf 7822338327135587500096) (lf 3288473609) (lf 3288473609)) (node (lf 12819292327) (lf 7969732104954111623176) (lf 12819292327) (lf 12819292327)) (lf 1008928926708973774) (lf 3416479)) (node (node (lf 981871590588432522) (lf 8634085152666482901082) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5704884293) (lf 1044953871543894048) (lf 5704884293) (lf 5704884293)) (lf 9224444023324234498250) (lf 8633941003393546321948)) (node (node (lf 88255274414894044227608580) (lf 1130525561656688652) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 121510062301325) (lf 8781541999571487998020) (lf 121510062301325) (lf 121510062301325)) (lf 2015464) (lf 100067101294636))) (node (node (node (lf 92368641532036) (lf 8486457137089800208438) (lf 92368641532036) (lf 92368641532036)) (node (lf 3288719399) (lf 1130514569895690302) (lf 3288719399) (lf 3288719399)) (lf 14564384967) (lf 3178833)) (node (node (lf 1728659) (lf 119859653066816) (lf 1728659) (lf 1728659)) (node (lf 4094124085) (lf 7969849198544423469064) (lf 4094124085) (lf 4094124085)) (lf 123710025179297) (lf 11543863340)) (node (node (lf 1302559) (lf 1053968763756265572) (lf 1302559) (lf 1302559)) (node (lf 126458200121538) (lf 7969876236634862157862) (lf 126458200121538) (lf 126458200121538)) (lf 61030076833871) (lf 8264916056523206393896)) (node (node (lf 127005338443943) (lf 1130512368456482842) (lf 127005338443943) (lf 127005338443943)) (lf 7449731147) (lf 3195139) (lf 105564659515436))) (node (node (node (lf 112711552966797) (lf 981890277923356730) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605737) (lf 1130514570432561222) (lf 35737416605737) (lf 35737416605737)) (lf 1843417) (lf 3408225)) (node (node (lf 117110136348821) (lf 8486511192379956658252) (lf 117110136348821) (lf 117110136348821)) (node (lf 105565935550622) (lf 1044949471886704648) (lf 105565935550622) (lf 105565935550622)) (lf 13134604253569890156580) (lf 756690506016423964)) (node (node (lf 1318945) (lf 1130480481410842632) (lf 1318945) (lf 1318945)) (node (lf 1477229061658411016) (lf 127556100014128) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 132507057856721) (lf 7822284270745919422504)) (node (node (lf 26940786647049) (lf 1130522264463933472) (lf 26940786647049) (lf 26940786647049)) (lf 6510223437) (lf 3211535) (lf 11543543852))))) (node (node (node (node (node (lf 548871) (lf 8264961099116549947444) (lf 548871) (lf 548871)) (node (lf 128104447402149) (lf 1130496975964553252) (lf 128104447402149) (lf 128104447402149)) (lf 123709085573325) (lf 3195163)) (node (node (lf 7527046286980775231620) (lf 1080969471201902650) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91880723694654925561987088) (lf 138004280164422) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 50033349713947) (lf 3391845)) (node (node (lf 1761463) (lf 126457528238156) (lf 1761463) (lf 1761463)) (node (lf 4362592317) (lf 7010483400919983849484) (lf 4362592317) (lf 4362592317)) (lf 65428391780423) (lf 7895981168451274506268)) (node (node (lf 10805829789) (lf 1130493675550572552) (lf 10805829789) (lf 10805829789)) (node (lf 58829979607107) (lf 972886377069330480) (lf 58829979607107) (lf 58829979607107)) (lf 1007699) (lf 918826689671823400))) (node (node (node (lf 1089541) (lf 8265096207105371308084) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 1130522264866586662) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14295916691) (lf 3178801)) (node (node (lf 1695883) (lf 14630469690) (lf 1695883) (lf 1695883)) (node (lf 93091568025196665124454420) (lf 1130534363252768862) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14832804045) (lf 3441009)) (node (node (lf 50031738724379) (lf 981902373222563926) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 7231979445490303877146) (lf 13356277955) (lf 13356277955)) (lf 16175145129) (lf 864776894657544220)) (node (node (lf 11476983971) (lf 1130491476795719692) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 7969930293024530235454) (lf 1679437) (lf 1679437)) (lf 958549) (lf 128654135607336))) (node (node (node (lf 13221666949) (lf 131953475846196) (lf 13221666949) (lf 13221666949)) (node (lf 11068316686594672508940) (lf 138001863180336) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 972894631594852500) (lf 3293511)) (node (node (lf 9731940489) (lf 954868680830386240) (lf 9731940489) (lf 9731940489)) (node (lf 4362510377) (lf 7969741112153366380552) (lf 4362510377) (lf 4362510377)) (lf 1004422578034032798) (lf 3383707)) (node (node (lf 18143888187405) (lf 8855473103149164445786) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 7969849213937586257956) (lf 117111747289221) (lf 117111747289221)) (lf 16175177963) (lf 1008892085149630492)) (node (node (lf 810742502202319010) (lf 137998641790996) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8707800064226900869260) (lf 8781623064364780814404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1007723) (lf 1035922479140782124))) (node (node (node (lf 1155211) (lf 119858981978166) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 1130525565012131902) (lf 7449468971) (lf 7449468971)) (lf 5973401685) (lf 3490133)) (node (node (lf 10182836931262867980292) (lf 126456722931776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362575901) (lf 7674728314962298044424) (lf 4362575901) (lf 4362575901)) (lf 1013431976714698912) (lf 981890281211904064)) (node (node (lf 6375596059) (lf 128658296356966) (lf 6375596059) (lf 6375596059)) (node (lf 4765294601) (lf 7231979454286396899370) (lf 4765294601) (lf 4765294601)) (lf 1080995317913796814) (lf 8264952085320225423400)) (node (node (lf 1035927981128999074) (lf 138004279803930) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 14027448519) (lf 3318163) (lf 954857685714108460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98962757861428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691580068) (lf 1130512369127571492) (lf 127554691580068) (lf 127554691580068)) (lf 1080987069898670284) (lf 3277089)) (node (node (lf 253963) (lf 13690830906) (lf 253963) (lf 253963)) (node (lf 91882494649641645491159056) (lf 1130525565817438282) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 9224371956933029675210) (lf 3539301)) (node (node (lf 1220745) (lf 119860995244116) (lf 1220745) (lf 1220745)) (node (lf 4362592289) (lf 8781505939988143390732) (lf 4362592289) (lf 4362592289)) (lf 13208400238163494748198) (lf 8633850931400998748188)) (node (node (lf 15100813469) (lf 855758703843328008) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 7453367415764194721854) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056439) (lf 954855486690852904))) (node (node (node (lf 4630585349) (lf 8265105214304626065460) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981860438154) (lf 138000118186026) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 14698569875) (lf 3309873)) (node (node (lf 927837191354318986) (lf 819258) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 99517749035156) (lf 7305577260705321746440) (lf 99517749035156) (lf 99517749035156)) (lf 1826911) (lf 3506547)) (node (node (lf 85232590831888008332066826) (lf 8634085150467459645526) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 999887084515098656) (lf 13624729795) (lf 13624729795)) (lf 61030076604459) (lf 1008892084880883740)) (node (node (lf 15235113123) (lf 137998104920076) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920055308) (lf 8191327250706466537534) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 7986798647) (lf 7822230229749414133804))) (node (node (node (lf 581639) (lf 8265006136212335362102) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 138003205521456) (lf 130303739076749) (lf 130303739076749)) (lf 52232775721043) (lf 3490121)) (node (node (lf 14026940553) (lf 116561118134336) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 891787497708060680) (lf 34638576050203) (lf 34638576050203)) (lf 53332689952801) (lf 1035920280117379083)) (node (node (lf 88521223348365) (lf 131956025983066) (lf 88521223348365) (lf 88521223348365)) (node (lf 116561454579844) (lf 7969885242734605287460) (lf 116561454579844) (lf 116561454579844)) (lf 16175177901) (lf 8634112140179386712092)) (node (node (lf 1368103) (lf 1130491477735243802) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 8781623065464292442182) (lf 1695823) (lf 1695823)) (lf 2056411) (lf 7822284272944942678060))) (node (node (node (lf 1155085) (lf 1080963973644058678) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 1130514570298343492) (lf 11745452199) (lf 11745452199)) (lf 14564384981) (lf 3424599)) (node (node (lf 117110136283283) (lf 8265096220299510841420) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 8781532959386884407304) (lf 1564735) (lf 1564735)) (lf 7181475939) (lf 1053962168901124186)) (node (node (lf 14966595743) (lf 137999045009434) (lf 14966595743) (lf 14966595743)) (node (lf 5973352517) (lf 7305793452179133595690) (lf 5973352517) (lf 5973352517)) (lf 1076488969238724782) (lf 8264961092519480180776)) (node (node (lf 26940786663461) (lf 1130496975696117792) (lf 26940786663461) (lf 26940786663461)) (lf 14966972619) (lf 3178761) (lf 117659287601196)))) (node (node (node (node (lf 1597573) (lf 7896071253637961613364) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1130534359360454692) (lf 1400875) (lf 1400875)) (lf 1080987069898653840) (lf 3227943)) (node (node (lf 647215) (lf 1080980466318344250) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 1130522267685158992) (lf 3959873587) (lf 3959873587)) (lf 9224371956382669815962) (lf 3359083)) (node (node (lf 1777801) (lf 1053958868151599188) (lf 1777801) (lf 1777801)) (node (lf 11806208975238779502624) (lf 1044926382947483668) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 131407143297191) (lf 7822230220953321111580)) (node (node (lf 8265006124671624773776) (lf 1130514566271811592) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129206375243971) (lf 1044942878440718398) (lf 129206375243971) (lf 129206375243971)) (lf 2056419) (lf 8486484150990983086120))) (node (node (node (lf 9463472261) (lf 1008905279289163828) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 1130512369530224682) (lf 26941055131685) (lf 26941055131685)) (lf 12544308436063486623812) (lf 3359035)) (node (node (lf 3288473613) (lf 1080992560946430010) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680295) (lf 7231862342004387381256) (lf 34638307680295) (lf 34638307680295)) (lf 12913148743045081579550) (lf 3219847)) (node (node (lf 711654513434574986) (lf 14362116182) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 7969849211738563002400) (lf 15235375299) (lf 15235375299)) (lf 131407411962059) (lf 7822284264148849655836)) (node (node (lf 55528357437477) (lf 1130512367516958732) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713566560397) (lf 7674737355146901635140) (lf 112713566560397) (lf 112713566560397)) (lf 2023607) (lf 810742497637990444))) (node (node (node (lf 9740061023700435124228) (lf 112162400469046) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129753983254668) (lf 882809988421550142) (lf 129753983254668) (lf 129753983254668)) (lf 12618104419557713788998) (lf 3293515)) (node (node (lf 1220755) (lf 117660629778496) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550600218) (lf 7231979435594699227144) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1585320401457250336) (lf 1053936880133685292)) (node (node (lf 990879889489084556) (lf 126458870415456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 127554489286694) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856929895) (lf 131951865233436)) (node (node (lf 88859811120685952419553286) (lf 137999044444186) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 7449747535) (lf 1941725) (lf 8486367059599694495788))) (node (node (node (lf 81000834017446539126980612) (lf 131953610063926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 1130525565414785092) (lf 16040452263) (lf 16040452263)) (lf 15101272277) (lf 3277151)) (node (node (lf 14295408773) (lf 116561923440716) (lf 14295408773) (lf 14295408773)) (node (lf 11732412989545260630046) (lf 8781541966586139164680) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15772442787) (lf 15435874315)) (node (node (lf 1564831) (lf 138001997799494) (lf 1564831) (lf 1564831)) (node (lf 1477229061658427460) (lf 891817184522125360) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 202317723713584) (lf 1008898681950650408)) (node (node (lf 26940786663433) (lf 1130512368859136032) (lf 26940786663433) (lf 26940786663433)) (lf 16040845519) (lf 3195149) (lf 1008900881242652716)))) (node (node (node (node (lf 1335443) (lf 105565196386356) (lf 1335443) (lf 1335443)) (node (lf 58827831861283) (lf 1130511269750145062) (lf 58827831861283) (lf 58827831861283)) (lf 6107619411) (lf 3195179)) (node (node (lf 1433745) (lf 1008926169741606970) (lf 1433745) (lf 1433745)) (node (lf 1482805) (lf 1130534362313244752) (lf 1482805) (lf 1482805)) (lf 14832853149) (lf 3285391)) (node (node (lf 14563942537) (lf 8855473099850629562452) (lf 14563942537) (lf 14563942537)) (node (lf 1581216) (lf 7969885233938512265236) (lf 1581216) (lf 1581216)) (lf 9076870067985174806694) (lf 8486313007608072929308)) (node (node (lf 2886000675) (lf 138004279656456) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 8191246185913173721150) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1859763) (lf 1008898682219397160))) (node (node (node (lf 10000375941) (lf 1080962874132430900) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 1130525563669954602) (lf 24741897609229) (lf 24741897609229)) (lf 119311307415701) (lf 3350935)) (node (node (lf 5435957257) (lf 8265060184905422045248) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220161190) (lf 747672308155727880) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 8265145767599913156766) (lf 3441021)) (node (node (lf 1286173) (lf 8855446081551400173658) (lf 1286173) (lf 1286173)) (node (lf 6778626117) (lf 747687701318516772) (lf 6778626117) (lf 6778626117)) (lf 9224444023324234498218) (lf 105563585773596)) (node (node (lf 95119098552483) (lf 138004279689228) (lf 95119098552483) (lf 95119098552483)) (node (lf 121509793800333) (lf 7969930296323065118788) (lf 121509793800333) (lf 121509793800333)) (lf 2015448) (lf 864785690750566444))) (node (node (node (lf 106507) (lf 116560447045686) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 936853183950094398) (lf 4228259887) (lf 4228259887)) (lf 14967038151) (lf 3375445)) (node (node (lf 12013756563) (lf 8486511185782886891584) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 8191210127429340741640) (lf 4094124077) (lf 4094124077)) (lf 123710025113761) (lf 12080734260)) (node (node (lf 2214846491) (lf 15435874404) (lf 2214846491) (lf 2214846491)) (node (lf 126458200178887) (lf 7674737338654227218470) (lf 126458200178887) (lf 126458200178887)) (lf 110620845065368920025317422) (lf 8486276985408123666472)) (node (node (lf 127005875314855) (lf 1130514567479771162) (lf 127005875314855) (lf 127005875314855)) (lf 6375989319) (lf 3219847) (lf 7822338316140471222316))) (node (node (node (lf 6346382602072256233604) (lf 1008911876090232890) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 936857582399258694) (lf 62125695672361) (lf 62125695672361)) (lf 1794139) (lf 3440993)) (node (node (lf 117110136283269) (lf 1053954470105088076) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565935485086) (lf 8191327221019652587528) (lf 105565935485086) (lf 105565935485086)) (lf 1603345245796859940) (lf 92369446043676)) (node (node (lf 53330676293661) (lf 666607519896076296) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 891820483057057840) (lf 1663051) (lf 1663051)) (lf 132507124990184) (lf 8265006128515753967656)) (node (node (lf 2751766537) (lf 1130525562998865952) (lf 2751766537) (lf 2751766537)) (lf 7583965261) (lf 3244303) (lf 8634112148975479734316))))) (node (node (node (node (node (lf 286739) (lf 100067638165556) (lf 286739) (lf 286739)) (node (lf 128104447402121) (lf 90168208261156) (lf 128104447402121) (lf 128104447402121)) (lf 132505178595533) (lf 3277083)) (node (node (lf 139275) (lf 12885426234) (lf 139275) (lf 139275)) (node (lf 91882494649641645491191848) (lf 1130534361642156102) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 12765696389844703002698) (lf 3424613)) (node (node (lf 14429905055) (lf 963886875201421396) (lf 14429905055) (lf 14429905055)) (node (lf 35738356260913) (lf 7231979437793722482700) (lf 35738356260913) (lf 35738356260913)) (lf 65428391780391) (lf 8043555121041219354652)) (node (node (lf 12953329823) (lf 1130494775062216712) (lf 12953329823) (lf 12953329823)) (node (lf 99739700883462732043010058) (lf 127557308121136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811091) (lf 112161460944936))) (node (node (node (lf 872488965) (lf 954862083760619572) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 1130525563401519142) (lf 129204361732267) (lf 129204361732267)) (lf 14698602707) (lf 3211569)) (node (node (lf 1433759) (lf 1053965465221333050) (lf 1433759) (lf 1433759)) (node (lf 99517816152213) (lf 138004683096174) (lf 99517816152213) (lf 99517816152213)) (lf 14832803997) (lf 3457393)) (node (node (lf 50031738740763) (lf 119861129461846) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 1044926383752790048) (lf 13624713411) (lf 13624713411)) (lf 131957033582760) (lf 918820090991296540)) (node (node (lf 12013854883) (lf 1130493675819008012) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 8191291221909447508030) (lf 44535388921869) (lf 44535388921869)) (lf 958517) (lf 131952670539816))) (node (node (node (lf 13221798021) (lf 864791188308705334) (lf 13221798021) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 138001997414448) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 990909030104334484) (lf 3342663)) (node (node (lf 10805715085) (lf 8486457142587358347328) (lf 10805715085) (lf 10805715085)) (node (lf 34638710399003) (lf 1044926382142177288) (lf 34638710399003) (lf 34638710399003)) (lf 1843297) (lf 864776894657298439)) (node (node (lf 10478020867438799912972) (lf 126458467762266) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 116561924366530) (lf 7305793448880598712356) (lf 116561924366530) (lf 116561924366530)) (lf 15906726093) (lf 1035913683048103964)) (node (node (lf 774711505958748292) (lf 1130514567077117972) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8707854109071898132620) (lf 7969930297422576746566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1007707) (lf 1053936877918699564))) (node (node (node (lf 1269899) (lf 123157516910646) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 138004280098878) (lf 4228243495) (lf 4228243495)) (lf 6510288983) (lf 3539285)) (node (node (lf 12147925139) (lf 8855491103254022799424) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 7969876220142187741192) (lf 4094074925) (lf 4094074925)) (lf 1013431976446263456) (lf 12885426187)) (node (node (lf 6375858207) (lf 131956831289446) (lf 6375858207) (lf 6375858207)) (node (lf 5973352519) (lf 7674701312056231444522) (lf 5973352519) (lf 5973352519)) (lf 1080995317913796782) (lf 98967321215016)) (node (node (lf 1035927981531660455) (lf 1130534358689366042) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 14966989007) (lf 3416479) (lf 8486457131592242069548)))) (node (node (node (node (lf 1138821) (lf 1080962874132086836) (lf 1138821) (lf 1138821)) (node (lf 1044928033423917192) (lf 1130514568150859812) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1008921229322190992) (lf 3309861)) (node (node (lf 253959) (lf 1008922871206674490) (lf 253959) (lf 253959)) (node (lf 1466419) (lf 138004280197194) (lf 1466419) (lf 1466419)) (lf 9224371956933029675162) (lf 3359079)) (node (node (lf 1777813) (lf 1008922871475208276) (lf 1777813) (lf 1777813)) (node (lf 35738356162593) (lf 7010456383720266088468) (lf 35738356162593) (lf 35738356162593)) (lf 131407277777095) (lf 94568469331996)) (node (node (lf 123708011454621) (lf 1130507969201946632) (lf 123708011454621) (lf 123708011454621)) (node (lf 113813212455107) (lf 7674728344649111994430) (lf 113813212455107) (lf 113813212455107)) (lf 2023651) (lf 116559507521576))) (node (node (node (lf 1409392645) (lf 963869283015376948) (lf 1409392645) (lf 1409392645)) (node (lf 1053936882281627786) (lf 855777395541000234) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 8043744303020015894674) (lf 3326257)) (node (node (lf 1187857) (lf 1053968763756265530) (lf 1187857) (lf 1187857)) (node (lf 12148048020) (lf 7305631303900850290696) (lf 12148048020) (lf 12148048020)) (lf 53332690034775) (lf 3252619)) (node (node (lf 85232590957989897477251082) (lf 123159664394326) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 7231979448788838760480) (lf 14161600707) (lf 14161600707)) (lf 58830516477995) (lf 1053928081825677340)) (node (node (lf 8338730055520019054755) (lf 855760903269236748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 8781623061066245931070) (lf 114912724082885) (lf 114912724082885)) (lf 7986667575) (lf 7896017206044386557996))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (node (lf 129753983303844) (lf 138003608223792) (lf 129753983303844) (lf 129753983303844)) (lf 52232641470535) (lf 3195211)) (node (node (lf 14027071633) (lf 8265105220901695832128) (lf 14027071633) (lf 14027071633)) (node (lf 32439015923739) (lf 936823494652854280) (lf 32439015923739) (lf 32439015923739)) (lf 53332287299617) (lf 11274616843)) (node (node (lf 121506840682645) (lf 1080987063388242016) (lf 121506840682645) (lf 121506840682645)) (node (lf 116561924366468) (lf 7969930278730879074340) (lf 116561924366468) (lf 116561924366468)) (lf 15906480301) (lf 8855473069064303984668)) (node (node (lf 56628540153895) (lf 1130493676758532122) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 8191327260602071187536) (lf 5436465227) (lf 5436465227)) (lf 208915397509180) (lf 7896071249239915102252))) (node (node (node (lf 42334217805837) (lf 12214632502) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 1130517868833275972) (lf 12819226795) (lf 12819226795)) (lf 15101272279) (lf 3490135)) (node (node (lf 12147990677) (lf 954875277900152908) (lf 12147990677) (lf 12147990677)) (node (lf 35738356244535) (lf 7674737322161552801800) (lf 35738356244535) (lf 35738356244535)) (lf 7181492323) (lf 14630871130)) (node (node (lf 1302683) (lf 137999850315814) (lf 1302683) (lf 1302683)) (node (lf 5436383241) (lf 7969876238833885413418) (lf 5436383241) (lf 5436383241)) (lf 1974385) (lf 819747497869492264)) (node (node (lf 2751782949) (lf 137999447097376) (lf 2751782949) (lf 2751782949)) (lf 16040714443) (lf 3227913) (lf 8486484153190006341676)))) (node (node (node (node (lf 1204363) (lf 8265006135112823734324) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 1130496976098770982) (lf 58827831877675) (lf 58827831877675)) (lf 1728595) (lf 3309863)) (node (node (lf 81605370723245044590002182) (lf 14227767354) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282405043) (lf 1130525566220091472) (lf 12282405043) (lf 12282405043)) (lf 15101305051) (lf 3391851)) (node (node (lf 10805747849) (lf 1080980466318475348) (lf 10805747849) (lf 10805747849)) (node (lf 1581246) (lf 7231979442191768993812) (lf 1581246) (lf 1581246)) (lf 9076870068535266394310) (lf 7896017197248293535772)) (node (node (lf 1335331) (lf 1130517864806744072) (lf 1335331) (lf 1335331)) (node (lf 129207314784459) (lf 8781532989073698357310) (lf 129207314784459) (lf 129207314784459)) (lf 2056403) (lf 8634058103580927934504))) (node (node (node (lf 10000343173) (lf 8486511179185817124916) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350187) (lf 1130514568553513002) (lf 33538393350187) (lf 33538393350187)) (lf 12544308436063486623764) (lf 3522875)) (node (node (lf 5435957261) (lf 15704342586) (lf 5435957261) (lf 5435957261)) (node (lf 65425170161703) (lf 7305649318299359805448) (lf 65425170161703) (lf 65425170161703)) (lf 123710025195735) (lf 3375485)) (node (node (lf 981871590655615114) (lf 126458199326806) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8338874188302428700867) (lf 8191210140623480274976) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407411765419) (lf 8043645193033766928412)) (node (node (lf 55528894308389) (lf 1130514566540247052) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301381) (lf 7969885260326791331908) (lf 121510062301381) (lf 121510062301381)) (lf 16577781975) (lf 98967589650476))) (node (node (node (lf 9731907717) (lf 7896161326730020814902) (lf 9731907717) (lf 9731907717)) (node (lf 1433647) (lf 1130511271360757822) (lf 1433647) (lf 1433647)) (lf 122610110881991) (lf 3457357)) (node (node (lf 10403094675) (lf 8265123235300205346880) (lf 10403094675) (lf 10403094675)) (node (lf 94905178115550791936065562) (lf 7305766411889671651336) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1585320401054597152) (lf 1080958477897957420)) (node (node (lf 990878240020267148) (lf 128657893703776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117661570228418) (lf 1044939578295173158) (lf 117661570228418) (lf 117661570228418)) (lf 62129856929871) (lf 6641602578033813061672)) (node (node (lf 88859811120685952352403462) (lf 1130507970409906202) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5302214727) (lf 16779149532) (lf 8633941012189639344172))) (node (node (node (lf 81000834017453136398098442) (lf 918839882200645690) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040583343) (lf 138004280148036) (lf 16040583343) (lf 16040583343)) (lf 15101272277) (lf 3318163)) (node (node (lf 14295670933) (lf 117661435084876) (lf 14295670933) (lf 14295670933)) (node (lf 106115691372719) (lf 7969930263337716285448) (lf 106115691372719) (lf 106115691372719)) (lf 1603345245797105732) (lf 1080992560946429959)) (node (node (lf 1826975) (lf 138002266234954) (lf 1826975) (lf 1826975)) (node (lf 1477229060987322376) (lf 972881979022753840) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 202317723467824) (lf 1035920280117526568)) (node (node (lf 2751782921) (lf 1130514567882424352) (lf 2751782921) (lf 2751782921)) (lf 8781650092566125297862) (lf 3244301) (lf 8634085127377715462188)))) (node (node (node (node (lf 1597587) (lf 8855355988668131672116) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1130512369261789222) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14430150867) (lf 3244331)) (node (node (lf 1695889) (lf 1035947767908483130) (lf 1695889) (lf 1695889)) (node (lf 3557187621) (lf 138004280311896) (lf 3557187621) (lf 3557187621)) (lf 15101305045) (lf 3309935)) (node (node (lf 118757994430600) (lf 126458065109076) (lf 118757994430600) (lf 118757994430600)) (node (lf 1597507) (lf 7969930269934786052116) (lf 1597507) (lf 1597507)) (lf 16175145191) (lf 8855247889082935050268)) (node (node (lf 6644097059) (lf 1130534357481406472) (lf 6644097059) (lf 6644097059)) (node (lf 8634058124478226456714) (lf 1044943977952362558) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1728691) (lf 123156577386536))) (node (node (node (lf 11074117765) (lf 12080414772) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350181) (lf 138004279935018) (lf 33538393350181) (lf 33538393350181)) (lf 121510330671253) (lf 3522881)) (node (node (lf 3288604689) (lf 918839883811356736) (lf 3288604689) (lf 3288604689)) (node (lf 4362526773) (lf 7231871349203642138632) (lf 4362526773) (lf 4362526773)) (lf 1008928926708973726) (lf 3473789)) (node (node (lf 18143888236565) (lf 123159932829786) (lf 18143888236565) (lf 18143888236565)) (node (lf 6778691653) (lf 1044926384021225508) (lf 6778691653) (lf 6778691653)) (lf 9224444023324234301610) (lf 116558702215196)) (node (node (lf 99517145063587) (lf 1130534357749841932) (lf 99517145063587) (lf 99517145063587)) (node (lf 130305886822541) (lf 8191291225207982391364) (lf 130305886822541) (lf 130305886822541)) (lf 16510681304) (lf 954857684640153644))) (node (node (node (lf 221195) (lf 963870382527004726) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 1130517868430622782) (lf 7449485359) (lf 7449485359)) (lf 9076798002144061571270) (lf 3391829)) (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 1044939576281907208) (lf 4094124061) (lf 4094124061)) (lf 123709622460577) (lf 105557411708935)) (node (node (lf 4228128799) (lf 15704342628) (lf 4228128799) (lf 4228128799)) (node (lf 1035945575865442498) (lf 7969885243834116915238) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13503521126143398363182) (lf 94569274638376)) (node (node (lf 127005338427555) (lf 1130517866014703642) (lf 127005338427555) (lf 127005338427555)) (lf 7449731143) (lf 3227907) (lf 112161729380396))) (node (node (node (lf 7526974222789667537028) (lf 105559827677242) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 1130517868967493702) (lf 62126769446957) (lf 62126769446957)) (lf 52232909905995) (lf 3490145)) (node (node (lf 7822230220957683957892) (lf 1080976068271964236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 864796144030826654) (lf 8781623031379431981064) (lf 864796144030826654) (lf 864796144030826654)) (lf 1892455) (lf 6641602571436743295004)) (node (node (lf 10625612834976808796176) (lf 1130484879457419272) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829174317131) (lf 936856480001851440) (lf 58829174317131) (lf 58829174317131)) (lf 132507124990160) (lf 864783494143279144)) (node (node (lf 3288670217) (lf 138004279853088) (lf 3288670217) (lf 3288670217)) (lf 62128917192781) (lf 3260687) (lf 126455380754476))))))
set_option maxRecDepth 524288 in
private def p25395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1452987f9133e02ec3d88a010496290412c823305f20c0c0ff82850c5217842f78c34988700a402a4c358092042c02a802913951fe63d8811114011f46329803f097a080c02d47b18ca60014529824b1482096462f80bf0f6209cc515819d0ff20ac43e847f982f61b4a3f6c653000a294c0fa824b1482067402580bf04b208cc18982b10fd70a1460681d08f6305ec61a4653800a181e2e885cb04a20954034826f0bc512f600285d10b96026404e84bd04a2180e12a85e3834608c225ec09b013a00be17e80c7063900163648a41005e1ec45298239137e031c3648a410f62294c0178239137e019411a8a15007e01f40a589e7027a180c01786c914821ec45298239137e019411a8a15007e01f4040816b0b9a00140478a9109062a945f68a9d097a1164550836708ba2a1a25ec16b0b9a131425d80ab031e0bf2047c5cd0b9630441da83b3150e29e41b08a9c800b294c11c89bf029a272c069825900c217342e58005152230441d98a87153a01341e8808f154a059409680970c0a04c635a85fa811f17341f6808e800b294c11c89bf029a272c06983a504b2019403085d10b9a172c3f58a9d0afe0f3c0028c4f154a12f432985e30c0e04c410b8949031609fc46c44bd80c217341c38323150e063425e4005825a181430385dd0bc617ec3298097000a0e1a3f5c3a50b9a2fb41dc8aa514f230fc0b287ea8c071ec43018a528f6305d43d847eb864204b41c386070d3a194a3d8ca010f6204f4387831d13ce0bf404e86da8397072c30047b1986e1b2452086d3057628ac130819d0562280462f87b114a61f4602581f3062607440bf86110d66182a3d8ca010ba602cc05c89bf133e019401a8c5100fa1ea608681528e1f173403381368db7310c0a08065137d1b4e18e82f88d2f17642f68054843b05c4618421b8d6617b2017c02f03d61fec2cc821b05520aac02181c7034228ac0fb810d133d086e0f580d10f6e06dc50a402f805e1b2452080610b9a172c36d86d30fe21f0410e821b02ea1a5c17c82fd0fa20ac405582731456294c0e886150bc217f41898a010e1e04143f5470f8b9a1b4c22584c5154a30fc30180968e0f0e941c346db8d2e05d417c82fd0fb602ac529831314021b6c08287ec8db71f2c36d8c5113ce049438785cd0896131455284af031a1fe236cc6c50d551a5e18186c914821f2c2e5880104361b64030802f14a6311454e85cd063a2fb45528c3f0d2e312a364c5cb01cb01a4072469794a60c74301c0bb082b04444cf42ad87660e7a0e5c1d10bca185a0e2c6bb0d2d052630b80970bca1802072c26f0459023e0c684c0811b2fb4552402f811e02440ad802f0e0e3184180862505620aec2ec8a2b14a618440e88c5b18ae065c52086c9082900be62f8a01005e279c3fd810b03d6166404682ab01a3071400981ca811b17342cc8a15055a06dc3d881270f5100be62f8a0102b6023404487fb0b9a019c09b813b029204f40a58011003a03444e589bf005e01c42fa85f70bba1784313860318c207ac0e38a15036e0392630c15b0122022438382fd06060a145294c5f82b617340ae89e7189b019c6264c5782b607ac38382fd06060c0415880910112172c142831d0c4a17643088c57014a08b45208c5b18bb0aec5154c5b8122023c62cc19d03a1315e0ad85cd18ae279c0b28aa5098a2fb422c845d153a2a841b38a8698af056c62ac06718a1314e62784c115491c1e0ad85cd014602ac139826f189e28ac5298a41154a067426284c10e0e041417c470782b6024404680890b9a0c0c628828513ce18940ae85d91402186c0c7821f024e048c3834c518b9a3132627c5cd02ca279c626c0d90275312e1428c49812e311e31286b30bf131162e685cb01860a1431285d90bf2025c1e783d11879310e09e813f0282272c4df8c41807a01f261fc5cd0b960f741ec8c3d950e30445484c3b813602741804c3984e61a9e0d081e08bd317a43534c37813a30d618e82fc9867031402d4c318b9a0bee033813a85f30bec05382f8985f064c18e4c2d8b9609dc2b680a905f911ae23585bc8353069c0d485a0985711e42de4c2981de0a5a2f5c5eb184f1adc2e74c2198461342229c5ab06a6114a14bc29705551ae62e784d518421ae2612c5b50b79134e2698c238cf6179e2f386b90b9d107e20f846b01f6110a610c6bb0cf5307e25380f1088530762d984730b79306e205857e8c131824330c6b10cc130661558043038d147e28f8c178b6216ea338c6c50ce13056229865d0cd31b1433446318d6218c220ac26f04551036206809f0829304e2d28465083210d2608c06b07d60cb41d14c0f851230363088c0b8d66189225ec3f102ee117425e4c09814a008a603c5a309fa30162e786870d621af2601c3eb06ad30062d885be88070f3c2014bff88fa2fb45f94bfd8a9e175a26ec4dd17f70f9c2094bf98b9622da5fbc20900b52fd61f38413013613025f9c9950906266a1cdc06b064e0e6a25fc3e5064a0d6225dc4bf015212ea5f8c3e508252fbe066805a97db05b426e83e709810e6e1d783e307352fae1f2835697d312a42eb4be78d8a1ada5f2c27104591a1635d868497c712842eb4be18a2a2f625efc423084a008a2acc5570ab2025a5eec27f0aed2f6e2e4829505de0b641684bd9834a09b40f44bd788ce0fec5eac35306e9) (q (ReplayFast.packedGroup 6 0x26ac013836906d60d9451c8a3b14660e6c51b81131356274c62f85d30b9a172c0aa89ed028231ec3a683810e8531ee0ae8141012e01cc63ac5f90d6617ca21ec43d0246194c4a28989146a01941b48365147228cc06483b90082020221ec0870246194c4a289890176001451a83df142e31440ba8c5504be07ac2e985d10c0e093c032803f06d20dac1b28a39147628cc06483b918f60d3c03f80ab087a103c26f8152928b172c034826f045a31d4303412382ea048c458c26f05fa1d1e088831c8247194c628858d0b2a14740ba8c55000a021c12f81eb0ba2317c50b89d3146a0f7c64580cd0f52048c3a7857d0412093c502819903a618442ec86250e3a26ac05a824105111c76032803500f91c2e385871d03721d1a091c25f03d617442e68a3f0412093c502819903a618542f085fd11661d440918125012e0a043f7474f8b9a251445881250e9d1ea62e981110f5132362e98035006e055a645ca3514720d9c08a8a3a855b0f8c1564c7d87b60f7c53d4c7b82ea31544e98c5f060202b415883e703aa28f463cc61502ca31de2f085fd012d31d603285cb04de08b4125820a8c8b185c33b864492c7172c4b188b1042e0a22628c04b009a287a2f2c19d03a5021e0f58653000a286463a8c51010e02bc0ba8c7d145a31ec2f28a4b018204444f745e5806a06740ba8c5513aa01941348c770c26185c2ee85e518f219145278c8987ce320c02585cd055a2924643c4c518e6112c5238c7f8a120c8c1aa4c7784d231dc15881110da531ee50c817518fa28b40ce8c5513aa02bc043806504d2012c0f585cd131602e405e89ef14962fb41058a4f007e31e42ee861318ee074c15884ff0a120c0452380ab097e0d74522845b06e2293263cc065190618743278c7b055a2924296848304420e2c11983a501010ab603285cd0b960ab2628c17518ea01943298a19000a31e463e8a2d18fe02ac0ce8c8304d2012c0f585cd0b9631544ea8c5103a613fc2848a471822321c52480970a5a17ec2ee864f18e6293c241838d063e0d62639c5cd1909314662a89d5190609a402585cd0c2a17842fe809718a205944f78a4f17da31cc5254c7f8ca628640028c7518fa28b40ce806518f2320c134804b03d617342e585950b1a0c04158802f03a202b462a861513aa17842fe809702ca293c1f883ed0a3a291c52485090a5a22bc093894298fb01942e5826f045a092c17e831d0222082a63cc5cb00be01844ea8a2d186209bc00e823098ef012c2e581d118b2065c516826f0461052e0a589ee98eb00146418653143209a402581eb0c0e26b4364805d145a31dc63e8c7f18f2025c18080a3015631444f7819d04d2012c2e68c55190e275452381650a12293c0e98bed18ea292a628c15d18a22752643c5cd18aa27540b28a4f190b11742624c7f833a0174134804b03d617342e585f90bf617f42ec85dd0bc217b430e861503a614245288a47182229242968221047a2824104898b004e015263ec9ad016602c463e89ee98ef194c50c86070d9228b40ce89ad000a320c134804b03d60ac40e886150bc217f463b8c7980ba056c0b58097016627ba63bcc771496286430386c9145a067413481eb00960ac40e886150bc217f44d6805d190631e404b80b318fe27ba641c5cd0b960f6c1ef8c81949230445234c7f935a01742e68bed149e0f8404b80b118fb04444c54c7b87c20f8c1f28a49148e14b41918483071931e62e68c5513aa05940ae8a4f17da27ba63bca190c0e1b24516819d04d207ac02582b103a218542f085fd135a017405b83d5012e056c62a89d502ca057452789ef18eb012c02e83d504d218542f085fd016e025c0ad86130bba193c63983ed07e22924523852d074e0c8c1c44c738b9a130426284db08ba29341b38a4698e330445414c6f93b630444ee4c6d80722fda316c0c307aa18b2145c28b012d189e2fa86b50c4d31ae0b587b098d30c4c4fa4c67862627f2632c6af0bf9318e0ff899c8c5b025c2b8828b8c020a2c2f2862c98c308144f24c5f80be01844e94c41818602ec4cb414d80ca05346204c5d8c9e0e2262dc02f063a315e0c5807c8ca70aec3294c5385fa313e0c5831c805f026c0174c35842e1de2329c273097b0be4180816b0639086e2e584bc800b17442e580050ca6019410d821d04e6093c25ec1a50461087610d8a15145607bc10d8a151456066402580050466174410e80890122056c529824f04de0c0417e841585620c0c3f5421d94a6086c50a8a2b0332194c0328005046617442e5824f04de08c400e821d13ce017c25e87f9017e02ec20a8a00897b09bc3298065097a0f3461f80ad02f22a923fcc25b0096025c62585fd0606178417c86150562074210dc17504351fb662c830305620be210dc21b0fa309cc3d8c2bb0601086e3d8899f1456086c50087ed0da5086e329800514a61ec44cf80bb04962904515819d00961f4412c806100ca08cc2e6821b05f20c0418181930156314c046421b9456012c15881d1186a086c308408d8b9a31146258a9d187e02323d8c1110f6204f438789e7140204fc08689ca8fa3294c3e881f314551f4652981ff0fa2267a3d8ca530ff2267c0ff8653189e0ac43fc899f00920014529824b148209643d885d90c22316462e47b194a61fe44cf80bb0f6228042f68c348297052c3874c4f8ca6) (ReplayFast.packedGroup 6 0x30444b1855d151e2a34119823504720f840b28a0f136e0824032803f132a02ec04b85fd0bc2185462c82b105f230ec62b86d2850f0014284819d0096021c12f81eb14f61a6c2ad82210c3618742ec85dd0c4a184c62c82b105f20c0c14382850ae202d453f82ad1369156e0028509010e07ac2e6855b0aaa22c41568607136a1fcc3e580b50e8522c604381eb0ba217342bf8a7f129a22e40618743824e1fe234dc0050a122a14043825f03d6174411a8239141a26d410482ad0afe29fc62083d50ae21a6c10b88b88d37067402585cd0b96252445a8c65024e176404b86250bfa0a342f083030c2a0be4282c2b118b114062e685cb13a227742848c1113b5063e106817518aa317c09184ff010e194c00285d10b9614b428089d10a1227944ed8505046a08e44e789a3041200fc4c0818f0d3615fc4b4469b87ca12fc1ae89d908b60dc44f0418f80ca08cc2e5856f0ae209fc4ef88e901920f940c784128a0b05d462a89e5033a012c12f81eb0b96088430d861d0bb21774312861318b20ac417c8303050a02ec400869b13011406002820d02ea048c32988b10a5a1d0c5138963143e1414280896f0a5a172c62e848518f20b2445b42238bf2186c11082230336049c5018097041202ec4c348b1800a083429681750246021c28385030a1222c44a2823718ba12144ba8c798b862f9c1678bf892eb25d44b1897897cf162c2e78be70d5531962fc861b012e049c1124c5d8b9a172c4a54a9b94fe258c54b49c7936a258c4dd49458a06141c29685d10b9a172c2e1880112962fe412781c1090a0b3c0d8884312be169c27c86d98b161b6434148b1800a083429687438b9a172c241894a8dd7301427c46bd8d7a173a106c17518aa317c0918005010e097c0f586530b9a172c50b89d30096142451a8c1112c61d0c51b8a3d07b6059424180970bf217ec2fe85d90bba178431286050c9e185410686eb03a20ac417c8303051a1ea62aa894a8dd708cc2e585cd0a1228d46088a3707b61744003800b033204b41c68387140a04f42aa806f129a1bbc4d5857f0503032401f807c841b012c1ed825f012e17ec2ee864f0bf2176431287f90512002c2aa838c824705d462a8005010e097c0f586530b9a172c0918c1112c60a041068a17147a274c51b83e100c61d0c025817512c628f40b286eb012e312c2fe83030bc20be430a82b103a91d0e05f80bb13da1bde08889888dd705d44b18a3d09060594031804b18aa08cc3758097015e02ec05a898913561bce3d4871c8dd708cc031804b0bf617f42ee85e10c0a193c30a81d503a60ac4003800b18760c040968387014604f41d2806f010626aa106c5cb037b01a4137822d046225140de820d0d3705d42e882091162093a140c1750246258c62a8005010e097c0f586530502157429686eb13a21a6c51346eb80c2012c0ce85e50442184c35a861c8d37001432981eb010e048c0ba82810aba14b42e685cb0b2a163424189430a4614622aec06102ea258c2e585cd182231544ee8a21151a05940ce83e10ff202fc05d89f7087b04444ca428180c2258c2e585cd1822315412f81eb046608d411c855d0ade15c413f8281087a27745108a8d02ca012c2f283e1029115866328614887b07ac2e685cb07b614b4379843d0096271c375443d83d60f6c29686f30b9a172c21e80650ac2178430a85e51446274450180c907ca120c01f841311b2063e03e818f0639158634d85608de701844dd8a13144e2a5c032803f0096032404085e5074a0ee43098a750bba0c8462e455d92c6315412f81eb0e860f6c296855d0d36178430a86f3144e012c2f246f383d617442e685cb0dee15f429086f31536250a37bc5cd0b961bdc4a48a9b8bca271e24189d08e8708e411a823300c2258c2e585cd1822315412f89b713ba28845078a8d0096179401f83e102ca184c30a85dd0bc218142fe869b012e157406182170e862a224b1c3f118e51d0e03285cb0b9a304462a89dd04be03241f2807d18e604f454683e102ca025c09580bf01a627dc0a689c68247194c2ca858d0a3a048c3a185cb1166085c4b2474f97da0c723a1c743024601843298c510b1a165428e817518aa0014043825f03d617443a789d1033a179430886130bb21774312861d044214b44ee82ad0afe277c061857112c51d3e2e88123042a1d3c12780610ca616342ca851d000a021c0f585cd18f215fc4b385711166288c53f8a9b033a0f7c1048c410ff2049c4a34c798ba2048c10a874f049e06c43a180610ca631442c685950a3a0014043825f03d60ab463e8c79144206742f286130bba187410f81eb0b9a2a3c4a38209024e265405d87f898f317342e585c30a5a22bc4a1895b05920494603874d067a01ec481474f8ca616342ca851d0ffd1d0e091865318a216342ca851d02ea3154002808704be07ac303874f18f21d0c03089a9134626942f280bf02ba052263cc3df0e8626d23a7c087000a173463c874f07aa0f841ef8a7f17da2a0a63cc0bb016a04444bd474f8c0e048c329858d0b2a14740ba8c55010e07ac00285d118f215fc3ff8239136a268c4dc857106d21d3c3d4897a98f331440ba8c5504be17345f6843d0e8708e43ff443d80c226a44d189bb18f21792091c65318a216342ca851d02ea3154002808704be17340918945146a26241ef80bb087a))) (q (ReplayFast.packedGroup 6 0x229417a88b70612120c240852b144225dc66cc2b719af0ad45f34ccf8b9a172c66789f099ab14b44504cd382d2326a668c0bb13dd333e4fb82cd0a5a120c45041498292074a666c483199714b44a54cc98b9a172c1ed83df18c1330666081d4998f14b45184cc584d2012405d80970bf217f435986af0c4a185414681d30aaa088a661c25b0152029c2e5856d0ad213fc2b781d3198330341464cbf846227b2635c5cd18d60bbc4524cbd8b9a236a65dc04903e232e6015805485e30b341784137814e02842e58197033a04da65bc4ff0ad932d612d89d4996709745164c9b809e326a658c26304b2290a657ca8d182232b61d18a83064e0d9453a4cab8152029c2e583d707b62a0c5528ca98a2a15b2653c3651439270e2e685cb1385327e1f083dd187e327c2b64ca5993a299a651c26b14813286187828c993f14545428c9d8152029c2e585110ad9326e05c828713dd31d61f08c3e8ac315840ea4c6b8b9a2192630c9f7182227d2629c1f51485310612d8a42985b0f6404b4c0f831e220a2f1c5cb141228b403485e29817279c1668a40919331d404b48b5945a0b3452146b780d218d232fc8b10bed186e30d80968c6b172c31a408b98aa197c4e0808b021a2602045c6b70115200626c86d586d2277a35dc5990b1a0af2339c36913b5197e070808b0ba6172c32f82c50ce61aec0a9831d0e7611e407188c88d7704744c086b783fe2752339c58d0b79197e07085990556172c4214635834a09b4118461b8d3a17fa16ac6bb0ce5086e30080968117172c04587a4841b1aec32f408b98aa022a0e6c5d10b9602b42b4856d019214842c04137846228c2045c08b13ae04dc0e6818f8606063c5fc41cd8116275c09b83170399076630d8c0b050907362e581cc826f04dc04585990b1a076415e41718ae222d209bc2d502e204dc4e8417182e2172c10d88010ba2318412741cd831e220a09bc08b039a0c5c09b41718ba2172c034806504a21b5209bc9d50116275c2e581710116275c2cc858d057a063a045c2d50b963254043813713aa31ac4e8804b04b6022c17c82fd185a0ac4054816b09fe15a44e681d50ade02fc607408b85aa04dc4ea8c6b13a2096c025808b0c0e01940438c950b960c0c017831d02d60c0405682b107de0fa44ee89df00c6030c106828513a618a411886af032e18540e84137992a17340338136831f172c0c782ef11d10b5616a8bf882e30c2c441413782e2314c09b42d598aa0b5431a86c50d6e0b744b68c40993331544eb4c9794b60f6c53449a3832e08ba16ac2d518aa0bb42e589d5062e0c2c47442d585ba170c16a8c5513ae32544d1817505f9316e11a89ce98ab05bc62a49a3992a08cc4ea8239046a268c4e7803f00ca316a64ac277010d0536063814c8bd717ac31a4c418b86173a61bc5cb04ee0fa42bc85688daf022c36b875e97e7274c29689dc8daf194c04581f303f207fc50189870072016c04d80cb186d19565f98980897b07cc513408b810e09dc25e86c918d6021c13b85cb056205d417e8303063a022c1f9856d0a1e0444108408b98aa317c64881eb18a21b5c057808b016a030c64a8c97014a0fbc1f483f51882288c4dc89df152e2a2453f8c59006a020419184830c2e0e9433b8655070d325e2ca858d0b9615b42b485210a3532564d58a3900ca324e1f480ac9923096412d8a168daf315408881eb050a18a4357861518a2317c2e582110dae075462c84ff131228d42b3857919170da451c46d798a2172c4e88a1f130e1b5c2b78569079a0fd46258165144d1b5e1b48a23019e15e41f486d7015931ae0438277191631ac18e4c8f86460032645c2f903ba30b24e1c3dd07b21a6a4d0c9c31916268409f89a2991705140a089c09387270c4e68143134931e62e585670ada15bc1e6828a848309dc12d804b0b9606743fc83cd0ada15a427f856f181e1792098c097026218720dec241037a26aa632c3df07b60f541e6855d136e30ce01a8c3298bb17342e58a37182228d262bc5cb033a1fe461a87a4989301a413785cb045a08c411981970ff1310e2e685cb073e15741d2802700e5269e0258c5903aa142451a4975812e25be2b08c5892d31abc30a494583da07d44c24241848208e450248b18d5e17ba3f9c5cd0b96265460889928fe3012c0fa8c428fdb14b451047438b9a172c1ed83df0d3728846088a1e8c27030c04b45e18d8a18d22eec0bb016a3104156897a8bb302a4180455d8b9a172c0358c11073e26d41d98a7e850f02fc05d89828447172c474420d833a012c110861b0c3a17642ee86250c261fb414241bd846a269a0c7c5cb10e5021e32985cb037a021a091ca210a1229ea043c12302ea3154002808704be07ac32985d10b9a172c62f820d031e14041438a2100d630446288a1f07be157411185550bc215fc15683e3073626a41cf8a1d047200cc1d282890c4f189c03a45e18b9a253445c8217024e156e62482888447194c043855d000a28a42ad82228abb030c05a8a23055a26a2111c0050ca6172c2e68c11143e0f7c628808704be07ac2e8855d051218942ec82230fe2252430382ad0afd15762e585cd1822287c11a8239140626a410482ad130e0da4511455b8b9615c451182ad0c0e26a411c8800850f0014329817518aa048c0c78501041a317c043825f03d617342e5804b050e) (q (ReplayFast.packedGroup 6 0x5a44e689ed0636156616688868a2b014411186530616144e0b489f084470c4c28980510152172c05385690ca605ec18d851504461adc6578c5518be056c02485cd0ba217bc2ac89e71482302c64f887b110609440ff8c4b188a0e0c54e82ad1521156662a80510d6e317c0ad80490ab117be62a80510d6e317c0ad804914d215662ab81ff1895155e2e5855711d1088e02886b704fe09f41118a310f0208d453382051415088e13f822304fe221c13e827f0152172c053856918aa014435b8c5f02b6012460582170ab21e042fc8a3f040a1acc50285ed1971145602885130ca605ec18d831311d5144e62a80510d6e317c0ad80a7009217442b78c410a2a194c2bf857d195e17bc119824f04a2068410282ad03c6144c60c828b061e1b9a60ccc7d150e0f5c54846e782ee29922f7c56f00a21adc2f786e68c530504187873c8bdf012401581fb00aa17bc35786290512328411a8a308dcf01440bb8a13040a306228ac051193a013c63186e7194a08e42e88051193a160405480a70b9615b428a856f18aa1adc62f815b00922a1462389bd07ae0ab45474cbf855a296a652c051193a1adc51f46e780a2327435b8a3f0ba2014464e85810d6e32fc12882ad0152029c2e5856d0a2a31042b78c5518be056c02482590dce05e46528ccd061e276c4ee83d705151b9e02880a9014e172c2b68515193a315435b8c5f02b601243738a83151a0f5c2ad4ccd84b217440288c9d0b021adc65f8251055a172c2b7817b18aa317c0ad80490b9a0c6c652830f059a0a2c43d888307062a3a65fc17b0dae0c6c652830f0fb532966528050993f0c3c16687bc9883014405480a70b96327c2b78c5500a21adc62f815b0092194c65781ff188130662cc81a118320342657ccb104ba28c2637c0970ab617e43598625194228c411a8a0a988f1adc51f82591883025c2fc86b30c4a0c4c14646e7809e318a028cc5502b602a405380a10092174c2e5817702ea05a402885690ade1b9c62089d113d6286c51389c300be02e418d8a19061e0a2c1198a29045a15e450b84e514460b34266887c9883029c2e5805102d205dc05080491882311c4fe80b9195e293c1878cc3032e06741188a3c988f1b9c05480a70b9601442b684ff02d231540ad80a1009217346578c47139a02e46298c61046200840cb83a30292018c4ee4c6198be274c0ce814898a717342e583d907ba31ba623ccaf0dce02a405385cb00a215b427f816902b601242e6805f188e314c668814907b20f746304c53814e02842e58197033a32fa34bc6970bf1311e05c805f195e310437380a90b96029c02885690ade056c0248ccd18a6025c1878c470519333605480a70b9615b405083d907ba33141878cc3032e06741188c5c998b29442878a46995f07d4629c0a90b96029c02885690ada29442878579148e0da45254c418dce02a405385cb00a215b427f816902ea05dc0ad8049193227c409b8a6500be02e461f8c53029130fe2e685cb07b20f7452d8c1114b11b9e0ba86e704ce3102373c1751436097450c405182ea014436dc6db04d209ac50d46db9456099c534405199a605a40ba817718aa056c05380a10092172c0288a2b13ce28045348aa5187e017c04b85f90d6617b436d8a410462068c65d8a148db731544f3805f02b6012461f80970bf61ad430e86050152026c05085cd0b960b340ce821f04661b6c0978483152230441d18a87064e0d7e1b28a7880a3334c0ba817718aa17342e58051144e29944f1835f147a0b3437383db07be31c66388a8c8dcf0d7c51e819d18aa278c02f815b0152028402485cd0b96025c2fd86b50c3a08942968cae86bf31544f1805f02b602a405380a1009217342e582310042065c0d183a314262a340f883db029213fc284835915050146669816902ea173418d80510dce33341af89eb143628846628a1899bb0c3c46d435f814e33741af81f503e2178a66ec17502d20c6c05380a10b9a172c0cb8199026e08c42f189ed146e3316187848311b50d7e1f0815b0092017c04b85ff0d3a19d42fe86af0c2a05d40b4831b0292074428482b106be337466289f7090631aa1afc4ff07c2056c05480a70142172c52d8a591462120c118802106be112c25a4cdd998a0c3c66d8c6a998b017c1f085cd11b6331466dc48314911b9e0ba816906360f8462a815b014e02842e589d113ae27344ea89d303ea0c3c11886e7032e3312028c17502d20c6c1f08c5502b6018402889d113ae27344ea819d03ea0c3c6624451864e0d944ec444f88a2113c5f34ccf8b9a28dc2418946999b02a405380a10b9a172c1be83a300420c9c118830994660d9462e405187c2334c0ad804900be025c2ff869d0c7617f435786150bf21acc2f9816902ea02a405085cd0b2a16342e5830918220e7c1d1851d074a333419383f9055a333c4d98051136a050462149b380be28744d4802d028201ca028c05f009214242f2805106ca31ec4d94ccf93ea0d944f94ccd8b9a172c0ba816907c2056c024805f012e17fc34e863b0612304466689f906d227d2666c17702d2174c27285cb01421734054817507c2056c024805f012e17fc34e863b061230442fc86b30be6333416682f3116622a40be84cd188614245114ccd94be0da452c430982b617342e58ccf0612333452d43098b9a170c2e582cd05e6) (ReplayFast.packedGroup 6 0x120c01780a30156095c13a827704e201e40e58a3118fa296c521839f075e02ec31c8a6709fe15e42b241cb80f200bc138827504ae02ac051848302ca003402f85cd0b960864608839f055a0ebc184861f039615e4542836514ed072e02485cb0aca13fc31c8a1f148e07d40e5463980920f7463b85f48c3f02ec05889ac8beb012430a8365143a29140ce81f503a50c262418308843309c413a82570156012451b8a49144207d436881cb833a172c2b284ff03a6185435788b90c3e18e410f827f05e501e6017827700f231f41b48a5e80f300bc13a82570156028c240848302ca003402f85cd0b9601e40e58c1107460c9c10c83690bbf0dbc5354219999a29fa0e6c1f50291072e02485c30b9625dc5448a49144202f41e9819d03ea025c0a485f90bf617f427f86b30d6a1abc2b286250c3a18542b78289044a074411b84ef19b101e60178271090617d2017c48300a2172c64785df00a2174c2e685d10b9600bc65981cb00d630441cf83a30042005419380ad079601e40e681c704320da4666c36514dd072e2ef802f0906059402f81ca9967177c017848302ca017c1f781ca805f120c0b2805f1966334c0174cb394b62a2451b80bd07a601a431a8a21149207d46244c8f87d215a44648c7b87d2172c2b486d18af22a3a2efc483001a01442e885cb0bbe0fa42b487f9119228dc5248c7b015a01944db825104721b4263dca49146e0bb42e880cf019227dc18d8c6f936e09444bac239193d23262e685cb00d633841cf47f98ba2172c034822d046202b40d18cda8bbf0bb40b2805f00a201242e985cd0ba2172c2ef821504c61fe40358c1107de0e7c1d180ad0ad215b40108015064e02bc2b783cb018e01e42c081cd0a22071c4648a7f143e27d452383d303ea31ba464c16500be01241ee83691422288c4fc8a4b03e231ba3fcc4830b962a243fc856d06d229ec2878a8e8ff3120c54483f306d229ea2efc48302ca017c2ef8cd30beb31746598c7a8bbf172c51b80690c6a08c46658197034633322edc56f0519086663e8a0d148e04a611a86d6805f322c62e400d8252049c02880490b96003410c8a6504ee0c0417e82b105760c0c51381f7005e0fa42b4856d0ade13fc2ef8a4e805f07dc028827706020ac402485d30b9a17442e58a97017a176c0178a8c8bb72a5c02f83cf0bb628f413089748bb72a5c1e7805f1892293a10cc05f00a217442e582cd147a01a431a8271045a334c1188a27151a065c0d18267142607c40158219152e0fa466f42198092172c05e83cf0292025c27f85fb0ada1ad41f985db191e2a0a006c0510b9a172c24188c9001a31f410c8ce7186e304454745df8176096c66042199192003463e827700a2120c093805f0ba617342e885cb0432072c017c06b07de0e7c1d180ad064e00bc1e541cb95120f4c0e54219801a232424181270ff2311c1e98cd315110036464848302520494093805f00a201242e685cb06a20f746718ce507f20fa46738cb914b602c4013806b073e0e8c1d2831f00e617dc2fa86af0d6a177c2fd800d0432025a673c3e90b2a16342e58277186e0c042b682bb0a353396093848311920d441ee8ce300be174c2e685d10b96072c03583ef073e0e8c19383cb00da339413b8369197133962e885cb00be049c24183dd039601ac2e683ef073e174c1d18327079601440568369005e297a0e5c0510092296c5448277017a0c0415882bb144209840ce81f70396025a671c0510b9a172c3fc83e919a228dc518806b073e09dc2b48ce1881602b23fcc0510ba617342e885cb0ff201ac1f7839f19a60e8c518832704ee0f2c01780ac8ff3017c2e58a3714b62a24034826f0c6a08b405e8231144208cc0cb81f70ff22922464c483024e017c02885d10b960b344648c4700d218d4138822d0462065c0d18cd314f633341f28cdf815a336e064825499a701a42e58271046200842e683ef0745333602485cb14f62a245108a0f07e602f41e9826703e215b427f814891930b342418125024e017c02880490b9a172c1a883dd18f632cc1fc80cf07d2334451b8ca900d60e7c0588027015a0e940398257119132ce24180510ba617342e885cb199601ac1f7839f07460c9c1e580c706d202b41388a3898f70f741a8848300be01242e685cb199a0fe41f48cd1146e27b4654806b073e02e401383a5196631ea668c3e90b2a16342e580690c6a09c42b4856d0af2146a666c4830ba617342e885cb199601ac1f7839f0746008419383cb00da0da465482710461332e1b48a8880a305a40284cbf937e0ab454e4cb994ca297c4d88483197d32a651e89ab1472120c1568a36993726b452782ad19b5014664d8050994b332c52d4ca38b9a327616688a498830b3428ac5cb0a29088e1118c40987b17342e58c3c98fb17342e58a5914ca30442418a5a988f31742418a3c988328c41328a6897e70d941938a5691d30e941cf46e78d6e322a2f7c08b17e6279a1c6c52d0719088e1318ca282b70d94519405180a2088c0ad86531485056e028822302b6320c5298c9d14a1145629688b68a27172c654438584c60b34004800b02660e14112415b98aa014435b8c5f044628b4131815b0092025c2ff869d0c76315411189d500a2056c0b489ef0d6e28b413182cd061a0bca111c22300a2194c289851500a21adc329822318aa)))) (q (q (ReplayFast.packedGroup 6 0x13fc2aa81e5117214942be46d18abe09fc1b28a4483ab01ac028897704c608542e585cd182231d402880490ba2025c2ff869d0c7617d417986390d2e0ab41cd81d504a222e43e5827f148a0d9452346978616292a31cc5cb0b9a30442e883f90afe22e42b88369148d17d663a82630092025c2ff869d0c761a5c52943af84720f8c1d0c8e91369023e0178481001a00bc03b808f0742056c03585cd0b9602ac1d1832704ae304463a816500be0ebc31c83b58a12329a1d0c21505da09e2047c02f090201dc006808f02b609942e585cd005e30440358c7502ca017c0288049012e17e42fe86b30d5e17cc30a83af06d20e84156839b07c60e7c1d280ad0bea033c28489b313d50ebe52c8a1f148e021c36843a184ca01440248a2314be067428483010562075a047c00d005e01dc0b2805f059a023c2e588b70b1a173460885950a3a22cc2aa88b90ba201442bf81d587c62322047c08f016202f465f408f9456098c63a8049012e17fc34e863b075d01de03b808f0d6e194c518408f80ee00bc03585cd0b96023c0ea80ab04de0e8c5f98c7c83ab023c006807702b600bc50e81d50613097c1348a1883ab17342e5806b046200841d083a507460f8c11682330b1a30442ca851d18ea059402f8049012e17e435985f3136a1ec41da86e682b70014534408f80ee172c2e6802f1822003463a816500be01245208a17146209a40ad8a1d18ee023a0adc02f00d617342e580ab07460c9c184408f8c2a09a40288301056207dc4d34077805e01ac2e685cb011e02ac1d1832700ee1adc0ad8c4680ef00bc03585cd0b96023c05583a30042095c0ea822f00ee120605d80bd0c3e0ab45254077846600342c685cb0b9a00bc60885950a3a01ac1d18327073e120463a81650242174c2cb835f0dce0fe41568077116e22cc2aa88b9081222a4257889b08be044c087815513421cca03bc05f0092025c2fc86b30be6172c03585cd073e0e942e1812505960b1c03b8c43135225ac4d6850903ea067a373c5d30ba2172c1e5857f00f61b9c09288b71166155445c46e78b961d4a1afc35f150d07560068c4714820da40ea80b11951023e01785cd143a023c35b8c470dce0e6c0ad4a1d80d601444bbc0af017602f405683e31495023e00682ed0db616342e585cd005e30442ca851d00d631d40b2805f0092174404b85f90d6617cc04781d5045a08c401083a307420f8c4bb8125116e22cc2aa857f117126d6013807492ef0e941198049012e17e435985f30b1a165428e85d10b9601dc3d8807b0afe1d4e3aa87530aaa1d423d8c9b906d226d20eac00d18ea017c0b282ed0db6012404b85f90d6617cc2c685cb0b9a00bc60885950a3a01ac6238a170a1222cc0928369147232a41f1802711d201ca047c06b00be17342e58a41045a08c4119802103460e8450a83a5011e00ac03a89be805f120c0068c7502ca017c01781d5146e25dc52d8273192a14ac3d849778906075451b802f04ae003463a816500be01241668a490176025c2ff869d0c761a5e18582f283ab00bc12b80a3001a120c63a816500be0124137863514b6288452480bb012e17fc34e863b03aa0ebe15982f483ab003463a805f02ca00bc12b80490906292405d80a30c6a28840fa8a9104de296c05583af12ee12042e182cb058e067c27f8123097e29b41ae837108b62a2a0cfc0970bfa1abc30a814903aa067c15b8be6805f00342418a91005e28dc1328c7502ca017c02486970a56025a34bc00d09062a440178a3704ca01442fe86af0c2a1a5c50e8a5a8d2f17fc34e863b152209940b282cd05e60c2c524402f801a120c5488c7502ca017c295802f14ed14ae05d8a48875f0034241848118ea059402f8a89017a0ebc2958a370d2e296c1398c950f63288452486d183ea315a295cc7500be059454480bd0092095c04b86010cee1a7c0518a9112ee170c2e8826f0c6a296c510857f149215c445c855f05960b1c1fbc5070a062f9a1d7c483151202f40068a91090231d40b2805f00a201241fb8a77146e099404b85fb0bfa17fc35a86af0d3a187430a863b0a560ebc3d88a5a8a5709940288a210a56296c18082b10da114ae510819d04ca25dc0b2805f0b860b3410f822505e60bd4171852b19b129de02485cb00d218d41188a210042065c0d18269141e07c40a484ff06b2048a1fbc483151202f40068a9118ea059402f805100920fdc1a8802f146e099404b85fd0d5e185434b8c7d143b0c0415886d105762882368c04903ee316234bc483075f2a4454485d1059a15fc45c85711491072e1598a20805f02940068483152231d40b2805f0092172c31a82311442068c1348a0f012e07c40158696801b17342e5802f001a01ac60883ef195901e61f785cb119215a2006c02f001a017c5468079075e095c13a827704e2293c5138a65147a02ec0ce81f502c6072c1c18bf883970fa402485cb029213fc0e58564875f01e41f4802f0b9615a40e5c579154501e60178a8d090a25e4006805f0092170c2e58a97017a0f3c03c80ab04ae09d413b8271149e289c5328a3d03ea06740b18149012e13fc2fd85fd0aca1ad4357856f0c3a18542ad822518b208dc2978cd880f300bc54b8079039508660fa828d181a31620e5c5cb0ada00bc1b48a830a1e2a8a03cc02f152e0fcc1b48a82805f017c2e685cb02ca) (q (ReplayFast.packedGroup 6 0x1241aa836b0a1214a20e6c003001a17441f383f107ea056c3138a59039a291c2bf8653010e15c450f81f50f4d189e001800d07ea056c1f883e70b2a16341b48a5f1496194c0438a230a3a14240fa87a28007003400183ed817202ec05e808e839b0f9c1f88a7e80eb2a2454e852d00e9023e2e689ef17da292a03ac3510b2a16342e5808f1445000e00182cd039a01d41f643af84ea0eba1f6c06b0b9a172c00683ed07460c9c6088a6b042a04842e985d1148e0dbc2ae8a7f00da08e45f6825113ea05540a0870080eb01d400681cd07a215f21d7c3af0ad115f603585cd0b960fb41d1832700a215f426045f589b20dac1b28a7280eb17340068051039a0fb4260806b0b960e8c193839f074a3044001826302c6017c02480970bf21acc2f985f514d600b4523836f0aba08e403a45f586d215f61b5836514e6136453741cd801a01440e681d50bea15f2289c2750a2517d60068003039a075416683cf070601444b185028a0f064c18d450385da17342e58a7f148e2fb44fa831b08070c3c44141d58b9a01441e684c107ae0ed20e6c003001a01440e681d5188215f20eac1cd001a01440ea85030a0e100c2be45078b9609d4289856d0a222a12281c05107ed100e2e6800d00a2075426084c70006098c02f81630092025c2fd86b50c3a17e4359865b059a12b42e58289033a08941c083f7090215942b78403153610244464481809213fc0a481f5198907561f883f5150d0736001800d00a217340e68c4103aa13041dac36b06d22a2c26c8a8883ab000c0e68c41001a0f9c66541cd801a17442e581d5039a2a441fa82750ad231ec1d7c56d0a2216020e6c00d00a217341d780ab04ea13041b5836903990756001826300be058c02480970bfa1abc30a81d5144229240fa82b318b10756001826300be058c02480970bfa1abc32185fb0d6a187430285f90d66189410a82ed001a01442e685cb070a0da409181d5098a130413c844b06aa0dac27f85650ade0ed426c8579153d0ed65118a4b152a07d426d8ca113f10ebe001826300be058c02480970bfa1abc32185fb0d6a1874302800d070a0da40eac051009217342e58123098a1304225835506d613fc2b681cd953a1364550412387ce0fd454e400382c6003402f85cd0b96000c1be806b18220fb41cf83a3074a008419381cd03a618d4669822f0466075461e8a1f148e29ac1ea81f5005a1574313812283ab172c2e68c1107be0d7a0e6c5cd00a20fb4262844b00d6172c1d18327063e3044176804903a618d466986db012e17f4357864306be07540e68a1e83ab01241da835483a70fb41be81d518b9000e006805104ca1204006805100061adc28386b703a6075602885cd09820dac1b481d483a70f9c6454003875e0034281800303a515f64b18a7a83a700340b1805f03a60a260288963143d074e1358049012e01444b181cd80d217e435986250bda172c52381f5024608cc11781a319762832091c26b0b9a0a14144830f0ae227d45f68a7e800709ac02f81630092025c2fe86af0c2a17e435985ed06a207345108123149207d40e9800300a9073602f8049012e01442e681cd143207ec05584c106d60da4294ca2509b2288a0fdc0690bf21acc2f680490b9608c40d18a03005607ec02a41cd864601a402480970bfa1abc32180510b9a172c284836906aa112c26280ab07ce08c452581970399140e135805f02c6012404b85fd0d5e190c0288a37142e140c283c9631469140e02880490b9a0c8c284835506d2112c51c83e709890ebe0068265075d12064b18c18875f01441d783f792c62a1a1d7c0510b9a0dac1b48aa1153a0f9c26c84c084cb172c1fa82650d6e09d4183c56d0a2228fa132c051058e099417ac96305e70b2c53d8a35079e334453f42cb86a20f5c1e88a3719a22a22163c25d04ce2862132c05107ea058c02f80490b96025c2fe86af0c8618541328963146a09a41388cb6856f17442e582710ad215b428787f90b0109a602485cb143e28d4523806904e208c40fa819703a509962e6805107ea131422584c10092172c017832306aa13fc1b583690ada09c40eaca3909b228ea017c351146e3344665400d805e00340cfc5cb0b9a3044541836506d229d41cd8a96801b00bc00680bb149d023e28e8509115d0036006802f154a2a34028808f14ca067c51e852d03aa1f4451341d5801a00bc2e58a4f010e07d43d2419f80a201242e580690c6a09bc3648a2704620c0417e823304d2065c0d182b10606284c0f881d10c221acc3128285149d023e006802f154a023c35b8c411479023e0178a27001a2a941ed805f02c6012413580970bfe1a7431d848512f2170c52781f5011e0bd41798bf9056e0ad4183852917cd023e02f816304d60b2c16383f7033d01de034826b012e17f435786150bf21acc31289790b86172c146855b060e08cc117819702920744283850319ad00be006802f00ee023c0ea8265016202f43298cb884cb01dc006802f011e07540ad826500d631d40b2805f009217342e580970bf21acc2f98653148631f41b48a5f075e32e21d0c239074107560b2805f059a120403585cd0b96075405583a3064e00841318215182231d402485d1012e17d42ff86010d3a19dc31d869f0c720bd41798697055a09443e5857d0abe1b4413f8a468afb174415885cb116e) (ReplayFast.packedGroup 6 0x17ec35a86050612283452343099486058c0908a4b0006017c1a88cd1116a04cc1b580d312d50486028812107a20f4c4b183d1079e0f342e685cb14f601ac1d183270bbd08762e685cb190104861fc80030b9a17441da857f0242194c10e80870f320da41da81210ca60874043863906120fe42e8857f00be01440248a190d36025c0b286ed92c6293a34dc0510092172c2fd85fd0d6a1abc32786150d3628b4034826f04620c042f18197056207c40e8469b8b9617346088a490006017c296838b07fa2522111c233134504861da869b07f217442bf80030b9a27141da800306d20fe42e8857f0d361bb4090837306de2a8453c832508b60d5a090c69b07f217441da857f06d2000c09086b704461ec40b1874e8f6317342e5815b14b228c42b88c1114491d3e02f8049012e17fc34e86750d6e0fe42e883b50afe0da400188a307e21d3c3d848a38b9a2a1c51a8571059a228a090c69b07f217441da857f06d2000c37683f10dce172c2e6800306d20ed41fc85d10afe1a6c3768c110db602ac052805f009204840ad8a1b14b615c40fa89490ab614b4119822d1461048600183b507f217442bf80ab014a172c0908231045a065c119838514d628aa1c2c05f0092025c2fe86af0c2a000c0fa8c4b03a20ac4635412180be012404b85fb0d6a193c30e860507f217441da857f06d2000c09085cd14d630f45208c0b070a228c1fe83868ddb29ac543469b87f217441da857f06d2000c2e685cb1486291c5298a1d0dda25dc527869b12dd25de0288c7292df058c02f804904d6025c30086770d3e17fc34e8675000612cc200855e8ddb01a431a8a19042a09ac0b1800300be01242e685cb015608c42f1819703e2052434dc94b0aaa25321dac36907f2014434d827706020aec376805112de0ed4648825b056e287a4b7c05104ee0c04158805f00920fd41f98a1f150607d412d81651892025c4b78a348ddb014452383f3056e144c1da897714591a6e1b483f90006173434d86b7075e0fcc376469b86d229b402885cd14de1a6c0b186e714e7321452c469b86d229b4537800300be014402485cd0b961a6c52c8a1b18220adc0fa825b14b628c404b819d0bf6120435a856d0aca181432780a3013a15bc2ad8233047208d44d88a0b007e020403e83a5027a0e2c10b812e8d37000c2e68c9d07f2174434d858100be01241b48a6d04ba025c2fe86af0c2a29bc1348a350a1e0dbc1ac8325146509a602885cb04e20adc2b684ff04d11a6e02f804906d229b412e80970bf61ad4327860514de000c2e685cb0aca29cc16681331146002400383fd09020e1c34d4a7386d229b453785cb0aca13fc2b4827100be012404b85fd0d5e1854134850f147d29be001805f0092172c05280ab07ea0fcc3738a1f14b2099c0fa80970bf217f435986af0c4a185453784ff0ace15bc2ad828d046631ac11682b118b228d2537ca1f009217941344a6d800601442e68a4707e6283615b8a0c94d715c44d94a6986a216342ca851d0b9a28640478a52875f17442e583ae944b296c2968948943b1734506c8b5114927162b8894c936717344a647998ae207fc3cc49a79946290a184c6db061208724bcc0ab014a172c118822d032e08cc3f5497784c228624b5ca4d021e2712474c8e9194624fe52f83e514b123a651c83e5146923261f483f314fd22be1fa83e9152d1ec62e685cb150628f45528c11059a3354546419f8006017c5528a3d033e2a343bbc32307191d4e2e688a48e9f1adc2e688a509660b3426684c913da044c51d46ed94b2327451a46e782c6059453246d38006328a368c4cd127d15862b080968cb717342e58069198e1bb2323c5cd079a01442608c1914fe0e6c26c8a6b06e22a022fac39b0be90fb651384b506a6251a1cfc06b073d0f4e2e685cb07a60f3c63842578566075a0e6ca1b02b6023e2848946801b058c001805f00120c8c09982cd005d000e00683ed0006023c2e6800d00a2073426284ad04ae191c5f6865a8d2f182c0c1465b820a1b4a323c0511535049e0ad827700a20bf42e6874e8007000c32982568007023c00680510006049c0ad8257010e258c31cc3f90ba215fc50f8a4703ea15c43d34257811e0034028800312c62962093c3f9011e07342e885cb024e095c2b4856d0b02143c662825b143d049e0e683f9011e049c1dac051009217442e5827705fa0c042b4856d06060ac42b7858109fe143c6628a1f03ea3302093c08f001a173402881cd098a000c52c845706e6298a047c00d0b9a01440e684c100060da4047865306d6196a047c36906a20734001800d00be01242e685950b1a0ed40ad851d07be14a418486430d5e17f404b815d024e023c31780870c722fb44f5850903ea1dda31cc58d06a2165428e8a230a1222ca317c5cd0c710ed61b483510b9a003402881cd0982000c2e5863d0c5e0f5c1b58365076a196c03583a304ee0c9c2b488c914dd18f62ca858d0b96095c2b4856d0a3615e4511825b149518be1b48351001a173402881cd098a112c2608003009216542c685cb06d6196c13b82fd0ad215b4181856f09fe146c2bc86971446292c1aa81f50c8e0a3431e862e8d2f0c7c19186271511196e52f84d914c518e652f8bed13e114a62e68051098214a418f8323076a189e2e685cb00d60e8a294c3df0b9a0144262844b0982))) (q (q (ReplayFast.packedGroup 6 0x7d44bc4007947209bc003400980020c24090800300a2013c2e685cb04ee0bf4180800900160fa461b856d001a077418e8c630d96033c056400d800209dc0908051060200240058c371451002e15d8a2280130c24004825900a2000413b830105620bf4181812100be01242e581f518b2185c30886770d6618043128097051a05942b788af0ad10026028800104ee0c24090800707d230dc2ef8a3e800f014418082b105fa0c0c02485cb147201a431a86c90462288c119819703ea096c3f5400186120484001805f009217342e5802f00021adc65780970bf61ad4302861d0c9e001c006808f1946297c0ad8a591822296c32d852d071a0e2c004800b074a04b4110813d046608e44d880c90105023e0068007024200bc02f80490612000435b8caf012e17ec35a864f0bf21acc2f980030b9a172c0478a5f02b61ddc52d806b055a0f8c1d089b0811f1b4c006c30900021adc0018a310b9a0c5c18588da800f0484017805f00920c2400086b7195e025c2fd86b50c3a18142e58275001a001c52f83e90ada1444533400784ea0484001805f00a217342e582cd0dc204cc097800701a604f410f8233047208d404783e90ada02b428880c91379023e4e489b914220ebc021809f00f9003613a86b70b9628e41f483068003048401783090006017c02485cd0b96003436d80970bf217ec2fe86b30d6a1abc2f686050c3a193c30a808f033e000452f8a591436056c60881f514b617941c684ff064212fc52b40018006048410a88e90db600bc02f85cd0b960b344508133000e087c11c855d00021fb45154001824200bc02f8003059a04cc000804903ea01520cfc08f024200bc02f8049001a1b6c04b85ff0d3a19d42fd86b50c9e0c2400180510b9a172c0cf8a5f14b224fc50d8a3118221fe40fa8a5b013a073425f8a5706420e1c1b883a506ba298c207844b08ae131c2588a64839b01a404b85fb0d6a193c2e584ff0292065c005822f070e08cc1d2855b0ade10420cfc08f024200bc02f8049001a1b6c04b86010cee1a7c2ff869d0cea000c028819f1456287c50b828914460f9451387f9096a12cc04e844b098e0f420cfc08f024200bc02f8049001a1b6c04b8309000607d40fd8267033e073405584ff050207d42fc86b30c4a17342cc858d0b96252c2aa85e285032a1c25f8a7906e20d7422d8aa084cf023c00683090242000c02885cd04f223a437780ad019e0c6c66e89ec83f717342e885cb147215fc54e81cd0f5226ca0e6c069012e17e435986250b9615840a482b1032e31ac11782330509067e03483090b960a02047c121005e017c024800d0db6025c2fe86af0c2a0c24047819f059a286c0ad81f50a1217920cfc0030ea5023e2c6800d0b2a0d4428e80030b9a07340018121001a16342ca83510a3a00bc02f80490db6025c2ff869d0cea17f43578643061217340478a2b142e067c29483ec833f02ac0fd408f8006048400682670b1a16541a8851d005e017c02486db012e17f435786150bf21acc312830900a2172c0fa819f070a01a43fc809d011e15bc2ad828d046631ac11782b1032e0742047c58d0b2a0d4428e80030b9a023c001812104ce0d4402f8049012e17ec35a864f0b9a0d7c1cd8a9106460ed21c2c5cd011e29020cfc00302420034133858d0b2a0d4428e802f00be012436d80970bf61ad432783090b96029405583e707c6067c140c231070a08b20cfca41033e142466742678b1a16541a8851d0b9a288c0478a9c801b0484017805f0b960034464826719620a043698a1b033a12042b285db8af2299a140c121005e017c02482671962025c2fe86af0c2a17e43598625001a232418480030b96288c52f81f5033a316424082b10aca31ac2ed4267824200bc00688c900a2099c52c8269856e28c2133c267024200bc00688c90612000c02f80490b32163412e80970bf217f435986af0c4a18541348c5d142e07d4140856f0bc70a3415e8c6a8503017c02480970bf61ad432781211192000c2e585690aca0274240841100161c1a017c16302ba18bc373400d801a00bc65883090006017c02485cd012e17ec35a86050c3a178c50d82cd0dc204cc0978007027a087c1198239046a26a41408a028bc717f435786150bf21acc31283e90092172c0fa8c590bca0ac427f85650ade15e41468c6b14cd00be09080030b9a16642c68a5f059a0af418b8c6b10f500361a881210006017c02485cd0b96099c1f48cd10c7a28c40b180970bf60d9435a8a3f146618143278579073600342b4802f013a0ed61c383a50821099e18481210b96288c51c8a5f04ce01a41388231045a058c1c2c19704660e12184c121000601442e685cb14960c241da8a530ca6021c50c83d3148e08741f285df145a14b40fb87968bbf09bc3fc43d38ca628640438a530b9a16542c685d10b960d44284851d1286227c3ca81f107a60854296821714921fbc156825087a728b413785e2876b0c240908a4b186e2942184c1211496017c0248a4302c60c24529826b012e17fc300869d0cee19d434f83b5148e0f945218a5304d6058c001805112ee293c4d384b5145a112c25987f9098e02741e8cbf10ade157c27f835c876b0c240018a690d6e2872184c1211496172c1f4830904ea15a42bc8a508613048452583e91486058c001805f00a201242e682c7012e) (ReplayFast.packedGroup 6 0x67404b85fb0d6a181430e821f046608e411a897b130a019401f802d029a031c4bf807d01a604f4095402d859a174c2e6802d01130fd4043c4c1098a116427440798a5a303a028c9bb13fa2a5c0a083a70e4d00b62e984e50002173432a899b132e260c006c4cd1139002e0f5805a801329944f885d30b9a172c2728a5f099a24ea003c2b31455000e16684830ea500060018093000100161fa83ae80033154003806b001a02240488003000201442e685cb13a2275400289d304de0bf4180823106060ac4010800b0745001600089d513a207d42e585cd000e30444ed837d0006022c2ca858d00120014043851d0a0230d43ae8607055a1b52004c00d0112024400180510b9609dc1f782fd060215a418182b10ade04b2003cc55001a022404880030002014402485cb13a227540fa800700d21b24137823104660bf418081970829001e000800d0112024400180510b96001c4e9827705fa0c0418182b1025a15bc0048568801b000c03c865318aa00b42e585cd1822000c00080490b2a16344e889db13aa07d412d800d000a021c28e83df0a1231843668c48805b000c016809380a21f42016c02d00f3024c05d800113a900b60168c55000232d44e8402d98aa000c176800113aa27744e8802d07b20f6c1e789e3024e277a016c1f500022774031800300a2012404b8c490bfa001c4e986af04ee18542828300800700040018c98804b0f341eb851314b1000e2e585cd00063044000802518aa276a012c00318aa000401284510c4d009600083e30da900362e585cd1822000402883ef0c4e007c1938c3113b20d944ed4003801a02bc03c800d0db63154000805113ce001c4ea89dd13b6274403183db004a258c00140258176012404b85f90d6617b40fa80bb0002009406a87f1138100960348001009232ec02a89cf004a00b40d18023064a276203cc00d00f202be35b8c55000d02565248a2d0a5a294a03cc00d0db631541a8858d0b2a147460c80010b9a17444f389d513ba2744284807902be000c4e68bed0afe277c2b8896680f31424031800113aa07d405d804905661582006c00100a217340068079015e0ebc13a851313b6019c387813b015a035c04a40af80f2003462a80ae812b174c04a40af858e000402885cd13ba276c4e88c85000201444ed82b713a60674045852f00c627540fa80bb12da01242e685c30b96000c4f18c530292025c24085fd0aca1abc2b786150ab6316411b82170b5a0ad4452847f17cd025606780c902b101e662a80788127014405c80bb0296187a03cc00d0002172c4ee807904ea15b4041c51113c901e600089d500a2173403c84c106d620044f04079800227440fa808304e2274c0ce83d700c6097405d80490b96000c0a489e509fe01e42b2408386a200042ca858d0b9615b42b4851b00f315e436a400d98aa0032029ccb1195e28b2006c00100130fa41f9867313bd001e00085ee8007059c62a89e2800301442e685cb0006000405780bb017a001c30f8a4b00ca0ab42958009000a021c1e98a4707ca177c516852d00a61e5a004c2771925001e0038003000202ec05880bd0012292c2e685cb001a26c40ad82ad194900360018ca3000f000c00080bb017a002452585cd0c3e28b4032863514d2291c1f28007097e29141ae894106e20cfc526846d1219001e2e680010176002405e80b90006292c30f8065145a18d45348a47000e1e6c1f289ef015e16542c685190a42104c20884df077229341b88a448013000405d800314860594028800907d20004057861f00ca02b413a86ba8013000405e80bb1495001e0298001800600040418007000a194c043808f0e8607d40064007810600041e681210006014402785cd0b96154c13b82fd060215b42b48303056215bc0038009186e01e404a81dd063a033c5f680ad0126318c365409585da02540938093025a270c513412d80920862049ca4907b2293a004c1210002020c00385cb079a09dc2b4856d0126000c02f85cd0ba2292c1d78581144614840fa82410ee6085c3cb400784ee154c17683cd00a20024017800700f228dc1ec81271479020e00185cd010632740964133861e21ea096c001025a31d409085cd0b96325c0ad8a6518220f7c323412d810600041e68051026604b4289827500f2073452c83d714b507362e583cd0ad2014403c80030b9a0b3463d88a10dc20dfc056840b111504b600083cd00a2173409681cd187e29cc53241cd8006067e35d8165862e04ba096c133025a020c00083cd00a217341eb83dd02ca299452d85f50981059600083dd07ae048400182cd02ca15f40ea4165842a17342e88a8d055a09444dd82390f8104ce000812100a217342e5813314fe304454483d9153504ce000812107ae0f74544857d152d04b60008051025a291c10e83d90dd904be6358cbc825b000409083d707ba29242be8a4e8107000409080030b9a172c0418c75011e04b409983df07b605945f6864706363324608812f14b505962e685cb18e104ce2e6815b154a2fb418d8a01025f0c3c65e412d800231d409085cd0b962a7454b83df07b6191c6088a88811f320c5294083800201440178a31010631741be83d904ca28f2041c3dd0596074c51e402f879a334c15b82f28013292c51682710ff1000600183090002002404381ff001b17343cd400b8092)) (q (ReplayFast.packedGroup 6 0xb1c1ed80970bf21acc312860b06360484187848502ca002c02d81eb03063284263856f17e1002e1ed804b02c6017c54b8571001601da0b2c5950b1a147454181318a122392095c1211549049e00085cd1306195466e40c18636174c0aa80c1020f04844fe40c1861e048404a89ba811f0b1c0b1805f0002174c2e6898b143227bc0478a530242293c0838035018a030426084c508e213a40958963148e14246448645024d04ae03485cb032e0664117824b1411049e02582568183012c000898b13de01a42e580ab07ce0fc41188a4b148e065c060850900160522083c04b02c6017c2e689ad0166025c2fe86af0c8602bc0558c86815f01a42e885cb0c0608b203ac31b005a0b1c0b1805f0ba209e4017808b012602bc03280c5015a0f9c1f8857f18a2040c1668075024e17ec35a861d020e06746208a2a820f031401a821f044a08d42968a1517ee2a9a081ca4113da28e418780bd8ae223aa057c02d063600bc2e985d104a2055405e81d301160c6c16385cd015e0f9c26084c7026102be016831b005e174c0aa80bd01161734043819d00960b34163816300be0fc408186b50bf602bc03ac07514fd040e166805f0c3a310410f8239137d02f64f68629135502560a0873c812700042e5899f1312260c29682cd0805022e18d8165025604b402882c70126000c513402f8b96025445a88b6805b0b1c0b1805f0ba2172c016821500d209c411682310466068c12a808b018e041c01780ad02060fa41f98a211492283c5448c5103da02f2083c1690115040e2e885cb005a01a4138822d0462068c12a808b018e08cc10a82c702c6017c01780ad07ea0fcc628814b033e120c45784bd017b030c1858c4a811700b413885cb00d208c40d18197045a08cc10a82c702c6017c0458a211492283c4fb804b03da0c3c05f8c4b198600ba045c5cb005a01a4138822d0462068c119808b015215b42b4817701360c6c0108013058e058c02f85950b1a174405e81070302160428d810317d5041e000899b07b2073205ec09b0042004c00085950b1a17444c58a4f0302120c2c0851b025e041c5f5408b8ba2172c0348271045a08c40d18255032e08cc10a82c702c6017c000802f01160fd405680c5039a262a045c31b058e058c02f85d30b9a04ec0e680c5015a0fa41f984e518a202f451189eb0116289a05ec05f02c60b1c05e85fd0d5e18542fc86b30c4a172c12b84ff0ace15bc09089fd142602fc0f68ca0839b00044c38983050e2514025830f189504ee00085d30b9a262c4f78a4f018a120c05683e909ca1b44525402d805a07340b48001132a172c05480a70ad215b404d831b13ee04ec0ea8a8e839b00b40b485cb005a02a405385690ada026c0bb81cc83ab00d40c041d393d625d44d441cd86361744028812d006a06042c0812b825602220c0c52100b5059618d8a1702560242016c5990b1a00b45248a37059a0af418b81cb0616211a09dca3714921744637402d805a04ec08885cd17da000432a819e827700b41f482c702c6017c2e685cb063604ec50b8a1913d60b3418780bf0dbe220c43d83830906025c51385f909821acc263869682770c6c01683e9058e058c02f85cd009604ac26084c709b204c4064813b059a06740b28181006a067c0e689fb06160fa42e58883070221dc1dc840913e615941b189ff0a1e27d20e6c04b07d2172c18780bf11060e041c188770812159402d84ff03d605220c0c4d9000217342e5898313320c3c441887b070221dc1dc899112c60d8c4c94165805a012c09582c706360fa42e684c1098e04c409d82cd09b227bc526819f061a0fa42e58883070221dc1dc8409148a15941b18cc4827717341f484c109b2131c18d82c70b9628b44f68a3b061e02fc0cf813b11060e0443b8963077228d41b18a328277058c02f81250302183434e85ff05ea025a098c04b02c6017c2e985d10b9609440aa8165059a06740e6813b03a6269411c80b50f8e087c1c1813083a7074c16685d302aa0c3c392810d1341074e000898312ea25ea0e6c2cd13de26b40a0830d0e4905960b1805f0b9a172c51689ab13da050405a830f0267060439d87370c1a0e0c30d412b80960c6c163816300be172c0968133059a052c0cf848313fa0c3c05f88830706025c2ff869d0c7604aa0a5c121149d04ce03683f91952067a096c5d30ba209440aa812d059a04cc09d848313fa25d44dd413b8b9a21ec3e0830f04722692099c5cd13de26b4527814109061caa096c5cd145a26ac4f68a3d02820c3c241873680a300042e689891316260c32a82cd026500b62e6858d005a014404483f50982136c2de40898242289a028c02d142e0b3450c85d30b9a0c6c4f5830f10f6120c0448a26805b00b4088805082570acc1784127879e184a069c0d302550486241819e80a300b416385d30b9a0c6c02880890127012c0b1805f01220b340ce80bd0bf61ad430e821f0466024a05ec0af149627e454b80bf185902be1e78097018603044f74093818a1bca048c5d309ca173451689ed147a28e4045c30f0906133446b40518636174c2e685d1078e055404485d104a2174c2e684e501160b3402884830e56222c44e887b0f8201bc0be89a48117174c2728a2d135627b451e8a39074e0c3c26688bc805b0b1c0b1805f0002261c4cb89891316012c06183cf059a) (ReplayFast.packedGroup 6 0x1bda001c0070d6e317c00085d10b96000c4c78a5b148628c4004815b0a5a002c066802500b600dc01c8035191a093c0de89a10e190096000898f040e299a005c00314b6001c35b8a3118be00240ad852d13e2290c18d85d10b9615fc52f85710626239a004c5cb04ea00241f485db0ad1002601289f102ba290c05f86b700a6003452c804d012e17fc34e8675146225cc2e985cd0b86297c1d783f509ca299424184cd00122274258852f05920b3c22740038636001c35b8003149227dc51b830f0ab1000e00386b7063601440058003005e0b3402f8077019a174403c8203049e1bca03cc051059a017c5f74077859a1adc5f782030a2a17441288a53140206f464f406d8342071a017c0cd06361adc51689ed061e00bc01a805b040e28fa017c9ed0ba6055404a89aa8007001c35b831b00a2000c103800b005e0b3428a8aa68007001c18d80510d6e002c01782cd00be000c02d85d30b9a026c04f8086805f17442bf81031459000e0488003059a293c4fe830f00ed002e003831b00a2058c35b805318be17442e58275001a002c1fc83e90ad215b42b78579005e28fc166805f17de07ac0ee8203025e093c044808b00f201b404689ef016a2692046c0bf016626b2045c3d70706140a044c04d0dbe31a45234079819a1bca036c0970bf21acc2f9806d13de28244d68141006208f4038406d837a156a02fc5d30b9a17442e58037006a323401d89a107921cac39783810e4d00be2e5827507d215a42b780cd001a058c18d86b700a6317c096806d00ca02b4080812f0906326c4fe8a8319560c3c05f804d051608cc379400b800e09d418d80510d6e014c62f85d10b960ebc052809f01520fd40968091027600d400585670b02081c02d400b8ba6139435b800d005e01e40b1805b03d60774101812f00be002c24180c3046a319c62540518d6e00042e5898b00a2024c13a83f5075e15a42bc899c80f30f5c1e78a7e80bf17344fc8a971472120c166830d10f500be2e984e5009a28d45418a7f13ea0b3426686e2801b0fcc289400b8b9a281450989e9059a120c0064007800e27444eb89d50b32163418b80c0800f001c005802d800204444c7400b800e286c521825b0096296c02f85cd13e2057405f800b02b6325c04b85f90d66182c312802d062607cc146856f0ae2297c0578bf4805b27c40ae805f148602fc50d804b04b6325c04b85f90d6618940ad831b14b600044c785cd0b962994241802f019a299c636802d141606641898149051a155446c402f94ca056c4f88a430ba617342e8857f14be139426685711279002e52189f1017e057418d8a1b04b6012c02f831303e600bc53283f50016025c1eb8a5900f2067409b826880f302fc0258cc312c5002e1fa80bf04b6172c2fc86b30c4a0a342b7800b0ad209c4518402f80be17342e583d90906312c372887b11b208cc10b8be5146100b6000898f03d607b402d80391415002e2fe86af0c2a17e4359860b07ea02fc0ae85cd0b9615bc0058569014e041a005c25b0096172c2b782830aca13fc2f240078002002c21e802d0ba21734005808f17da15fc2cc858d062e001c0178079057a0c2c47585710112288a03cc215062e17442e68bed0ba616642c685c3143225c415e819f0566213c0c783050702173c35f86a90c4221541e3806d048a212404587ba805f00b4005808f0b9a2fb418b80070b32163401782bd00f202f450b40798b960b3403c4007858e058c02f85cb14a628ac54e804b079e030c04b85fb0bfa1ad435786050c3a18540698069000e0c2c0f9808d04460742069c001133e032c0b1805f1482302c0ce821f046608e44df871d029a04f406989ca824300042e58989132e0b342968170811f16642c683170242292415e81cb011d048618b85990b1a052c0908a2701830af405ec30b01130acc42740758002262432a8ca2801700b4163831b00ea002c5108a4913ee012c18780bf011205dc546400b80ea05dc005408f8616213a045c12f024a1c8c03d88548017022c005814a80ef17342e5887b1106120c2968aa480eb0c6c01682c702c6017c00085cd00ea26545108a49152227dc025830f017e01dc0448a8d011e01b405e84c1015e183434e85ff0c56025c632855703d6328205ec3cd0181023e4fb85d3136e055404a408993ee058c02f85cd18ea025c46d88870bf20494359860b02fd01de52489f7061e0c6c2ac8a3680eb0c6c0168075011e002c03b80890616258c50089eb0b2a163428e813113e90226163816300be173418780bf011228ac3a180bd098202bc306869d0bfe025c4b18c50817b28ac2e883e70afe02f45114089817e0c3c0b1805f0b9a012c04483db012e17e4359860b0182041e05784c08183012c03485cb01560f9c1168233049618b462581ed1421022602580bf061e058c02f85cd01121304057860d0d3a17fc04b83d707ed02be26381828113012c03485cb0156048c1168233049631140f68a1480ef12b4163816300be174c2e68155015e02ac26084c5098e112c03b89eb140233244d2804b016a025c2fe86af12c6190c63f89f480ef058c02f830f017e02244d481410d8e01da044c16300be012c03b8141137e0f6c04b85fd138e1abc19185090c860d5203bc5cd0b9604ca005c31b005a030409381070112031401a812b033e058c02f80bf0096))))) (q (q (q (ReplayFast.packedGroup 6 0x38c0be8485064113de16d82e90e59137e38f82df101d0b5e16b81dc89bb119c48344d988ce242225fc1a504da04b225ec33f045512d616d82e90e510eb640682df0e3509e60bb827884c30fe413040b789360eb2039c0b700e5086e250821a87bb16cc1ee4231816208c206fc17301bd12ce1fa8271015912c62d385c905b60522123c1b9048d12b62918c1688df007400881c8834306840f241d784ba047a0cec19d03ad0ca619482d905be1cd2142c49f088509861b4846e80ab0cf44824027804e015206fc0df04c101c6062828480ab02c40388054892b02e402a44938a8e13cc1ca80b48923128c2354029805202ec02a448f834207a2246c5650156159a245c04100f912262528446890f106c0fd4485841a120e33d84d68903308c26b447f867e11945db446f97720dbc5e4446d842e2f6a235c54d0bad04a6094807888b70e5c05a4459837207d222bc4eb03d911462d985ba889f10640fd443d8b6a16ea21dc49d0bad0ad61fb82b4833316ac0cc84528873106422984d10cd219e221bc5370a72145a21ac4a7088110ce00a801b00422f7c222426189160bea0ebc26103ad04c61f78535066a04c220fc33f082b13b40f64403867a07b21fbc46905770cfc15d43f18b0e10cc11543ad872e0f220bfc14902fe0eb20a3c1470c1208821f6c1d30d490fae08b831c87bf0294051806b00d2163c2d883ce87bb0294050806b00ce1644261809687b311ec2de43d788de0b1a10dc06b00ca006c007854704350f4e1a081ec827704ec1e8c19703f50f3e08380bd0a8a15aa10dc34d079105762af815d04350f3627681dc843f106c10f43b98396199a1dac02700a90ebe0a485e90ae50ea60a483a382ca07b21d0c1b5064508762e482dd04390e2e0e0825282830e2c0a08b1102862c121c5c38b16410e7620983c68737019403384a3031a0552152c2a50d790e3616481fa87172c3c0a28b02828304fc0a08b0087131e3419e8782843b085c10e41ab835606b42d04387965e0504592438581e60aba1c1c3f306b90e061c08ad303ee2d521c0c1f303fe2b1a038c65f00e10dfe034826f015903660b780d902110d7e22b835587e20d72178c3eb05e10d3e40882e70f950d1e23d85c086531ca41728878864713ac0ee43218832118c10f430f82be1a0a184c0ef05550c1e2c982aa860b127c22042fd81ae02ca17ac42108810bce2a285d685e30cb41ac42d783a61a62169c347002a0d3a168c401059f05242f485768597032404042c9832e052a163c5b30b790af624c842108850aee106868503da161c0fd42b789360e5c06142b58cf61342156c33908810a96330821e851b126c069428b808201fa144c4a302b10a1e1438b8506e22df2143c36506d62e02142c03500fd0a0e2a783c881bb03740594281884e125c25b80c284f3042422c811e84d30fcc19b400d89ea0032133c331065e1682132c547020d098e25285d684bb0354084425b8072016a122c245069908762f5821c84b30c941ab4073875201ca12bc4a508850936010834a849709dc2b54199833204ea0cdc32506990096030823503360092122c32b06521682120c24d0bad009612c8024846301744da405580920152117c5c50a6108b62e384868457168c27d407180ba01c2031c0630711075e02581d680e7017403942258b4e0a92111c5a5087508862d28438843f169421b421d8b920b4210cc5c7091108562e482d68407172416941fb8b4a10d20fac5a309f907b62d184f683bb168c27c41d98d621a420eac6b10cd9074e358868683a3190431f41cd8c8218da0e5c6410c6506f63208622833f1a0433f41998d0219ba0cbc6810cc9063e340865883071a0432641818d521a4a0bfc6a90cad05c6354864a82cb1aa434441398d8a04e20b1c6c50d29057e362868e82bb19dc34f415b8cee183a0a6c6c30b9d052e36085ce82931afc2e7413b8d5a162a09cc6ab0b1504de253841e826b16cc2354133819e1372042c065010902060328080826301ac1ce412f8b9614f2096c069046104ae034822a824f01a4116412380d208ba090c5cd091d041e2e585408207173424840d38b9a124a061c5cd091901fe032807e80fb019403e40c18b9614fa05ec5cb0a8502d62e5853a8167019c09a40af80ce04e204bc5cd0929000600087f2812b0cb46014093819a31b2048c001133d023e000899a811b00044cb408b80022652044c0011325021e0008990810700044c540798002262203bc001130d01d6000898480bf00044bf4053800225ea028c001130100be000898e805b00044ce402583b20882006c4f30045002e2a385d68013153c12740078982130c2138492800731540014005803e00441a64003800e1adc00189dd0bde00344ed83d7064600140008111130100164ea800d13b601344eb86b713a6098c000898118be27340af80bf061e00140f5820318b6312a002c6b718be275c4e6815f001a276c02689d304c6275405f80970bfa1abc32185f90d66182c18782750002260400281a103c613fc0c1811506aa119c4f0400593aa00344ed804d04ea1adc4e98c5f139e08d40418c78800700140168002800b000c0888009059a000c00386b7000217344c5800b062e0014185887a800b000432a8bff0009002e000898b132a17342e8899f00ea2fb42bf81208013000c00080070d6e) (q (ReplayFast.packedGroup 6 0xe7a123c4af1271085636b836f15e1050e14982e90372085410b824702860892371c5550ae51b862c9830881930e5c132407d819201f20cec969033917c624f82d282b7056c2f841a98352078a36fc4110942104a36dc0a90136104a36cc17502111b5e36b8ae706d22ef236bc36106ca2bda36ac8e511660bbc43846d390de238c17788ac8da31f6c3dd82ef0f951b3625483c08d97011407f46c98076016a0c4c18909c51b1e42e889705de2332362c89b10c60bbc46a46c386d20d8457546c1802600841a646bf81f6129c306438b81de1832050c06500d20e2a003c5cd014a02840358067000d16ee2a78be8860f0c1c2dd43dd80d6019c2c883dd092e034a344c11b05550f3e05280a300d601a41e7465f838218e2146c01f08560a3434480c28463197c11846bb8eca20d40da87b28bf717ec3fa81b30f391ad61d980c907c61042359c6d903d91ac60f4820a8d5f064418e46ad81c620d210ac293042e08520d3c1e1034e0aa2355c5a318091aa655c836b16950936009824c8d4b0a6415443ed83fa07fc1f681f48c9b1744127864c818b17541284035806a0312165c03f0595189e313832700051a8602284408d3f113c20c8c14888f129c223469d84e6078234dc27102591a661f2835c8d2f1a5c0f781f916a91a5e5a081f3167d1a5629285c08d2716942f3469184ee15a2347c1ab0255036e06d81088c1f00443074295852a080a344c1730165183e00f834a899f0b0c160881684db133c30741a5834a09b40f043d587c20f542684687872e0a32340c1850046039c155467f8b96002a33cc0f7055d144e1cc80c2835b144c0d682c1058a213a0d6c81d0586201a093c127025606b405a467787fe1ae233ac20d0c9119ce2a582628cdf0a4c16d82028cdb038c1114633861e1432141c07b050517be25386328ae317bc2b840b78a8e02da17ac49905e90f162da83d887870f142ea83c28ccf168c2f3466583820aa232dc04506910c56084829b05550a1623b828484ff0b8c13f83148cb3029c05485688793019403583c88caf019c03580d2818b031404046378c6e2ddc1898b348cab129c078860c80e7020c03980528ca717242e288b68c9f171c2e488a48c8f01ac323464d8106000c07280748c430f9c2614007800e040a11cc09b0c4101ce36486d7047201e2019c03300e5192e0d181228c8f0c9c011464585ba0b6c3db4643815604aa094c26f025903962e580e50251189e31380028c83167c1554429813610a231fcacf16fe0d945c1443b8b9a10ea31ec2dd05c6221a31dc1850611158e3b8877905de1e02213c1070ac604aa075c0eb0045061614c829b00450566213849c82af05640ab818505f518e607782ae8c6f0c2c1868b2a8c6b18d41858313166d18d65bc830d16590a0e2548282893b127406145138ece144c3c0462d87f60cec2348bbc8c3718b4411461381b2054a17fc09d01360bfa304c5930b791686192835a846f08dc15444fd8aaa13f22bac8cd10560afc42e45418aa2175a10cc219184d10a604f84c482c715540b1423b894e110a0e3c021038d08de0df81c3004508d61be822c845f182430941c5885213c42d041638b4607142f38c270a821a8c0b18575046a08ba0e2c2370d461a140e283cd047608ba29ec53d045d178e0dc85e28bfb186c4ac42b588d20ad20c1c1830d15178e2f187b685af12a42fe423f90320b8c3da423789da15d411b823f05ae08ba2c5c5a30b1518ce0788479088508be276822e8c630b8417387d287db0fb42bb42b588020ad2290c40107ee1482217c021085d18be15f88528c5b0afc42b462b8b461502314c53103e90eae1fe83aa8c4b0afc3be4623813e130a310c0a9081d086633882188c3f0afc432461d82be1a8230dc55512a9185e19d8c12818f054c0ab80c70101146e13e82ce848709f4121439d80ca01ac04c80a50739145e5e88b3b099a2f4a0edc51b0a2e076c2b44615906612bc4184613903a0b8c3db46118ec60b8c3ab44cf8c222e9c2678b368c23132c2648b328c1f2cd45d284cd17591836033806502ad182e2008bdc8c130b8417387da8c0b148c2dd460388e618062918c008bff06e41738c0684bf097c62545fd8a96175a2fdc1b9036e1d6a2fcc867057e237a2fac6310b1208922f9c2e905ce1c222aec55d0d7916862db85a0882b0cfc20a43d187a21a2a2b8c5710dfe0b8c38945ef85c20ba417387028bdb0b9c0a545eb88d20cfc0fd4415882a198c0fd45e58a060e7a2b0c5610d15178e0db875e82730a442d68138871b16941c645df8b6a170a20ac1650829176e01f80848b9f164c2dd45c38a4a16ea2c5c4ed0b8a0ea22bec2eb0f6d15c617582e50f55159e01f807e8acb032403f4561832e088a2afc07104a9140e1f185028abb074c201455b85d21d2a231c46308d224b2231c46312ad0b2616482228ab3106415243418682113a2abcba517360d845c84543883224922a0c5c509da1baa269c4af09a514fe05482fe8a7b1a640e984148a770b6c4424539802a072229ac2c50f41055611181fb05460fc2067c413019e0552298c1970d1514be067841288e311c422f452b89d60ea2294c4010901148635185728a2b16c428b4513858a0afc3b84511808e0d32282c4070a070fbc2bf45018aaa247a27ec3530a1513ee071832089f30cfc609448588c6) (ReplayFast.packedGroup 6 0x85c3f245d9867e158420f4247848e253229ec0ab0bb113663f1890f0a7a223a231c46309b22442314c33f0c5213e21d8c40d0d320ec419b472f86be0cda388c5a50292059419f81ed0b0e0e3237fc56108ad0ff61fe86fe8c6323f4498863107fa0cec1ba46ff86760d4c1ba4613831a128c30942fd83da161c11040dd81ba0bf237ccc3304a904e620e81388c2703bc30940ed81da0aaa377c3fb103d1b8e47783ff121d1a8648d86d711e1191620086e28c831f9c23688928c630d4c4ad45c590da21a443584ef10bd0cbe1ad832f088103b62cf80ec806b30a401a42dd8a96306a005c5cd001507c616e85c4805700ac0f8448b8baa122a146c49b051904962e481248c2f171c37741398b4e04e2277c5ab09dd184639c82df10f90b6616c87d705ba220a16cc2e305b21f1a2bec33b0c2e121c49242198b2208622b3c33d11e114ee5cf8adf06ca2e52244c33f067a22220c4c6df03110efe07b864105090a261df828881db0a640768489030908de0c2823683b70e3c0ed45078c220b9c1708758892b12543d682dd101112561738494847f18c411f448f891e14ec40d448f85b20b8440744239242225c466846d0fd108de340801d046d064e0c9850702eb05d40eb438583860e121f0c57d0dfe0b743884345868a0b8c16c87c4869f159c21142739122216448a87e508da2312109c2e905ce1be2108c2130422123c139831685fb0bf415540f98c8a0d3a075c0f9038606fc07540f985520abc07c8184837706ec40682dd0f6903ae0c280eb055505761f0815c8d27007c3404425884a093a131c54f04c5188e31182d905c61f22311c7d905ba2212282c4970a09171617582e70e21166e14983b88acf0b6417187c2806b0c2407786390b3200d2272c33b11fd06ee16d82e70f85056e0ad81ba892317143d244498b92225a212c56704a1102e2578954880f102c20380ac832b027c054819488471f4c16e887e868b1f5416e888085930adc4af4279892e175a093c2c904f20b7c17587bc81af049c06040d38a0a035c06942cb8e961fec037890081fb026c31140ed81fa03b2074c4a50596110c220834301d10b2e252842317be03a41a2844884f30b94164416f8d42110a076c0ed004500d614d84a3031a0a2424886e7059600d413c84e48083010403d842482a7128c0c6816f02a506ae0d581228753168c1d444778baa0952212c4a7057a110c21281568083129c15e844308921094211834b0082055a10cc59b0b3e1a4a06fc4a7043203c423b818d09c6037c0a944d382fa0b94269472d89020c4c167472b83fe2afa33fc4a90cfd10be00e842e8e530b64336451385ba19b21e9c42d0a26008a1a0c3d30a620d0227ec19503ad002e24d800a81d703e407544ef89de13f2393c2df0b920a9238ec31d057605ec241453d842e14f238dc33f09d61c7238cc4ab0bad1b9603d86e48e03198c27583a2888f03ec32084468ab316942ac46c383e62aca35dc70d0a4d1a3e22d859b056d19b62d1852a8be717cc3da82eb0e35050e341868d0bc206f40e58142820f02d408382710d1d098633682610d862bca336cafb17820d945e443b985d20ee20c0c4eb030118565d98ba30a5a2daa2fdc5fb0d75138630a8838892b0b6c3df43b98cda038c1dc442d885a10ac01143778ba21adc12841f183fa12520b6c4e902da13820c0c16502e20604115837703e2143227ac5b518550a2e1de828a87570cf41d542298a9213d4114812e8a2f070415744b380d212ca1dac3b50e65132e27581b7045513262658b390992145a265c4cb0a2d18b616d8700839318b448041b583921d9c0da81b70f6d1bce14b82f88a671754083448b8b3614cc06943c78cde1f8a1e0c3c709160f021bac465182619d41ba46d789d6100a349c6f30a390666233841d095e0662303c0cb04b5178e1b88363155903fe00f801501fd1466408873301c6225a1dac5190e7902c605883b48a330bbc39144f78d2619ec2d2833b07f611a405984d7028a05fa1dcc3b90449137e26f82db05d21cc225fc59d0b2616642cf81ab097e1a6c28c40f589ee03d438c4505815e034a07ac4f705be202a074c0e901ea008a146c393051901ce303807282df05bc62644a194b2173400185cb182104ee2d2813a884f151421341638b8a058a0e4c29d0bc5068e2a58504818b03440e481a30189059e25084e882bb059c0ae4215842a1b5c1b5836706c62b9210ac2150e4e0dc41b68aee8e4f2ed41b98ae2842b08545db44d184e6079a116c4d1045a0fe41be86cc8e4b060c5eb471f8b5e0d4c27581cf0a190a962d282a48e3b1c3c27c4475893e11d4612871381b60974221421988ee307a092c125043115762d184eb0ab91c3e29881ec8e1b16c42de4215842a2f1a384c107016a09c42b54707894a1102381c29305b60892105c20b04e607a2304c60905510a5609282948def06c431c466f88d2119c60e87e08407080c33782dd0f6d1bbe23384af18410b26164870305b21c02164c2e305ba1c92059c5a5059102be05980af02e6030a1c4c6ef07121e12379c26706ad0e2619d8388848b011412246ef867e0e2221ec5230879159601e856480ff00f403f46ed84ce0d6a22dc54708b51176010812b024609c4249415988ba0562373c54b17c50bce2e582f289130d1424446e58a9e09521d9c3e30766))) (q (ReplayFast.packedGroup 6 0xa9410f8542825f049c32985a30d7a074c0e1400781ee01940978961011a1b4c1c28097031e18042468653024e0be4003864b042e25440a681cd04e611a411e8bae800f1b4c329812705f20abc15480e101ce167c2cc85930532001c0d5821712a21af40a68661039a09cc4a08469043d04be07b808d00ca063c30081db024e194c2d1814d039a1af433081d3055e0384097833f05f9063e07b8065031e258404686d3095a194c09382f90596192c12242cb81ee01940c78961011a1b4c2568653024e0be4154859f0b32164c0d5824592a2100412282178b4a28bc10b8914848b0ebc11ec77912bd076e0d881270393194c2d186bd03a60c8c48f841f12c9063e032808d024e194c2d1814d039a03dc2308711025f108c42e40d389e230440ed409780ca03dc329808d024e0be416980970362034c34a8601081a019c0978961031e25440a681cd039209ca097c5a30d7a074c375832309da1d344a986a109ee240a069c08d047a1b4c09785c30b260aac08d85b10b221494239846101ee0b4c03282f901a61a6429d40d38da60b4c09382f901a6056c52a8a5d06de263211ec12f08c2025c03280f7011a049c32985c30b62168c35e81d30b260aac07081b10385034e35f80950706034c2ea857e83870c8c3ca84bd123d04be239846100ca025c2ed81b101ee194c046812705f2103409784ad091a070c4b0818f029a0734139895d0c6215541658b0c8387049c06e418f8b4a1b8c52e415b8ca61af40a68661039a09cc2be890081bb194c06e412f8ca61b4c06ec6eb09da301c3888566812f03dc16980650ca6023409382f9055e0aa4079859f0b320a3c2c980850356170c20680970c02019c06e896112a210045a18ba516122d9c11e866e81bb103432985a301ba04bc0ad86bd02920f1c0e985e90d42248c10e86451125056e06e8469025f194c2d1814b031e1af40e9895907860d5c5838457171e162c1d3890281bb2d145858b690ebe2e4204bc2a90b26170c206808d0532166415780f705a60194329812705f211cc08d84ad0d62037403387190d7e16742cf8095012e0d6a033c6d30daa1aac177406581ee019c08381bf038601943ae85c30b1e109a083c5cb055e0aa4079859f0b2616740834067811a0be40ad812f0d2a180460e83ab06b609140df81c30bb61a04037806700d2005c05183cf0992122c3c243ab825e3074300815b01ee0b4c04682f900420054279808504e201bc1d58733099306c434a840d0c0203dc169808d05f212ec3cb8215041216fc2c982ab17622e5408b84c90ba51e5e09384038b461af40e98c07064601521d5c12f0c110d5e1d583c308ae23ea122c2af0552039c079859d05320f3c011412f82b603dc169808d08e604bc12281bf03861a0405283df06ae170c201424585a60912097c47302b603dc169808d004213cc09784ad04e2100a399c39908560cda201c40d05f2045435f42658f2a168c35e81d30e22100c47a415b81ee023409386d30b46056c30086d505de1a2c0b28197029217242c286c70bd622a2122c473055e0aa407380f30236164c2ce82991812008c2e183cf06ae1034291826082b711cc07b80c0825f13cc0108427025e0bca060c08d0da612b436a82ef0d16065c36384f90d8901be2e489af0e66223403787ca80cb172c0e181bf0eba151c018859d0b1e13cc155824500ca1a02018c54704ca030405a402b96662d0c5848b6715b200ac018823d02b5041e3ae8547020d03de07b82ab0b2630aa3cac5830b0e13ac152891e8d63029c358478d86c22e5213cc5cd04f10bbe27581ed0dae0cfc244885105de22ea3afc23d0a250a363af8ada830b061422e828c8dd7168c37544278a8a109c05a464395b60d945cd427186ba190c13847198aa21c62146c59d0f060612003c28d0936001c0114505873214123c2c4f3001a30242b54783872a099205ec4f301791de62aa895c8eef17244564773928e12bc49b4437886e0cda01bc037055d189e5b181f3171117f65c381f316c1176619f891289cb139448b45d3921e0cec47c4513867a0cfc3ee44d9922a0cec47e439f873e1fdc4a98513114d0f0e19e833f11d90e7e2fe85d909b10e762e985cd0ba2172c0018627073d023660e808c80cb01941ce806b0132029436f83c288bf043c22f475f974a0dbc5c841c7808e071a35fc6bf0ebe0d941b78b988d7f2e3c56a836917150e3e1b7836916f903b635f80fb01d9033e36d840d003e0e4c35a838f05f6033a3b1c4a709520b4a339c67306951d7e56b836115b109c604a82708ebb01ac1ca82368eb72b041b18abe84e30e0c05e412f873212aa060c2710255003609780c100d600323acc117055d1d5e55d8b4f06d22d32022c04506990c561db82d2811b0c740c3808d052e0c523a9c75315860d9c560475386d60dcc5ae474f8e9e07cc0fb8ad08e9f2b140ff8b528e7b1cf4562474387060cda0e3c1c706990f2e0878296873f0f2c1cf473d96b60d945af442989ce125c214417582ea0c6239dc1ff03fa07dc59e4739956e2ae41b08ab48d2314f434847378b620d0e1a185bc8227044c612472f95960d84566420b84160c5a1f3c045008e0aba04bc72f012d0d0e089831c811b042c18e408987ce138a043c08d010e0d8404440ed868603b2123c24712b11cd62ce83368e63057c32e42179122) (q (ReplayFast.packedGroup 6 0x25844a881490bd2100411e85728053033c00380c10062006c249818f095a111c05e845d0ca60e94046831f05f203ec5cb8b65171a04dc057852d07b6018c32888b10052118c388402986a212840f585b304ce18e410482a716e62b540148b1681f700c400d8007095a124c223818f011a0cfc31c81b101f60f3449040cf800e033c0e140fb8d0a1a8c34185e1067e176449189210c8a03ea067c007003602f425480cf01a7023417c819a817b001c00d80310926063c256808d01a60ce405e40d3811a001c018801b09261b4c0c784ad088e1b1c19f80bd8da6168c36a86530da2115c0b2802b0b4605240b182d88057194c3118148803712b406983250036001c223808d01820084018802b017a197c091c2f902462e545d9861509b2037619f80ae817b023432f8066805712b40698331000e030400a801f004200c405a80bd0baa15240958271013a02040ac812e8037001c32f80070062034c06083250a46006c01081230056023417c80070062111c033811b0ca6103430481b1041203740a681ab039a254413984690519037609b81268057001c01880d301820c942238523011a006c2a880210246103417c800306a207ac23085b906be099c2eb843b051e019c08d802b036208240938c1d026e03740ad41378c460b642aa834480570be4223811b0ca60a7415780e1029e054409b834f12c225440a4840102e200ac0278378826f194c09b8b8f17260e7c2668b2e826f0cfc244833d0a26087447840678ca6019a00dc331002a007c00d8021016a02f42ea8549025609c404e82c7010204bc1af83d281f7216c4908641118d034e0038137011a0be4069800301f6034c00381c3837e0c2207dc76305a603ec28b8540837f167c39a40d380620cd40698007064e111c09b808d037e197c20682f90aa2072421d81c2837f001c32f81370aa21034018833501a6001c1938447011a0be421d81c3033706fc35f4137802a007c00d80210062001c279819b016a02f42ea85490256027405380ab010204bc21583d3066e130c09b82d283a71b842df419b833600c427980d3000e0c9c22383990cbe103404682f9038607265cf878d1751070e32780678da218f4033419b833606fe00382090c71066e193840d006213cc0698007088e023417c8c1d0d7e1b4c36386c50e361b52069c5230a2900c601883f3095a30741ae40c180d60cb40754031811a0be400380c101a6000c16b803082630524059838d02ca0fc2018c0d30182001c01884ad091900c609883e701da0d34010832b0062063e0e086e48263151c25483c9050603ac279845d0f05034e060800701a60b5c2c685c281a7001c03580eb072a0e4c24685230b62034a097c0ef02ad030600380c1025b1b842e140c18182001c1c2830901de167c2ce8299053617bc16983370c76302403480a30c1a14cc2b44107813a027c2b540c1800e0c242c985bd000e03bc1838473000e197c18485930b86023431c80ef00d603ac19384470666005400f83ef02620be429182090ad6123404e83990102055c06081068237168c10b40af9246140449040858ee62552037c5c710c9009e1ae8009813e02a427e4007800e070430480070cca164c2e18085015e0e14013854f014208dc28b81c1012e19e40708599011a11cc08d8bfd08c201bc14c859d0b3e0be4097835d015604b4004412f8a9e0194083c3b10d7d01be36986c7067e01ba057c085000e009c33281c10a4612fc004409595be2ea41b48b9e810b0e1400380270a9e028411b85170cca070433c85930b8616742cf875d0f06124c11384ad020e1c240cd80a907ea117c12e407f95ba2e741b48ba680df1b4c36386ff0da9009e00381c10c12023400381c10cf2145c07086650b26170c04b806f095a021420682d305360a642cf82f902361afc08d811908e6038411981eb012a0d74055809f00fe009c09685d504a5009e230808505a60be40578027010a123420682d305f204bc093402795aa2c1c1c38026825f194c09784d90ef21392097c265067e0ca2093cae1172e0dbc5d5409788f61822037c385000e07042a4824f0a2e19942cf85930b3a19e4050823700de089c2e182d3081a025c08380b5065a157c10a41078b3a167c29b82690ad5025e2a486650b3a16642cf84730bae12ac1cc8743016902161da86d30d8e1b542d1833f08ae1a2c0e981970446088423485850d7a0b94308406f8a461804301811b05a6083c21b809517c202d2032c3bd04a9001e003806508f61a52032c00700ca01bc1df808d012e0f5c23d86090362192c09382f903921b4c10b8653024e1af40a681d9039a1714471895f115a11b43fd406f877e0e143ae821b020e08dc0df84f30061019600383bf011a0be41c280650da611ec30485c10b7a06fc10482d300de29844c6837114a901be037827907ba063c2a8406f811a0be404286d300de049c0a681cd10de1d2c45682951281019600383bf011a049c0328097025e194c30481b10357168c35e862b180e074c19f86a0831f08dc216801f0a0904be04b8065070a001c04681270c1216f40d885910b260f7c155823701ce14143278402812f1804032c47b000f023409382f901ee01943298097000e149434a85c30a961144230858d0b2616c42eb82ab0552126c07081b10c9604bc36982170d7a053433081cd04e6) (ReplayFast.packedGroup 6 0x11840058049122620e449780bd836e18a2024c7750f161d942e481428017309423082330092002c05e884501a606dc080414385b61c4205ecc2508c2044a005cc2508c2248c415890b036e002c16d8896801710042d186170c562434490800b11ea0cf405e404981ea1e9c07a878f0d9e1e4c19f8049083204c609c838c825f0e342c383a882270cfc1fb84010c920fb41bd40f98b4604c2014c029016716d41e585bc8103060433140298052020427a8113183a147c2da85bd08c203d40a1815101660b142d1812f05c6063c41540b381f2233419f8629102a234417380b28287141c2d1818f0f1d044e07a85b5183a16f4089814302a30544162882d0c5220920a8c8c30c52233a0a1c78b0c521e42089c46101a2061408982c5025e0b8c13d8a0702a104be3d786290f59044e08988cb0c52234a089c0f904fa281c11785a305a103e63e686290f9d033e19f877a817b168c0988449180d00a62da8c2508c230ac01480bd011a033c07c81018b46063a067c08d092a1124603862b067a248433f88f4817b0234040c0f5036900a607a8113030630942da8c2b183a1184067812f0a3e309404685b51856307423080f500520cfc31487411136166c41840298b46225c39f891f105602f43f4890b052613ac0a181570b5600a4079892111ea154c48685450d1e0b7424d839702020202067c0cf025f24bc3148912819f023406785a3025e11240c7c33f026104be04680cf0b460544375814d063204bc2c481cd05da146410185a30e221cfc491813f0a5106163c986290f1d060e04681b482c32c4c0ff8aa882bb07e40fe8aaa82b3056439d86c3156105660fc81ef03fa2af20abc33d0e4a1b5a07ac3c501e9052e2328162824b1064232841481eb13d40a58157184a11842ef8007189e0c7426f80f502f6049420082bb0905049625a812480930cfc02441578bbe04142568c2508c205640ab89550e361c442e4889882b313d40a5831d02f6309423089230892244c2d1852882af0cfc0b0414b8bbe13d40ac814b067e001c0ab414b983a10f40ac84f5000e057419f89131216100448f84eb0b5620ac4668449029505760ac833f09ea248a0adc15b0c89056660e815d09ea001c0c1843d045e08cc0ac4183800e123a0aecc1d02ba10f40b081830cda172438d8898830724ac2328c130e2205ce33185830745058e20c85ab027505862d181390d7a19840a4816503da161c2f5415d89ea10f40ae8913020a100448f890b08ae119c0c18bd482bb24742758007105207b40b284b1112904c609885830b0a0f4411541398b06161438785ea816711a405984570b0a04e434540b38b4602cc15181308297168c0a586eb059e067c14f831309aa2f9c226848082b71874277415983d6055c0ac871b125e1c6c374804882b3001c0f586f50092237417088368093100415a83f70a4211a4324867b0d460f541bd84d70aee012405d831102c2097a0abc8cd05c220aa07ec33f067a23d2056c54b080e02b40d183c081930adc22d80c90d0e03f40b984b282ab11e430040f18b16301c295884303721ff2020c0f108f20102033c547056e0e5c0334153837204be2d1812e82a31c44415414f8d0a08340aa4139832e17aa09bc33f067a22ea033c067016904be35e85f50dd5035e2a380ab0722035c096c54707220fa436640e581ca020a095c0210a71049e2e384eb0271049638a82df1011048e3d782eb0e2d047e2ad83ac8237033420840a589d6029207dc5a30d6503ce2e3819881df09ac0ae40ed85be0492075c5c90e51022604484e881a7211416d88b8819f0f840f882e90c5902c611880b0818f1b141a986d48183047c0b48108817b247c48c878f07421fa2011c0e701e6008a057c4010a3502962d681cf0c660e82035c54d013a09bc2128251077615fa034c00703ca06843524007800e01ac03440a18c7e0e3c39740818c420f02014c353005101ae0878c2480d30a5c003406787ea1c2201ac0ab03d100c60b48712803700c400d864280632e2c56a836b172100ae0bb81d680370dc41b18ad680332cc41898b74801b155c0068b8f06ce2e2a006c36306da2e62003c007001a00d4003800d00320e6c0754019803600ac006800707ae006421582790062019c28b82ab0aa2164c1c985bd093a06fc26d828880cf03bc003403181820d5424e4019801a0064003401b800e0c2400680070c26001c015859d079e03ac00a85930b3e0034251801b0c720a9c0e0829b02ae0614063808101360bea015c02b000e184c006402b800e0c242db800d000e167c00c801b8946195c14084b701d60cb4238401981de054a007c0ab0a7d0036003808d003603ac034800f002e00c41c585d5001a0284254865500d600641a4802b025a12b403381228057001c00d80eb011a19541c584a90baa0284034800f002e00c400680a50132103c1a4852300ce0d64069401b800e04b4003801b0055018e11e89608057173c184402989d6142c18781dc8037006c00380310926063c22e84ad0ca6023417c80bd005203b408d80630062006c2498007031e00a4256832501da0ce405e845d011a0be40578ba10c7206c410481f515c2059434286a305f200aa057c653026e1bdc603402b82360da42b9802a8053001c22380bd003600c4249818f08ba12b4329808d05f2046c0148063869e)))) (q (q (ReplayFast.packedGroup 6 0x1e8a03bc08d0e1a2102030c70d00ee16f42c980e105560184420407780ee01843868c4f00df1d44071891e80c301842de859301c20aac2e082c701de01bc05f852500ee1e241608822817f0b1c03780ef0b7a164c07082ab0b8216443868c25121608ec2218257057a11142ea80a10672149c3078129041201c412a80bf0cda24d2094c0e10181033e067831c80df03bc070806f0b7a164c15585910e1a0b1c1a9882b050a0af42228839097613842d08467179501be094869501de018407085bd0b1e164438685a7052230bc03782571226050e491891902b613ac49080f300ce2432037cc2f01de01bc0a1891280df038461282c70b7a1644222860f00dd050e48c815711e904e64798157122d04a607780610b7a164c07082ab025201de070807682531e3c160882a8247134418b40ef81de038c09182c7189e1d02091c5bd0b2603841558c4f08621c6c0a740f1883220fc38f87310bd503be2de859301c20aac16388310e3620fa03bc5bd0b22095c222860f058e3094037c0c1022203ba030c5bd0b260384155858d0b221c341638c2510c621c4403806110de01bc42e80e300ee1c8c16b885480df0a1412b886702ae2152030c5bd0b2603841558c25100e169c16388630b22313c39180e305d221741428257057a1114433885500c201bc19c80f102fe051435c40f1895e217415e886481df309436c8318817f048c17382e90e0902e605c8acb03ee2d4205cc1f30e55005e084801d002e004434940b38a9a14942c0409f803a005c07480048123002c0d6406b84ee01aa047c5970431022e1eb847b078a13a4271802b17de00440bb8108810f1c6c48940838106002c3b686250ec9020e00584cf109a0b1440240798b4e17b203bc4f90a621b5a03ac1a51872093a039c073155e02fc5664073817602e4594406d836a1e843fd81b3107d018642a83ff10e9017617c805d021618dc3c0405d80a604343a7405380a618240d640538e1a0682028c6730a21013625680f08097191c05a402d800e181c3ac401581660dcc1b58b98800711f425d4001802a00842e5809f00a20134000800305f204a4046812b0c99000603b804b0ade17342ca858d0b96005400f802106fa30443238001010e0ecc01680530af201740418073012214742ee802f0a121b54077831b17da023a026c56f0b9a17442e586b703ca1a740f0807909fe00bc00180830a06029c13a806106fa17942ee80910afe0004204804d098203bc0474051802a027c2e685cb003e0084028869d005e000c18b80831822191c2b181f9010e01d435a837700d9014600a809f00ee014404885cb0042020c0f981390006022c09480790a5a1e9209cc09100ee17342ca858d0b960df460880010a3a14243d140518b96007c01086910d361964017807918620acc02882cd010607cc3b4409f9866016c04f80cd18760e72082c47b07b204142e0411f82f20dfa082c5b10a4d03d600582f881e31a54292831d023a0842072c7570d520dcc1b38ab6819f032c36440b78a1e0e0a059cad706ce2b62057c7a102721e3a056c0cf0efd0206104825480f70fa42b540338b4603c2005c03300161bc2019c0b3006501062008438806700cc00580f5015d00ce08285df09ea00cc21e800b029100ce1e2800b12c2002c49a800b12a200cc056800b008210f403d854f010210044ae891902b60d4c072895f06ea02dc4a040ad801602b427a811f129e24cc48b883d0e92020420c80e30e4e22aa08fc00b12a21d2c49a883f11c624642008484815b002c2da8c2b184a050c230831d023e02b2019c3c50065052649a8961123224041fe895c827b171c26940e5895e106c2d5845306a619ac0ea869f05aa19f419c822c8143171c4934033801600cc05080af91c614d441f40a1801600cc27a89510bbe002c4b0800b047e1fec0a18777029217a430588e2810311a426e40338016028461285b5037630ac0a184ad0a3e307427f846105621ddc040813d015e243c494894f0bf61e743fa84190bce05341c681bd006502be0a180af0f41020661285b5001602843bb851f037630ac0a184ad183a11843d080af121e20d43a28081125102be4b080af0ff5028605081810bbe0342056c17b0eee0582050cc4f063a06042da8c2b015a0b4c0058c250eee050c60e85f30bbe11840bd8119023a0c5c3a587a101ca05640a882b90dda02841fc84810d5a243a050c0a103f207fc39c40ad863a16d46158c1d0302177c612800b030e064408e831705ee1e8405680e502b2126c0ae40e581ca01d20c0c00b184a16d43bb81bb1856050c230831d02f605864a8852912c105760ae81e2829f1d2c0a7883e82bb10bc0d4415182ba05820a7c0e31231050e2d285a7104d034e0868380816f0ce405b408181c61562019c6a30c3209f41218577049200cc1b785f7033a0802005c3c50b6a16f41e5800a805313e41a985ab0101002e06980f50052002c2da85bd08c2307428f814310620cfc27c866310820d4c2d581808287307428f82c511aa0cfc16284f90cc6059426588e481a703d401484f501a503d62da8342805313d4005851f183a16d42de8461005203d43b3833f029e19ac3c987a308320d4c2d5845482731e4c09287a480173074005411388d2044a069c82b058a2332024c139025d00a607a878e801713d401480f5184a) (q (ReplayFast.packedGroup 6 0x147c03485b903d616cc155805d0612163407b801301ea00241ae801500d611ac0e340098016002200ac06b05a60edc00a406b81de0acc00d4015802a1d4a033c0130586238a016c0130586238c28f8013058623942de847300260b0c46a8013005203dc16188cd00261c7c39884f88053004c03282c3103a004c032851f004a3074030847b1072210441880f1105500861a38097012611ec1eb8609005a096c214808a8027004c0f5800b004202341eb83d908f603dc431859310ba119402e82aa8043002c03288068027002c03288070016219c07b885d08d2004c43a851f10e221bc60e833f0052218a009c013001600844338467001630ac2d988628043002c010846910b9008600588668027307400985b11856002c433800b00ce2172009c56f03d6002c293806b00da079c01081e5013a02ac00986c10826016c130406d8ade07ac293800b07021a5c12d80cd0bfa1004433406b83d6002c030847900a6189a032c0650582002c60e806110de217405e886280cf044c437406585820b14005884e80c311e40124039986600e202ac1b901f1011e023879b0016219402a82c110650156023879b011a0152023c941095a251c0038833008e009460e8479124e1c6c48640558586236a023c8db0016187a022c35b0b4210ca01cc25500720312012c08d004a0b1c41885c1008e023429280250ece011c0468025008a16f42c68c25100e20fc1a980a5189e01ac3db4047811a011401282c710620d4c02385bd0b1e1644386883f185e20e4200846702ae056c410884300ce138425d805197961a645e74047811a2114012c2c700c2009449c8055008e11942338050808f00940308065052201542d380450b7a163c2c8870d008e30bc4898143027101466178912808f01140328291008e01b4030805080db13ac19f8a71029501960308025184a21d202ac061008e00942de8591058e0c1417a84bb048e1c1c02a840d00ca2bf45e7836f17850196032837106da2be2032cbbf06e62ba2030c5c100c214943d08061184a0b0443740618b7a16440238c2f0b82313c022858f0b1a0b1c612806500d601b4039807507421a2c0cb82c110c613e4030407585821eea039c2c110cd01b6036807280d70c5c18e846b02d601ac180406d8b4e149414884eb0f261e7c0ab80f30f0e03243cd40658b7a16440238c2f0b82149402282c700ca1e4c3cf80af02ae1c1c3c34065984a16f40228c2f0b22011c16382c110e6219c431812500c3055c42e870710a9011e14e85c10b7a163438682c7184a011c29280cf0b42313c01a80c10d9610fc23580d100c215ec03680e480c316f42c68047058e30942e08525019e00d40608c4f053a1b2c21f85d6808f011c028c02512c1011e0128c2500c221d4030829d0b7a16342e08c250a4a033c03283170a9a01d40398159008e04ac02840738a4a1dc2032c70d0b82309429280cf00c20a74068812302b21dc2030c339053a17041638c250582018429280cf189e00d406086cb087e170429285bd0b1a11ac109804505e612443364061808a13ac19c802500c20194115868d03961c0c45c4065804a0b043d381b10372200c2de858d00e62ff42a7806480e70c742de85910e1a3094169824d0416045c065823b08860a2c23b401585660052012c2c7184a1d1c0ba8025030e0b1c6128109006b027c3074025808a16f42c882c7184a0094431886f006a219c182871b10b900d60ab88550e361c1c42e40258b7a164401282910b4e0114030858f0e1a0b1c6128035126a13ac039890b08d20cfc2b081ec80e71c1c17a85ef11ee02843a082e90ab900d62b7840108ce0d4c0ad8073006a2f1a039c35308ce131c34c86db081a2edc31087071796050c257833f05922502012c5bd008a0b040128591058e0154617892f010e2542012c56f008a018438685c1058e309404280770aaa00d403b802501de0acc284801b0db2035458c85e3163900961818bd90a4e081405d8101156e2b345648aad004a042c039410186a6064c49740bb840a0404143836b06ca02ec5b78025169104061028287017604041b88b6d004a2d1a080cb71004a2d32077c73d0eb60dc41b58b58810b1c342e082c7016e041c10a83e9185e104a03bc03500ee2f345e2836515fd01de03b8bbb06d62bb203bc36306e22bd201ac35b06ba007c054810880430d6c1ae8021006901561f58444808b16f42c88c2f008a01dc030858d0e1a0b1c61281290d2a03bc49b895d12aa1ffc4b38467063a10040bd84d70cf60fdc48f826305ea015425d8085178503be1738233126e25744aa80ef0372119c08080550e0e247a094c70d0f4601dc612870d058221c2022c045067201dc030870d184a04a4077895c825301dc38682e70ffd03be07784590ffd03be07781b90ffd03be34681cb044a0a444384045985e1c344aa85bd0b1a30bc077869502520b1c386804500c2259c2008b1f08ce24da094c40d076e2ff2022c0ef063a0ce403b829d00c216f42c6870d184a045c0228263049a082c0d8812903ea2572094c68d03961c0c4594045828a0112077c077053a16f42c680cf01de04a40a2865b17fa16ec2a783bd0d9611bc12a4145858e309407f818b02e904a607780cf058e309400280c081df1704067870d0a4e16f42c68263058e3094235860f087e030205fc8710582) (ReplayFast.packedGroup 6 0x11e434a8090802f001c466800b000a0f5c30d400f800e00140058574800f0184617831d02f6003c489802508c2005c20084d70cf6001c01482e912321124333401780c2009c491800f804a0c7408c811d183a01846178c4f08c2001400b802f001e006c19d833f12a2053c480802d0032017c00e400f985e24bc00789348037113c00d8662805f30bc39b8955001e257200dc17102ca115c5ea840112a1005e012831d023204740bd8027183a002c00b81eb0e6e313c003846100361d5443a896712c224e417482910b5a0cfc275834108320ee409d8147037202c44be402d80c2313c0038005029e24d419081970ff61ddc03c402980c2313c39f40278016013400b4015867e005200ec02d17f9005e60e80010f260004030878f003a000462780170cba19a420c80230b5e0ac439b8007004a118405f835308a90076000801c804700040058770802f001c0128461002d0076617879e8037313c00380611246038c3aa4017889e13ec19f86fa80230cfc37f4007800e001441f4007800e00442ef804c802300140008766800f00146178839000e003c00280611055003e200802508c21c72003c845000b002c60e8029004603640468001001e009c0038011005e001400b80a902d20d7400d810f055e007436d82390a962fa401b803f0776090403e401d8022003c011801701520d7404a800502d205dc05380f701b20004013803b06ba001c293801d071100de007800702821bf2002c0f7006e0014084403780461684003808d002200bc07b80d90002003c01380a7015205dc01b82d30a96007407b82d3076e175a00ec54b002215fc2b6801d00ed00de01185a10022003c01380070db6149c04a4023804603dc06c8001001e009c28f8011002e02a40bb81690db600e401d825905a600dc00ec01d00fd00de054803680770234000800f004e001c597804f171e2e4c266877c8073005c0b481770a3e008c07b80d9011a009c00380a9000202b41c48635003a00de0168077008e19640474023806e0abc12e80a7004500de00386a7014e005a011c007004500a604682f8804f003c1eb8011011a0f642d8847b00160be4000858d01ee001c08286e705a60e245c88ad506d60dcc5c58699171d00760038793000e12bc3cf4011800e004412d803700b5004660e8057013602640058109003a1a4a007c08d0016001c01440038b82129409a85d509ea03dc00780270a4a16f42c8801100060d2c21f860f02561be406040278d76003c2de8591000610fc27a84a7094a04d42ea860f018201c4040400f801e03dc0128090801f03dc25380250ae201cc2e3849f094a04d429285230b7a16442c7803b001e00e402280b701c2009c19e803c801f009407b84a70ae213d403985c7094a003c125802706720cf422280e1007b20840a987de8077171c0128951107e25843a5890111c6028c2d38068807316f42c8849f004a1494252840d0a4603dc253857109ea01cc2e381350b46309c01c8c07075219b42c3809f0e1603b445940398a4603dc09a802506720cf42228215022e00cc46a88131096049c460403380120d8c31b402780e6171c2d18c270ce2127c09a85d500660ea433680b50b0e027c11a4003826a0c1422084350e0e000c01c85bd0b8218042da802700e2082423b40398d2a1032001c4410e0e111421a8011000615942ea825501ee0312001c441060a111421a803901ee16f42da85b1026a01cc00185c1004a009c636811705fe025a01cc6090882175421a8305026a16f42d885b50072009e0128027042900460b78011007a1112008c16f007610fc00880430b79028e2e3809f095e23dc2ae8934808704d42da80c0807b010c01e8476810f05e404340a1889e19d45ea405d882e0172017c00101ea002c2b1802e813f102c49b409d805a011a04bc02904da020a042c2bf108101de01680770109022e233813c810f11f426240478242011a042c103008d01de1cb804680eb12e402340738932011a036c497008d01ae00585f880d305f433b40678d8a031c363847f0da50196210804680bb030c0234053907e001c3d0404f96e60c4c597404182ce17c4274402d8936011a014c0010ac500860108838803312bc02040158e02113a004c01906160c3459440018002002400a81eb0016008e35381a680030054005800900d2077c05380a303d600a415580e7004600040e281088053002414d800b014e004e60e81088013002400a81eb0016018423c805280130194004884500260194415802508f600a441f401380ca004c161881c804310043774015801207ac00a802108f21aea010c0090042004c16188eb0042004c16188cd004200240f5810500260b0c46f802100260b0c08988e28053044c41c402180ca0234004884500ca0234012847b10720184032883f022620aa00ac01305860194010881d0042005406986f2802b004c00a82b303e62dea010c7470701005600a804f0701005600982c300ca005440e80210016114406c4021802a2b1c0058b23022204345938b1505f204fc5ab83b5022a074a00ac6af03d62b1c12d8696801300a40468029005a164c00485c10d12147c0048029001601a41c0400983d600a40048021005a019c2c680f70a3e00a400982c3001601a4373813705a602e2004c02d0052164c155810d005200b42c982a90016))) (q (q (ReplayFast.packedGroup 5 0x2c00b801b800604d40184017983a00ec00586010d2a00141ae8111021605a40848035042a14bc0c680171636014c5db835300de210200bc017001e0cfc02c8353007a006a02cc14f163900ee005800502d200ea02ac05700a5005e02a833f002d00ee02c844b08ca00ec23a800e80b3014c09a83d7004e11a4007405380a600fa02bc465001d015601f885f057e20ba029c863057e20c200fc2c7184a00141ad801f01fe0302026c48d06c20db40168bcc809711942338912801b001c0064045895e009a021c043067e011201bc039067e0cec01b4007800e019a023c0070329011600386d28087001c363403f800e235201cc007119900de00388be8047001c17c401d800e207200dc00711c10066003884e8023001c4754009800e238a000c001001e00a40aa8479003a04d4008801b057e001400488311082037c1a98019004d006e01480010022002c002800f100e04d423c815500060b84431801d10e20d4c53e8bc708ce009c43783d90cda164415640018022008c0008005057e1d9c256801100460afc0008053000a004401182bf10820cfc00d402380160014403804308ca00dc20c80230ade0044000800b000a00fc01c4037895a010c232800b10e200dc43740438016218c011801105c216941eb8473004e11a4549872c804700040058023008630743b540438016008c0218c1d0a4a02cc42f87b9067e2a642ff40438016008c60e88608047002c01188750166119400882e1001621bc3dd833f00a900fe3b78761067e0b84098403d801621a415f883a806f0cfc0504011800e00940088473006e2352012c0070b620014302809080231c34003802515260014472881d11c6004446a8353178e168400e8bbd067e2332008c007026a233419f8011054204ba012c007000a00f409a83d7119a11a4012403d800e235423288cd0006002c01d816d0e2500ee23380268073001c0028105010500de003846108f22334471833f089e198c0b88bd5005f001c472402d81ba018a004c0090e4100a600380050121009e0028025800e01ac41c401d800604d42d0832e8013001c0048155012100662338bc6801320fc003884100321b7409a8831103a00740bd817d1072001c23c80030112138c27483c5026a02441ec83470056164c2c783530d32016408d8c6d040e03a4004811f035d007600384eb0032211409a88310b56207423c8003003a20e41e2880707b216442c78353060a05bc19c803503da1a0c346815f03a2143428582b30aa6155413f88430f6e08a42a4804a803b001c2d181351062207423c8003003a0ce4220808b00c90076003881d003703ac4084019800e) (ReplayFast.packedGroup 4 0x42e0800f03ae024c12e86010d3200141a98b1d169a0a8c00e400780061804017400380460b1c00680010022033434a800300262fec1ec8591000e04342214007801e18dc00280548007003400086010d32003c0198003062a001c0274013801e18dc34a800d0002003c27186db000a1c4c025805280230034000800f0d2a00ac0eb809b0152062436d400d858e002c1fc800f0c021a5400280130022139c2748355000601b4006853d010d004e002869507f2003c020800b0021003e00580170156180434a8013008e003c19c801b091a01ec09680210001006e0078339002e004c023853d0036180434a803107ca00d4016801f00860d8c5d04035881a0f8c14180d68063003c00b8013008e14f400d86010d2a00041b6802100620bc41c8804c8043006c009800f006a1a540028021006e03f4317403586760fec489403186721b342a3801f808600b45d7400f80261a54002800f0023009c200884510ea0afc008400f803e005c009804700361a540bd800102660f8c20684a9001e009c26b867b041a121c02e81fa803f006c0028057183a014a009c0170152007c01a8012803f063400d800f00620cfc19d8111002e006c300801f042a10144804031831a0014300801b07ae014c02b80170a7a2e44088801f000d006e005801a802f)) (q (ReplayFast.packedGroup 3 0x11cc006890a8013000423c800900021184007886f002a2172007c007057e0016004800108c2001441f847908e620ac00a8830801b0cfc0244009800e0094002808510e1001e000800708e600fa003c025000211840028019005e0074004829109d611e401c8419067e07ec0b98162800711ec000c02900160b1c0018601005e000c01f8353000e003400086950db618842068003007e1804013846700a2011406c80db0139001e001803f001a00040078695000a16f42c885a90022026c05486df09c601d42e3841d000e002400c801d09d60a4407d8339067e110401c4011800618040178003007e11d401c8465001a) (ReplayFast.packedGroup 0 0xb000e0014170800300020024006847312690036013846108f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25395 : (runProg 6 (evenMask 217) (s25395,get4 s25395 0) p25395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h75 h76 h88 h93 h94 h100 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s25395 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5309 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z993 u52 52),Z6348,(R Z993 u52 52),(R Z993 u52 52)⟩,(R u36 Z2047 36),Z3388⟩,⟨⟨Z296,(R Z5516 u93 93),Z296,Z296⟩,⟨Z1198,Z6640,Z1198,Z1198⟩,Z2308,Z3763⟩,⟨⟨(R u76 (R u75 Z525 75) 76),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u76 (R u75 Z525 75) 76),(R u76 (R u75 Z525 75) 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6892,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2625,(R Z4923 u93 93)⟩,⟨⟨Z782,Z5968,Z782,Z782⟩,⟨Z1879,(R Z7708 u88 88),Z1879,Z1879⟩,(R (R Z2930 u88 88) u128 128),(R (R Z5126 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5372 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,Z6428,Z1046,Z1046⟩,(R u121 Z2115 121),Z3531⟩,⟨⟨(R u71 Z324 71),(R Z5562 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1300 28),Z6700,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u126 Z2388 126),Z3826⟩,⟨⟨Z599,(R (R Z5785 u63 63) u127 127),Z599,Z599⟩,⟨(R u1 Z1666 1),Z7298,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2699,(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6032,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1922,Z7781,Z1922,Z1922⟩,(R (R u121 Z2964 121) u122 122),(R (R (R Z5182 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5411 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z6492,Z1088,Z1088⟩,(R Z2183 u122 122),Z3620⟩,⟨⟨(R u7 Z343 7),Z5603,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1396 28),Z6811,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R Z2451 u127 127),Z3878⟩,⟨⟨Z654,(R (R (R Z5827 u63 63) u114 114) u127 127),Z654,Z654⟩,⟨Z1729,(R (R Z7520 u52 52) u88 88),Z1729,Z1729⟩,Z2770,(R (R Z5028 u63 63) u127 127)⟩,⟨⟨Z901,Z6108,Z901,Z901⟩,⟨Z1971,(R Z7810 u52 52),Z1971,Z1971⟩,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5478,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z6585,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2242,Z3710⟩,⟨⟨Z440,(R Z5638 u114 114),Z440,Z440⟩,⟨(R u62 Z1513 62),Z6855,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R Z2501 u128 128),(R Z4392 u93 93)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1819 36),(R Z7625 u52 52),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2851 u63 63),Z5073⟩,⟨⟨(R Z964 u67 67),Z6280,(R Z964 u67 67),(R Z964 u67 67)⟩,(R u7 Z1997 7),Z3322,Z5268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5330 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1012,(R Z6360 u88 88),Z1012,Z1012⟩,Z2070,Z3454⟩,⟨⟨(R u7 Z304 7),(R Z5532 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1205,Z6656,Z1205,Z1205⟩,(R Z2318 u46 46),Z3780⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z5757,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1609,Z7004,Z1609,Z1609⟩,Z2632,(R Z4931 u114 114)⟩,⟨⟨(R u76 Z791 76),Z5984,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1894,(R (R Z7728 u52 52) u88 88),Z1894,Z1894⟩,(R u57 Z2946 57),Z5148⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5379,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,(R Z6444 u52 52),Z1056,Z1056⟩,(R u121 Z2123 121),Z3547⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6734,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u126 Z2394 126),Z3830⟩,⟨⟨Z618,(R Z5796 u114 114),Z618,Z618⟩,⟨(R u65 Z1694 65),(R Z7437 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2731,(R Z4969 u93 93)⟩,⟨⟨(R u65 Z853 65),Z6052,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,(R Z7789 u52 52),Z1937,Z1937⟩,Z3018,(R Z5194 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u54 54),(R Z6512 u88 88),(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R Z2188 u122 122),Z3653⟩,⟨⟨(R u71 Z364 71),Z5613,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1455,Z6822,Z1455,Z1455⟩,Z2459,Z4124⟩,⟨⟨Z679,Z5832,Z679,Z679⟩,⟨(R Z1760 u100 100),Z7542,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 Z2807 126),(R Z5044 u114 114)⟩,⟨⟨(R Z914 u114 114),Z6152,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1975,(R Z7825 u52 52),Z1975,Z1975⟩,(R u62 (R u57 Z3131 57) 62),(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5494 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z6600,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u36 Z2253 36),Z3716⟩,⟨⟨(R u76 Z470 76),(R (R Z5649 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1519 62),Z6860,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2506 u128 128),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5870 u63 63) u127 127),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u36 Z1825 36),Z7656,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2875 u127 127),(R Z5088 u93 93)⟩,⟨⟨(R Z969 u67 67),Z6296,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u71 Z2013 71),Z3335,(R (R Z5276 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z6384,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,(R Z2079 u100 100),Z3498⟩,⟨⟨(R u7 Z314 7),(R (R Z5545 u93 93) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),Z6672,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2345,Z3787⟩,⟨⟨(R u76 (R u75 Z577 75) 76),Z5770,(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨(R u28 Z1618 28),Z7073,(R u28 Z1618 28),(R u28 Z1618 28)⟩,Z2646,(R Z4938 u93 93)⟩,⟨⟨(R u76 Z801 76),Z6000,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1900,Z7772,Z1900,Z1900⟩,(R u121 Z2956 121),Z5158⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5389 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1075 u93 93),Z6460,(R Z1075 u93 93),(R Z1075 u93 93)⟩,Z2136,Z3566⟩,⟨⟨(R u7 Z335 7),(R Z5578 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z6793,Z1341,Z1341⟩,Z2423,Z3861⟩,⟨⟨Z624,(R Z5803 u114 114),Z624,Z624⟩,⟨(R u65 Z1701 65),Z7454,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2741 u54 54),(R Z4976 u93 93)⟩,⟨⟨Z864,Z6068,Z864,Z864⟩,⟨Z1952,(R Z7794 u52 52),Z1952,Z1952⟩,(R u124 (R u121 Z3046 121) 124),Z5200⟩⟩,⟨⟨⟨(R u36 Z157 36),Z5454,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z6528 u52 52) u88 88),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,Z2206,Z3665⟩,⟨⟨Z387,Z5620,Z387,Z387⟩,⟨Z1469,(R Z6835 u88 88),Z1469,Z1469⟩,(R (R Z2475 u46 46) u64 64),(R Z4200 u93 93)⟩,⟨⟨Z696,(R (R (R Z5842 u63 63) u114 114) u127 127),Z696,Z696⟩,⟨Z1765,(R Z7580 u88 88),Z1765,Z1765⟩,(R Z2821 u114 114),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z938,Z6244,Z938,Z938⟩,⟨(R u7 Z1984 7),(R Z7844 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3197 126),Z5239⟩⟩,⟨⟨⟨Z268,(R (R Z5502 u63 63) u127 127),Z268,Z268⟩,⟨(R u71 Z1171 71),Z6615,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u76 Z2275 76),Z3733⟩,⟨⟨(R u76 Z479 76),Z5713,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1574,Z6865,Z1574,Z1574⟩,(R u121 Z2547 121),(R (R (R Z4692 u63 63) u114 114) u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z5910 u88 88),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1833 36),Z7669,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2888,(R (R Z5101 u63 63) u127 127)⟩,⟨⟨Z973,Z6316,Z973,Z973⟩,(R u71 Z2021 71),Z3357,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5346 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1034,(R Z6408 u88 88),Z1034,Z1034⟩,(R u57 Z2086 57),Z3509⟩,⟨⟨(R u71 Z318 71),(R Z5552 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),(R Z6683 u52 52),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 Z2380 126),Z3805⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7145,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2661,Z4945⟩,⟨⟨(R u1 Z814 1),Z6016,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,Z7777,Z1914,Z1914⟩,(R u121 Z2960 121),Z5169⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5402 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,Z6476,Z1079,Z1079⟩,(R Z2161 u46 46),Z3609⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,Z6801,Z1378,Z1378⟩,Z2431,Z3874⟩,⟨⟨(R Z650 u93 93),(R (R Z5815 u63 63) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1712,(R Z7481 u52 52),Z1712,Z1712⟩,Z2764,Z4984⟩,⟨⟨Z882,Z6084,Z882,Z882⟩,⟨Z1963,(R Z7801 u52 52),Z1963,Z1963⟩,(R u124 Z3105 124),Z5213⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5467 u114 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u7 Z1132 7),Z6576,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u75 Z2222 75),Z3677⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5628,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u62 Z1504 62),Z6851,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2485,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R Z704 u94 94),(R (R Z5851 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1814 u67 67) u100 100),Z7605,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2829,Z5060⟩,⟨⟨Z948,Z6264,Z948,Z948⟩,(R u7 Z1992 7),Z3318,Z5244⟩⟩,⟨⟨⟨Z289,(R Z5511 u93 93),Z289,Z289⟩,⟨(R Z1177 u88 88),Z6628,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u124 (R u76 Z2284 76) 124),Z3758⟩,⟨⟨Z483,(R Z5732 u114 114),Z483,Z483⟩,⟨(R (R Z1601 u93 93) u127 127),Z6875,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R Z2582 u52 52) u54 54),Z4904⟩,⟨⟨(R u71 Z751 71),Z5942,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z7702 u88 88),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,Z2910,(R (R (R Z5114 u63 63) u93 93) u127 127)⟩,⟨⟨(R u28 Z981 28),Z6332,(R u28 Z981 28),(R u28 Z981 28)⟩,Z2030,Z3382,(R (R Z5297 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5311 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z999,Z6352,Z999,Z999⟩,Z2054,Z3415⟩,⟨⟨Z297,(R Z5517 u93 93),Z297,Z297⟩,⟨Z1200,Z6644,Z1200,Z1200⟩,Z2310,Z3775⟩,⟨⟨(R u76 (R u75 Z526 75) 76),Z5743,(R u76 (R u75 Z526 75) 76),(R u76 (R u75 Z526 75) 76)⟩,⟨Z1606,Z6923,Z1606,Z1606⟩,Z2626,Z4924⟩,⟨⟨(R Z783 u12 12),Z5972,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1885,(R Z7713 u88 88),Z1885,Z1885⟩,(R u57 Z2942 57),Z5138⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5373,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1047,Z6432,Z1047,Z1047⟩,(R u121 Z2117 121),Z3534⟩,⟨⟨(R u71 Z325 71),(R Z5563 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1302 28),(R Z6704 u52 52),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u126 Z2390 126),Z3827⟩,⟨⟨Z602,(R (R Z5787 u63 63) u127 127),Z602,Z602⟩,⟨(R u1 Z1672 1),(R Z7330 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u124 Z2701 124),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),Z6040,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,(R Z7785 u52 52),Z1923,Z1923⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5414 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1098 u54 54),(R Z6500 u88 88),(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R Z2185 u122 122),Z3645⟩,⟨⟨(R u7 Z344 7),Z5610,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1399 28),Z6813,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R Z2452 u127 127),Z3879⟩,⟨⟨Z657,Z5828,Z657,Z657⟩,⟨Z1743,Z7534,Z1743,Z1743⟩,Z2771,Z5031⟩,⟨⟨Z904,Z6112,Z904,Z904⟩,⟨Z1972,Z7812,Z1972,Z1972⟩,Z3124,(R (R Z5229 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5480 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z6588,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2243,Z3712⟩,⟨⟨Z459,(R (R (R Z5642 u63 63) u114 114) u127 127),Z459,Z459⟩,⟨(R u62 Z1515 62),Z6856,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2503 u128 128),(R Z4393 u93 93)⟩,⟨⟨(R u7 Z719 7),Z5863,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1820 36),(R Z7628 u52 52),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2855,Z5075⟩,⟨⟨(R Z966 u67 67),Z6284,(R Z966 u67 67),(R Z966 u67 67)⟩,(R u71 Z2007 71),Z3324,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5333 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1017 u88 88) u92 92),Z6368,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,Z2072,Z3469⟩,⟨⟨(R u7 Z306 7),(R Z5534 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1206,Z6660,Z1206,Z1206⟩,Z2334,Z3782⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R (R Z5760 u63 63) u127 127),(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R u28 Z1611 28),Z7005,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R Z2634 u52 52),Z4932⟩,⟨⟨(R u76 Z796 76),(R Z5988 u88 88),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1895,Z7769,Z1895,Z1895⟩,(R u57 Z2948 57),Z5150⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5381 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1070 u93 93),Z6448,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u121 Z2126 121),Z3548⟩,⟨⟨(R u71 Z332 71),(R (R Z5574 u93 93) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z6737 u88 88),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2396,Z3833⟩,⟨⟨Z620,Z5797,Z620,Z620⟩,⟨(R u65 Z1695 65),(R Z7440 u88 88),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2732,(R Z4971 u93 93)⟩,⟨⟨(R u65 Z854 65),Z6056,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7790,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3032 57),Z5195⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5432,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R Z6516 u88 88),Z1108,Z1108⟩,Z2189,Z3656⟩,⟨⟨(R u71 Z365 71),Z5614,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1459,(R Z6831 u88 88),Z1459,Z1459⟩,Z2461,Z4160⟩,⟨⟨Z680,(R (R Z5834 u63 63) u127 127),Z680,Z680⟩,⟨(R (R Z1761 u100 100) u114 114),Z7547,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u126 Z2812 126),(R (R (R Z5046 u63 63) u114 114) u127 127)⟩,⟨⟨(R Z916 u114 114),Z6168,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1976,Z7827,Z1976,Z1976⟩,(R u126 (R u121 Z3155 121) 126),(R (R (R Z5234 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5495 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z6604,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u124 Z2271 124),Z3718⟩,⟨⟨Z472,(R (R Z5651 u63 63) u127 127),Z472,Z472⟩,⟨(R u62 Z1520 62),(R Z6861 u52 52),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2509 57),Z4633⟩,⟨⟨(R u71 Z739 71),Z5878,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1827 36),(R Z7658 u52 52),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R Z2876 u127 127),Z5093⟩,⟨⟨Z970,Z6300,Z970,Z970⟩,(R u71 Z2016 71),Z3341,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z6392,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,(R Z2081 u100 100),Z3500⟩,⟨⟨(R u7 Z315 7),(R Z5546 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),Z6675,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2346,Z3789⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R (R Z5773 u63 63) u127 127),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨(R u28 Z1623 28),(R Z7084 u88 88),(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2649,Z4939⟩,⟨⟨(R u76 Z803 76),Z6004,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1902,Z7773,Z1902,Z1902⟩,(R u121 Z2957 121),(R (R Z5164 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5396 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z6464,Z1076,Z1076⟩,Z2145,Z3570⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1346 28),(R Z6795 u88 88),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2425 u63 63),Z3866⟩,⟨⟨Z625,(R Z5804 u114 114),Z625,Z625⟩,⟨(R u65 Z1703 65),Z7456,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2751,(R (R (R Z4978 u63 63) u93 93) u127 127)⟩,⟨⟨Z875,Z6072,Z875,Z875⟩,⟨Z1954,(R Z7796 u52 52),Z1954,Z1954⟩,(R u124 (R u121 Z3047 121) 124),Z5201⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5458 u114 114),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1127 u94 94),(R Z6532 u88 88),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2210,Z3666⟩,⟨⟨(R u1 Z392 1),Z5622,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1470,(R (R Z6837 u52 52) u88 88),Z1470,Z1470⟩,(R (R Z2477 u46 46) u64 64),Z4221⟩,⟨⟨(R Z701 u94 94),Z5843,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1773 36),(R Z7584 u88 88),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2825,(R (R Z5053 u63 63) u127 127)⟩,⟨⟨Z940,Z6248,Z940,Z940⟩,⟨(R u7 Z1986 7),(R Z7849 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3198 126),(R Z5241 u114 114)⟩⟩,⟨⟨⟨Z269,(R (R Z5505 u63 63) u127 127),Z269,Z269⟩,⟨(R u71 Z1172 71),Z6616,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u124 (R u76 Z2278 76) 124),Z3735⟩,⟨⟨(R u76 Z480 76),Z5714,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1577 u63 63),(R Z6867 u52 52),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u121 Z2550 121),Z4693⟩,⟨⟨(R u71 Z746 71),Z5918,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1836 36),(R Z7697 u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5107 u93 93)⟩,⟨⟨(R u28 Z975 28),Z6320,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u71 Z2022 71),Z3372,(R (R Z5291 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5349,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,Z6416,Z1038,Z1038⟩,(R u57 Z2089 57),Z3517⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1271 121),(R Z6684 u52 52),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2382 126),Z3821⟩,⟨⟨(R u76 Z587 76),Z5779,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z7148,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,Z2663,(R Z4946 u114 114)⟩,⟨⟨(R u1 Z817 1),Z6020,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1919,Z7778,Z1919,Z1919⟩,(R u121 Z2961 121),(R (R Z5171 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5403 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1081,Z6480,Z1081,Z1081⟩,(R Z2162 u46 46),Z3610⟩,⟨⟨(R u7 Z340 7),Z5598,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u75 Z1384 75),Z6802,(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R Z2448 u127 127),Z3875⟩,⟨⟨(R Z651 u93 93),Z5819,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u36 Z1723 36),(R Z7484 u52 52),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2766,Z4987⟩,⟨⟨Z890,Z6092,Z890,Z890⟩,⟨Z1965,Z7802,Z1965,Z1965⟩,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z5468,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u7 Z1135 7),Z6580,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u75 Z2224 75),Z3689⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z5631 u63 63) u127 127),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u62 Z1507 62),Z6852,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2487,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨Z705,(R Z5853 u114 114),Z705,Z705⟩,⟨(R (R Z1815 u67 67) u100 100),Z7608,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2837,Z5066⟩,⟨⟨Z950,Z6268,Z950,Z950⟩,(R u7 Z1993 7),Z3319,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,(R Z5513 u93 93),Z293,Z293⟩,⟨Z1193,Z6632,Z1193,Z1193⟩,(R u124 (R u76 Z2287 76) 124),Z3759⟩,⟨⟨Z485,Z5733,Z485,Z485⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6876 u52 52),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R Z2585 u54 54),(R Z4915 u114 114)⟩,⟨⟨Z758,Z5956,Z758,Z758⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z7703 u52 52) u88 88),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,Z2916,Z5117⟩,⟨⟨Z982,Z6336,Z982,Z982⟩,(R u36 Z2041 36),Z3384,(R (R (R Z5302 u63 63) u114 114) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5320,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1000,Z6356,Z1000,Z1000⟩,Z2058,Z3443⟩,⟨⟨Z298,(R Z5518 u93 93),Z298,Z298⟩,⟨Z1203,(R Z6648 u52 52),Z1203,Z1203⟩,Z2313,Z3776⟩,⟨⟨(R u76 (R u75 Z529 75) 76),(R (R Z5746 u63 63) u127 127),(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,⟨(R u28 Z1607 28),Z6937,(R u28 Z1607 28),(R u28 Z1607 28)⟩,Z2630,Z4928⟩,⟨⟨(R u76 Z785 76),Z5976,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1888,(R Z7714 u88 88),Z1888,Z1888⟩,(R u57 Z2943 57),(R Z5142 u114 114)⟩⟩,⟨⟨⟨Z35,Z5375,Z35,Z35⟩,⟨Z1049,Z6436,Z1049,Z1049⟩,(R u121 Z2119 121),Z3545⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1313,Z6708,Z1313,Z1313⟩,(R u126 Z2391 126),Z3828⟩,⟨⟨Z609,(R Z5790 u114 114),Z609,Z609⟩,⟨(R u65 Z1689 65),Z7362,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u124 Z2710 124),(R Z4966 u93 93)⟩,⟨⟨(R u65 Z849 65),Z6044,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z7787,Z1924,Z1924⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5189 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5416 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1100 u54 54),(R Z6504 u88 88),(R Z1100 u54 54),(R Z1100 u54 54)⟩,(R Z2186 u122 122),Z3649⟩,⟨⟨(R u71 Z361 71),(R Z5611 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1405 28),Z6814,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R Z2453 u127 127),Z3881⟩,⟨⟨Z663,Z5829,Z663,Z663⟩,⟨Z1756,Z7535,Z1756,Z1756⟩,(R u126 Z2800 126),(R Z5036 u114 114)⟩,⟨⟨(R Z912 u114 114),(R Z6128 u88 88),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1973,Z7814,Z1973,Z1973⟩,(R u62 (R u57 Z3129 57) 62),(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5487 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z6592,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u36 Z2244 36),Z3713⟩,⟨⟨(R Z461 u12 12),(R (R Z5646 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 Z1516 62),Z6858,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2504 u128 128),Z4440⟩,⟨⟨(R u7 Z720 7),(R (R Z5865 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1822 36),Z7652,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2872 u127 127),Z5081⟩,⟨⟨(R Z967 u67 67),(R Z6288 u52 52),(R Z967 u67 67),(R Z967 u67 67)⟩,(R u71 Z2010 71),Z3326,(R Z5271 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5334 u93 93) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z6376,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,(R Z2077 u100 100),Z3472⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1207,Z6664,Z1207,Z1207⟩,Z2342,Z3783⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R (R Z5767 u63 63) u127 127),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨(R u28 Z1612 28),Z7008,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R Z2637 u52 52),Z4933⟩,⟨⟨(R u76 Z797 76),Z5993,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1897,Z7770,Z1897,Z1897⟩,(R u121 Z2954 121),(R Z5151 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5383,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1073 u93 93),(R Z6452 u88 88),(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R u121 Z2128 121),Z3550⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6741,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2401,Z3840⟩,⟨⟨Z621,Z5798,Z621,Z621⟩,⟨(R u65 Z1698 65),(R Z7441 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2735,(R Z4972 u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z6060 u88 88),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7791,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3033 57),Z5198⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5436,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z6520 u88 88),Z1121,Z1121⟩,Z2190,Z3658⟩,⟨⟨(R u71 Z367 71),(R (R Z5616 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,(R Z6832 u88 88),Z1461,Z1461⟩,Z2463,Z4171⟩,⟨⟨Z689,(R (R Z5836 u63 63) u127 127),Z689,Z689⟩,⟨(R (R Z1762 u100 100) u114 114),Z7548,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u126 Z2813 126),Z5047⟩,⟨⟨Z917,Z6236,Z917,Z917⟩,⟨Z1977,Z7829,Z1977,Z1977⟩,(R u126 (R u121 Z3156 121) 126),Z5237⟩⟩,⟨⟨⟨Z247,(R Z5496 u114 114),Z247,Z247⟩,⟨(R u71 Z1167 71),Z6608,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u76 Z2272 76),Z3719⟩,⟨⟨Z476,Z5710,Z476,Z476⟩,⟨Z1553,Z6862,Z1553,Z1553⟩,(R u57 Z2512 57),Z4636⟩,⟨⟨(R u71 Z740 71),Z5890,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1829 36),Z7660,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R Z2877 u127 127),Z5095⟩,⟨⟨Z971,Z6304,Z971,Z971⟩,(R u71 Z2018 71),Z3351,(R (R Z5284 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5343,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z6400,Z1023,Z1023⟩,(R Z2082 u100 100),Z3501⟩,⟨⟨(R u7 Z316 7),(R Z5548 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),Z6676,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2347,Z3801⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z5775 u114 114),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨(R Z1630 u64 64),(R Z7105 u52 52),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2658,Z4942⟩,⟨⟨Z808,Z6008,Z808,Z808⟩,⟨Z1903,(R Z7774 u52 52),Z1903,Z1903⟩,(R u121 Z2958 121),Z5167⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5397 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z6468,Z1077,Z1077⟩,(R Z2157 u46 46),Z3589⟩,⟨⟨(R u7 Z337 7),(R Z5581 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1352,Z6798,Z1352,Z1352⟩,(R Z2427 u63 63),Z3868⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5806 u63 63) u114 114) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),Z7457,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2757,Z4981⟩,⟨⟨Z877,Z6076,Z877,Z877⟩,⟨Z1957,Z7798,Z1957,Z1957⟩,(R u124 (R u121 Z3048 121) 124),(R Z5202 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5463 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1128 u88 88) u94 94),Z6569,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,(R Z2213 u11 11),Z3668⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z5624 u63 63) u127 127),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1471,Z6848,Z1471,Z1471⟩,(R (R Z2478 u46 46) u64 64),Z4240⟩,⟨⟨(R Z702 u94 94),(R (R Z5846 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1791,(R (R Z7586 u52 52) u88 88),Z1791,Z1791⟩,Z2826,(R (R Z5055 u63 63) u127 127)⟩,⟨⟨Z942,(R Z6252 u88 88),Z942,Z942⟩,(R u7 Z1987 7),(R u126 Z3207 126),Z5242⟩⟩,⟨⟨⟨Z270,(R (R Z5507 u63 63) u127 127),Z270,Z270⟩,⟨(R u71 Z1174 71),Z6620,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u124 Z2280 124),Z3754⟩,⟨⟨(R u76 Z481 76),(R (R Z5716 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1579 u63 63),Z6868,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2551 121),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5926,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z7698 u88 88),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5108 u93 93)⟩,⟨⟨Z976,Z6324,Z976,Z976⟩,(R u71 Z2023 71),Z3373,(R Z5292 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5351 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1041,Z6420,Z1041,Z1041⟩,(R u57 Z2095 57),Z3519⟩,⟨⟨(R u71 Z321 71),(R Z5559 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1288,Z6688,Z1288,Z1288⟩,(R u126 Z2384 126),Z3823⟩,⟨⟨(R u76 Z590 76),Z5780,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z7154,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,Z2665,Z4947⟩,⟨⟨(R u1 Z823 1),(R Z6024 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,Z7779,Z1920,Z1920⟩,(R u121 Z2962 121),(R Z5172 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5405 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,Z6484,Z1082,Z1082⟩,Z2177,Z3613⟩,⟨⟨(R u7 Z341 7),Z5601,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1389 u92 92),(R Z6807 u88 88),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2449,Z3876⟩,⟨⟨Z652,Z5820,Z652,Z652⟩,⟨(R u36 Z1724 36),(R Z7490 u88 88),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2767,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z891,(R Z6096 u52 52),Z891,Z891⟩,⟨Z1968,Z7808,Z1968,Z1968⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5472 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z6581,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u75 Z2233 75),Z3707⟩,⟨⟨(R u65 Z430 65),Z5633,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),Z6853,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2489,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1816 u67 67) u100 100),Z7613,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2848,Z5068⟩,⟨⟨Z952,Z6272,Z952,Z952⟩,(R u7 Z1995 7),Z3320,Z5258⟩⟩,⟨⟨⟨Z294,(R Z5514 u93 93),Z294,Z294⟩,⟨Z1195,Z6635,Z1195,Z1195⟩,Z2295,Z3760⟩,⟨⟨Z486,(R Z5739 u114 114),Z486,Z486⟩,⟨(R (R Z1603 u93 93) u127 127),Z6878,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R Z2586 u52 52) u54 54),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨Z774,Z5959,Z774,Z774⟩,⟨Z1871,(R Z7705 u88 88),Z1871,Z1871⟩,(R (R Z2926 u88 88) u128 128),Z5120⟩,⟨⟨(R u28 Z984 28),Z6340,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u36 Z2042 36),Z3385,Z5303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5326 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1006,(R Z6359 u88 88),Z1006,Z1006⟩,Z2059,Z3446⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1204,Z6652,Z1204,Z1204⟩,(R Z2316 u46 46),Z3778⟩,⟨⟨(R u75 Z538 75),(R Z5755 u114 114),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1608,Z7001,Z1608,Z1608⟩,Z2631,Z4929⟩,⟨⟨(R u76 Z790 76),Z5980,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1893,(R (R Z7725 u52 52) u88 88),Z1893,Z1893⟩,(R u57 Z2945 57),(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5376 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,Z6440,Z1053,Z1053⟩,(R u121 Z2121 121),Z3546⟩,⟨⟨(R u71 Z330 71),(R Z5568 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1322,(R Z6712 u52 52),Z1322,Z1322⟩,(R u126 Z2393 126),Z3829⟩,⟨⟨Z615,(R (R Z5795 u63 63) u127 127),Z615,Z615⟩,⟨(R u65 Z1692 65),(R Z7421 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2715 u100 100) u114 114),(R Z4968 u93 93)⟩,⟨⟨(R u65 Z851 65),Z6048,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,Z7788,Z1928,Z1928⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z5191 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5418 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1101 u54 54),(R Z6508 u88 88),(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R Z2187 u122 122),Z3651⟩,⟨⟨(R u71 Z362 71),Z5612,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1450,(R Z6816 u52 52),Z1450,Z1450⟩,Z2454,Z4069⟩,⟨⟨(R Z678 u46 46),(R (R Z5831 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7539,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u126 Z2806 126),(R Z5042 u114 114)⟩,⟨⟨(R Z913 u114 114),Z6148,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1974,Z7823,Z1974,Z1974⟩,(R u62 (R u57 Z3130 57) 62),(R Z5231 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5493 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z6596 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u36 Z2247 36),Z3715⟩,⟨⟨(R u76 Z469 76),Z5647,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u62 Z1518 62),Z6859,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2505 u128 128),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),(R (R Z5867 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1823 36),Z7655,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R Z2873 u127 127),(R (R Z5087 u63 63) u127 127)⟩,⟨⟨(R Z968 u67 67),Z6292,(R Z968 u67 67),(R Z968 u67 67)⟩,(R u71 Z2012 71),Z3331,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5337 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1020 u92 92),Z6380,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R Z2078 u100 100),Z3495⟩,⟨⟨(R u7 Z311 7),(R Z5544 u93 93),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1235,(R Z6668 u52 52),Z1235,Z1235⟩,Z2344,Z3784⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z5768 u114 114),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨Z1614,Z7059,Z1614,Z1614⟩,Z2645,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z800,Z5996,Z800,Z800⟩,⟨Z1898,Z7771,Z1898,Z1898⟩,(R u121 Z2955 121),(R (R Z5156 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5384 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u93 93),Z6457,(R Z1074 u93 93),(R Z1074 u93 93)⟩,Z2131,Z3551⟩,⟨⟨Z334,(R Z5577 u93 93),Z334,Z334⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6786,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2402,Z3854⟩,⟨⟨Z623,(R (R Z5801 u63 63) u127 127),Z623,Z623⟩,⟨(R u65 Z1700 65),Z7453,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2738,(R Z4975 u93 93)⟩,⟨⟨Z859,Z6067,Z859,Z859⟩,⟨Z1951,Z7793,Z1951,Z1951⟩,(R u57 Z3034 57),Z5199⟩⟩,⟨⟨⟨Z141,(R (R Z5442 u63 63) u127 127),Z141,Z141⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z6524 u88 88),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,Z2200,Z3663⟩,⟨⟨(R u71 Z369 71),Z5618,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1464,(R Z6834 u88 88),Z1464,Z1464⟩,Z2472,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z691,(R Z5840 u114 114),Z691,Z691⟩,⟨(R (R Z1764 u100 100) u114 114),Z7557,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u126 Z2818 126),Z5048⟩,⟨⟨Z926,Z6240,Z926,Z926⟩,⟨(R u7 Z1981 7),Z7843,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z5238⟩⟩,⟨⟨⟨Z267,(R (R (R Z5498 u63 63) u114 114) u127 127),Z267,Z267⟩,⟨(R u71 Z1169 71),Z6612,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u124 Z2274 124),Z3722⟩,⟨⟨(R u76 Z478 76),(R Z5711 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1554,Z6864,Z1554,Z1554⟩,(R u57 Z2518 57),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5902,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u36 Z1831 36),Z7663,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2878,(R Z5096 u114 114)⟩,⟨⟨(R u28 Z972 28),(R Z6308 u88 88),(R u28 Z972 28),(R u28 Z972 28)⟩,(R u71 Z2019 71),Z3353,Z5287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5345,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,Z6404,Z1032,Z1032⟩,Z2083,Z3505⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1265 121),Z6680,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2377 126),Z3803⟩,⟨⟨(R u76 Z583 76),(R Z5776 u114 114),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z7137,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,Z2660,Z4943⟩,⟨⟨Z811,Z6012,Z811,Z811⟩,⟨Z1905,Z7775,Z1905,Z1905⟩,(R u121 Z2959 121),Z5168⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5398,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1078,Z6472,Z1078,Z1078⟩,(R Z2159 u46 46),Z3596⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1359,Z6799,Z1359,Z1359⟩,Z2428,Z3873⟩,⟨⟨(R Z649 u93 93),(R (R Z5810 u63 63) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1706,Z7458,Z1706,Z1706⟩,Z2761,Z4983⟩,⟨⟨Z879,Z6080,Z879,Z879⟩,⟨Z1961,Z7799,Z1961,Z1961⟩,(R u121 Z3058 121),(R (R Z5207 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5464,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1129,Z6572,Z1129,Z1129⟩,Z2220,Z3675⟩,⟨⟨(R u65 Z418 65),Z5625,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1472,Z6849,Z1472,Z1472⟩,(R (R Z2480 u46 46) u64 64),Z4244⟩,⟨⟨(R Z703 u94 94),(R (R Z5849 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z7603 u52 52),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,Z2828,Z5057⟩,⟨⟨Z943,Z6260,Z943,Z943⟩,(R u7 Z1990 7),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z5243⟩⟩,⟨⟨⟨Z271,(R Z5510 u93 93),Z271,Z271⟩,⟨(R u71 Z1175 71),(R Z6624 u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u76 Z2281 76),Z3756⟩,⟨⟨(R u76 Z482 76),(R (R Z5724 u63 63) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1584,Z6874,Z1584,Z1584⟩,(R (R Z2581 u52 52) u54 54),Z4709⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5930,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z7701 u88 88),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5110 u93 93)⟩,⟨⟨(R u28 Z978 28),Z6328,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2024,Z3375,Z5294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5370,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z6424,Z1044,Z1044⟩,(R u121 Z2112 121),Z3521⟩,⟨⟨(R u71 Z322 71),(R Z5561 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1290 28),(R Z6696 u52 52),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u126 Z2386 126),Z3824⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5782 u63 63) u127 127),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1659,Z7163,Z1659,Z1659⟩,(R u124 Z2697 124),Z4949⟩,⟨⟨(R u1 Z827 1),Z6028,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1921,(R Z7780 u52 52),Z1921,Z1921⟩,(R u121 Z2963 121),(R (R Z5177 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1087,(R Z6488 u52 52),Z1087,Z1087⟩,Z2180,Z3619⟩,⟨⟨(R u7 Z342 7),(R Z5602 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1395 28),Z6810,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R Z2450 u127 127),Z3877⟩,⟨⟨Z653,(R (R Z5822 u63 63) u127 127),Z653,Z653⟩,⟨(R u36 Z1726 36),(R Z7499 u52 52),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2769,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z892,Z6100,Z892,Z892⟩,⟨Z1969,Z7809,Z1969,Z1969⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R Z5225 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5475 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z6584,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2236,Z3708⟩,⟨⟨(R u65 Z431 65),(R (R Z5637 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),(R Z6854 u52 52),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2498,(R Z4369 u93 93)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u67 67),Z7614,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2850 u63 63),(R (R Z5072 u63 63) u127 127)⟩,⟨⟨Z956,Z6276,Z956,Z956⟩,(R u7 Z1996 7),Z3321,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨Z295,(R (R Z5515 u93 93) u114 114),Z295,Z295⟩,⟨Z1197,Z6636,Z1197,Z1197⟩,Z2306,Z3762⟩,⟨⟨Z491,(R Z5740 u114 114),Z491,Z491⟩,⟨(R Z1604 u127 127),Z6880,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2613,Z4921⟩,⟨⟨(R Z779 u12 12),Z5960,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1874,(R Z7707 u88 88),Z1874,Z1874⟩,(R (R Z2928 u88 88) u128 128),(R Z5121 u114 114)⟩,⟨⟨(R u28 Z987 28),(R Z6344 u52 52),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2044,Z3386,(R (R Z5306 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25395 ok25395)
