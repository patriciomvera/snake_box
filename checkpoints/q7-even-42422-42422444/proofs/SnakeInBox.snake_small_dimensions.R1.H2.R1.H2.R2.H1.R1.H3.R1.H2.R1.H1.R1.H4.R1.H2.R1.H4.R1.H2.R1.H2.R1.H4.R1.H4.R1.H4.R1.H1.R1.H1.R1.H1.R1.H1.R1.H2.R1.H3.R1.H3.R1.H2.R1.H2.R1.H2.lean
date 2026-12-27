import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s38118 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 828750302701420570) (lf 57349)) (node (lf 864779649745649808) (lf 119852807847947) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55530505183301) (lf 1008916274136809524) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 101165808181280) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 9060122635) (lf 936849888703545382) (lf 221195)) (node (lf 15772115115) (lf 1117019159478976523) (lf 15772115115) (lf 15772115115)) (node (lf 1053955576127045770) (lf 1008906378532274230) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657385143260282928) (lf 8191047997842755108872) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 5570224147) (lf 100064618266676) (lf 5570224147) (lf 5570224147)) (node (lf 1387172460461703204) (lf 1026906483658948636) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569875) (lf 8043681241621995257920) (lf 14698569875) (lf 14698569875)) (node (lf 16510730430) (lf 828747003226963980) (lf 16510730430) (lf 16510730430))) (node (node (lf 51129505521691) (lf 900822189384204346) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356244527) (lf 109956934729768) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457250336) (lf 1053962166686400588) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260715) (lf 7305658332095684329492) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204363) (lf 3539297) (lf 1044925284241145888) (lf 1204363)) (node (lf 15235063971) (lf 119856096297046) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 128649974693940) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925227) (lf 5534653800828964536328) (lf 1925227) (lf 1925227))) (node (node (lf 10537246853) (lf 837755301926486044) (lf 936853188446388286) (lf 10537246853)) (node (lf 1062946280492531852) (lf 1116978477548240924) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 100344827939109294114897932) (lf 9150620988537844842550) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 679987) (lf 828753600028393480) (lf 679987) (lf 679987))) (node (node (lf 3556941829) (lf 5771788299) (lf 3556941829) (lf 3556941829)) (node (lf 101717107957911) (lf 8634085118581622439964) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040009) (lf 1035933474257289280) (lf 2040009) (lf 2040009)) (node (lf 3547567) (lf 7453250294686092181516) (lf 3547567) (lf 3547567))) (node (node (lf 88521223348365) (lf 1035930177937129530) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575583) (lf 128649974693928) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 1117012562409111638) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 7674737328758622568468) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3539307) (lf 7674728328156437577760) (lf 4630814725)) (node (lf 15369281669) (lf 1026940571136852058) (lf 15369281669) (lf 15369281669)) (node (lf 40136939708425) (lf 1117021358502264884) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062978719843958954) (lf 6124985639985762959368) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433759) (lf 1035913683047514123) (lf 1071971072872398928) (lf 1433759)) (node (lf 12819243183) (lf 8043600157037493141532) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 8486403096093294919738) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 936849886690279432) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214780949) (lf 136348502523956) (lf 2214780949) (lf 2214780949)) (node (lf 9076653868811560468630) (lf 126450682724392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244826) (lf 109956934762568) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227927) (lf 828744804740546580) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 105562445103168) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 864791188308672564) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497681093) (lf 9150612001129799385178) (lf 130307497681093) (lf 130307497681093)) (node (lf 3473729) (lf 828752501456273430) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 3424633) (lf 1044931881579446308) (lf 581639)) (node (lf 26940786663461) (lf 1117015860944044039) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 9150449851752004452406) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927759) (lf 6493929528659879837704) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 5100601355) (lf 1071984268622544976) (lf 10805715085)) (node (lf 12953460881) (lf 8043645193033766928412) (lf 12953460881) (lf 12953460881)) (node (lf 123159329751240) (lf 8412697184591615311930) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712016057) (lf 7674755336560062316552) (lf 16712016057) (lf 16712016057))) (node (node (lf 87421711769747) (lf 1008906381149601846) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276699) (lf 102260353220648) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393756454942) (lf 8486511190180933402696) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277089) (lf 8191048004439824875540) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293663) (lf 981894679258415176) (lf 53330676293663) (lf 53330676293663)) (node (lf 5570617411) (lf 1026922976333217844) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219110) (lf 127552476585992) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 891813891356016662) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 828753601236353050) (lf 548875)) (node (lf 1008911880453079184) (lf 125353386082380) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953940559313576148996) (lf 1117002666804314164) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076843046387410583718) (lf 108864000188486) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1269899) (lf 9060401163) (lf 1044949473899970598) (lf 1269899)) (node (lf 11879669901) (lf 1117021359777448042) (lf 11879669901) (lf 11879669901)) (node (lf 44535388921925) (lf 1116992771199778870) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007733) (lf 6493974564656153624584) (lf 1007733) (lf 1007733))) (node (node (lf 14161191059) (lf 102258474123275) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 981870486714236956) (lf 1499191) (lf 1499191)) (node (lf 14094467220) (lf 8633977051981774651456) (lf 14094467220) (lf 14094467220)) (node (lf 3162371) (lf 7453178237092054122508) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521685) (lf 102263910137914) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638576148511) (lf 1117002666804314152) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025113761) (lf 1053965465221333068) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 828759098391920660) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3457381) (lf 1044926383752790048) (lf 1597587)) (node (lf 12013887651) (lf 125353386082390) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1035947767908483124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261609002) (lf 6124949611188743929864) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 81605370723245044590002182) (lf 900805696709787676) (lf 909834889216999492) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 900805692213329948) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 864793388808405050) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 1044926382142177288) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 119856096297012) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 9150611967044938924060) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189259) (lf 8412697187890150195264) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178765) (lf 909828289194442764) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228692) (lf 1053944574500093963) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819325087) (lf 1035947767908483112) (lf 12819325087) (lf 12819325087)) (node (lf 15772442819) (lf 1035953265466703958) (lf 15772442819) (lf 15772442819)) (node (lf 3473723) (lf 8191291198819703324692) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 7674737335355692335136) (lf 13221568645)) (node (lf 56628540137507) (lf 1053962168901124186) (lf 56628540137507) (lf 56628540137507)) (node (lf 1477224663142154248) (lf 837769592020877366) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7315742821) (lf 7010429355525432049672) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187857) (lf 9060122664) (lf 1044949475510583358) (lf 1187857)) (node (lf 16040452267) (lf 8633895967397272535068) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 981886979388571706) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 7305766411889671651336) (lf 16712130791) (lf 16712130791))) (node (node (lf 153933775552532) (lf 837769590141796363) (lf 153933775552532) (lf 153933775552532)) (node (lf 136352328261814) (lf 900819985864507432) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 1053952271081635912) (lf 6510321755) (lf 6510321755)) (node (lf 3522841) (lf 7674521155976508391444) (lf 3522841) (lf 3522841))) (node (node (lf 12819112095) (lf 1008911876090232843) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171361) (lf 981884780365135924) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474179749) (lf 8486529217773582450784) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 828753600967917590) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3539321) (lf 1071957877390688292) (lf 1630343)) (node (lf 1333091880732508196) (lf 1035953265466703883) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15638012041) (lf 8265042165009354391606) (lf 15638012041) (lf 15638012041)) (node (lf 13503516619794991923246) (lf 7305586267904576503816) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879456905) (lf 119855827861544) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 9150449837458353291292) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322158224) (lf 8412724206189379584058) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007675) (lf 1044957168468213768) (lf 1007675) (lf 1007675))) (node (node (lf 120407060603027) (lf 1035927976698888203) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221082) (lf 1035930175722176552) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195679) (lf 9150611991234194735176) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309861) (lf 828750302298767380) (lf 3309861) (lf 3309861))) (node (node (lf 4362346513) (lf 1026930672914726919) (lf 4362346513) (lf 4362346513)) (node (lf 13356277955) (lf 900825483422728244) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643271) (lf 693635714730115092) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391821) (lf 1071957876451164182) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7674611231267590848538) (lf 1106053)) (node (lf 2885984291) (lf 128651921014860) (lf 2885984291) (lf 2885984291)) (node (lf 15369576645) (lf 125351037075508) (lf 15369576645) (lf 15369576645)) (node (lf 128108608659657) (lf 15570763899) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 42333143965709) (lf 85770967089180) (lf 891813893100847152) (lf 42333143965709)) (node (lf 15906201741) (lf 864776894657396764) (lf 15906201741) (lf 15906201741)) (node (lf 42336231399437) (lf 9150566945342316298294) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 7453205256490795139080) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 109960223064116) (lf 12013756563) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 1116978477548617756) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232641372183) (lf 1008911876090331200) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 7010483400919983849484) (lf 3260675) (lf 3260675))) (node (node (lf 10478164980977407000588) (lf 981886982408585274) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11732412989545260630046) (lf 125351037075496) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 1117018059967332428) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 936849887495585812) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3408231) (lf 882806692772347936) (lf 872488965)) (node (lf 55528088969251) (lf 128651921014870) (lf 55528088969251) (lf 55528088969251)) (node (lf 127007486173379) (lf 1035951066443415604) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407546245291) (lf 7305541231908302716936) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1433745) (lf 85767678558219) (lf 909835988728627270) (lf 1433745)) (node (lf 7449485359) (lf 1008892084880834588) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 8486367067296275890234) (lf 7449731147) (lf 7449731147)) (node (lf 135255098540210) (lf 828759097586614280) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5838725143) (lf 125353386082356) (lf 5838725143) (lf 5838725143)) (node (lf 105015642841239) (lf 102258474123304) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357895706) (lf 8412724209487914467392) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 7453376395475658784780) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 1116994971498381370) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 1035951066443415592) (lf 1581121) (lf 1581121)) (node (lf 55531981545509) (lf 1117019159478976598) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211583) (lf 7674539171474529533974) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 8191291205416773091360) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1117012563684425818) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 9150422830154240180278) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693645) (lf 7674512142180183867400) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 100064886702120) (lf 8191291225207982391364) (lf 5435957261)) (node (lf 1450033) (lf 837755297698627612) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 1053944574500241466) (lf 6510223439) (lf 6510223439)) (node (lf 16577781943) (lf 7674728314962298044424) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 900819990092513334) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1008906378532012072) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 1035937872303800392) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 6125012668180596998164) (lf 3375389) (lf 3375389))) (node (node (lf 14966579355) (lf 1035933474257109003) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305118368) (lf 1053942375476805684) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1044961022799544484) (lf 9150621011627589025888) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162439) (lf 828755799991205910) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 828759099599880230) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 1053967666459263076) (lf 58827831894059) (lf 58827831894059)) (node (lf 50032947060803) (lf 9150485880549023481910) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040943791) (lf 1044917586049024008) (lf 16040943791) (lf 16040943791))) (node (node (lf 14027202705) (lf 126452897726504) (lf 14027202705) (lf 14027202705)) (node (lf 3959840787) (lf 8265042150715703230492) (lf 3959840787) (lf 3959840787)) (node (lf 5839151171) (lf 8486529196882861523002) (lf 5839151171) (lf 5839151171)) (node (lf 1711434936395595868) (lf 828743704692031500) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 6862900449933387776138) (lf 1116992772206690358) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559227) (lf 105558217064488) (lf 12953559227) (lf 12953559227)) (node (lf 14967070879) (lf 119852807929932) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 7674566191972782178324) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919820304) (lf 1035937872303685643) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624729795) (lf 1008911876090232884) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 720658412006014998) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178833) (lf 8191237156723686408214) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 127555698114586) (lf 1597573)) (node (lf 6644097059) (lf 136347495530507) (lf 6644097059) (lf 6644097059)) (node (lf 1026930679425286276) (lf 119852807929908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136355080093924) (lf 936859781019861066) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9887797105876965343236) (lf 819740897712504843) (lf 1044943977012838448) (lf 9887797105876965343236)) (node (lf 12684927117) (lf 981870486713860124) (lf 12684927117) (lf 12684927117)) (node (lf 100344827939109294114947140) (lf 8486529194683838267446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007699) (lf 828752500516749320) (lf 1007699) (lf 1007699))) (node (node (lf 3556941843) (lf 9060319284) (lf 3556941843) (lf 3556941843)) (node (lf 11437512784544503480342) (lf 8634058096983858167836) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104419007622332438) (lf 1116998268757835840) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3350935) (lf 828753600296828940) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638235) (lf 1008908580441292858) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575611) (lf 119852807929896) (lf 12953575611) (lf 12953575611)) (node (lf 7181459523) (lf 1008926169741606998) (lf 7181459523) (lf 7181459523)) (node (lf 3359031) (lf 1044939577087213588) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3391851) (lf 127555698163744) (lf 1409392645)) (node (lf 55528894275589) (lf 136347495612427) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035941177416278150) (lf 1053967664244621364) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407411765419) (lf 5534689829625983565832) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695883) (lf 1008892084880637963) (lf 936859785516154954) (lf 1695883)) (node (lf 7449468967) (lf 1116978477548339228) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 900822185827434554) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 8781442887394336833544) (lf 2023543) (lf 2023543))) (node (node (lf 86871553228934) (lf 126453166161972) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076653869361651925158) (lf 5771788328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 8634103152771341254720) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 6051207677487115059220) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 900825487919087680) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 1117018059967332392) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 107598678076771388835266596) (lf 8634085152666482901082) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 7305631311597431685142) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3424627) (lf 1044926384021225508) (lf 1105927)) (node (lf 1035923583015338118) (lf 1035951068658057312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399365) (lf 8043645207327418089526) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 5682272789415183171592) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 105562176487464) (lf 1044949476047454278) (lf 3288604689)) (node (lf 3288670225) (lf 8633913981795782049820) (lf 3288670225) (lf 3288670225)) (node (lf 6510223433) (lf 1026922976333447226) (lf 6510223433) (lf 6510223433)) (node (lf 206716307161204) (lf 7674737322161552801800) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85231410240267290920763402) (lf 100064618528822) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957843482) (lf 1116992771199516712) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690001999) (lf 8412697192288196706376) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490077) (lf 7010456383720266088468) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 109960223096904) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 102259682132020) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 9150639029324633423974) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 7674638250666331865110) (lf 3342663) (lf 3342663)))) (node (node (node (lf 109960357789828) (lf 3506557) (lf 855785095410728998) (lf 109960357789828)) (node (lf 12550791339) (lf 1053968763756265483) (lf 12550791339) (lf 12550791339)) (node (lf 120410416439491) (lf 1026920777310109750) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449747505) (lf 7010456377123196321800) (lf 7449747505) (lf 7449747505))) (node (node (lf 1812111379) (lf 136347495235591) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 9150485866255372320796) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 9150620990736868098106) (lf 1794259) (lf 1794259)) (node (lf 16577847487) (lf 828744804203675660) (lf 16577847487) (lf 16577847487))) (node (node (lf 8043618172539877081226) (lf 864793387331960843) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559197) (lf 1026926274868150312) (lf 12953559197) (lf 12953559197)) (node (lf 53332555735073) (lf 136347495612492) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522857) (lf 7305649324896429572116) (lf 3522857) (lf 3522857))) (node (node (lf 106113677893777) (lf 9060401228) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 1116998268757737524) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 936831194120192022) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359063) (lf 8191246163922941165590) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 7010483408616565243930) (lf 155653)) (node (lf 1008894837821505680) (lf 123154362794060) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 42336097181701) (lf 1026930672914726964) (lf 42336097181701) (lf 42336097181701)) (node (lf 9076870068535266394310) (lf 936836691678330912) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 352267) (lf 100064618266635) (lf 999900283486847014) (lf 352267)) (node (lf 129205167022243) (lf 1117019160754192486) (lf 129205167022243) (lf 129205167022243)) (node (lf 1053962173398212746) (lf 1026920777310191670) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1657385143260282928) (lf 1044919785072312328) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10134659219) (lf 100059182432267) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703188) (lf 1035913683047907356) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1728709) (lf 8265042170506912530496) (lf 1728709) (lf 1728709)) (node (lf 16510599358) (lf 7010456379322219577356) (lf 16510599358) (lf 16510599358))) (node (node (lf 15944730714125) (lf 102259682131975) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244511) (lf 981894675969933352) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401323032608) (lf 1117012562409111628) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309867) (lf 7674593213570546450452) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3375461) (lf 828753601639006240) (lf 1335435)) (node (lf 11476983971) (lf 123154362794070) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 136347495612468) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 5682227753418909384712) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 702640716170477700) (lf 864776894657298443) (lf 999903583229689918) (lf 702640716170477700)) (node (lf 1062952877965000844) (lf 819740897712701468) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1695823) (lf 9150639002936354357302) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 7231871349203642138632) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537312403) (lf 9328836660) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091751) (lf 9150593952646429409308) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950537) (lf 1053947873035206720) (lf 16711950537) (lf 16711950537)) (node (lf 3178761) (lf 828759097855049740) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638229) (lf 1035930175722176523) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015911309471) (lf 136347495612456) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772475619) (lf 1026943867054456918) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 8191246162823429537812) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 8191237162221244547104) (lf 9463472261)) (node (lf 125355399856260) (lf 1035947770123173978) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453641) (lf 7084387493895012302902) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 6272559592575707807752) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695903) (lf 1053928081825431563) (lf 127558248497246) (lf 1695903)) (node (lf 16040468655) (lf 8264961085922410414108) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 8633977048683239768122) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 999900281473581064) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675913) (lf 136347495333899) (lf 1543675913) (lf 1543675913)) (node (lf 136902151184567) (lf 128649974415400) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489179290) (lf 981894675969966152) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408153) (lf 7010438369321756573716) (lf 3408153) (lf 3408153))) (node (node (lf 6375858207) (lf 981890280943468608) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 900819985864507444) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 8634112174264247173210) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506497) (lf 7305649325995941199894) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 3449251) (lf 909828290805055524) (lf 1122439)) (node (lf 22542605918217) (lf 1117015861950873696) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638077641) (lf 900819986133090358) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 828744803935240200) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 9060401192) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 8412580074508629049372) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322158224) (lf 8486484160886587736122) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905708339384) (lf 1044946173351772168) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 102815008792731) (lf 1008906378532012043) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 981886979388424232) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393488019486) (lf 8634085142770878251080) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326241) (lf 1044919785877618708) (lf 3326241) (lf 3326241))) (node (node (lf 4362346525) (lf 1008916276754251848) (lf 4362346525) (lf 4362346525)) (node (lf 6644359235) (lf 1035930175722176564) (lf 6644359235) (lf 6644359235)) (node (lf 13208400238163494748198) (lf 127552476635144) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195211) (lf 936849887629803542) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 828755800259641370) (lf 548883)) (node (lf 1008911880453062800) (lf 125351037075467) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490495683) (lf 5771984948) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266164902) (lf 114361558278224) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1400971) (lf 136348502523915) (lf 1071984265803972646) (lf 1400971)) (node (lf 15906250923) (lf 85765396955164) (lf 15906250923) (lf 15906250923)) (node (lf 51132727140427) (lf 8265123229802647207990) (lf 51132727140427) (lf 51132727140427)) (node (lf 958563) (lf 828750301493461000) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 102263909990452) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 1026906483659030556) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470535) (lf 9150485886046581620800) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 7674539165976971395084) (lf 3187075) (lf 3187075))) (node (node (lf 51129505521677) (lf 102263641784378) (lf 51129505521677) (lf 51129505521677)) (node (lf 11732417495893935570974) (lf 5771984936) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15101206689) (lf 1117015860944044108) (lf 15101206689) (lf 15101206689)) (node (lf 3260721) (lf 7305703368091958116372) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3506533) (lf 828755800662294560) (lf 1597603)) (node (lf 15235113123) (lf 126452897726550) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 1053962166686400564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261412394) (lf 6493884492663606050824) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187979) (lf 85770967285788) (lf 936856486981271620) (lf 1187979)) (node (lf 3288719403) (lf 85767007666204) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 8043645209526441345082) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 828755799051681800) (lf 1859795) (lf 1859795))) (node (node (lf 3691175955) (lf 123151745187847) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669479) (lf 9150620974244193681436) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 8486484164185122619456) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 936849886958714892) (lf 3195149) (lf 3195149))) (node (node (lf 846764701413228684) (lf 1053944576715079738) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819292335) (lf 1053962166686400552) (lf 12819292335) (lf 12819292335)) (node (lf 15772442787) (lf 1053967664244621398) (lf 15772442787) (lf 15772442787)) (node (lf 3506491) (lf 1044949472692011028) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 8191246169420499304480) (lf 10000375941)) (node (lf 56628540203047) (lf 1117012562409111559) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477224663142137864) (lf 8264979114614571089974) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7315742797) (lf 7231790284410349322248) (lf 7315742797) (lf 7315742797))) (node (node (lf 1140957193) (lf 3489988619) (lf 8191246189211708604484) (lf 1140957193)) (node (lf 12819226791) (lf 9150404801462079504412) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 1008908577555447866) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 1044939576281907208) (lf 16712130743) (lf 16712130743))) (node (node (lf 153933104447496) (lf 837769595577647158) (lf 153933104447496) (lf 153933104447496)) (node (lf 16644513974) (lf 100060658843688) (lf 16644513974) (lf 16644513974)) (node (lf 6241869901) (lf 1117002666804346952) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 8191029990041315360788) (lf 3195163) (lf 3195163))) (node (node (lf 14966595743) (lf 1026926277217255488) (lf 14966595743) (lf 14966595743)) (node (lf 106115557105825) (lf 1008906378532012084) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497435301) (lf 8634103170363527299168) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 7305658333195195957270) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1044943976207532068) (lf 1122313)) (node (lf 1333091880732508168) (lf 1035953267949748324) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8560226109437932765320) (lf 8412616117599299239990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943847) (lf 7453160220494521352200) (lf 16040943847) (lf 16040943847))) (node (node (lf 14026940553) (lf 123154362794024) (lf 14026940553) (lf 14026940553)) (node (lf 3557187603) (lf 900805692481929244) (lf 3557187603) (lf 3557187603)) (node (lf 123159329702032) (lf 8486511182484352008250) (lf 123159329702032) (lf 123159329702032)) (node (lf 1007725) (lf 8781650052977196253192) (lf 1007725) (lf 1007725))) (node (node (lf 120409073885339) (lf 1035927979182309430) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 1053944574500093992) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321423) (lf 8634112164368642523208) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 7010483405318030360596) (lf 3162407) (lf 3162407))) (node (node (lf 6509830161) (lf 1026930675263766600) (lf 6509830161) (lf 6509830161)) (node (lf 13624713411) (lf 105558217064500) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643239) (lf 936830094205911060) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440973) (lf 7305766419586253045782) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 882806692369694746) (lf 1138821)) (node (lf 6644080675) (lf 128649974611979) (lf 6644080675) (lf 6644080675)) (node (lf 13490495621) (lf 126450682921012) (lf 13490495621) (lf 13490495621)) (node (lf 136904835915977) (lf 936856482887630916) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42333143932933) (lf 85765396856843) (lf 936849889374634032) (lf 42333143932933)) (node (lf 12685025445) (lf 900805692213231644) (lf 12685025445) (lf 12685025445)) (node (lf 51132727140421) (lf 8412724203990356328502) (lf 51132727140421) (lf 51132727140421)) (node (lf 974931) (lf 7674566185375712411656) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 109955995041803) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 8265123215508996046876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426780905495) (lf 1026926274868248640) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 1044923083875680268) (lf 3293443) (lf 3293443))) (node (node (lf 10478164982626875768844) (lf 981886979388424203) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691405495) (lf 126450682921000) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 1053968763756265548) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 127555698065428) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3424615) (lf 891813892027105312) (lf 1409359877)) (node (lf 55528894275619) (lf 128649974693899) (lf 55528894275619) (lf 55528894275619)) (node (lf 927851487757353094) (lf 1053965465221333044) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130307900137643) (lf 7453115184498247565320) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695889) (lf 85771235803164) (lf 936857586492899398) (lf 1695889)) (node (lf 3154468903) (lf 1026906483658752028) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 8633941019886220738618) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 7305703361494888349704) (lf 991349) (lf 991349))) (node (node (lf 5838921751) (lf 125351036878859) (lf 5838921751) (lf 5838921751)) (node (lf 105015642742935) (lf 105557411659816) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584816600607743361050) (lf 8486511185782886891584) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326221) (lf 8781559983183671934988) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 900825483422728199) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 1053965465221333032) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418382426180) (lf 1117021358502264918) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244351) (lf 6125039690877872898070) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 1044949473497317408) (lf 13221666949)) (node (lf 100617059360931) (lf 1026943867054456839) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638012103) (lf 7379562420672666271798) (lf 15638012103) (lf 15638012103)) (node (lf 15906726117) (lf 8191020976244990836744) (lf 15906726117) (lf 15906726117))) (node (node (lf 2214731785) (lf 102263641554984) (lf 1044949475913236548) (lf 2214731785)) (node (lf 3288719401) (lf 8043618171436002656284) (lf 3288719401) (lf 3288719401)) (node (lf 53331750395977) (lf 1116994970222952506) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 8191237149027105013768) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 900819990360948790) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576050203) (lf 1026920777309929512) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 1053952271081717832) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 6272586620770541846548) (lf 3391773) (lf 3391773))) (node (node (lf 12819095703) (lf 1053947873035026443) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305052832) (lf 1116992771199516724) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1062975421309026468) (lf 9150639026026098540640) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211591) (lf 7305676347593705472022) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79174032212100) (lf 3416479) (lf 7305703377987562766374) (lf 79174032212100)) (node (lf 58827831861283) (lf 1117018060974129252) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979623499) (lf 100061330112566) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 8781325793804024987656) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252833928) (lf 126453166161960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550856883) (lf 8412616103305648078876) (lf 12550856883) (lf 12550856883)) (node (lf 5839151123) (lf 8634103149472806371386) (lf 5839151123) (lf 5839151123)) (node (lf 1941693) (lf 7010429357724455305228) (lf 1941693) (lf 1941693))) (node (node (lf 8043492070650799079562) (lf 1116992771199516683) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548475) (lf 105558888153128) (lf 1548475) (lf 1548475)) (node (lf 1008928926708908190) (lf 123151745466444) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408169) (lf 8191075026037589147668) (lf 3408169) (lf 3408169))) (node (node (lf 106113677910173) (lf 1053952271081603083) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 1026926274868150324) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 101165137092630) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211601) (lf 1044942875756363798) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1044942876024799258) (lf 1204359)) (node (lf 11208532131) (lf 136348770959436) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 123151745466420) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 127557308424272) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9887797112474236461066) (lf 819740903416971292) (lf 1044949474571059248) (lf 9887797112474236461066)) (node (lf 15906152589) (lf 1008892084880736284) (lf 15906152589) (lf 15906152589)) (node (lf 100344827885064449117683724) (lf 8634103147273783115830) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1007667) (lf 7231862342004387381256) (lf 1007667) (lf 1007667))) (node (node (lf 29139004465171) (lf 5100699659) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730988573316399126) (lf 9150566931048665137180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104422856248573974) (lf 981890277923536960) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3449251) (lf 7453232280287582666764) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 1026922978682372154) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 123151745466408) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 1026940568519524438) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 7305793440084505690132) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3441003) (lf 1071957877122252832) (lf 2483134469)) (node (lf 10773132748219717271556) (lf 1008926169741606923) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035941177349128326) (lf 1117018059967332404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071986469458690250) (lf 5682263782215928414216) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1302663) (lf 1008892087766876188) (lf 127556906319946) (lf 1302663)) (node (lf 7449600047) (lf 7084369465202851627036) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 8043681238323460374586) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 882806691161735176) (lf 8121147495) (lf 8121147495))) (node (node (lf 100065692762246) (lf 128651921014836) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651925142) (lf 119852807651368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 9150611986836148224064) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 6124994653782087483412) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 105562176585792) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 1117019159478976552) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418382180388) (lf 9150593986731289870426) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375425) (lf 7674566193072293806102) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3252619) (lf 828755800930730020) (lf 73735)) (node (lf 1035927981061849222) (lf 1035951066443415563) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 8265006136212335362102) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960551) (lf 5903633718300100444168) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436088337) (lf 105557411561483) (lf 1044957172628963398) (lf 5436088337)) (node (lf 4362477585) (lf 9150422815860589019164) (lf 4362477585) (lf 4362477585)) (node (lf 101553310987325458780586000) (lf 1035930175722405946) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924212) (lf 8191246156226359771144) (lf 25233924212) (lf 25233924212))) (node (node (lf 85232590831888008332066826) (lf 100061329932299) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104749883086422042) (lf 864793387331960872) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690001951) (lf 8634058121173113978952) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522845) (lf 7305604288900155785236) (lf 3522845) (lf 3522845))) (node (node (lf 2214846493) (lf 109960223178824) (lf 2214846493) (lf 2214846493)) (node (lf 4765294659) (lf 102260353220660) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 666607519493423112) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424585) (lf 8781442895090918227990) (lf 3424585) (lf 3424585)))) (node (node (node (lf 109960827576454) (lf 3539325) (lf 882806693175001126) (lf 109960827576454)) (node (lf 15772016811) (lf 1053968765970890854) (lf 15772016811) (lf 15772016811)) (node (lf 129207314800843) (lf 1053942375476985910) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315529777) (lf 7231817306008113594376) (lf 7315529777) (lf 7315529777))) (node (node (lf 5570207763) (lf 136348502523944) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 85767678951452) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 9150639005135377612858) (lf 1728707) (lf 1728707)) (node (lf 16577716415) (lf 7305586270103599759372) (lf 16577716415) (lf 16577716415))) (node (node (lf 1286173) (lf 900822184887795719) (lf 1286173) (lf 1286173)) (node (lf 1548445) (lf 1053947873035026472) (lf 1548445) (lf 1548445)) (node (lf 1585320401457348688) (lf 1008926169741606988) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162411) (lf 7674584206371291693076) (lf 3162411) (lf 3162411))) (node (node (lf 123705863938193) (lf 5771984907) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 109956263641140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 127553416159254) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408215) (lf 1044943975268007958) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 7674566195271317061658) (lf 286725)) (node (lf 1008911880453079196) (lf 123151745384459) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11953832472922519257092) (lf 1035937872303685684) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394278) (lf 101166881923120) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 614411) (lf 102263641554955) (lf 127555698212902) (lf 614411)) (node (lf 8633913991695749628042) (lf 1117021359509012586) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053962173196812426) (lf 1035927976699150390) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 202317522141232) (lf 6051252706886319079432) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10403094675) (lf 100064886702132) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 1053928081825824796) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728661) (lf 8412616123096857378880) (lf 1728661) (lf 1728661)) (node (lf 15973728446) (lf 7231817308207136849932) (lf 15973728446) (lf 15973728446))) (node (node (lf 51129237069845) (lf 102263641702458) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738356211759) (lf 1008916274136809512) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321425) (lf 1026943867054456908) (lf 15101321425) (lf 15101321425)) (node (lf 3178801) (lf 1044926382947483668) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3391845) (lf 7305658338692754096160) (lf 1597579)) (node (lf 12013854883) (lf 123151745466379) (lf 12013854883) (lf 12013854883)) (node (lf 56630687883331) (lf 1008926169741606964) (lf 56630687883331) (lf 56630687883331)) (node (lf 58830516477995) (lf 5903588682303826657288) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 253969) (lf 900805692213133319) (lf 127556101013566) (lf 253969)) (node (lf 1062952877562298508) (lf 837755296490618908) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 5436465227) (lf 7379562422871689527354) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 7305658325498614562824) (lf 2023651) (lf 2023651))) (node (node (lf 10537312389) (lf 119855827861556) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091735) (lf 8486529180390187106332) (lf 105015777091735) (lf 105015777091735)) (node (lf 16644833480) (lf 1116998268757917760) (lf 16644833480) (lf 16644833480)) (node (lf 3211529) (lf 882806691430170636) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638221) (lf 1035930178205564986) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325111) (lf 1008926169741606952) (lf 12819325111) (lf 12819325111)) (node (lf 15504007363) (lf 1035951066443415638) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 1044943975133790228) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 1044942876427452448) (lf 10000343173)) (node (lf 1368103) (lf 1035947767908483083) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 7379535399074901999670) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 6493920521460625080328) (lf 1941613) (lf 1941613))) (node (node (lf 1695919) (lf 1116978478555529244) (lf 130857454469230) (lf 1695919)) (node (lf 11745452199) (lf 8412535038512355262492) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 9150485882748046737466) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 127555697967112) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214780937) (lf 136348770959412) (lf 2214780937) (lf 2214780937)) (node (lf 12886417590) (lf 136347495333928) (lf 12886417590) (lf 12886417590)) (node (lf 120410617757850) (lf 1008916274136842312) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424537) (lf 7305586274501646270484) (lf 3424537) (lf 3424537))) (node (node (lf 10805829787) (lf 981890277923356683) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 100060658843700) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307766132933) (lf 9150621008329054142554) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522881) (lf 7674584207470803320854) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3473785) (lf 936849888569327652) (lf 1237127)) (node (lf 26940786663433) (lf 1117015860944044043) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399305) (lf 900819986804178998) (lf 14027399305) (lf 14027399305)) (node (lf 61030076833871) (lf 7010438362724686807048) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14026940557) (lf 5771689995) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 8486367050803601473564) (lf 1466419) (lf 1466419)) (node (lf 114912791167120) (lf 8634058113476532584506) (lf 114912791167120) (lf 114912791167120)) (node (lf 1007723) (lf 8191291192222633558024) (lf 1007723) (lf 1007723))) (node (node (lf 120407194837147) (lf 1008906381418037302) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 1008908577555300392) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195727) (lf 9150593976835685220424) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178789) (lf 6125039689778361270292) (lf 3178789) (lf 3178789))) (node (node (lf 6509830173) (lf 1008916274136809483) (lf 6509830173) (lf 6509830173)) (node (lf 5570650179) (lf 1053944574500094004) (lf 5570650179) (lf 5570650179)) (node (lf 13208400242012120989734) (lf 765688910319009804) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244363) (lf 999900282413105174) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3162463) (lf 7231889373497756303386) (lf 548899)) (node (lf 1335331) (lf 125353654517836) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 119852807847988) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 114361558327376) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 85770966990876) (lf 127555698245674) (lf 1663115)) (node (lf 12684976293) (lf 819740897712603164) (lf 12684976293) (lf 12684976293)) (node (lf 44535388921869) (lf 8412697182392592056374) (lf 44535388921869) (lf 44535388921869)) (node (lf 958547) (lf 7231844327605877866504) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 105562176487476) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1035913683047989276) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 105558888251456) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 1044919785340747788) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875818004) (lf 102260353220619) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11732417495893935505438) (lf 119852807847976) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709957996704) (lf 1035953265466703948) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375413) (lf 891813891221798932) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 7453250305681208459296) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 126450683002891) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 1117012562409111604) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288167125515646877738) (lf 828739306377019400) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1187975) (lf 85767007469579) (lf 999906881764573252) (lf 1187975)) (node (lf 3288719399) (lf 85767678754844) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 8265006138411358617658) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 7305676339897124077576) (lf 1859763) (lf 1859763))) (node (node (lf 5838659603) (lf 123154362794036) (lf 5838659603) (lf 5838659603)) (node (lf 135802102669463) (lf 9150638988642703196188) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961290) (lf 8634058116775067467840) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 999900281742016524) (lf 3244301) (lf 3244301))) (node (node (lf 846763051944411276) (lf 1116994971229945914) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292319) (lf 1117012562409111592) (lf 12819292319) (lf 12819292319)) (node (lf 8634112179769926238370) (lf 1117018059967332438) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522875) (lf 1044957169273520148) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 1044943975939096608) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 1117012563415990362) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 8412553067204515938358) (lf 13490512069) (lf 13490512069)) (node (lf 893029) (lf 7305577260705321746440) (lf 893029) (lf 893029))) (node (node (lf 2214731789) (lf 9328558120) (lf 1044943978355015748) (lf 2214731789)) (node (lf 16040452263) (lf 7084387479601361141788) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 1026922976333365306) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 7305793433487435923464) (lf 2023655) (lf 2023655))) (node (node (lf 153933775552520) (lf 864791193073483830) (lf 153933775552520) (lf 153933775552520)) (node (lf 136352328261814) (lf 100061329932328) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 1008916274136924232) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 1044917586854330388) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 1026926274868150283) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 1026920777309929524) (lf 106115288670369) (lf 106115288670369)) (node (lf 1062977070778040516) (lf 9150612004428334268512) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227973) (lf 7674593214670058078230) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899086345) (lf 3219847) (lf 1044949473765752868) (lf 4899086345)) (node (lf 1333091880732491784) (lf 1053967666190827620) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1663051) (lf 8486403093894271664182) (lf 1663051) (lf 1663051)) (node (lf 131407411994831) (lf 7674521149379438624776) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879587985) (lf 125351036780555) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 900805693153017884) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 8634085135074296856634) (lf 1728595) (lf 1728595)) (node (lf 1007709) (lf 1071984263790706696) (lf 1007709) (lf 1007709))) (node (node (lf 120409073901723) (lf 1053942377423388726) (lf 120409073901723) (lf 120409073901723)) (node (lf 846779546229620890) (lf 1116994970222805032) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321375) (lf 9150620998433449492552) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 7231844334202947633172) (lf 3211559) (lf 3211559))) (node (node (lf 6510092321) (lf 1026930672914726923) (lf 6510092321) (lf 6510092321)) (node (lf 14161584323) (lf 105558888153140) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 936830094608564244) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 7305793441184017317910) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 891813891624452122) (lf 1204357)) (node (lf 2886000675) (lf 128652189450316) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 128649974612020) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899593) (lf 936857581996605510) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887580933094851559428) (lf 85771235524636) (lf 127555698294832) (lf 9887580933094851559428)) (node (lf 15906250917) (lf 85767007567900) (lf 15906250917) (lf 15906250917)) (node (lf 59928820162629) (lf 8486511180285328752694) (lf 59928820162629) (lf 59928820162629)) (node (lf 974899) (lf 8191075019440519381000) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 109960491499572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 8412697168098940895260) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856248672326) (lf 1035933474257207360) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3318163) (lf 828752500785184780) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 981886982677020730) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405487) (lf 128649974612008) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181492323) (lf 1117019159478976588) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 1071957876316946452) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 936849888300892192) (lf 2483101701)) (node (lf 55528894308389) (lf 136347495612423) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 1117015860944044084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962059) (lf 7674476113383164837896) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302667) (lf 981870486713761803) (lf 999907981276201030) (lf 1302667)) (node (lf 4228243499) (lf 1035913683047710748) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 9150449853951027707962) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 7674638242969750470664) (lf 958565) (lf 958565))) (node (node (lf 84023517546408279781031942) (lf 126452897726516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 109955995041832) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825607806998102042) (lf 8634085138372831739968) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162383) (lf 5682272796012252938260) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 900825487650652224) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 1117015860944044072) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604257418382426148) (lf 8412724223781565628506) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277119) (lf 828750302432985110) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3359091) (lf 828753601907441700) (lf 13221798021)) (node (lf 127005875298467) (lf 1026943869403299936) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512009) (lf 864791189114060854) (lf 13490512009) (lf 13490512009)) (node (lf 1941739) (lf 1044916486537379848) (lf 1941739) (lf 1941739))) (node (node (lf 3288473609) (lf 102258474024971) (lf 1044957172494745668) (lf 3288473609)) (node (lf 4362477615) (lf 8264979100320919928860) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 981886979388653626) (lf 5436448841) (lf 5436448841)) (node (lf 206716307161204) (lf 1044942874816839688) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 32437539397651) (lf 100064618446902) (lf 32437539397651) (lf 32437539397651)) (node (lf 11585104751532957909034) (lf 1035927976698888232) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 1117002666804428872) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 6493947549655459119124) (lf 3440925) (lf 3440925))) (node (node (lf 14966579351) (lf 1116998269764829248) (lf 14966579351) (lf 14966579351)) (node (lf 869299194036617376) (lf 864793387331960884) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1062977070777794724) (lf 9150621013826612281444) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3227975) (lf 828759098526138390) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900799099506311300) (lf 3441021) (lf 1044931881713664038) (lf 900799099506311300)) (node (lf 10994520702000933650442) (lf 1117018059967332363) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99739700883462732043010058) (lf 981884780365316150) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 6125012661583527231496) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 128649974317067) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 8486403079600620503068) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 9150611983537613340730) (lf 6107586627) (lf 6107586627)) (node (lf 1933500) (lf 7305577262904345001996) (lf 1933500) (lf 1933500))) (node (node (lf 8043618172539944263818) (lf 1116992772475125814) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 981890277923356712) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 125351037157452) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 1044923084412551188) (lf 3424553) (lf 3424553))) (node (node (lf 123705863954589) (lf 1117002667811340360) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 1035933474257109044) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288167) (lf 855766400827375638) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244369) (lf 7453376400973216923670) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1044949473094664218) (lf 1335431)) (node (lf 11476967587) (lf 119855827861590) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 125351037157428) (lf 47833655337027) (lf 47833655337027)) (node (lf 136355080093896) (lf 127558247997534) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 9731940485) (lf 837755301658050588) (lf 1071984266475061296) (lf 9731940485)) (node (lf 846773498378748044) (lf 1026906483658653724) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 100344827939109294114947084) (lf 9150611981338590085174) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811091) (lf 7674584199774221926408) (lf 811091) (lf 811091))) (node (node (lf 1946329093) (lf 9328754740) (lf 1946329093) (lf 1946329093)) (node (lf 105015777091763) (lf 8412724189696705167388) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843401) (lf 1008911876090413120) (lf 1843401) (lf 1843401)) (node (lf 3482023) (lf 1044926382410612748) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186389) (lf 1026922976333217803) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575607) (lf 125351037157416) (lf 12953575607) (lf 12953575607)) (node (lf 15772459235) (lf 1035947767908483158) (lf 15772459235) (lf 15772459235)) (node (lf 3424567) (lf 7674728321559367811092) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3457387) (lf 1044939577892519968) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 1026940570868416602) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 1053968763756265524) (lf 1646665) (lf 1646665)) (node (lf 1071986469458690218) (lf 5903624711100845686792) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433735) (lf 1026906486007955484) (lf 999913478834339920) (lf 1433735)) (node (lf 11879702699) (lf 7379517370382741323804) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 8265042167208377647162) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 891813890416492552) (lf 8121147479) (lf 8121147479))) (node (node (lf 100066162565254) (lf 128649974415371) (lf 100066162565254) (lf 100066162565254)) (node (lf 9076626847213796245654) (lf 123151745187880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 9150620994035402981440) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 6272568606372032331796) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 105562176667712) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 1117021358502264872) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108474425541) (lf 8486529214475047567450) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 8191075027137100775446) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3375481) (lf 828759099465662500) (lf 188423)) (node (lf 1035927981531652230) (lf 1053965467167572064) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638012101) (lf 8412580088802280210486) (lf 15638012101) (lf 15638012101)) (node (lf 7449960527) (lf 6051207670890045292552) (lf 7449960527) (lf 7449960527))) (node (node (lf 5436219409) (lf 109960223064104) (lf 1044949476315889738) (lf 5436219409)) (node (lf 11215908654132681310224) (lf 7379562406379015110684) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709085573321) (lf 1116994970223034426) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130793) (lf 1044943974328483848) (lf 16712130793) (lf 16712130793))) (node (node (lf 85232590957989897477251082) (lf 981884783385329718) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 94905178124557991190806554) (lf 900822184887795752) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909938767) (lf 9150566955237920948296) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178785) (lf 7453178241490100633620) (lf 3178785) (lf 3178785))) (node (node (lf 4362346527) (lf 109960491614280) (lf 4362346527) (lf 4362346527)) (node (lf 5033730115) (lf 981886979388424244) (lf 5033730115) (lf 5033730115)) (node (lf 65427854647335) (lf 666607519896076296) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457353) (lf 855785094336987158) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 3383707) (lf 891813892429758502) (lf 1138699)) (node (lf 12550758563) (lf 1117019159478976519) (lf 12550758563) (lf 12550758563)) (node (lf 129207314768067) (lf 1116992771199696950) (lf 129207314768067) (lf 129207314768067)) (node (lf 202317522370640) (lf 7305604282303086018568) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1812127763) (lf 136348770959400) (lf 1812127763) (lf 1812127763)) (node (lf 837769598262853778) (lf 981870486714155036) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 900825483691229248) (lf 1728659) (lf 1728659)) (node (lf 16040845503) (lf 7674521151578461880332) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143888236565) (lf 900822189115768890) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 1116998268757737512) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348640) (lf 1026940568519524428) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195179) (lf 1044925283435839508) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454621) (lf 9328836684) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613893) (lf 109956934729780) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 1071939182941552662) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424599) (lf 7674755344256643710998) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 1044923084815204378) (lf 548869)) (node (lf 8265006124671624773776) (lf 125351037075463) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926681079912863791333380) (lf 1053952271081603124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 909823889604427824) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155211) (lf 9060319243) (lf 1071957877524906022) (lf 1155211)) (node (lf 11879669925) (lf 1117021358502264843) (lf 11879669925) (lf 11879669925)) (node (lf 8634058124478159274122) (lf 1053942375477067830) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317387923504) (lf 6125039683181291503624) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 12013707411) (lf 102263641554996) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461588500) (lf 1116978477548535836) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1613973) (lf 8486403099391829803072) (lf 1613973) (lf 1613973)) (node (lf 135255903944894) (lf 7305604284502109274124) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 18143888187405) (lf 102259682131979) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211743) (lf 1026930672914726952) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321377) (lf 1035951066443415628) (lf 15101321377) (lf 15101321377)) (node (lf 3211569) (lf 828755799856988180) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3424613) (lf 8191102054232423186464) (lf 1335443)) (node (lf 15235080355) (lf 123154631229526) (lf 15235080355) (lf 15235080355)) (node (lf 56630687948871) (lf 1026940568519524404) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133265261609034) (lf 6051162634893771505672) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 385055) (lf 900805692213133323) (lf 891820490707484740) (lf 385055)) (node (lf 1062952877964951692) (lf 864776894657495068) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5436465223) (lf 864793388137316410) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 7674593206973476683784) (lf 2023635) (lf 2023635))) (node (node (lf 85771907383428) (lf 119852807651339) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802505339063) (lf 8634103132980131954716) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 8265123235300205346880) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 891813890684928012) (lf 3227913) (lf 3227913))) (node (node (lf 720662262378037388) (lf 1053944576446644282) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325103) (lf 1026940568519524392) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 1117015860944044118) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 7674755343157132083220) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 7453376406470775062560) (lf 11074084997)) (node (lf 56628540153895) (lf 1053962166686400523) (lf 56628540153895) (lf 56628540153895)) (node (lf 1477224663142154308) (lf 837769591349788726) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 893035) (lf 828743704423596040) (lf 893035) (lf 893035))) (node (node (lf 7600842271574581133446) (lf 1116978477548142603) (lf 1044943977952362558) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 8486322014807327686684) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 102260353368122) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 1071957875511640072) (lf 2040055) (lf 2040055))) (node (node (lf 2214764553) (lf 837769595309211702) (lf 2214764553) (lf 2214764553)) (node (lf 136352328261814) (lf 864791188308672552) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 1026930672914759752) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490073) (lf 7453160227091591118868) (lf 3490073) (lf 3490073))) (node (node (lf 10805829783) (lf 1008911878707740736) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171377) (lf 100061329932340) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132901) (lf 9150639022727563657306) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 1044925283570057238) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3506553) (lf 127555698196516) (lf 1368199)) (node (lf 26940786647049) (lf 1117015862219309152) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 8043681236124437119030) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076833839) (lf 7231799291609604079624) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715081) (lf 9328836648) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 8633941003393546321948) (lf 3691421747) (lf 3691421747)) (node (lf 123159329751184) (lf 9150566947541339553850) (lf 123159329751184) (lf 123159329751184)) (node (lf 1007707) (lf 1044949471886704648) (lf 1007707) (lf 1007707))) (node (node (lf 102814874558611) (lf 1026920779927552054) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 1026922976333217832) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321435) (lf 8634103157169387765832) (lf 15101321435) (lf 15101321435)) (node (lf 3227941) (lf 6493974571253223391252) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293661) (lf 1008916277022687304) (lf 53330676293661) (lf 53330676293661)) (node (lf 6644392003) (lf 1116994970222805044) (lf 6644392003) (lf 6644392003)) (node (lf 131407277777123) (lf 675621316220600340) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342667) (lf 127555698081814) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 7453250302382673575962) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 126450682920971) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 123151745384500) (lf 15369543875) (lf 15369543875)) (node (lf 136904835916005) (lf 122058139721822) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 85771235426332) (lf 7674755355251759988778) (lf 1155085)) (node (lf 11476967565) (lf 837755296490520604) (lf 11476967565) (lf 11476967565)) (node (lf 51132458688581) (lf 8634058111277509328950) (lf 51132458688581) (lf 51132458688581)) (node (lf 1007735) (lf 7305631303900850290696) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 105557411659787) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 1053928081825906716) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907527) (lf 981890277923455040) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227907) (lf 828750301761896460) (lf 3227907) (lf 3227907))) (node (node (lf 10478164982626875817996) (lf 102263910219834) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11732417495893667069982) (lf 123151745384488) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 1053967664244621388) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 909828289731313684) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3359079) (lf 7305703374689027883040) (lf 1089541)) (node (lf 1351717) (lf 126453166162006) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1026943867054456884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245323) (lf 7231754255613330292744) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1302673) (lf 85770967367708) (lf 127556503666756) (lf 1302673)) (node (lf 4228259887) (lf 981870486713958428) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 8412580091001303466042) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 1044928581165465608) (lf 1728691) (lf 1728691))) (node (node (lf 3691241495) (lf 123154631229492) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 100059182432296) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961242) (lf 9150566950839874437184) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260685) (lf 127555697999884) (lf 3260685) (lf 3260685))) (node (node (lf 846764701413179532) (lf 1116994970222805003) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7084410014100092207262) (lf 1026943867054456872) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1876069) (lf 1053968763756265558) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 7305604289999667413014) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 7674755349754201849888) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 1117012562409111563) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 8633913996089433210934) (lf 128106595147973) (lf 128106595147973)) (node (lf 893005) (lf 7453151213295266594824) (lf 893005) (lf 893005))) (node (node (lf 3288473613) (lf 100064618266664) (lf 1044946177378304068) (lf 3288473613)) (node (lf 16040583343) (lf 7379535384781250838556) (lf 16040583343) (lf 16040583343)) (node (lf 5436465225) (lf 1035930175722324026) (lf 5436465225) (lf 5436465225)) (node (lf 2023607) (lf 7453367386077380771848) (lf 2023607) (lf 2023607))) (node (node (lf 153933775536136) (lf 864791188308672523) (lf 153933775536136) (lf 153933775536136)) (node (lf 16644571321) (lf 981884780365135912) (lf 16644571321) (lf 16644571321)) (node (lf 6510321741) (lf 1026930672914841672) (lf 6510321741) (lf 6510321741)) (node (lf 3326235) (lf 8781325800401094754324) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 1035933476472012864) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305118384) (lf 1035927976698888244) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1062977070778040484) (lf 8634112177562782056544) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3342661) (lf 1044926383081701398) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899282953) (lf 3375485) (lf 828755801064947750) (lf 4899282953)) (node (lf 1400875) (lf 1053967664244621323) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 8633977046484216512566) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 8191029983444245594120) (lf 16040943823) (lf 16040943823))) (node (node (lf 14027071633) (lf 125353654517800) (lf 14027071633) (lf 14027071633)) (node (lf 3959840803) (lf 8043681221830785957916) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 9150593969139103825978) (lf 6107619411) (lf 6107619411)) (node (lf 893021) (lf 5534689831825006821388) (lf 893021) (lf 893021))) (node (node (lf 120409073868947) (lf 1053942377691824182) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 900825483422728232) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070927) (lf 9150639012831959007304) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 7305631310497920057364) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293649) (lf 1035937874518523976) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235326147) (lf 981890277923356724) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777095) (lf 720658411603361814) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490125) (lf 7674728322658879438870) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 936849887898239002) (lf 1335429)) (node (lf 3422871587) (lf 136348502523980) (lf 3422871587) (lf 3422871587)) (node (lf 15369543813) (lf 136347495530548) (lf 15369543813) (lf 15369543813)) (node (lf 1117020816129425608) (lf 127556637384774) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000833945388945089052676) (lf 819740903148535836) (lf 1071957878195994672) (lf 81000833945388945089052676)) (node (lf 15906250893) (lf 85767678656540) (lf 15906250893) (lf 15906250893)) (node (lf 44535388872717) (lf 9150593966940080570422) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007715) (lf 1044923083607244808) (lf 1007715) (lf 1007715))) (node (node (lf 1220629) (lf 5100699655) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 8486484144393913319452) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12618104422856248672278) (lf 1053947873035124800) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326211) (lf 1044925282898968588) (lf 3326211) (lf 3326211))) (node (node (lf 88521223397517) (lf 1008908580172857402) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405471) (lf 136347495530536) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913024067) (lf 1117021358502264908) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 7305766418486741418004) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3359083) (lf 999900283084193824) (lf 4630585349)) (node (lf 55528088969221) (lf 136348502523990) (lf 55528088969221) (lf 55528088969221)) (node (lf 1035937878814244998) (lf 1035953265466703924) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407411962027) (lf 1044912088490803208) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433739) (lf 981870490002604060) (lf 127556637884486) (lf 1433739)) (node (lf 4228243495) (lf 1053928081825628188) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 900822185156345914) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 1044931879700398088) (lf 958517) (lf 958517))) (node (node (lf 819742003734659206) (lf 126450682724363) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 5100699688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 9150593972437638709312) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 5903633724897170210836) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 900825483422728203) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 1053967664244621352) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604253569890156580) (lf 8486511200076538052698) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309887) (lf 7231844335302459260950) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7231862348606289805445) (lf 3391859) (lf 7305658340891777351716) (lf 7231862348606289805445)) (node (lf 819750800901554310) (lf 1026943867054456843) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147913) (lf 864791189785149494) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941733) (lf 8781316786604770230280) (lf 1941733) (lf 1941733))) (node (node (lf 5435957257) (lf 102263909990440) (lf 8191291226307494019142) (lf 5435957257)) (node (lf 4362477609) (lf 8412553052910864777244) (lf 4362477609) (lf 4362477609)) (node (lf 6510223437) (lf 1008908577555529786) (lf 6510223437) (lf 6510223437)) (node (lf 206716307161204) (lf 7453376393276635529224) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 50031738724379) (lf 100060658843659) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909018) (lf 1053942375476805672) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034775) (lf 8265123239698251857992) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473693) (lf 828747003763834900) (lf 3473693) (lf 3473693))) (node (node (lf 14966841503) (lf 1116998268757737483) (lf 14966841503) (lf 14966841503)) (node (lf 869298094524989600) (lf 900822184887795764) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1892455) (lf 9150639028225121796196) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 7305703369191469744150) (lf 3293511) (lf 3293511)))) (node (node (node (lf 900799099506311300) (lf 3473789) (lf 8781442903887011250214) (lf 900799099506311300)) (node (lf 10994736874783047434250) (lf 1117018061242564708) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99740291179273090748661770) (lf 1008906378532192310) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1076488969238724782) (lf 828747002958528520) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1543675923) (lf 128652189450280) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 8633977032190565351452) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 8634112156672061128762) (lf 6107586579) (lf 6107586579)) (node (lf 16577847519) (lf 1044916486805815308) (lf 16577847519) (lf 16577847519))) (node (node (lf 8043618171440365453450) (lf 864793392096739386) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581245) (lf 1008911876090232872) (lf 1581245) (lf 1581245)) (node (lf 53332689952801) (lf 126450683002956) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457321) (lf 828752501322055700) (lf 3457321) (lf 3457321))) (node (node (lf 123708011454623) (lf 1117002668079775816) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 1053947873035026484) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 936831193717538838) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 7674737329858134196246) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 828752502127362080) (lf 1597575)) (node (lf 12013838499) (lf 119852807929867) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 126450683002932) (lf 56629748359235) (lf 56629748359235)) (node (lf 136355080077512) (lf 130857453969518) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 10537279629) (lf 837755296490422283) (lf 891817192172601406) (lf 10537279629)) (node (lf 1062952877965000868) (lf 1053928081825529884) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100344827939107644646129676) (lf 8634112154473037873206) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 1044925282630533128) (lf 811059) (lf 811059))) (node (node (lf 3557007381) (lf 9060401204) (lf 3557007381) (lf 3557007381)) (node (lf 101717107957927) (lf 8486511165991677591580) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040033) (lf 1026926274868330560) (lf 2040033) (lf 2040033)) (node (lf 3514795) (lf 828755799320117260) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186381) (lf 1026922978950807610) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575599) (lf 126450683002920) (lf 12953575599) (lf 12953575599)) (node (lf 15369789635) (lf 1053962166686400598) (lf 15369789635) (lf 15369789635)) (node (lf 3506487) (lf 7453376399873705295892) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483200005) (lf 3506539) (lf 7305793446681575456800) (lf 2483200005)) (node (lf 15369281699) (lf 1026940568519524363) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453701) (lf 1117019159478976564) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458493610) (lf 6051198663690790535176) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695879) (lf 1026906486276390940) (lf 127557308973136) (lf 1695879)) (node (lf 11879702695) (lf 819740899189112860) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 8412616119798322495546) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 909828288926007304) (lf 8121147447) (lf 8121147447))) (node (node (lf 819742003734659206) (lf 128652189450292) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 125351036878888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244874) (lf 9150639008433912496192) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326223) (lf 6493929535256949604372) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 105558888153099) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421857) (lf 837769590141796404) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474425509) (lf 8634103167064992415834) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 1044923084546768918) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3408249) (lf 7305703376888051138596) (lf 319495)) (node (lf 8486322024707295297670) (lf 1053965465221333003) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 8633941017687197483062) (lf 13490495625) (lf 13490495625)) (node (lf 7449960495) (lf 6124994647185017716744) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731940489) (lf 109960491499560) (lf 1044957173300052048) (lf 9731940489)) (node (lf 12953460911) (lf 864776896133988380) (lf 12953460911) (lf 12953460911)) (node (lf 123709085524113) (lf 8265123232001670463546) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130745) (lf 8781541966586139164680) (lf 16712130745) (lf 16712130745))) (node (node (lf 85232590957989897410068490) (lf 981884780365135883) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 102259682132008) (lf 105015911276715) (lf 105015911276715)) (node (lf 105784551419033653416149022) (lf 8412724213885960978504) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 7674539170375017906196) (lf 3211553) (lf 3211553))) (node (node (lf 6509830175) (lf 981894678989979720) (lf 6509830175) (lf 6509830175)) (node (lf 5033746499) (lf 1008908577555300404) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 675614719150833672) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490121) (lf 882806692101259286) (lf 3490121) (lf 3490121)))) (node (node (node (lf 106507) (lf 9060024331) (lf 909828290939273254) (lf 106507)) (node (lf 15771984035) (lf 1117019160485757030) (lf 15771984035) (lf 15771984035)) (node (lf 981897982089117834) (lf 981884780365398070) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202317522370608) (lf 7674539163777948139528) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 3422740499) (lf 100059182432263) (lf 3422740499) (lf 3422740499)) (node (lf 29140480991253) (lf 1008892084881031196) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 900825484362317888) (lf 14698569923) (lf 14698569923)) (node (lf 16510730462) (lf 6272586616372495335436) (lf 16510730462) (lf 16510730462))) (node (node (lf 18143888236557) (lf 900822184887795723) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 109956263641128) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600452128) (lf 1035947767908483148) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244331) (lf 828753600833699860) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454609) (lf 119855827861580) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505150531) (lf 981894675969933364) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941351) (lf 891797396467007514) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 1044949472826228758) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p38118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c142443580d210d209fc065027d01ee031807a8273019409c407780c601da87bc08921ed05ce044817282e302240b84177811205da21bc069086d10e60348438a2470fc4891480d80922032876c06721d91dee3bd8276a30301948c0520d8b5200b2905c0e10147021c0515209838e04f6032813ca40f0abc06c83b305b9473602180df223515762ae91cd072148160e58587040510ee034843aa4071b8429251b586e60daa3a6d1b50e99480607784e48f6f20443db476f8ede216c3d947e78f721f9a8a0c047228146a603f80cf007602523b8c00f23521dc28ffc2a523fb038c17151fb846a43fa8fcc1c7018d47de031804700ed47d6263860ca34b033c8bc40a98ac202a48d2880e8e771cec054511d808e44728f9c4ef220d47c607891ef897a031a8f6c719013147ae16182e2a3d303940d751e78fa21c8a8f2c05b010a1c548e951e390a61f1c3e283ba8fc721b43f151e181160af40634483811a120a8efc0ed0405121e0468486a3bb111426d51db8376020407e830d026947660188098a3af02cc17151d3894a016c1ef91d2a3ab016c8e9c44308551ce639c80a8a3a31c6404a47398e721c9c03851cf8b1613a239fc73f01511cd639a80a8a2f745ec12751cda39a02a242bc87310ae1a8a3c4c7270f11473639d87b590861ed28c1c00f0152460c386478390221e0a8c3c08b230d472e08191c88277019409d51c980ca075409c51c580ca040c8e247cd90b61f328e3c103026d47160e381388fb31ee43ec51c387820b8a38cc71901511cde39b80a8a30b0d4c054918502b1445605484db222a1cd28e0d1ad077546fe19183d2a31b086c8c651bd8e4e1cb213ac35304e946ee2a484ef0aae14ba8d9c0c1236546e60418274a36f09a43bb88648f4b21cc3d251b590861e028d9c0af05c546c607682e2a35f1fdc3dc8732886701a425d83e908651cc63c188110e6146b643087bea35709dc2388783001e46a640887128daf1b5c8d3c6f110be21cc4384777909e1dda8bbd17703e14696421873aa3470194081813aa34313ac2be480390e6200a3ddc60f0b9d1e8e3d1887d0f76467e16b83b490c3218c430473d8e7a02a28cec6b702820c0a89cc6b705d20c0a3bdc77b22720b728cdc1fd07a546661748300a32f1acc17483570f4621f442e86d6a32b12fc06342278d6e089a09bc06503a60c9409b422785d2089a3bec2770152460c3be513f808e44fa3a0c85b0edd1c9e42d8726826b017405487410269089e180822706ad464643e87a28e5721b439551038d461bc48818854a2ff1a8c8bf8822a31f020c02f8215232209dc3b687d790da1df23b5c1fd07ad1c6639a886b0e511c563ec80a90e321cfa385c76b0ee21c2c38a87230fae463a8c9c7390151463e8c780708fab216c3ea5191842a093a3c3c09505ba1cac436878680e7011403947418e82216c39c518f800e10aa8c6c2cb00ce0c8c12b518b90861d328c4c86b0ed51d2e436874aa30f087414247d190d61f428c2c74b230721b439b5177815245dc3ae4175811205d28c0c103026d45fe43e8854a2fb1c543b8483990e620e28bdc77101521c5439e41798112042c0bc517985ba02a43c2917790d61cd203cc06300f1213633f871d8e3a21328afc06907d210da22dc04908b521be43786f08f4302240bc47218e421e82113d15f0f45089611282270d6145d62a881e50af945ce35d86d4a2e3055c0c6516f90be1e3e439878e8e37218438d87bf076945b616883b4a2d71b042118514a2c71bc42bf916310e11c7e40e871f0f860eda8b4c2210059459e0f683b6a2cb1eec3ccc87d0f31458e4398816a2c3079c1db47918f220edc38d87bea2bf21f43c6515d8606449637891250f21456e0998314a2b30b9c123831290b321643514801900221f43a851578d8e1c028aac1110d611d1e38f8746a2a7202440f87aaa2a321f4400514f900221f442e47f990fa1fe28a6c7552297218c3c85149804e00a42d651478d8a04cc28b41e985b607a41dd47c9880a003c3e4886b0e11451636a857b09d72184431881889c3138405984eaa2870e641b4514180c603a4039513f80c611a403c513d820e049a888c3f1222144ee0938027048544e64358784a26f0dcc1b65135815e02cc2b947af90d61eba899c3770de944c605980c3040544be0348432a25b17a42f986b0a25702e405f802ca253193435a85bb224f1bc4413912590c621d2110c21f04421ac2891c069098210ca890c4cb018d447e0e58572a23b039c88dc06300e52036073807580c6117c03a420b90d62032103c0ad0176081a102c20b015e08122c4c589097a13a288cc2e30182081a88bc0ed079a0b8a88ac86b0fe1444e36386cd0c2d444604684c108fd443e04683eb221d116e03180eb08b601d2887c4b908fd443637883b510e221cc3de510b86f61bd2884c3790de9441e2a586e708e6192c882c52d0de22004881c87d10dd4406373864b08e618aa87fc6b30dae16d487ec85f104b21cc41250fb8dce152c2398532a1f3137426f80c68db31acc35e86d8a1ef044c0b950f58d561a9c3048603059a095a879c6b30d7e1b62878c4fb09fa00b2877c6e905da0dfc1aa50ed84460b1412f50eb8a921b9c2ab84ef0a5943a62698446a1cf193c2a78498a1cb091c13446d58d661b52871c4d509b2362a223c423088d) (ReplayFast.packedGroup 6 0x23043d3886106f627c437a862f0dfd27c635c89f0a543152c5074a2d810202142aa8567148a28b42778534950329e450786ef126e296c04080830a96154c52288c10ace13e42a0816b13462a044b4c35906b60df417687030d9e25a2540c08501061e9c3d48861106e18ac31686590d221bfc4f8c6c70daa2a020cfd2a1148a24dc52d819f0d721b1c54086d510be1f84507864f13e1379641b885493e3021403f849d09aa14744f8419f926e296c2b384f90a8214fc040807f01061c0c37f837d039e0b3c26286770c6a18bc31c8a0f0d621bd432783610222268c0b886e906b2067c3d68de50de14a8604080850a6613bc51649d186fa0eda49bd2bd13464ae446092af0dde4a840408083226624dc4e882e925360d6c8c88750a57b4a8495b52bb850218f295cd2a122154abe95092af0aa2442c46052afa5424abc4d192b786e61bd295ac6f10d1e1b52957d2af0dd202040418937256721bc174919106b54ac61b886f4a55f1adc49b52ad85020d9a955d0e7253d4aa64d18937254b0ba41ad52a1a54a191495092a9141e4a7e042807f253d4aa6322808501061fb49548a690ca629e4372862d0d162152954c645254e195453c52a7810a020c94952a1a54a1914042807f107e1fbc95052a58a9e283a951c86110754a86507929f89ae127294ec6fb06d14a6e040807f2533079c0c75297a376201494ac8610da94a4e2c9862ca523131433b528f810e0384063528d87d211348975235a46a0252945c35307214a260288242a50f1cac3e9442b8856479c03851ef839603bc8f74f338b4618ea798cf330bb63cc2942c04301454a0e1619281897e19da93fc0890ad6159c063801b02e549f60e6810b02e149ee29c90f6a4f3172422e8418a4ef04140e2819502e149d6068803d092e0262916c653245949ce0b88175022614fa938c72300e149be0e383c5041149b6232807aa4d7074c09c520d8b5648322fec5270ae517e62fc85fd0d6149a627c8544a4cf16b435852658d9e1bfa931c321065a49861fa83f30d61461604182b52309497e3b48712a4bb0f2c37a525b818a139a92cc7410499495e0e38138a4ab03c4171525389521cd2928c027024d493e1e386f4a49b19bc37f524b802a446a924c59d0b99491e2a48716a3f301948fc524581820802921c0f109c949061e282c1236148fe14b86f4a47b075c1d7523b86a606ec0ac4397872e031a8f8c2c103ae47c2890c1d7224148e62d18640a46f0f6c21452358e561d7a919c3db0e1948c619a83310d6144861679120a45f131c21c522d8b3a1902915c1d310f948a61f49227898e44ba8eac03101964752912c2e906a9488e24b8096a443117c03c521f897644ba90ec2210485486e370861e85330a6c14c86f4a4330fa489752178056106290ac58509d1484e3ae81f0a417482c1d752118aa60fba907c72700e1411e2539046a4170b3c37f42a187b610aa14ec2a10de60a728f6c64d0fd147963f884daa3bb0c948edc1d30279476632a82a2a3ab0254398827687df1bc43e283b687db0fbc1f686b0a34b06f439a51978a961fa28c7c0e722f7011488d513b90ea20742bd4787819e00ec3c3511981de138a873c7ef10e921f6081813890f710f4292433f809606849054337866e1aa419f477b85561dea3c3c07f0f0d21e603f91a490ef01fc8f6487380be45ea438c6bf232d21b625691e48e1701843854275810609d2435c0d723b9218e15b91da90b7014489d485981da4462427c4a723a9211603f91d890870acc8c742278dd2089a038c05b00e118ae372862a8c5b1b9431646298dca18a2313c6e50c4d14d637385348a631b9c298452d8dce14b22dbc6b50b6d16e635a85b882b302040ac424d80be093204cc07f013109de041827682b702040ad415f8102057a215c0610855025603f809488ef021423b442980c210a2217c061085d10b6030842c82bb02040ae425180be0942127c05f049d11d60428474812f01fc04b409b80fe026a41ec4d721cd0c1635b830486071adc18143078d6e0c1a180c6b706010d5637483548a671b9c299452f8dce14ba1aec6e906b90d6e374835a86b31ba41ac43578dd20d5a36dc6b30db516ee35a85ba8b671ad42d945b58d6a16d2039c06500e520ce4318858904f218c41947fd90c61ff23edc8630fb51e76431879c8eeb218c3ba474590c61d1240fc863104d1fa643988708fc321cc3f4475390e61d4a387c85b0e1d1d9e42d87668e6b21ac39a470990d61c223e3c86b0fc11f163e387c48f5b1f1c3d647978f8e1e5a3bcc7c70ef11d6e3e3875a8e931f1c3a4481d903e2072404c81f10111ffe40f87fe8fdf207c3f747df903e1f7a3acc81f0eb120de427883c906b213c41a47ed909e1fb23eec84f0fb920a642788288d4721f4351482f90fa20da409c87d105d1ee63dc884490231ee440947f78f721fda3e7c7b90f9d1da64088768901f210c407476190861d82386c86d0e191f2e43687ca8de321ec378487590f21bc2438c8710de1215643b86f08e2f21d437846a390aa1a8a007c717001d1c4e389800e8e231c44007470f8e1e003a386c70d001d1c26384800ea3331adc8cc51bb8dce46ea89ec05122791626077858888ff023423f425780ce095a240c08d09011216046848484bf019c12f425b80ce096a12cc06704b10976033825c850b)) (q (ReplayFast.packedGroup 6 0x24e62cd9358894321543f684a09217153c873883c91e7196c2ca8626882b103420a802c91df02340459238911f223c47793410d8e23ca482c2d10cfd23f635b895291ef3a8483d844120f923ce37185210c3523be05b868106ee223c05c808d010e022c4778619245a195c33b82a3054a0b4411780b70046095c4798a8312ea23f454482470cb6421a479c9650daa217c432878f0eee4664482893921ca2332477c377111e0234043808b131e242c479922d0caa190447782a3054a18fc2c7864d05a208bc32c867f133e16d2479c8f3017202dc47b86770cb64312485c96506ee223c05c80b7011a022c485908d21761b5442f8825129619dc53d86232189252e0468087011648b432a864114d60a942c7864d045e16d2485c0b70046095c1bb888f01720234045894b121619dc9168f150c9a259a485c0b70046095c4a5890b21893c56485808d010e022c916865512ce0a8c15282d1045e19fc980899f903e212a485c08d0116196432d890b12dd263e05b802304ae223c541897511fa252e12390849217195431f48d78d921b8a340c377111e0234043808b1216252c14e82a505a2191432a865711ae26244d5899f0b2608d42da90631e2a416c412848d0c462124340494b92964d7c046808b26c2267c91689ab0dca191c4c788e71361269608b8304931f223c9b0899f017202ac012851f1332263c9b186150c1e2604274912f134a136421190b2a6c71b1c37153618026008c2d78242a6bf4d844cc8471114215349af53618a924d7e9a38994a6bb15542bf535b8ff2145a9acc6110b994d5e361859522054d561be8700a6a7135433e53518b221ad4881534f811a02242a1534da5e615f29a5c6b30dd21b5a9a4c5730e093bc67b48f5702fe3bc29a1c85f267f1e3c89c51259eb20c0a7b5c6450de93d9e32c87009ecb191c4684f43810e022c151829d0cae4cba79dc5b51ddf20a43c94a2785ce047c181496b85ce0c0a45bc087011206b2238c379010e022445b446f88de11c48c149658d7e1aec4b54953a24a4662494c85f12471e3c8cc48e78d7e234635986d6911f223c1a548bb811a02242b38542916f07f40d5488f911e0de437a801300464d0c32b8242916711cc313489b8b2616d244ac4730a59223e99f8895111e226c08f89049137004c055911b268e047c48588cd1252055c44d81331245226e0448e5900de148448a488f802602ac88d889b116e223a44ac0210026049c99f808b0112234444d88a1112a0bb4181878d0f3222cc1768f66916f4d1c45b80b9016a148428f88a9116615cc45d806f0266155c73748d191a200840098127016e008c12b80ab22364cfc043808911ce235c4c781331e7638e47778265079a3cfa473c8d10042004c09380b70046095c055911b267e02d4043808b01123d0c099851f0406254c7b288e692a7079451348d19296241446882e906061e543a3895303ca147c4b24953829e01bc29089529e874d2477783c31e853d9e362813326920c527b2cf651c7a3cdc18682651ed60f047b34eef9e6a3bbc0bf8f36a6933cf41a98f34a2b71b148ad5347811a02249345345810e02240d5534386f2021c0458089053a0f340d553418cae44ca99fc0b5004204fa99ec5550a5d179e2f386b0a677215499cc71d0cf94cde4268854a66b215441485b2a66720dc3145331854602dc05582e2a65f004c0118242a00737943144a0d811a022c323864f0c9a28549168a0c9e071ba43f44a718c9a191c5384ef39de63c0a788c6bf26553bce7798f6b03063c42781cf0320054cb632788749eb31e5c7ac532b862a4ca636a872110d14c9e174915ca64b0b443415323904a1fa434b85b49eb321a436a4f039eb2061c7814ef382fa05fc77947158e2a10a2990c2c504460962115c6910d3a1452114c22904561ac298fc08305561cf298ec21b04b14c6e1bd80a2a63302bc273531781e2139a384c05f041e1c2298ac085095e1cd2989c2b70386464a11dc263041e08ea988c0ed261f0724063530d8a82443a985c0ed2613072c0635307899210e2982c1c905820f141d753039e5e00e47c953018c9a4b7297fd0fd0da94bf633f92fb8e3a219218cc5910b2a326a188c3110d2a0c6297cc031091a025a97bc52b08e94bd68de8094a5e7207443a52f182221e82977c70d0e494bb602a802ca5d71694974c6d10d614b9e155821104ed4b960e6810b027d4b5626092d4a5c7073c1b182c7075d4b868a587bea5bf0e4c1798366a5bb16442da52db9026208a96cc10502e14b5e07284e6a5ab0fc421a52d38cae1bd2968c81f10754b3e42a871d0d0d4b36173879706014b2e2a4857ca593192495352c789f21422962c16b03594b0e3f08816a583215441b862c8f4f1e9c8a59138a57f0a0489b52bd8aaa150295cc59d0c754abe0fe83d0a5531d6443a52a1902e15ea94dc16b0a812a060f6858294f3135c327849c94d304942844a5b8b42167c0164a458aa24a6a516c4f90a7d283e0b589f189f215024d1c6a70a7d067e0cf880b0f5a201c41b89f114f2191c9538a690cae268a4f8c19f10161eb432a89a38dea02040418373255125a604280830c8e18aa49bd1ad076d23060fd81f5018d067e49b8a5b145a0204041819f254229145078553118213e42a0816b134625a40cf893714b628b454092a1148a283c27c853f0aa6) (q (ReplayFast.packedGroup 6 0x1b8400584230a1a144c10c83e1020202140408e4f1c7610be29d938487c3018c0338e41017a02b415b82ad1c92470c722410183661cf48be81008433018c72386e11bba019c7208ddb041e086407f8e3f104621742e485b70daa29ca080c13304a103fe10c82170d45002e0318ddd00ce39040328e391bb601644448a3706160f8415b830d232604d43ea800b01fe040421785dd282f1764a0c43e180c6505c72b430b8bb60ae48c987d5085e002c1f183e1026a0c3c18594198daa1a8c42e54178dfa3922a0ac5752805504e12388faa80f501c37a54118b2619242da540f8b36173a9e1d3c31d51503646281e713a9502e30f861d0b36174aa04c6570c3d04ae15680590e7a45f4095824ca80f049ca02c379069d500e21e9401801a14929ffc5910b65182e3c783068c0f182c3528606a7fb02ec0568208a7f73f7c0a29030a7f342cc9fbc44121554e7e2e4939ea7eb051481f53f380d201947dc81431edd4fc6033806900c63a9415c82b71dbe1bf476453bf87020d529d5c85f274f1e3c18053a5846a46629a1d3430db54e262e2841893b302ec056820927a5003605d80ad00c64e9c4f7800d0dc227641049389088610fc75d850727a54e2637093aca1b74f9c75e49cf8f2244e246cc0631d8910ae0318e54801b02ec4f780ad0412019c46c90db001a05140a18521136a24447ba850711ba4e94183878f0f7a4e241dd400d91b202ec4f780ad0412273c0328fbe800b0034002842aa1b702ec4f780ad04124fbc46c89ef139f14849de48d9817627bc0568209274e01a4033806521b61b1c4e793ef27564f1409993bf11b2182430586ad0dfa0d029e2c06500c639c24e7c06900ca110c7fd88f1828a413246cc0bb015a082403488d9139e238c47893c5084641324e7c0bb015a082403793ef03da4eac4e78a58a7df018c74b49cf80d2018c9f748d980d2018c46c89bd139e01bc9f7c4231db94e961178235274a27aa9e0c37527811f2e3e58724a7db11147f653eb80c63aea9f4c06927d2110c2228f9aa7d301a40318e4d087e392a9e9c06500c64f4a4f7c9ef0dc24e6c4f786e1274e4fa44ec8443088a01a40328fe1214e050c2838f8c93b314849d389e309ae27629f4c52113de4fa44a893eb13b54fa64f786e1274e13649f453eb82661b8403280631cc54fa64b08a2300ca018c0998e62825704bc0959182a7cf110c22290a6a75319349a649efa0e614844f750738d960d0c37149efa74e019403189ef26c64ee42218e71275201949dc844300c639c421f8ed500ce3aa436f8011003a41cc9d182431d3e141c1308e551d6e05041e68e96a0e7018c9dc8067088641cc75453b980d2018c76e806900ca01bc9dc8ffaa1b701a403190db276f110c77449ef92a201949db806713de3f3a9f2d2d3048527be48880650022007446e824713de1b249d189eb048608d47e348cf861a233a9f1c78f0f7a4f6e16b83baa0e713649ed505780d2019c0318ea520ae099c83953e1846a4f7e98093dd9dde0c02202c3db08094f6e4b0824714b14f664b08a59048e23aa9ebca2b12b2091c47153d3a7a24f4c723806500c64f560a08e62a7a701949e880631d154f469e88145028e3d029e8cf6902863ed29e7ce6d028239429e6c1431fc54f2e05d80ad279308241bc8202a78f01940318e6f1d2a050472953c591d607b446c53c384c23ada9e0c16b03514efe4b081ed12994ef64f181ed13694eee0a281471e914ebe8a58818a757288c0f689bca74f4e9c37080650a424ebc1a193ab27764ea47ff53bb8a424e729dcc34327514eae9d386e10a424ebc1a186c7017e02b427493aaa76f04cc4ed53ab80c6004400e93ab04864e8c773806700de25444f7824721114ebe05f80ad276e13a403393ab27724224132909b05264eba9dcc0631dcd4ede05d80ad041223ac46c81ed273a414a9dac0bd015a0b8a9d9c39906e20f4a9d8c06700ca0e941798340a757019c0318ee72112098c83653a78d8e019c03280630dc64eac23193a6a75f0a5437a53ad80d201940318fe11d7a051481953ab817e02b4033806500c613a49d3cfe321023b049d3939b27520994131909320ca0a5489953a991c604cc467505d84ca098c82e53a7817602b4104806500c63f8c760814520694e9632b85d4a74701a403393a18b361822848c26521214e7e008801d04854e7605f80ad09d14e6e0338065073a0cda9ccc46900f54e5e00b825690e70ab4439470b8e16093a9cad165076d4e4e179939186e60da29c7c1cd02714e3626d920f0fe94dc60219370a4430124910538b894a12243f2c475080a1f343f24435899210d29c4c26520514e1e06180b304114e161f5847ea70703e40c1815aa7031b3c380537f8a721e829bec22504ad4dee1ba86f4a6f3070c15d8390a6ef01740e0873ca6eb0fe4358537383364b629b8c0df00ed4dbe20b80510ba54db60f6936b926e1b6a9b4c19d25b14d9e1bd9365835606bc08287a0a6c3131431a83f909014d7e460858ca6b3215441b8626a5bf20dc403523982a20d5a8cdc37125bd45be42f88250b65439e2c985951b192006400818ea1cb1b3437f498f8ca2263a78ac04500f129ee2c985b294d71b3c1ce8702931f10042d9497592ea20a42da86910d3e1b548b7830492eb1e4c432830512cf1a5436a49658de6466a4a5c28d2459) (ReplayFast.packedGroup 6 0x10ac2378862947b01a40318e8d1d2610fc747486380d2018c76e88119daa10fc773446f801637b20d1ce35087e38ba005c42b09c6002c05e806900ca018c02c846f147a3a8c0d18ecd1d1e39a4726858b03823b6419f84a91c6200f40688497222e204475941a3887a018c4318e4b1d1a068c28f94091da9218e431858b087a1cf62aa873c90c710fc2598575017a018c02c886311e23a4c0e08511067e38d488b8eb5150a01fc15680cf0e7d3a8e51e842b09c601a40318ebd1d763a2c21f858b1d8128f6005855503b210f439e48f180ca018c733843f1cd9218e03193e91ca11cf61f0858c88df10ac271843d00d2019c0318ea51d4610fc1f08ea688571cf4034886311e210ac2c58a3d1ed211bc7c64f6980d2006c0088f691f4a1bd4093851f28093da67b4806900ca3de60a28f449ed31b8400d8011280d28f6034846f1edd10ae21588f190c628f4222873d00d242cc47890d88347068c37a48f18dc244cc1a7486390c628f422284e3087a02fc056806909ca4fe2431ca3d088a1cf421e806900ca218c7fd90d91c9223c2431c43d10c539262c5939c947b1cf4271800b087a01a48538f9b147a43343708e491ed240fc0d194090de93da62aa81d90b19392603490cd1bdb1b8443d4a3d887a02fc0568a3d09d137ae2cd85cc947b138c39e806900ca3fb42c593f49113219436d473d887a138c2208443017e02b4032873d09ca3fba39ec06f147a002a271c43d017e02b4032873d0a0e22246f584431e9a3eac271858b028a3dd26f5c0630a0e3952444ce490dc210f4283800b0e7a12cc05f80ad00ce019402c8f69088613947a48f831bda37ac0e0851113f2222451b86db00da193c432830b26713da603185070e7a002c0328e390a2227e421e80bf015a018c27284d51ca13d063e283b49deb1b6c51b4ed7a8123b2692793b490230ab443b473d9c92002c03485b70a0e3e8426c806900c639347d28ed70dc201947a281c10952035c0338f81087a016439e8ec923261d0430f85c91ef2098c1078145049a3dbc184830d06920f0c7cb473d80d2018c72680651e8a1cf4293806900c6393476b80651e8a070425480d700b23bd48c9873f0e8220447a0855e83330f240cc82009e8301a40318e4d1f4a01947a280671f02007c008927900de04cc7bc820f04993bd60568069002201fc0408ef51eb63b7e0cb80a29daf019c0348f81055a0adc7c58f9707824ed2764c0bf00d202149c28f9e9d5b02ec00d87a106ea05ca74ec797060d3926724843d017e02b42838e9d239e3da274ec0651e82018c0a28e469c9301a403185071c8e3e342218f90950b20442b14a3d8a22238a511c5111445249677785ba91570b44132905688434e2437a41a3803600440d18126826b0ab41078877013210843968741049d04067ac896a801710f41f08e490016018c08081351dca10fc2838ed2826b002c7248101087a04d421f80631156141c75d48ab80c611bc2838ed510c71b84a04446f8dea006c008837b024d04d60058e4900c6006c0088ec11dce1b84a0394030ace04d2201c655090108ae0b582f306d104d672480630016500c7608ee70a0e3b4437085871d26019473680bf003e11fc7708135080627e411581330d9e2552201c063017e007c23f8ee1010a019473681b300ce3a9c02c84010806124471a819b052e39fc75a829b0cae03f415680d91d3a28f4107846e8457285c4fc891902661af44aa86d52762217c99f8984826b02f405d80ad00c6004493f80a31cfe38d40bf849111550406724806900c63b6409a8f9d1c92018c0348ebd1dba1b84a018edb0b0e3a3c06d80671d4a019473480bb00b2006c9f88863111629344a0813309de25c436793b10f4226b473e913905d21e4c3c6883723221fe4115916b14fe249432c84ab0e0204041be821506a9249603480631dbe1bf43358ec9150a0d4c323862890c71af436a885f10ba1e3c3fc851509de2494099913912ba2644187c6cf276104d6724806300d23af476e86e1146e3e74724806300d23af476e86e128063b6c0338ea500ca39a409a8309061e0c3436a8ec910be1e3c48f834922720e644c5413580c601a42c38e8f01b6019473481b310c63b24031806900ca39a405d801b27e21bf437d888912b23b7c9d884ab0f4204d407e8e7c90c7018c03485871d1e036c0338ea500ca39a405e80bb003600741be895927021b3c9d8898b0f4239f44318353094a3ab476b863905093e76724806300d2500c2b38eda9c93500c03480651c9211142208f9d21ae3fdc2c3814520913e7603480650b0a162c7fc8145209539260058e4928053dee7ac91389c93141c03480651c92110c8658fed0b0e4fd2724ce4921a23fbc2c38145208139262c2858b1fe205148214e3d846a24b26edc6950605177642f878f12d5002e6ed800b00d2018c72694150bb9376e005806900c639347d180651e8a161c39ec1451edd16de21e83e0885710f49ce400b887a02fc056800b088610ac7d592151f5910ae0059415087a10ac9ce8441088616dc7ce45dd80de23aa2dbc5b7273e3dea2dbc0671f06098c475442b887a002c2218065085616142c393bb1ee110ae7d483e1817e02b427242198b9238fa005c0631ca610f4a00806300ce39040328e391c8e02fc02c85871c7a06cc2c28e5127d210ac253843f01b6)))) (q (q (ReplayFast.packedGroup 6 0x38be1cc87009c570e749c04e29857e0972713c027002a090a712c21b04b5388e32685b29bdb4a8c36a4de38b3a194c2e74de18d0e4bec36d4a3d81aa0012385c4c5059218e433b4005800a1c2a4f7c6470c9e19346c748f188863a92471c99f0cfd21fe089937e849b083c15b824c90f7037c942487383a24b62408c54d22e11d9e2d3802c8e830f7424484748e7b17bc21a45cb81ce4e622dbd265075d04de085813688430a0414f438b8dd20e2a20fc08101fa06e48c1441d87b6129c24b803d24ea21dc39681310faa10a21f0d13304010f2603d807901660064897423b8ca216ca0d1c6bb0b2245bc36a4199817602b40ca8202825f0b9c881400b8b6e002a07bc72b0129002e07b819900ca018c9e2823b025e002c9cf8e5c8017019407b8063033239b421e876704764f14370800b1dae398406e84a700ce397c02c803f041e098447d887f11c60ab4211841d0d7a21cc12786d50eda2174433870d0ff21d1c07d814d036e145a0ccc43d047603dc09780650ece002c08b803308863ffc0cc93bb1f7506663708065003e00449cf8fc51c963f649c480d500ca019c7e68263017602b437a83c9040238d40bd87411df904be03288f10882110c7f740f78016050c07b800b0ece08ec08b8141025e018c28484f9033228f42c383e1087e3b4c2888a1d087e02fc0568063003e00444fc847f1d9e123429581a31dbe39ea1f0c587017e02ec031801f00363b947688511143a27e423f8ee10a56124473f81a3032e05ca0ccc43d00c6162c2c2873d1d2904be43d843d00c61b8440884cd033103de0058141001603dc1f0800b028610f43b3812f1c921b8407b83fd0476018c22587dd10ca107c2c38ee50a223bd220fc01f00224f2c21043e1887a018c0a183e11d2504be07b843d001604bc0a1819886171504243419980c63b9c7248e96825f0504005412b8c9a19f207bc00b028208ec221843d0ece03dc095920327dd04ae00f801127964b4c20c40f781ee08ec095812e826b171430f412b8b0e10f411d84430016018c00f80110832147c09a8e37273e04ac01f8e26826b37b40fe86571c6904ae21e801f0022140c20c87670476129c221806700c64e7c2e281990dea14fc09a83c91d5a38d47118e331c52389c715808103720f7c107826101ba04aa097c43d088602b4031801f00224fbc71284190146171488540f78476110c00580f70ece018c01c80d10616107c2e593ef1d22123403180671d0e10f402c801f002210642e285c91d0a04bc7648e888b97147c21e801f0022161c20c85cb0b8a38ba2e5c44300c63b8c9db848d0a2227e220fc43d003e004420f93fd27960f3437a841901a2110c033806300b217142e58ea91dc63adc74f848d025d107e221843d003e00449f786e10832171420f8de086170c2c4f74de1802210f400f8419011e4fbc2e48ecc883f16bc03f844300ce018c9e58e8727de172409a8e851d12083c1568261047a1d948c48709083e093a185c23b01a201fc2538443017e019c0318059003e15d428f8eb527de3aa46f08de30b0e4edc0e08511146e0c2c776847f0902149c31c855f1d5e203c159873a9d6b1d9c281843d1d6a161c0ccc01f017e02ec0568011083211fc2e2854103321bd275ac01f017e3ad423f4ecd9dae0a9a75ac4cd1d4f159c2c64135a49e0d3a097c20f055a098404c81350e5a04bc92c4e31a5e6160a4f7c4d509b2280a46cc53b02e522ae8dc8783263d1e1e1dd85830ed320743e147678016045c9e98063047610f403287671cc6110c72493cc8ecf002c08b93d3047610f405d80ad00c6050c3b487670a223b0c2c3820913de14923b4c0630016045c9e9823b087a4fac21f8e491d811d9e0058143022e4f4c21e80bb015a23643b389d904020dec37a85c50a3e187a3b3c00b028610f446c801f00221da420c85c50ecd1da6005811727a607f4457811f123d1d9e005811727a64f2c37a44cf8ed208f2215d1ad0db508ee215800b00ca01a411d81431fc108ee21e8ea7001610ac7188e4b006601a40328e491d6a1b849cf88ab028601b47fb8fd71f863b347f5823b1df637b4267819701f23eba11dc06500d2019c0a18fcb006602b402c807f0e8205ec08f920504763fe43b384a926251d0610782ad0f0e02541d8872d0e8209341848348899f019403480671f960ab421e8e491fee01646f681971db23ebc8c580810376133c39d4ed980ca01a40338fcb055a02fc02c817b032e3ebc04081bb2476056c7e98527270a3fd414884a522f20ec471a4ecd80ca01a40338fcb273e3f0c10782ad0dc202ec056801f00220f0c7668201061205ec126876d0e56025477d93891c693b361e183489d6b050c03480651ff53a9e215800b1c623a9c0a1806900ca4fb47fb4ea7887a3922752d0cd088a4362751c6570831392e1e693b49c6b02ec0568201034a1bd2718c00b085638c408b93f29c63002c0a3842a915722ac034905704c6417a6f6c0ad0022028a431c187019a025a215c06300d216dc215800b00ca39a475e843d003e00440a08e8f0a3e37b437a86570832187c4314e2f8dea37b61e4834e89c70ff4963446f8d561422215c06300d2002c75e806300d20194734843d017602b429286e102823a3c9dc8208801710f405f80ad001613a421584e300d2018c2378ebd1d7610fc760446f89c6) (q (ReplayFast.packedGroup 6 0x529e2a7854918e952961648700a9470e6438154a190de454487d549f89ae153c89d549d87d61202a4dc2f90b421ac2a4cc557253e43aaa4bc1171bb552560fc83d289db13b43509284a927182430284c9225d524608b9124a50b4a14284548f9916152c63b548d82a214caa45c2f3074a0da2a44c26f290f0bcc1d28366a90b1afc36b54838fd21ef41dd54818cb219faa3fc5510a9e2c123fdc78f0ff551f63fe9146a8f70fac24254798ffa2012a17c4c5280d3f0e1b88fc3285d376e6ed868f0d364492a3bd0ff10be4e9e34f93a6a8eb1a549ee5473822e445e88b86daa8e3153c2a48d80a8df07940c647558d6e1d543ad914b0de21a6c181546d9dde4b727e9c5511fa551ae2a785491af951a62ca8dd4a8cf519c2a585491b15519e6dd854f1b0551961a583d0a8c71b442d386b0a8c337042a48dcca8bf517c6dd854d1645517e2a48551163551768758dac984b303c2a58c24a8b701bc0a75459a8b22ac42a68c24a8b315242a88aae9bb71acc6ed545789a615eaa2ad4551a22152c69354558a92153c68754539b0a152c6da54518a922a62a27c6ad06cd28ce173811f14660642a26c3fd25fd512e0298418a893153c58f47eb87fa1faaa23d445160e153c59154458aa615446c55441a882153c2a88b00a887154c54d54419b0a154c58e543fa87e303c2a98ab0a87f153c2a88aaaa87b13e4a1dc05500a21422a1cc6b7259950de17986cb0d611c6e38d86d4a86b0bcc1b752ff8c924bfc53d5433a24e29eaa18c797286150661739418a8631a541804fed9fda189aa17c3991d0d50962119424a85b05b41d4854128571a9c3815429a546189aa12d4250da9509e409885ca84b219441a85dea84707644e854218b221aec87f541f85ce1b0c351541d8d762f3a8b6c37d22d9506e7778306a82b07b4718453d8a7a1ac29c5d38b21e5501e36386fea80b1bfc32c8626a8070b9c1804e9186ea3a429bac3f726e93a7674e86f0a59b4b343785401898a031a9fcc37105e60e4c1b453f58d4e1502026c04d01454fce17393eaa7e3079c1f753ef85a20a7a9f6c0e501454fae1178300a7d308d496e53cd8d523b3a9e2c4b909014ee632881a2a76f0e949dac6cf0e051b5e35b86d6a76319449a6539f87e213042404e879d0e1c0a9cec1c503920daa9c7d13706ce073c0b9538da24e16d29c5c2e727554d6637285930c924d629bfc6c90c194ce689c830305ce313298fd1170da94c6e0f28e30a627079457144eb8afa13ac36a53118c9a068a979c105024d4b0635986b518754ae61bf893693eb002c4fa52b3801626d2953c6b30d6e2502950c6bd0dad1da63b483baa53f200c95052938c9a3e82945c1ad250b045c18151c1a3821b5293fc649252549ee1fc8486a4f3133433e526f8d9a166c30652598dd21adc9935215898a0b2490a523b8d9a1832911c60f27414856142802b090d37b635d8ded11e5480e19d91c3839a042c0b95189845e174a8c2c81d0b0545f69d586da9f870e647e14ddb8fd21c5c42f914b1bb61b528a1c60f0b36450a6f5c60f1bd545c641c88490cf945be3708e8aa2d7164c71951438d92180a215c42b0775445e305885ea2074b841dd4815a2a2205286bc019048525d611a8974a1a3007405e8284a1970b8415350a78182082282fc58320af13ac36d467b903a1f142c1867b0775410621185de9ff320cc41d862c9fef1ef48b04ff58b26215a2eec5dd21e524de49b90f29fe309042e94fed8d3e0c0a7f5c1c5018d3f6611783069223002c4884fa98d6a3ea27e9c1e703193f1611182c505093f0e38287030d9a1c2a7d7c6c70e053ea637286491f513eb637492b29f53164c9604fa38c9a375a7d0d1a70db529b6323864d14d93e7e37486e517c93e763238c389f37079c7184f9781ae4e327c6c05524f13e2e0dd91848ef7020c3bd48718dd221c27c1c0e700f53e061ee938a92eb19344ba4f69856a4a2a436c0d710d938ce3268e329dfb1ab49c848f1899a23c2210c65508413bee076926e9deb00ec04c4ee581a2488a76cc2c126213b5e327929e84eb0ad413a4741894a1d0246cc1d111b1218e01c88629da7042c9c748f38c8e23ca768c0e52635211606588449d9f0dc48a14ecd8ca64ae243fc1d110fd3b260e8927a940315242a78a009d6b154c5024eaf89063ab624084f907d61422752c16b0a853a460b585410d5e0db273dc08101064a9272ec4cb0592031a523c4c7251928ce8a6830291c3135c2bd47eb822e1422315c085146643ac523449d927a18ac24e8e5d0c8a238494f87ed0fd6207c73d4e898d6e1ba442a4e7b8d6e191442a86971cf53a1e35483669d0b1c141e98659264939ee31586450caa397c71988f4893b24f431588e10c8a147428f8655010a01fc4f98a8709aa127436d88610fd5397e32b865514dd397632a8a5e9bcb07f42c6462b8c8a238435b808501063794953862b11e618b432c819f0d3a439432b85550dca215488387ed147e4a7c2b38a569c97183c37186050c060b2c19184c7251a1744724c21b04ad379632286e50d6e3792470c6571416191432a8a13254e164c41d881f1c66238271ac2f3067138ce11a85b4927b38cc32a893c9c6738cc41d881f1c6a250c32286571266246c2c985b3080214844894e358caa24f4719883b10c21b5435e89209c67191495386571265) (ReplayFast.packedGroup 6 0xefcb045611a562313c5e8960f85d2583608f9124ac1307f45648399189e582435c86c71946582c2a98c7aac171ba437a864511a158260fe8ac90732313c374896d12de07fcb01856b03ee1bfc33984c5193e49cc2a18c8f0a9a147c37a8c871946191436088d0ac0f0f3cb02c2c32615580e1d0839f018d58061cf870105862592a58c371296157fe0f385510af957f6323864f1b2d57ee143836aa197027c86555f9809201e2a63c089011a1512612d4c7184957de2cf840f0b9939860a381411cc117fe2ff86b0abeb0de40fe81aeabe71b4430454cba97a532aaf8c54f254157be27c84fd0f41532ea65802cabdb168411f85cea14f02c485355eb838a1e829eac02d02ce53129e8c54f166d391e9e88e8b27aa391aa4cc549293157a620784fb0a11579eaf38cdf0a96332aaf3c5490a9e3322af2c08901160db2af0c08d2bc156a60eb836882d305a4ad442bd857a0b0c31e4ee5807a3b92af1c1cf0f4156166d095851b6557861f5802cabbf0b1c14243f787ee11fa935c33d24d60ce2831c6af0d5a418a0b0c2cb04b104560b081a9038e0452895c50102d244acaeed4f10a8944ae29f8541090205a489555db82ca1502a65c12302ce532a46ec00b20ba2372aecc6d12b9a1ac2ae2c54f28294176ae28e9920ba4152aebc33d021f043c35855cd85ea575aae2d5cd2b89575e17b802cabab002c46e55d3859a0962adbd5b7295d57462698582ab9f155429f55cd84ce098475055cb9d8a4254ae4c2652109571e35783389f5b1adc7d6444789aa111aae2d07120ba3ac2ae1c2fd07d9570636595b8ab7f041c08486b0ab7b0d1437155bb8c1e1b2430455b985ee0ce2adbc1cb035156d60e881aaab670ba41738c4a8f231e448cc55b189aa569aad7cbb5048e3742ad6c09f035556ae46080c7013e4d9aad4c5010a81569e32792ceab4b0d3ca6d55a3848e2efaad0c64f11a1567e16b9336ab3b2fe416b8b44ab371954885439786f6521a1cac395072d566632a9132ab2f4a6c752959589fe1202ac9c9250601564667f813318a5563e6a4854b1ab556365f4958b8b26263aac4c16b0a8941a66ca84731b89418e1fd94bca0b7416c834862320c5561e2c98626ab0b11cc6bc55838a965212ac0c5672535410632d9040aa17542c437557f86ea0ea40b18368aafb3f7c3708ff2a94b0e9ca528366a5bf4b7c87d52a18d664a82abdc1d9011e06baabcc1331be555de172915caaeb189c96f8530a7bb19249ee55738a963622a50c6e50a965282a3ad4750b691d9e2d28766aae305ac1b4556f8aaa1c12ab6d547237555ae0ec9464911322242da535ba6b62172a26d44d0a1153be2aa94ee8b73207c8a583070602045c34f85b90a1155a60f681331f69559e8a88530aacb46bc26d55638f8e1ca2444c8291111226e44d86da91570aac45554198d7e5062ab0c26f0cb218a2aafc6b52525226e87e889aa53f13bc2ab84d708e64a7a8d6c3b7235a1b62aaed50b0f19556ea4a80c68ff70c0c3fd8516aab301bc136555782c655422afc73b101e157a471c64905ae238c44d5511905a20943e28849076a544433f55558a423002aa9cb8f0a962e92aa8cfaf2a5e15caaa7c6730c3555361a29362aa97207c98055498c8a4dea419c2e70d8a20caaa3c15103511f7e3ef882aaa8b135c71845b987fa16e2aa1c5930c51550611a9540a8671b94a195541a8063bbc44d53dda7ba226aa9fc7172296207c180869f0b69478e8f18686aa7b1d24410553b8fd20df4424948122ad54e637386e51b7d54de0f69184aa6b039c0d7533390aa164c99952e1a2ce4b8418147438f1e1d0aa99c5950d86196ca98c2470bc154be8ab84cb1f5d54b62618572aa574b7c313526982d649a2961d2c3093154a62398498aa4f20ac3ef844aaa4b135424c5523859a4df2a12c6bd2849548626c8de0a52f1af494b4e4b8b36392aa8fc555280d547606282c92691546e16b8de0aa33132c2b95517821e04eaa8ac6cd0e01544e07782090186139aa88c65906fa455aa3cd47921d5543e97d8686a53f152494f852caa1b130c241550ba2a214baa84c1ed2699541e37386e51b01541640e8850aa071554a80c37d1f5d53fe02781aca9fb13bc2ab9146a9f711cc87d85310d3a15543138659280d53e626b8682a7d70b949f554f786460d9aa7ac47311e5211e2f088139026211aa79c6110c0953c62618480a80b1554a0254ef8cb21bfaa76c2cd04ad53ae173915c8ba3166c2e854e98aaa1c0aa73c2e7062953960f683ba82b303e40ac918b0e21538e37386e51b714ba62cd92e8a9c31a6c18054df85ce1afc18954258b2a196ca1254dda97a0d9aa6bc54929ad536e09c8336a9b3135c26c8bfaa9af46ec2ab929ea9ab120ca17c4c3285d505626b9414a9a7165432d8628a9a31b9c3728c2a978f1afc35e8bc6a99f30342ab8c0aa99b018c03480ad017e139c23554cb86ea52bc1b481c9035153263598fa0a98f153c2a48c0ca98b0da41b5808b2979530e044808b06d55306265911ea97f02ac05a8209268952f617c82fb005952ee2a586d6a973168411648e18a9e2382a5bc54f22b952d636a94b38d7e1af462b4a01940212728aec6b722b94f369e694a2a9630e641e854af835206b40708208a95b1b9c3728dc6a9571b9c3728c8ea56b21a495a54a98db621848be869b0e2d))) (q (ReplayFast.packedGroup 6 0x1964518910113f124d635c960a9193262c2ab89908bb31b3c36686a7253614fc2a086f502a23f2c382837d0bb221c4099894690e30ba41ab45d992b221c44c5438b8a9e1944950424d8bca3cdc35c86cd0d9e09344ac82e727ae4ca418b424d8d9a15544758557049a2324521424d91d6155c2ad8f370aaa179435983b10d72019403189350daa217443387990ff2207428c8423049a0b9c18b8f110bb2091c12594190dd21bb46ef9125071a00cc3d9872700e2051c06b8582849b1ae436786d510ba1fe428c842310be1e3c35983b112ba254484e838b0d7201942ed85d9049a1a8c37c8dfc8717019c0328fcf08c63f3426b8954849b019403185d90d4637d46ef83010716098c3b7824ca13b1b3c353869b05d2251c1b8929b112e15447b592a09f9702fc05e862f0ced24d647585570aaa142c464806900ca019c7e586cf12ba23a612388e891931a9c05f801f0a7e150420190768bcb247c8508f370aaa1ae436a886510ba20d43cc85e5213a1b3c48086cd126a1ae418b83110d3e0df438286590bc1179635c86cd126a1b3c48085550a22232436a885d0f32219441a85e506fa0e6448382ed0625179638286590bc942863678901123e01a40338065213a42840998fcaa1433cdc84e86cf1202247c35c86d510ba1e6485086a10a1a0c5a850c91f0d723cdc36789010daa21743fc9146a13b1b3c48086cd126a232612388c8a1334d6c36c508b8882434a79bc6c721161b3c1a548c591d602ec05680650036004446281270406079408f8f36a1171b3c4b886cd14fe23ac05f80ad00d2019c0328a1709ce135c85990811fc60c342ed90a10df2430283bc0bb00364ac437a837902e138f61a593d294db050c0a08e9694c71ab4352833c94bb1ba417486a294ab1e3c37482e909da1a8a501cea10bb63af2384c0350e1249c24f1c45d0a11271e06b80db029924b6977807091d724b4475499785da0dfc189496180d2019c03286d12be61ab41a0492d938e24b400589e31406298c83b8a6d0c22295432682351c7a29742c9941123f620b435f879712c2466418789969c7b271c3358e3ca0ef1b344e34fc786e64ab2536ca0314c624b44e3806900ce18249d1858f0b4629545368a23846a2222501c00b13c624b44e3806900ca004400e800d1406184c52a8243046a3f1c511906a94b31224aa14a038b3601a403395ba938f271c531800b0a42278a4e3ca591c7a196435d86d510ca1c7483b89c705ae19fc3278a02a0ef38f47edc0bf017a3aceacc86769c7b3f6c71e86d31d66296435d86d510ca20d483b865b14ba566471e50779c564f6452c80672116178430c859514ba194c899502f8cae11be23785d29faf3ae4140944e9d73195495d4eb38016278c03380690c0e184452a864d1c7a48ec715858f12c21afcaf64e3d80ce01a4759926f14aa181c00589e30c26298cb048e3d12c13ace4e380ad017a0b8c52c8eb91fae298c35d86d510d21f147594eb99d723f6e5318fd7aa3e003275cca59015a02f41718067138e0b5c83b865b14ba271c52c86bb0daa21a43e288650eee002c4f180ad017a0b8c16b90992c4a29542ce86531d6609a422e91889d670b5c034806500c63ae47598fd727fa05148174eb980ca018c2ed8fdb1d7205141dd509980d2019c84e90990bb641d2b12c6d300d2018c2d7864d03461864a8d83fd099a11aab04c9c705ae02b405e82e30b5e1b4c03383092c122974b1293d90c3241d2b12c06900ce168c91d56098d7e19342c995eda3f624b271ec06900ce01943688e3d0c1a1ab41a0837d0db621a471587c5233e271a71ec64d0cd629742c98e3d1111561e20889388ee3083c3b8824c9ed306ec7b455438c92561aa55c6492a85485631c921494f7192453d442186e6108277ac0cf1de93b5e2a78ed6a753195caf652c18d6e4b0220ec05d083904be35b812ea6af1b949ab53238d6a4ea2725c6c91c95440e881913898f71ad49914c4f85c20b7c06344dd989e0dccb0484dd1d4e323c64394ab0a3e328c35986f50c8a589463d961d8a961c5a627d60909ba3a9c647851f1946313c2c68c870aaa5894b0e854b18f5587640284ef0a5e055c564837b0dd21accb0e86f4ac4b1af494a561d8c8a1c5ab09c39905c20f4ab08c5a5225d137626e8c7aa32f0df48cf4c9f8d8e1bfc1678fae92df011403b44dd89ba19643278c87099a584c33e92fb0db1137e1bb83d289bb13742c2940689bb193c6438ca30d661af436a885f09ba465c37f44dd9946193c64386bd0daa217c35991970c9e13346518c870d7a1b54432871d0d0e0b44b0484dd09be587462f44df87ae1bcc1bc96111591137638284dd12de25b464f84df2c060d3264fc6cd193e13346518c870d7a1b5443287dd18de108cb1244dd899a15ac25f84dd0dfe501c8728c6f190e1ae46518c9f08461b5443287dd2c4b11240378b56ac471b3433a8700aa1f543c36a51978ace323ca559196ac4313bcb0fc1570a5d5876a8d8b56a5074a0c3825609ac12584e28f8ca2ac13584c2c387032c120df462f81d9076e1efc43086d9190d5826b0985872c121c0ab0dc645256d58664089617a29a44e2b0ac701059252941b5811102e5584e3638ca30d9a327c35c86d510be20943c796130dea0dec95b8ac9189e2f4408f9138ac27195c64d831918f6263c28e8c6eac13) (q (ReplayFast.packedGroup 6 0x3f2408b850705ce07b40ef81eb1fbe275401b86d91e22221442f82b70f1e0e3418287b304c6483a002c00b11d602ec056806700ca018c0028555001a03fc104801b1202220c1a4894d12e24f4c9d681ed0db21af408b85071f6a3a2c81181ef23824c7c818812d1341006e05d80bf000a15cc2aa800d11d603fc27c8525061e006c48689d512ee1af43748513082226ec1c589ca803702ec033801b03da09344a086d910d21f1444683b6849b07b495380bb00ce006c12689ad0dd20ba42858509022e2234970450b8822285c539854f2761093636c88690f8a22348b340ff800a155400688eb01fe24044a08e2b0db2196442f886510ce209441c871d103a45d444883790dea191432b8655126224ec48c867d14b229ea07fc0bb017e00142b98555001a13e429280bd11d6093407f806700ca0c3c1ce89ad0682234c36c86bd05ca217cb0688250f1e22741bc86f50c8a4a141fe8411133608d42dd424d817602fc00285730aaa003427c852511d6142c12688fb0dd24a9c00d80110a1e142408b812722720de48a586f50c8a1c5c2a78a168a1f1ba42088a1714e6153c11a865112a509361ce8e2b05d21b6435e960d0a26217c208845d0f1e25848cc824d06f2232437a450b801a23ac07fc9710db2219c40e8642800b02f4475801b003a03fc2ab80050dfe528c535895d05fa13e429f8069a6c21ac2002c0ff11d6155c00580bd017602b4032806304120014034857703da4ef44e1894d061e25dc29089d50d7a2214289814702821164736406981fe02b405d820900d2142c28893ad069e1b84826450b815a02ec10480651f6a0d3c02cc6e11f7d00162ac800b00d2019c03280631202243418781ed120e1ba447480591bde3ee472d888b0a1e142c1db83bb06fa0e0413280d51f5e0d04002894105ca505a02cc1ed11d222042ac855b001601a403180590a223a3c0a1888b1ede0edc1dd85070702099406a903f232600dc90748e980d2019c0328fb30a224092445c9110f7e218436c85211281221635e8f7a8a273dec286c117258d03fe00692a7001623ac05d80ad00d2019c032806300b226444428971111629ac18789d5041223a44d681ed022e141c37491031f7a3a54813904b208644e413280d50a1a04b4289803707b61e3407f892c910b264447586d90d7a219c40e864310be1e3c475800b017602b4034806700c629ac18782091216045c2838f7b12ee22140f681ef06060c1c8e08e95204e412c82182eb1343099c1ed8708932323ac00692a7017602b4034806700ca018c02c89411102240436c86bd14d60c3c42e886710d224341048907103a1f140f6890b0dd247041db8fbd0b023a54813904b0a0e0abc06a83830a1a04b425390430e6e03fc01b9232930b104432b893892ab168c75c490b80ca4f1c4858f73028a3d2a485c143028e3ef2474c8eb017602b4032820913aa4f1c0f68f7302863ef2467c3090695081e327890a833305ac3578368817b06644678955017a003447486cf040d25b635486a702d64a6c1ba929c840f25c447580bb015a019410348e9919e02f40068a36817b233c05e86c7146d081e10483492ad102f636388cf0d9e06643668a7f0d4e0d1c4b888eb0aae29342aa80bd017601a4033806512da3f8483e830d11d20ebc94d940d040e40ca4b6c06700ca1444a098fc892ab1b1c4ea48cf8332233c48686d30d721b3c4a6834905ce52444ec48cf8d9e1ae447586d510d21f143698199017602b4033806500c607b48b3820907760d2474590231f6a0994467494785da48e2474c06900ca3f74288909e917b153c3f441ef90d21f14433881d03de160406e83ba8497092c2f0488d86fa56922f2c16b06ea0da22ecc065121a55a4480440388da18ea189c6390901093645e82351119066689983130df623ac35c8f370bca1b54433881d049a02ec05f85730806195437988eb0d521a9c05f80bb003e006c240854502e20d9c14583d303b206642be854f0bb1190e470895488070de437a86f70d721b54433881d10be1a9c20185452b12054432188e11309190e32287a50f1e1acc35286e922724a943f4811704de153c32185d98d721a9c32b8a11289a2822201c0bf003e100a189c6b91e6e23ac2f286cd0daa217c3d2824d0d4e1764189853f0a8241dc23681511f961c141be8871134237b432a89a68c4b1c2c382441f82ae46ea189c6b90d9a1b3c36a8867103a21743cc885f0d6626441be86f913fe15ec2be80db11d20c4c37388030f4a1ae43528959128e13bc87582e9244a215c236862504de190c4b643138dce1fe43cc88030f4a1e3c359805905ce0c4c18a8a291456268427790eb237644e48cc92250a2a03fc1ef84ad007e0acc20f4a29828a01a40318edb0bb63baa474c95d14860b9c474831293ff15242a789fe93231c143668fda919302fc05e86550ced1766366837107323a1c38280bf017a4ac43188676849b17944758f370bb2093244bc00b13b60ff420893b91451176636785550d72176446489910266225c84e960c93232564457893585ce5832464c6cf0d721aa405d801b02e63b3c46482e9126a583445749358aae04cc4ae45d98d721b3c36a885f0f4a15541bc85d9126a25642ab895c926b155435c86d510be1e941bc85d9107204cc50e8549126a262c9e683991d0e41dc382826f0c62) (ReplayFast.packedGroup 6 0x7c419a875d1c72394c10584b30a22158a19ac031019a0ec40c543339da610f42198f791c99000e1d880cd003e15d44a68333036207c43af872b0e960cd42c289f11ca6443c727852b02b6000c04a43358762033400f8575129a0cd419943bd8a56393a19ac1b103e21d7c395803101290cce06683b10aea38ec01885851ec2088e0db818ba46a07c200fc223003e062c21e850712b205fc0c385030b0a0ef47b18333028a3cd2199c1d323b604e4192833306620cd400a80292bae16f420c43bd830e3b4c1de8879836e06cc7a543bd9da610f4219817b030e0ef40a28f4b09663d121deced3019a05140e7805b087a0ec47a683bd0a7e12e41f5838f24863e3479f8f3904ce21e448f82b11e7a18e47a743bd82ea05cc958801500524e22111c01f031610f42838433019a25344ac817f030e393471d8ed31c7206cc2c28e530a22088c4b842ad8a4e05ca111c43d086639342c28e530966018403f8575077a0f0437a8e4504462a1439f422385520aac15682b11c86390472b8363044618c414247898f120b724d6c6d30c3d25660ec895906ee0f424c8c4b909c925664a6817b031610f400f89590a3e140c2838433132226b49279243018612e429f8173002a00a475149ad83b2137a4d3c5eb0d6126460bf843d030e023c0ec83b11ec238ec7798f5b036e12cc02d8f6300de26444cd88791ea9266e09a924e93230abc15a8f551ea60a2c927495983b2007c0c5843d097a490c26f418b8a0e062a1e3c2b70e69062e899801f0b0a14744a683c70c8a061c0c5817f133629ac46885c18d7e1af463245ad815e030c27243c78a3e007c0c3817f0caa0e3c6b78d4b1aaa140c2c28a6b18e204cc29f8d5d08e63d747698f46871f12e4a4e41db88863d1200fc1d90a0e147c2c68a47003e4ac437a81db02f607640e88ea702e9076e0c3817f019a023c03f81d907623d6c7af8f5700c2129c1e383bd1eaa3bcc15781b50e761ed4467838e803f076428385030a3a16340c3817f02f625340478ea70ad6007c4b881db148e07647ad8f5f1c7625648e4895d004e00a40868991073a1b3c19486b124f63bcc7a885c10b5a3d7415b85d710d926860b8899f802a24c24cdcddd1bd205147698de6803f15b475386f3003e05d24c8c029002a194c20c498b9eb63d7c2218e3a92ef0bb41ab497192a63b4c7ab4395a3c2466c1a5401f83a2022432b89710832007c014839492e307440448011002a0e560b98565189e03cc1ca83d292c307440b8495d83aa04f2056c0ad1cc239124accf35028a38ea4a9c1d91c8d2536024851d00f1250604180811dfd24c60148418925b00ac01495c2923f020c1559178923341f4186909e80eb012403a47cf8f9e1cca486c0eb24d9242e32a86f4920f2c7c0f68ae48f77166c3dd42c584460b1412b4901a95e071c0d448fb827a04ec057801500ed130626083f1087523a61f594f091a712dc255857a8037194c00d4669896e19a2464c05d00be0c5a462c5670a8122be166825c913b1534b0f4897912e1a44a3a4897a8ee1b52448c5572595223635b9418911715449a648878d5615042a283f929e1220e26a84010cfa267c11d4881891219f23d9c54d0fd11ce635985531f411c268b886268c870154af045d98fd24d343de85818aaa54041db45138d6a4cca287c6e92635142e2ed90b687170ab451e412d838a05c207fc05b0e7102fe0458087053902f625683df085102ee1df86f4815b051c0a28f3e8037167431e400d89ae458a002c0bd000a247c0068a3700361b6c42f878f015a02ec08b80be817702f4002891f001a28dc00d80ad01760d3a05fd13913160c3c1a540bb817a001448f800d146e006c056800b13b6019c032834b073a0d0435789e2815b1b6c42f878f0016276c05f80bb015a045c08f89d9115e11749cd83790a121bd44ac84f90c8a15cc07f94a3131502b689c898b061e17744ac401b800a23ac05d80ad003604b44de820903da40e2096c01b000a003451b891f017a02fc05d80ad025a4e6c9e989592796080c37a864501fe262ca5183990ae61c0427c95890c5e3aba07fc8eb0dd252142a789f8803700140068a37017a03fc096824d003600341a5424d873a0d2a096c0050016276c28394cc81ff00341a7401b80ce01941a089610d5e28ac284889713f10036002800b0a42276a002c005003600342908910801b04cc05e800d0aaa1c0c1be88eb0aae1b1400582e7062a1e6c3ce87a50f7e14844ef84f90a820544438897d2946459c4da401b8a4a00143628309017a02fc05d8133003603fc4a086d910ba1e641c5857309f2093422e812c849b250447581330db221743fc80bd0d8a1e641c58555228e1a84788837d10ce207412686f30e8e0c2428481172ad605221c5c70329460df448382ed0629093695886f5120e0de417688911e2245d40f7c37d29d103fe002801b02660c2407f81ef00ce0194031834b11f6398c1318fc883df04cc46283790dea0c240968065002200741a58fc10b8e090a096c06506963f9a07fc00505ce04cc3628309001602f447586d91e22217c42e886706fa1e3c3cc87f90e8e207438183170aaa451c27984f109da141c096814d0afa160406b854f2716221c07f412d83b238f207fc2630e11006e0998309001623ac05d80ad00ce0194031820906924f4c2ec8fb51cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x18e416449a7816644ba2fac5f5134d485e37b86b0a41f4e4414245ff8bf617fa903c6f90c6e1ac28f8c2c3018e0b8c2658a6aa3c317bc2605195858646528e7c0eb00f546d621f9236a34f08a414251898b4618e4302517fa51a45de897917187e6142289bc463239d44a606b80fea243074c09f510f81da47e223bc4a507ba11da880c2cd099219da087c10d021d43f60da82af0e6943461f692eca183042c09c50a188c257e284fc0d700e11cf63d388708667481c1d981b50665179e2f685e6889f113c39e509986f6027c0d74ef18dca42622f1d173284e178a217c42f1de1178e2c885e2a0b30dcc82c509d8dd2457284cc6e70dd2339283bd3fb1d7510ee264843a8f0f15443c35075a0ce42141318ec4a0b344dc0e78366a0973cfc3585043845e10825bbcb7703da07945484b7796ee078c54d503f822205c2813c0eb12dd1da60f687690af94096221843f1da9401e0248076a00303a403d4ff18c9652827efc1e710213f6e277933c9f9b153caa24fcb8dd21b944d54fbd89ae160a7d9c08d011602241b786af0a8929c608f8dda91df19144778a709f370d3c19d4f798aaa29aa296c4730c9654ac2964f7386e257927b7c65511dd3d8e35a93588c071aa435686029ec319343238a771cfe2a227afc55127e13d7605c80b5268e147c2b94f5b89de14ba0aac5510dd2079ca41415382a605548c14f5785e657927aac37b26893d4e05b86769ea315447cd4f4f811602241d294349e97022c0448f469e93022c04491b49e8f0dc41b54a378d9a168c51b4f4585c60a7279fc02b00520bf279ec64b0dca1adc2778473106620ec3134f398dca192c79bc5530fd13cd6324954080b301647da4f0f854a0a9c86891e09e0315144b0853e9def2a9c7198a909de70dcc14482c106da073c0634eeb8dde285a722c37b1c893b6e1b98edb04fa537276dc02d02de5312751c54f0aa62b5274ac59d00520a0417d8eb9245a44dc262816f08fd3a06a3895731b7139fe045808d245939f632b84171fe139e61408373084239d615280e3014539ce1b286b09cdf1b947b24e6b85d6046c1814e658aa21fa2730c64d0cfd396607391f69caf09142f04e53a1fa4c02728c4c50a7d393e3288896842f083c10b83009c9b1a7c1804e4b8c9a16ec416879729c244a2722cc4f2ab5390e32688969c8303944c84e3fa34e45ca71ec281233538ee8bf85b29c731924a194dfd8c9611cc2a595749beb19546f7c5a30c7937b636195309bd342147f3830d2149379e0e581c52799377e1cc952f1f5e455c1b896072961220632d888111e537762d1866b0c792c7e1bf90ef076a09bc9f74a858dca164c0974a7f8dd24432539c339067a074caeb813894b30e641e748738a8a21cc29f4a4d8d621834514c2251451290e13e9136947b196433e4a378cd6180a518c6591c5528ae00b921694530b2c1978256942f08d444b4a118cd638aa504c6570b9d27fe8ab8e4b280d27e626a868693bf132cb0249d98cd6501a4eac1d12b51272e366866b0c09270e4e193c31d3d270e4e1826504c641824e1d05904ce41d24dec51d083126ee2bb81f0936b016c06a82ab0e75266e37981aa931700ac011801d002e0dd4a6e4971a80e47c48ab49598d7a155c8a2489589de225229ec53d06d910ce32a828106d60d9c356811111b21902217c959085e10ca084c105021215024acc1870865254e35395c6929b032c03848798cee132c38142c985920a123c5c4bb08711d8e833909504c242123afd6030e05158e00c807688673c3c0be8f00885f060c80043bd9eea3bdc0bf8f62866b061c0c190068007141c001433383e21d843c5432b84ba096419582248447009420c4219816213920edd5bf024d062e1109288815b03f40ad401f86f206aa001c003019a253400f80390aea0ec40a080ad00fe076c2c28a4704323b4c4ae818b1cfa39dc73f8061094e0c941948e791cea06d415b91768433033404781d9076215d47368e691c8e129c10c81b50362399472c83c1011203cc73082231cd6123443187330fee136c0058679224239ca111c4c3085d086601c80cd03e21d7c3a5872b012e123473584c3270a149c29d93831cb1076e00180cd129a007c01c85750762050405681db044639ba0edc003019a007c01c85750762076c0c5c1b10315076e066894d1da6000c0568039003e0ec42ba82231d0102b60a38003929a007c001851d0a3e02b410c81d90b1a291c01881db019a0cd20edc1b10366262c76981db1e9108664a6801f03b2000c28e851f015a16342ba8219066638e210cca471caa03341d88ed32392262c00a8029036207c43af872b012a00ec10c84188667253400f851d0aea0ec406681b303e21d7c39581291caa254c90d85c50b92493c71f91a91c8902b60ec858d148e155404795f5019a01fc1d88575114a2bb457c83331ca2393425383bd1c72254c0d981f10eba1cd454982d3015a266c72a43bd948e393425380cd1da6472471d80f5036207c43af87630e961fdc0ad84db0a4e123472784c327090cce0a286bd03b23a9c57784ef2131000e2c28003036206dc43c8ed31ec1000e066894d003e023cafa8003066600c419ac3b10aea062a199c5851ca61474281843315da39342888e391da638ec4f8930d077a2bba001c0cd129a007c1d8857500063b4c2c2833310f2) (ReplayFast.packedGroup 6 0x494091876697cb0b2c12e4bd183ca07b45734ab78db6217c41288610d66376c3f585b2928f415c8ba493f904a1acc2a7898f0ca21a5c3f446638d76568216ac2d50cc619fa3c3c1e70f0d15ee2bd8c209037153c7de457b927e31041888c330d7a1b54433881d10362adc60a854f0c9e15ecaad481b862230cc40d8bf70aa2079cad485828af724fc62086bd062230cc36a8867103a153c26b89590af630ac2aa8a0e8fbf1f7c874493f982a0c44619881b17ee135c2908c0709c2251ca688f9f03da380c102893f26f6195c61c4947862214842708c33182a135c3278947062230cc2a7881b17ee1b847059414928f0c4429084e11866305426b864f0a9e206c5fb8e1b282924fe269854f0d6a10043288e3125863e7c236926892770dfca85483da85e19da40dc9471882206c2908c069037305440d855514d62f446108133128e31047d791db0d8e528c5f283111866155c61584d70a9e193c21e883d09c22adc6fb850e90370c4461984d70a9e15ec40d871d10321ff440b864f128e31043638c21261e1964715870117a20e648a38be50d1a3c0a41ec379128e310437a83111866305426b864f0d8e24ec49f843d09c2195c61c8401107a4c3c343865905a21bfc2aa856f282e580c40c809f03f21f6c93880f2907b10041888c3309ae153c42488510fc2207441e857b08da13e4ae755a782a227c2a8fc7e909b2205c99d94ef0af5251ea8f84f9128d564e35786a7294614e4767551f982a0c446198c2b0a92135cac94947ab76569c61086bd062230cc36a885f10ca219c3d2871d103a15ec2aa89470cb2547aaddc311186656a626b8c14ab4f0c44619854f18294e8e09993a2ab270c446198c2112b230aa4a3ce2b17a21c141be83990a82251c5f2551faa3e19f2abac3712c2555ce437919112ed55ae0fc83d6a343468436c5527931e1004a9355698d92450c9d0940f059a3922aadcf9f11a1551e30988d6aa83414c3709034a61f193c987553f83be21daa98c255045954ae7f186e11ffd4f0e32793c2aa170bb48ad46858c8a442a188c3110d09480e367948b05e60e9490152fd8a9a055ca8543118622159c6158c2109de1af4a6886b30aaa1b5442f880325fa1fa42978645256e442c5f28157156d4bf62a58c14987b19645a1d2fd0da91a8608b954686230c44342c51f18810c4628e8311180e135460a431186222f4436786ff0cb2308434286d886230c4432c90f30d0b219438e867d0d0a547c5a18bf686231c148728c3d22e621743cc87f918420df435f83090da604cc8ed831122b61a84176851917ca176c1cc83491fd1547e3229132a24f1ad42c88651224e263a5a1c2d7168554061d59380a9d3183c83954dd83460ff48b9885f14aa2172182c5b51dde0c1281dd03b1fd2051476354d3897e13a2926c56f24995336367926aa943168c2d382848efb020c3be549181da08229ebc13327ad506e1cc866b22ad0c161748304a5bb506c96e5485846a506c719422586760cf41658224a907408c7e481451d41097e165825e8b8b171430d547785ae425296fc47325be189aa3ac11f29d54fee9fd8702a8e30e649fd94a2a8af153c26b95a6a46b194c91a5419846a506252cc37114b1513637482ed10ad50d632c867926ba1c1a6f6c8271bd950ce38e8792a8331adca9f54178a9e515aa09c46309c150361749592a80317c445753fd8d9a15ac33986fea7f70f441e789df0e0105de0b8817703a214fa74dc031007600f474d5261a4c244ba91ec2cb247949160589244a5ef1b34381520ba4161c0a3e5ccbd03da3292204c7cb081112be25792f6a633030c98c53f18356012c0d445b38e2e1a5c2d9538f86e60a0474a959b271d20469548810a7df04140b953ed80964fb29ecc105038a05ca9ebc11f279705243a1896aa78f1a4c46853c389aa478a961c54f09a64b0cae853bd8ad2576a9dcc04700f14c5632a828106e60a92987c4d70cf9440e3248512a1ff1adc8864a7f873254ba510c37f03c624da50ec69721fd0d560f1811f2205061635e8d9903034c3c35e86bf0d2a1ae435986ff0e0231fc50e8a210ad615b41be83ab074a0e7466a8d1b262a4ee46cd82d7076a1ef43d2835506ae09bc00d8d9f0c8e29fcad58b09030206148818c18a7731af498a9389183148460f19210a763078c9b553ad86f606a29d1c6db02921d1c433539ba14a42341a99018a713193450b53838bfe0cf2994c06f1d894c3e9879328a6b7047c8ae5359a6764d642449432a6531af49948d9ea67b313c1e9533386e60d9a994c6590c8e1af434786910d661b6c7d0885f10ca20e438e86270cfa122c6b8531b8d7a1aec6ce53158d7a2e62987c6bd0d7619ac6ce530d805200640935309811a019c1669400a5df02342619308a5db3f8c7c881431d814b86327864d1af94b2e0e8952ca55f0de495752bb8d964ab6769833aa54f191ca69529d8cb619f2944c6570ba54a1626a849a9e830b5c7a0527b88b21422938c06b089549b632a82810c810ce635686a506711f9e25481c30e691d3e167930e82b70de41e9400789520344246852b02b61d3c8c587e70e5e11d40038096a4a7036c929524f806e111484f52398886427a112c22504b1119e23391ce8543129c21f82a0a46b16742e9513781de12fc89b444f87d2113a919c1b7262946560789194a437)) (q (ReplayFast.packedGroup 6 0x12624bec0050dd2147c66286e71976159c3728cc313021bb434d868f0dd613e45168cb908da11ec36c8cb71dbe449442f87c5022e575c3f0850907fa1264266935f0b1a19c40ec89d10e09244637486e706e632ea38fc71f0b0523ae0028e91253609f4b2a48ddabd606ba442c6e722091cc61b1817484eb00ec10880950e6209d23b5c5112465043e36a92fb26a5002e0878138800b001428f800a861f1654820406786960e741e94065882248d2005c8eb0015018e328961c8017002caea401186f21daa005c8eb13ea019400588eb00ce018c488834b0022237483a940924ba2212005c00b11d601944ed86d910be1e3c187891112fa466411a934113d553be32394c89167192c45953e591c253bc987401d978e2d0a008c06506ee004400e93e4aceb4bfc2bd56738dce23423fdc13305ce1feab36c6530de940a616b8e60a043408474b826320510196032966d069d08ae1ba822aace3149c23f4ed183523b440d3566f8d7659ba726c8250f1e3934719566f8c8e196c5a1561d8dce58729e9c37b25a54ace32888d081ab034c06a91c0a35b161c9e0406591d601924a8c4ef0a2d019648880652cda27d4442d3d3022e002c4ed86bd110a44944be82e7061e2542032d66d13ea002c95981d900ca254448890f310d21f149c583bb045e0b4446e406580ca019c19b837d001646b44ed48dd80ce018c46e566d8a3e001294ec647253959ae335923aa5674acc475d66b0a3a23aab35c575000959a6367834cab5b07e4ad654ff80a653faa61c4f921ed51c61b88399298651c2b33c55111a159962b789f0a117580c9fd48f191e23b9c84590d8aa471aec35f8b548c071ab435486af0c12548c3015025858e4b5a478c8f1204a3b72b31c4d909ae32dab30c2ed05d22f2ab2fd3211c69597633589feacb725748ed8faeacb354cc409867eacaf196c24ac4950cf94d4e32793528b9f096c10dc5a10436173a968c48d1089424e53d92d12a853fae0448fea9e47414c0a08faa81bb424c79580dd1e45424e06780d12125269e7978187207111461f48451134d479627792fc9e1301fc0428f088a6f14dc26183f6a35f15dc8f24f69894a123426d91af01311ec6041807f010a3c823a5d0f10a1105760dd8f6906a61ec43a5815c9fd33fa47ea56558a0259527f4c6791fd1595627f802caca711cc7fe562ba4aa0314b154f138c9e3c4aab0c6f30c8a0e94a4395610e015946372882510721fa453d848f11e5593e93684c51d71410e1689042a887153ca21564d823e4d0ab25c0af0162159c2db8704ac93085415982769d6f3adc33c8ee6ac8f19542d5827f0c7959162c284e0a50f0dcc14091d8862713141895233a2024a1c93a4e5d811639728d2c0812349479625280db24664792b21c1cf06c240fa24ac4950912189a494c9290da959061cc963f86e20d9a951d17325464a9ab1ed1c906813f3e02e805f1f9d58ee6a3855315e558e6862850b210958de32a863cac6b1c044ef8702ac67020c1559192ac5703c427455cf8732056aaa2c28100354aa67e98551255151b66048cc51ada2e24574c23528da4e9256dc22f233114361bd8b0706ee2ba4ae7954506e62b6c55c8aa105ae143426a851d15f1143632786e90d6e1a1c96788490a961e3c58d850d2271573e1bd8b072a8a0dcc56d86e915721adc1bb8ae907fa2a84ae7864f2c622ca42088af909aa1a1c96788530a961f1458d962b076958c611a940cac5f193c437562b86fe58ac565562d8b22263ab15c37d2c531b3cb13c5670e0558961fe84ecac3f0eacb115617a4c21832b05c6c12c1555161bd8b07288e585c5918ab906e62b6c37486b70c9e5512b0bc37b06ee585657481ed1645584e3c795f29fbf047c7ef477d84221df2b05c64d26a1582637386e917b9581e35a864d1e05581635a8e389fbf585c7ef474383ca047c89c874328b54f1e9e392fc9e27135c3434f0d8cd63cca19ac3351e2605f478642238026088aa07c611281d57ce40b87bd03da459c0f7857cab770344add55ed853a023c92455e589b23d42aebc11f159d5746262847eab9f0b5c55055c78c8e15eaae1c64d0c9e3332adfc64d283155760ab955d227156ee24684a510ed56a60a7806f1759556e0a08f10aa3b1ba41bf83ee8bc71aec2f154fb999615445684fbf86fe25da7bacf7514da3efaa69c6ad044952a617493dd846a4f72a4ac64d1721518e356860ca85b30bc55981e717e5505e142829ca82b267c2844d35856e0ad48374bd197a234d40f18b20a7b32b740f68af0a7ab4d8429f52bd82a24af296bc6a90d5e469a890c10d22414b2e35686a90c0a0cbc38052c388e6526295ac3fd0a114a6626c84d51af510ce1b98432a4e30de4a4a48958a9622524dac0831369386e0138e1aa1970de48654e0b8182382a924c551253111de2448476a36b03c4a695101894e46d2300c6012201272e2d189ca929b00c44a6517589724b5a8b8c465204d45a60ca93d8a257194c924494180fe25020bcc1cd02f143a61d39614a1b7152ca7d441d887e107282bc37527a93ef635b94a89dbf1acc95a4e1b802a44aa419c6b71065382e1cf951c94f3153c53c4df78ae250b2620c2f528c530e61f4917098671acc35b8c2c9857038476f453b8a764b2a610c05122d1305602783eb0831082e2b0820b0eb9301e86d90b297ef) (q (ReplayFast.packedGroup 6 0xdfc63586cf0e0615542b38d5909de215c28a851704260f8c8ce871327b6133a6fdc8711bf60edaa4dc3992946546438041318ace04c23a5c1e327ad0016002874a9cbb001472e4feb800a3faa845c005211551f60029654a8e30014a384c21800a3082a27c0052c69377e0028dde97ef00145fb53fb800a4fea977c00525dd4d7e002935e8ecf00143b350d1800a4342321c0050c8546560029194a3e300148f8474f800a1d3a779c0051de539160028e449db7001476d5409800a576252dc00514b50e5600283948ebf00143af4971800a25c2627c005189d4dbe002960293bf00144ef5057800a415a831c00520c54cf600294caa6170014af052fb800a5732962c0052b554a3e00294bc882b001420a5279800a4c2a76cc0051db149ce002928e9183001446051ef800a47ba063c005018d43e600290f8805b001401650f1800a43c287ac00521e920c641c8830a49b22546ae523383ce4f6a906c2d71e25459e16b914783c60eea8a2c6c5150938763f488491c390c6e2b3831aa20b25fc75c50d58aae4682867c1ed103541062b388c52b2a150a80dd1230c193b7e4d18910939f078c08f89ce9bf30d0c6fc8c689caf49cc2a14e1f800a030c2d6935e9c3b31bc7894e179802285c5c24e0f85ae2e12704c0050d9a4ff43af4dfb82a207649d642c7850a0b2416387009bf330045c28f351ac537c6a0c8b5c9ad700140fe9367015e030c2b6875e98df0b5c5c349f58cb23d8a4edc00527f60e848458c4f2ad5274600286cd21ca4ff43818659059e49e49af497b86fa0d5a390c37707ad1bb686a90cf0a56406a34cc281289e49b2344c00506ea05ac934847d298918ce20b936f0a1106661ba81992b1118c60f384d70e3d14662b386ab0d4a14fc31a891086373a949bd86331d2105a636384f9280e3ebc4f88a2d0c6a590c358412986ea4b1208ec04f2629035618d89d102521b94318868901aa35bc36389da81ab1a2437281691a1227cc18d89d102521bb434d86990d1e1bac76f86d50e921c8442e89f50ff21b3c366896d18de354c6b58af70266456c1c381e30292145c18b8519029a0e1408e84b3048e035407f46898dca0c6c4e88169025215ec6f886890d8e25ec08f8af706ea05acadb8a0e8d131b943444df18dca147c344cd531ade1a2436c4d5b83ce206a4fac9db02511a263728d67063613e44e8850907fa1bb4375868910be218441285b293b7001427c8509268e57a420b949b297a00b4358816f110d27464e8851f0d8e045c09489db00a2012c98a897a93b70c6c4e8851f13b604a4363811713d6049c0b792bf12f705a437686e50d3634246b1897b0af527ae17d812693b700144e8831b0d8e045c9a384f902521b9434c868f06ea05ac507926902460494a45855513b61ac4a5e847d1aa615ec3fd8c6e93b74d1c4bf888693a3045c18d84f902d204a437686eb13a2448c2928567118a4edc76983491c12383c6f985111aaa376c5fe49d1863628b42b3852492ff001490640698d9a0d8c1b280690e0d25f633589549223159c37f4631825213ae32a92b686370c6c37386e50caa356a18dc9110de905a60b4831b0ace13aa18dc31b09d71b9c3728d5b02d204a41cc959b08650c6eacc800502d215c42b7855502520e647a583710dda1b943478d63063635bc27581d926790c6e002812907323d2c6ef83430dca354c637813d02661b846fd416982520e6438283711d0e1b9437392b10c62356c098cfc3145904a609481310dd21b9466186e7197605a465e85670ffa1872098c6e902d2147c65e41298dd205a465e81290a3e3312094c12903b21b9c3748cbb02d232f475384cd0d1e1bac36a88650e3a28f434786e9026232943738cbb02d232f42b3812903b21b9466186d510ba1e6470e87fd198229ac6228ea70d361c1470f8cb90f160df470b85db0a220c6a3fec66b21c905a637486e5198632dcb3181690ffa33144be87050aaa25fa3fecfaf22ae155432c89d111c105a63748131194a0e7462281690aaa32e465b86990ffa23824bfc6e90dda1a3c8a28cc492fb19643358cc122e6209e97d930e82d31ba4b31857509c21ba40988ca5073a31141d081290dce32ec0f28acf02d204fc6fc8133197104a63748131194a25f466281291f5e25fc65e84e12cc6209c1e18e0c93a3541498748278dd21384413497f800a1ba40988ca5025229ac62289810dce32ec3728cc312fa3314363924d0ebe3ebc0ff8cb923b604cc6f84827acc6380a094c6e90dce32ec65c8567197a15540988ca50dda1a640948e2b188a598c2bf87fda8fa2062094c6e90dce32ec65c8567197a15540988ca50dca330c4be8cc50dda1a6434786970cb219ac37e8cc10afa20643fe8827228e145c62281290686395c19b497d8dd22f5c374897d0d361a3caeb912492fb1ba40988ca50dca330c1bc897d2cda32fa4bec6e917ae1a3c375869723f62d72098c6e917ae25f4098497bac260c0a098c1310dd232f44ed8cc50d8e1bb4af941318dce1ba465d84f90d361e3c18181170a120ff43f086e9197a0ec43e58cb9026215544e841318dd2276c66286e5198625ec4bf86ed0d321a3c2be8769103220843fe87c50a2a145c8a3916702620df41579157072219ac3da8cc103d2109c39d49db8da625f429249d18dce1ba465d86ed0dd628b42368cb72cc6) (ReplayFast.packedGroup 6 0x553ca0349658d8e0de437a850912ca06bc0278419052e0fb46b5815a92cb14244cf8a2b06f2147c45b81f912ca06b46f886c72bd615bc7f5936f2116588c8ab83430ce20bf649682fd24cd37c636394070ebe50bc3378673136645248aa496583e61b1c60a804f032e151420c89652aa135ae1ce8f3e936726cc3814d678ada19dc3824d598ada1c0a46ec8dd035926f638194c10e0109360ad824d07ad0c161828d692686300a4d9ca2d2bc525961ce892c83bf077c29248198f42007a39fc39f2589077e0ef80fd06f21bd44d9873f0d4e1b344de89651bca16b432a84710c8a20644628a2d26e612e424084e5189e00ac0588285053a08bc498481983fa20649b3496588e215ac2b686fb189e25924dec8192be926ce238839d14d625942b588d38ada313a39fc3790dea195423881fd0e7e141440c8d6b0ace3a9c4888a2d097e4d84825848090330a5c3a2c34b00211cfe0fe83790dea57d49d680a1052e0f4c1d095ef0a1224b44de41df81fa0de437a865503fa32fc6b48d4f1a8e359c60186bd1ef639bc08b854b2bea35642b38ea71c8228b207ec0fd03be1cfc27087451a0633f426b89b319fe4dec469881893670dd417983a52afe55c4aa848d3ab22468ca9548199a0607ac4d98d0102a2535a3a2c73f01fa077c270937b0c8a234c35a937b0c8a1b1c1ba80d50e8a20646a28d4103da48f42a48d4302d607aca45811718c604cc9e548198d6a4dec32a86450d8e20646f8816b09f2221c35882e527b937c606a95c51aad206632a864506ea0354b0e854b229658bc8a8882f10320544a4589b3022e25ac8ff4819a1b620646a949b386ea06b4a5781a905224e7240cd0db2376358a3a2d37b0caa1b1c1ba8bfb18022ff4a6c857b03da164c40d8817103220e43a29561178604cc0a4811703d614a4a6a965317fd234e06a8d5f1a8e153c60186b71c391ee635b86c701aa48f239fc51f03bd19a606388c121310c462ab916283d705ac934966509d63aba0efc0fd062234144db89b31a162fa46f88d0319fa1b6c433881d10ca1c7442f88250c9a153c26b930f1036238434388d30562077c0f591790e7e08d48b587b9284219a26f8c3750dea144c67f86551a0233f435e8d090a9639ba188c3110a4924561fe855989da2232188c31101fa0dd437a86550ab21b3c17983a529163b4c7cd45598d0a03f4289855901aa2454ac785931be2152c6a58c631a8213bc4464df18b2603546ae818118ce1b6c97f888d10be0ff43c784ec922b1adc06a92931aaa35bc6ae8c7109de45122acc0d51ad2353c6a38d590d7a52ea289c4f92b010c4607e8c030622302460081ed0db6219c40e881b17f50c4632683750dea1954604891517fa2fec18886bd0db2164c97f885f10ca200c41c871d2cae30144e885550ace22545ff40fd9bf637c43268e1f1a062fa44d989b7194a1ad407e80d52216195467e8d0919fe153c26b87e90e2e38c489d8849103e077c0f585550ab23c4c8b5940722f219641388512a47b1fa4af94df19bf6387c6f886b50c9a48f4174910b0caa4f76a3694bd16fe4f746a454bd8c9a1ad406a95c4a8db358c9ee8b84a72b35849f08b84907b501c64f883d145948f606a8c012b8a2fea8ffc0d518d257146314df18c9a03545eb8cbd1be247a62a78cb69c3f147c07e4dfb81fa1a146828c030a3e357c0f686b701aa3f346a347fb8d8a1fea661ccbf1a0a357c6358d4f13ef0dfc0f693952a1527b6496841892b315244ac49e99802153c5fd489b912e226c2bd49319262225c6628d6d05d24f7a07ec0fd0a4924068ff829e8a534b9448043e3997e331444d8cc284bf3cfc93040fd87c6045c4f4852904be15b409180fd270227b416695a493db097c1f1811713d2159c2b6856b258903f61f1811713d214a412f85670ada048c3d08139024a15ac1a4861f214a3f9c80c805d037e03f4040817b22161954962950d01620aa485d807709ca3b1485f80d7094a1cd47c58729211a4b441488f2e93d326044fb9343122914a612f856d0ad6159c29483ab258924c660494211809237e06a8c0917f62ffc2a594c88a53097c1f18125022e15b41a4923d075e02c416080770c3e572c5ae8b3526862e221f1c25f0ada159c1f1450b8d561abcb0b43e386f624c4af785870351097e12f92f70e061c1430b93070d9e0d2485290c3216e0e2c7f3813d23464b940fa93ac871756442888cb906fe3192165c80d26e206ba12fc37b07c61bd432289e90c3e0d3c12f8f1505961b3c1d5838b015626e446f82e328ed0e2e37f834f024604e47f38f151d8a430c28390af006e0e2c460814520710e2e06a93fd098a12fca3690bb217e53242948f8085973b14861920b075e1b3437c80c505960b0421c90c5210a572c84a90b7096e142c1c5425f8c3e0d3c86186f513d219141be83e301aa22dc12f86cf07561bfc4f693fd098a12fca368a2d21761634a6481d90a524dac680425f916e097a182c889198a0c1460449eda6be23048f480c693d302d4267c0c11c3d097e8ed8349099e439437f86170d4e430c8628fe70a1228ac8af825f216e4214288850b1aa124c62848587035e06a402789310f41133e37c82cf1c3e482a1f1ccbf1ad2341460182e91a9e1af435989ed13d2035436c885f10ba21a4892878f0f4a1fe43e28117023204848cc8dfb06fa)))) (q (q (ReplayFast.packedGroup 6 0x1fa44378d5510121ef4424882f03c60edc1be92b71a9619546b785930ece4bdc6b696571c711d9e2aa8567249901a6079830502d2149457c86b501aa4a4c03481d915da1af495b865515d62bdc2a592ff15de0ff42b384f9145a3a9c284867ba61a4f1228ac54b15d501a635a8af901aa4a4c36d885f0c9a4dac1be8373256e2bac32a854b15ee2bbcb28856709f223145168af500d23a1a1c0c6cd0ece1ac2182c0f315e607a446f851f1abe15443dc8c0283d335a407980d51a9e1af446f963b11a105a607980d503d20c1428f93630702341456e8cff1a061ad432681e5111615542ab94071f5e340427c816913e220f4b2185e687030c1407983810a2a147c3e545d983ce15441c545158a3e2e1a1c5c64d0d6a4c8ca8183ee870303cc57983050a3e357c2a88cbf0d8e300caf9811f267d0c1607980d5060a0e046828add1a1633fc681864d0d7a599a1c0c30501e603542ec86b507160e046b2864d03ce3f346a5438181e60c142ec80f30d6a03541c0438b8d6a035457c83818c6a4a4a182c1e9060a19ec1c586cf01e61fec35a80d507021454685438187161b3c07987fb0f3a1ad4079864d0702330a1c5c0f30ff61ad406a838b1a164a4c452c55319f90e2e07987fb0d6a1e74326838b070315340f188a507011e76079879d03c6229688990388cf703cc33d87fb9ad224c468241e981e607a428f88a5170e03543fd8d0317d2229c5b747fb970e1f2e3e586b50c9a1fec2a88c0106aa2e123fdc0d510ea1fa43fd881d10920df48ab8faf0cb2155433f95ff1c1d1f2e35a864d0f952e1e5678add27b22aa45498a3da7c64e92452ccbf1a0a2bcc6018b8706ab0b5c1aa41e981e603540f485d90cf622946b28c091712229e2a895be914b193406a94c90aa2385a33dcaf915524e2454945d981aa35a46828af31abe1b6c0f3855110ce21a433d94c883d3176436780f3060a03540f48d0515ba342c35a85158c9a4a4c36d854d10ca340438e8ea71222133451e41e98d9e03cc637879d0c9a1ad43678cc303d215341c0c38106fa1c0c2b38d5d2c9a2ffa1c0c1e326d6273c60441e98aea1b3c57c88a7114a2bb436d86bd10ca2174434871d0ff21f140f48d4706fa0e0c1c087030e0215542b3865915de19f4277854b0a2a129c88a4d478db621a43e283b505ae2a4a661c0d529921fa46aa8af90f7a078c1db837d0e0615542b391e51ab91e7635a80d5159e331494993b10f3a0df4b134c6f9ad224c65798d4f0d7a078c63791c08bb30c14079834d0a3e1b84661965b0bb22b74681959103ca01622ecc6b50c9a1f2c2ec8d6b06fe24c42a88d4d03c604cc81e91dd00b124c657889f715d9176649880d5157a31a40f185d88f97035465e8d470f9617626b5cabd0aa231a26a3cacf0aa232f26a2cabd0a9a319a3cecacf0a9a32ea1c5c0d50e2e53243ce8cc51aaa31c41c5950a92630dfc3fd46358c6a154c2a88d448ff703543f487bd076e443416b8b768ed7135c99d463595e2153c575438b998a342c1bf8c70860b03cc1c583048b6f1c140e485b68717147c102430581e6081418285870c6a1c0c97b87050d9e444c98390c3214a42dc1c592091fcd18d607992450b16161c18281c90c6a16dc10083af0a0e141419f91c50df202cc076876b234e19dc14e913d27051dae3fe8617260e42dc79790c3217e3f9c3b590ae860b03cc1028587060a24c21f1c0b301860802182c0f3040a351c2829277118a0cfc08b8587248a237c0e485b704020ebc37c80ed063a1ac42c787fb234e0a74117830507c51fee46f87fd240e0a7411787fa9a8f03cc10285870c6a24c6b34870291bf193c3268d468ff7237c49891171ad118d60798205039203cc10080b1075e039c07780e1019202cc2c3834f0d9e1bfc2ba861f1e5e42fc7628f9326063da485d8eaf0c6a002c0a18fe681fb0a5c0d740f381fa03cc1cc83790dea1fec53f91571f5e147c4ed8c63ab9e0e647a58623003e2d760b18c4e93b707e40f9911f1cba05ac7a349658d9e55823fdc0f301fa0de437a89652962573c14587fa92cb03f40fe85248ff7521c1a5462387320a5c14895cf032e3d1a0efc3c5289d03ce07e81df0c460de43fd934502461b1c2828965003e03cc1eb83d12bc62d742b789da96bb0b846f840f381fa077c3fd8965003e147c27086230a0a0de49a281231e2a2d740e887a10ade03cc62783d281e70f04079936e96bb3ebc6f883c101e52596311850503be147c3fd811701fa1b1c1bc86f50c8a03549b8829702b60f5c1cf839d0dc24df40c589c3166a2d745bf8b8505d252da3fdc9650aaa03f40fe84e103be1b1c311833f03e607e408b83790a0e14147ae8d6b27f6422c1ce942f0ade1dec6a08d4318c62fec27787fa8ef71dec6fdcdfb091a12247924dfba152125c7944d6b867e1b1c1e183cd0316455c72e829c92cb03f40ef8623067e04947d783c50a0a327c3639599234e487414e477b9e5642e424890aa8c47077c07e837912ca13e427e8623035221fcaf18fae8c4703f40ef837912ca13f427c88dd26e213ec28f84e1116e1bd41d881f903e6495caa883c3078a4dbca1792ed1ad61bf414d86231bf61dec0a18f7704ce3e226fdcfd51f82099c731462381420a44016820d1fd2188c3bdcec70cf23ac2311c0d702863e3c7c38f891f2a188c3bd4d6ba6c6) (q (ReplayFast.packedGroup 6 0x21c77947098c8e1c22874c0c121d11076068841ca1fb183cab44a1d8c964b7a375c6eb143924d635f893481b3036487e5253836e494a199c0d90665001e0de80068a5b152c2964e798caa39e2441c65111054f5e35b941e937706dc4dd48fd8dd223f276dcf491db50c3e360830ea6471934587c647193527461be95148b3300fc3cc82e711921b942cc4951978e2474605932313a204cc606855512a122de45b8b0f0b16161c9494b0f835e06a49b892e51c8d2b9e57181ed16392ac60f68ab0922b1b6c42f878f104a1b942c9891514f52b6608f8b0f15ce24ec56c53d5823e2b129e8c54d18194f2e85790b7087e42fa285c6a70a154f067408a7b26bf51aca294e0fa6be2c12439c8730902030c96c8e0e9f2b1abc7ca88c485930b2430353b1918206a29d2c0c313414e76339908aa72b0ff453d5383958a1534646420f89e6083a9b9d35f1632152c582535f8a9a154c6c04b21a8fe2c842a98d88a67f0e643dc532783fa57d4082801e8edb0b9c8ad470d985e3614ac18db48b330464107424f874e588a107c7990266456c18b820f056e093c3b6870d0b3213c43515323a7fa1b342b39597208205949055303a7a22cf2956c56725274ff4872867526bd3e3e35f8b4c9f133e3c2a98f88a5070e6497b52678a922bfa92dc54d171949366498551158948f654e85531721487663c8553158947fe94183d2a3d31534a7551e5897a12fc37f51dd8d7a1afc64151ad824e00b42058004a2f307540e98702a2931afc35d8c98a28b33842ab8cd8a27b04cc6d151158dd21b945b551038d7e50727ebc6bb1fad2afe55f938b287d2afe55f85510aa631da86dd443171e154454a456983ee15a286ac0b104052afe55f854f15852c86a3f8b20a14b344c2a98ae2a0972e542a98a9ea03705447f84fe98aa651227ebc6bd0d7e3212026c04d053d3ca63528f28854703841514fd5869651c27e6c47314f13e562b38f949f370d2c9574f95ac861c0a7c7cb150a962c027c4c54d1af93dee674854f19993dde5f8854f17d53cce32b93a91ad617326acc5c31ab13ca6355856727aa244215fd321057d3c96367963d14d5137e62781ff09bd3c4e2cd93a107d2524a77ec1d5068138e636787b90e020b341a04d6b881e35aa70fc11700090ce6323864f1b25089635286ad0d56089408181390182074c19c42bf84b20afc14f4e1d8162496a6b5c59b082e35aa2b4c5690b1935fe2a685531afd0ce62d082590671385e0f189069ab3140c358404d809a0a8a2ead3b92bf217526a2c6cf075a3562115cd45045522f632888bc95e71ba45794e0f93e2130c43949a1a58e26844f8487389f221ca6fcc6ab0a7d37c627c86b09bbf055c7f84d6ba1e250226b4c3ab018d358e7f181451d81357e17992ad272135363038605098e58426a3ced31df912ee25d92609a8b508c9e04d0594d6132c7154cc38a92435265fc54d2ab931be327961c98d7159429f8de508f211ec9e24c459da60d02620c3a504552f5e2658e44978713e462085090826102c01694090b46386a5c3c6750ce6031a57bc64f1f991f9e15787e695e71b94679433d82060cf2567d2fb0d6114561b98fd682d305a428a8aee957b1e64a6f4931a35a283a482c47d0c75237e8f48cbc915307f40ad48a7a0363cca452c2f303a24e4244ed1c30681222e35a93349003267c002479d8ae23ebc0e789f08b8343dc0b993ef28290e2e2c886bb0d665372079c8010a6501a607980690b8218d20f4c1e527ad01a6079806903d21e7446f85c11116229c452838b05da1ad436380d5120a0df48ab8faf0aaa22a44f3889d180237e43359394920b035443786f10f321e5ca858a2717f9229e03481e90f3a237c2e0888b114a1b1ca51855501aa229c454c1e52645229e3639471180237e4173941b27290e2e06a838b17ad229606a94751805222e0798af315520354adf8a928f3b07a4079879d107b147c31a479d8b8201a40f486c701e6237c3ce86b5107a222c1a1839d14d63d7444ec37727f5222e06a8c691786079408f86f10eb606340a8888b188a55dc767488b823e0354993483d81aa22a45548af1157a0d0c1ce8a6b1c56377c2aa8659159e4d3474481d90e3a24141ea479d91be01a407980d515e631ac6af8c0303ca29ac35b85551115170628f81e98f3a03cc03481e90b8220f42a98d4b0d7e154c49a8bfa907b1ad406a8af915521afc17386d510be1e3c899865515ee164c97f962510ad17063ce81e900d203cc31a85c114d6159c0b48af915523bac54945c197862af46388d6b1a8a04c42e0960f18891e760f486b501aa237c3ce86f10f2e20f4604811f060e08d45c4483d81aa557a3fdc24513951f2e0998fe68f7321e4380479d91be07a435a80f301aa2be43f4885f0db22bb23b3c823105e52aa182c6cf06091766277889c8717575ca75430586fa1c0a0b4c54d0aa6350a034c0f300d2341456e81690a3e340c0f2864d0d6a03547e68cfc82d3342c3268add01aa33fc35e88a511a101a60b4830500d2147c079838b01aa176431a81e30c9a1ad406a871707de452c1be91571f5e196421983731ac6440c137948718d2289c600438b80d2147c079830515e24f6431a80d5071501a6292806902d20c143b385530a9a0dcc6a58d432762159c516837d25ee189474347678c9a1ad406a929310ea) (ReplayFast.packedGroup 6 0x459c597471b83c6451c08f9117029f099c0a744098772083c5e08abb0db6217c4528c5487734f4c204820f11b624ec99186db10be0ee4a0f851d00d10ee636d88650e3a0ee464182d70d7a59bc33f871b1932254632c89d092771b6c433881d12762f2c0f6881b178924ee36d88690f8a0ee4649891583da4f6a46dc6db10be20943728b532abe2d2cac5854f169214745a84409841e10249e98c5c88132d1c5e083b98b261924511420f841e236c1dc84090da60d3428e86570c8e1afc36a88690f8a21743cc88650e3a20d442f878f122a0b5ca9991470cfe196449d8951256e50724a8c9d104c124ee30e8af50baa4ca248ac6570f1e24545138a21256e2cc248ac65712762a2a204c6d3069a1afc36a88690f8a219441a84090cc91dfe26a8afe8ccb1b4c29244098b5e2614208840905ae54cc8a3890727b5102621e820516ee40e4818846908a6118c7459033206a00dc1ed840924710ee646d820f0d7e1b54433874710ba1e64432883510be1e3c369834d28ea54cc1dc859b130a39f403c877f144e2fa403786650266052c0a68e6302fa4b9473b477f954e2b74173806f15be04cc8ad8e6325ca1dfc09d813d1cee3aac086905906a62b321dccae5144e2fd2130c6bf28061c6c13094de83bb0e1c0ee83b891db500c4b593db045e045c0a0814703b2147481793ad2bf22de2294d40312d608bc08b85288e1b1b4c2ac902e8a530dec32b902f0a521044afc8e4703b21c341dd48dba7a6083a386c2d120ba0b1414f444b80de1354225455988221492107c5590e1a083c47686470d7e1b5443487c510ca1c7441a885f0f1e236c16b9533228e19fca0d86590d9a4d5438d48db953a289c59f4559841e1c3435f86d510be209453d86e50c921e3c46d855907fa504443487c510ca1c7441a86d3069a254416b9533228e19fc55a8aad0cb2439428e813312ba24524a8c6bf0daa21843598a8b16721c5c2a691fa91b71afc36a885f0f1e236a48ac61f1fcd236e369834d0cca236ca3a470d841e1c3448a86bf0daa21a43e2885f0f1e218432386b312a22dbc16b951b07760ed426681d906fe3a9c6668c6f19c12dbe5b38b3f05da0dfc95c955b2271254632386d3069a1acc1ba89512a362dbc173896b27b6045c0ec919d028e06bc0d491cd16f34b947314b6f9822135428e8c0292a32e446378513174d245648a86bf0daa219441a820f10be20943248a172a6621743fc871d0a3a01a4ac589511825245610786bf0daa217c4128a7b0f1e1b942ac851d27451c36107870d11db2de4369834d1a3e236e28e813300d2187c7f3806f11f63b12386c20f0d7e1b5442f88250a3a2dba107c20f0d7e1b9438688db28823d9246dc6d3069a236c35f86d510be2094324941114f6285c1fe8bdc91b708145bb90390c3e1864234846308ba114c2eb8e8b206a40c4819924f23ce0a82386c6bf0daa217c3c788250dca46e4a3a86470b263bdc81b88da841f1b4c10785248b3301ec9b88f152a6909262bc93da841f092410786bf0daa21a43e2885f0f1e2094372864705ae546c73783bb076a07b41bf8599185e33a4386896b022e07aa2ccca7b142e124c60742498d7e083c21e8e6f122a1afc36a86b311da2e7459f82490b31245648a9302956301ec78a80e72131083e10786bf0daa217c41288db0dca2ac468f86472be2344c8b58bea91b734c48b58bf0841f1afc36a885f104a219438e883910ba236c5bc8b330c8e164ca088a7b04722dc4b2b820e92771e3c95b8a27151e24ec54b54759666289c548546d8276391aa29c1250246296aa27c24717e94e8e59b958b166947ee35f86d510d21f140f183bb0d7e1b54433874702664e8c0a6811704ce4b1c59d4bdd8d7e1b5443487c50da60d34102866720724ae4292846917ba3a2a81bc55129912f763338bdd155a2ce4133914697bb04cc9d18fb5022e04ec97291db12ba4b1c0869391206e2f742ab8bde96df164c3248b6f23f656345f54b6f96e2562c5b74ab18d7e1b544308ab0841f164c3cc86bf0dca1acc173888d23f623241078b72a89350fc473544389b24a72a11c65b261d4916a1f87e8891723cc245929ca04f409c907c4411d8946e65f98a2715c51dfe09d813d25ca476c08680270182483a213d24524e5092e04f80c6849304cc879885d0f3224ec433874710ca1c7441a86bf0b2a092c21392a30cb659bc94e85e105b6017c12488ab237207743bf93a3029a1c9c019909e87130e24a854ab18c921b9435989151eee1c5a333c1e3156119965f68a2715bd109e2ca8665084e177a125c5950cce092aa0fc825179a562c5e2459990be1e3c42e94030b3225aa08ac13b027a043408a4cf79b2633dc19c961d03d6370a67bcdaf127633da933d26715f950765568aa712762a92a0dcab5122a2c92a0acd7529fa35f2989cb27144e15ea2acd38b07fa16c42ac4ae795ce078c9898d30a55b22ec95648a58d6e3ce21d1c3a31149297635b8a5c91d74d3c47553e386ee56b2375c68f0dd526ee06d89ba9f2b1aa47ca4731839e1cc29eec64d27fd1a661b98698a5fb1b942bd4e1b8052386a784c0811e1140961af9024a2430cc48904a558d6e29520a9c08102a538fe35b8e3ea5bf1ba497e50038dca400a95dc343257516ce35a85b290231ba44084a858c922a123b8c05f0ee1143e2a8850e9de7))) (q (ReplayFast.packedGroup 6 0x4a563479294aa9f053ca9ecde3246a1b4ca55490188da54f2129d32104a62402aa5c5ef22223b32a9ec6591d99227644e9390aa6b0b5cb3754f7a64253daa7dc55315213a8e75194fa8bf3179c2fc952b91e211ae2358068a79f334c2398ce6845b08b43584f458116021c05580b71e89495636780c1075a1ee2116c22d21e1387670e925486831b3c9e78340aa330a2c4544947928e2c02453c5a3114d542e6c88dc108e6375a8c4c59d0ca61b343359189114d1d9e3b3941085c70b8c0265059a0b205caa82c6710cde031aa81d5f1173953763278d84a91f523caa942c78b461954366866b29ba3c34888860c845308a416354ef873e588a995c6bf05da4caaa5ec4732979537633582c51be952563279494a99711b4916452989f23ca429454c5a98a2c6c2a58b06a98b154c2a68d82a9833d9c9874f8f8d7a3e3a99bc6b3266d462600d8ecd0c220b148c44a1d8b2a055c50e54bd91e620c4a995427a1e6509ca994b6996ca2dac5b4942316bd52eea5d8c890d823282a5dc6c30d8a36c212dc65304b63bb410d54b79bc648d4a55c4110c39529e0ec83c32ade15f2a47c5490a9e2e32a3fcdcd1652079c69d547d9f263f9c0a18ec4a8f70e840b854758aae22126b3c0c101860e846b351c185ae47029f3c66b0caa241213dc66b1bea1ff4a8a827b27cd3e8e3238fa2a8d3191c32d9002a83f2ca42a88dcc90231534408541daa961c5a813d0b7215e409c9e5541b993e19da03bc0ab00ed3dd67ba8068a71b2cac2a98d949e034e344cf8f00a7ff131437f43fb87f600b23bfc4d90efd4fde37386e919550cee367833b279f472438153bba7764f3a9f3c56d075d4f4637486e519f54efe963845d0a494ef620992c6a74b257438153558ae2576a91cce7900964c526bfc03524710feea3e83fa920b35fc045897f120a00b2991c69126454a462c885e09caf58a46a2856715920eac9488e56a33b135c7a84f1185da0dfc788503da6aa5852164cfc505913e669de80c69e5710048ce4a6d9e5629b472a4ecb9d9640f40a38f98a7474b944ae89f0a71b51ec47493a51d5d438e9a7947d0a8143260b584ff08fa15121fdc47d07f5431e76590c90886431a73ace75053d3f4e8718fd2a6ab07940f18d36a663193c3268d90a65315342a88d7aa6471ad49c64b7b96f63a2a95ec029257911e62b78478a6271b9c3748ce6a6071b9c3748ce0a57b11f478052b9aa8651a4313527f9d8a40e40a28fe6a3ff0a741538655234d3dd630b8cf69e9b14ac7714f2b9eea051c0a28f4c9ce33cac73851fba3723b9c7d591e782863ffa8dcc4d909aa2e3a8ced0451daa05147f942258b3608928b7c4c90dfd3f4e6a584d71ac929b65368e709ecb4dbc8ff4f2b9ffe11147f94ef7a2464c1c7664eed858a500400d4e3b9c763a8207fc0550831032e89480ff01963caa75bd0bf215e125c7974e3ba0fa110c8404d7f8c7a18fc046897e88f311e42a34b7b96f640d2186d0a31fca0c3484145f38be649826b8c0b10182080a68bceb71dd9301e85f8ec5088a42ba5eecc0717ba4fdc7604cf79d8a42fc22190b6993348bc983940698bf1354a934c039b4e07945884bdda7ce10fc75d4b7b888a40c25bcc0ef09cd095612a8a7296df0b0c33b4b51aa7a516a5a4c4d90a1d2c7e8b78e9695f735c42a68afa960735fc5814aff8a9e152c2a98b12914b22942a993d095cb2b942a9854b15a52b96664854d15a12b7635e81810a9a152c57d4ad99a8a1b3c56685671222395c2628481208200a40b84acd874a58a2564c6cf12212b0e27c820f07d615123f2ca9b0a9a2e92258d27f29560f7425887e4957b1aec35e8d20957709c49df4ab7958615346454005800a40ba54fc6e529dd2a76a53948e94470df4a1a4a218daa16ce42f8861104a16ca4e8c08b010e4cc24a8c11709c5001612080049277022c04382a4926f08bc9c54931957a2172476cccd19b233848a2889491b70dfc8cf446f8de611ba45bc54f16251ce63258738914b2aac2a58aae8e3757fc95e8fd28e1b0dfc7df817d126d14a63668f950d61112e2b390e4882b1b942c98e3a8813191c3f44261882a4a22107c4f92bba27c20a7c20f04c22d5c62f86db10d21f14433874710be1e3c2048ac903c6451c0a7857a8813083c2bd93d3041e09845ab8c9b2646285a130c261041e102435f86d510ba1e6442f878f0af62b644b5440984c2083c1b986bf0daa217c3c7857b144e500c54f823525a64c4a130c20f0af61b4c35f86d50812217c3c788690f8a09841a6844b11da14a2225c20f0d7e1b54204885f0f1e21a43e29403045e09841bd87a50cae2c7c4b5811710c21acc5ca870d16d6193cb0e89311755098635f86d510be1e3c204896b022e21743cc8861041e1acc4f7844b04c20ee41bf8cf31b1e58740f58dbe8897102435f86d510be1e3c369834d041e27bc4b5811706f621743cc882510c21acc5db8b952c3a2eac27c92c7156e0ff42a793ff19ee2ecc28e88b68813083c5bd86bf0daa21943ee885f0f1e10242bd896b2806045c117902f07fa104468b844b1a1110265bd86bf0daa217c3c78d390af60ee611a9402829f047c0a78306841f10241dc820f0c8e1b6c43487c5114a219c3a388db0e361b6c43487c510ca1c7416b966f0cfe0ed44a88ac691b71b6c42f86b3151a3ce45a548a59546) (q (ReplayFast.packedGroup 6 0xa740e58d7124e508c62d9801d14d615547158d05073a09546a2962902a608c446648d386ee1954aca808b002639d2466ca170bcf1accb0488a511a21a4c35e818117b64b7c55645b3803a38ac32c8255046e51041d185b30bce1a3ca6446959b924c3c6c645e78daa234443286e90e3a33a49878ccc8b6729ac2aa94dd0c9e251a1d1cd0514d638ac367839d06ee38f47a7919b05e64fe41d18c4f04f2397476483d310f2039c2f385ff138508de53585551a0a38ac1ce8d452c523e240a9823126061acc46886930d7a060466c92df161508c64f78a0d2b29054e7a7919b09be397200ec37704aa00740a990db292a08c411b85b305b3242c88a4237a92a08dc86d83770732575c16c8b570dca16ce7c788d085b3525486d86bf0daa1afc08088e70b66045c37386e507fa4ca211bd0db06ee2cf45978b372566135c35f83992a1e1b54aeb82d110ca219c1e9871d103a0764aa88a59261d08c686d825516a6239c37486e516ce41645db4153803a23349c488d3003a2334359943f0c9a56647cf857b179e2f2c5df8bc5154623fc26b933b259e351cb0288d10de2196432f865d05b208dc11883ff0d721a543d6815312f61c025e7c01d119a56644698f9f0c9a5122469c25506ee0e64aeb89ef003a233450b825506ee0e64aeb89ef003a2334a1f857b11a62f2c5e28bc709ae1b5497f950f10be219443382d110721c7440e83d311024c3c0ec8bcf14b31b34a1a48d38da61afca1392ff11a6304c3668fd491a743cc433881d10ca1c7442f88390b260e6424a86590e021c14366855511c2554a466c25528822334acc89ef15e6477446848cd86ee0e64aeb88cd13de0e64a2086b311a61b9446888e70fd21ae46498c7910925302469cb27126a326a466d4410d6630bc5e68c1109ae1afc879864f2a1e217c432886705a23c0c38e881d17c24c3c1cc8a590cb2529c1e9401d84aa234ca4a95d5003a2334acc911510e63e3c61ec6d511a2217c42e8ae52096164c99192fe919b1b4c1cc95251e962f441688f8f187900763698b2f166e2a2c46686bf0aa61b5442f960716620e64a928bd105a2196400e55d5a92a48f45a995d90d7e4d2c5b348d3abba4e244694d679e062f62469c8d3178e577412a959913de3e7c2bd92ff07fa2344ad588a491a757741bb86d304aa0e64a9295d705a2359c4f78659003a08d446986192ba9234e1cc8f4b11a5577612a95d923ba56644f78af311a221cc7c44bd186ee1c142b5856d189e2f42aecc3770da60e64a9282d11ace1964aeb89ef23ba2d0a469d3fd11a64a0aaebc28108663a1a6b3c3991e961454a8a87051ace15ac62752b3a1b62cbc5988b370d7e1ba495955d58696419aae6c5291f1156e6277852caa4b0d2c52c55198cd65452444c5930c922222a4bc85f10ba4c8e1fe8a54a51308d447e523996ca45ac6764f9988e231ac7cc5059850239e408e9239002a00649638f010d5a416495f4f01a4da593c23f487389f214744398f012b554a064f788d0a4cf023c53c5189a6f60e4ca8c919a9ed3079479fc6db1ab7219c40e881a96bb0a0434c8f470a2a13145ae4d478dd64c8c4684b95a72a2e52622c37917a30d2c1e74b05859e0f4a581cf3f26e909569a0810f1e8a166c94491890da639f420792fb0da2166c1a782551ad519b62cd8e7d081e2c0c3368d6a96074d1c27c940895f7103c20b934725f6386c52d8df095bb44d472e410fa7a6043a45bc6ff2502163231ad34709f22b24b1485670c6a14fc1d584c5118118d656496291d4e0eac94042bf85e631141b4425384a60afa2acc0d11ed1100e2b2847b14590ce69a995250cb2100a087c3392a7a4d0436986db021e22dc31a85592b5522de08786db067254f49a091890da622dc31ac635160522de17986cf24ce37c231ac8650e3a217c41c86b30c6a22dc57d84110af62c84a4b92c6916f219c40e8861116e58746dc8d2d1ab62c62087c3392a7a46246a28ad9160a3bc4a648add0a3a043a582c6cf05e60e9471c8d4700150ce6a9e83390d76571c32292b70c9e1bbc58286472c1e334231acafb0c6a08142708b2117a2532426a8e029607541c35986db29922c0c42f4afb8dca2beca645267910e3b4cadc4b039606499aadcc34f29a539be3678373074a597ca434a5d89de2972582ce6f160956de29b863aa8a71aaca298508a9a71aaca6943959a0a1b3c9fc8163072a51c2ad6c015024a2372ad5c873258d54c617a9530ab2f56e48e48336903307f49938818ab2b0e747158d051a8a137ca825591873a1b3c9fd558f8b5a05c2ac6c54f259d560e5d984d7172955de3728baaaad3191cab45571a91e2342141c283267955be369834aa05f4a24a29902eaad7153c46855698c9e33422e8c4110ba1558632b9108aabb2f1c468555ba7fa19ac3668f0d12224e1254fca9f0af5554ea138c30aaa32cdc2bd94231681174630885d0a313195c8999188a84b1354a6c8c00a6534b1c5d54fe988de0f5a439d30d10e5383e3278c46916f2184b0e885f0dca3ce445b87e89607541c99487e895f7122c7f4410f8daa21844688169021e383c581942515f5043e359855318de043c58b865b16312b4e3748ad2aa9f15b4063466d84fe591c916866d08fd047608e8e788c6b035431a94c8893f154c24f5189829e553c6f18eed2311552e2ce954b2cd5) (ReplayFast.packedGroup 6 0x194450b8aa717aa154c37488d10d7a2fb208dc01d16b61ba4a7d81018ca25322007c00f02363bac080943f114a14a4201411b82360404007801d029e09ec35f86d510be21a43c787c507720b1c98a842101c60b448f5838507690b1e12a86b312f6359a13dd3891789057e293911082370404007801d18aa1afc5f58f59077104060078651142e0404a1f88a50a5214743e541018ca2003c50b801d029e095436983470202239c7088619023625f413d4101803a053c82c8bbf0dd25572007c00f16961afc00e8b710daa217c3d28a95029e2cdc08090590e1a2d7a007c01d029e15fc0078553151a4164547837f152e04cc995400f896a19442bf8897046608e45108ddb07fa10041ff85b1022e0bfc2f0800f0d7e239c36a86e70dd2035442e87991192057c963851d1749003e08b8239003a053c12a8069258e1474163800f16a9178654692c711ce1b9c54c457f803a053c5a3801d1522154c32888e70dd241645ad44b5803a095425a8553151512d63288b33144210043698b2f00d2239c28e84b4870b0df428a415f8d7e1b5443487c510ce2074432871d10be1e3c3a98e6b03ce29148b087110e1e0e1c1c2918b02be4924048849723264c3c25b857e82370074369811b096b08141a486671c01046e5f88f69154d003e08b8233003a053c35d91731c7e217c43288690dce1ba43a988350f8a2a8c55681e7023629148b087710bc6178403084b50e26003c3db87d926f246842144aada58e2b02551c6e90dce41644d14a59a30a219a510c6b314421a44347933488070954369801d029e304c452931109f2100c1fe851d0a1210e403486170692409a3e5c54b0aa6194400e82550da601a430b840103462b1c58b856713e22c341a492e50f95278e9ca92c693b758949eb49a3a58e337a4d0cb1d14e230ba24ac85f10ca20e438e84948673163c32a833892f719344bd499b9826154c55a497b8c9e30424a3c4f92579169e2d3953088f313fc23c48ff8ca25942466c64f293d220626589da8bcf193c44044df8d9a4e72251c0ab09bd03ce2a680f28597117c165446b8762385a1e0c39d1e490e569a38bc2846f1934b1840bf81c63bca01dc9f126d2268200ec01d06f200ec53580bf22160a5c11b81f32b6908de00e803b1c5602fc16186d305c20e545358237073e34142b9439f9a0a11c46a292c4846f15c49a391f0817f00ec1ce801d1a0a29ac715815b24e207cc72e80bf29de49cc14e40bf84aa007401d839d24e229ac715815b03e6397468288a90da6186405f80c7059a0a740508197034247344e1911f1c560e749388d0502b607cc06382cd2a0a22a42738a6b1c363c948e486af25f647ec2a283f107d611aa01dc255003a0de42f38399046e4c14369803b128e0f0417086fd0df20e841bc817b0762149cacc934f12f646549ce84a30c32430c81c90bf036e15dc10589ba846f179c01d801d06f21b4c7a182370ce623fc9b7423784aa00741bc86d31e86179c01d86fd0df20e641d08619115e0e7c466875f2a0a12fc4f78ef11bca55bc11b439f8dfa0e7cacc86770c0f1314516403b803a0de42f383990076181c982894692f70e641d0837926de0224043899b1e1d251e8858297019a06aa40cc8190ec70a5c884460784aa00742f38399007623341be83790da63d0c9b782d913de1d8c9fe90e52a1a131c1a58607048a0b144a386bd0d7e3e3c5e391dd190e08d482d4607a476181c3558bf713c6187a4a3c6d510ba1e644a38c2529be2a724a3cef129911d8e01d85e70732095400e82d91de227bc369861917ca1d141a582378ec608da466c37903f2432c04f899b019b06bc08295e28077179c1cc83a104aa00741bc86d32b32386c09f88cd05c24c1401d90e50ade4d149b7403ba60a0f040bd861917ca223c7e7903920ce42148628fe7189e442415c81b309460a2c14b908d1e5e020c01d80cd23a1233600e85e707320e7c1bc8f43119a1b34872856f26de4f8c04f887f23fd233612a801d06f21b4c7a185e707420e7c1cc88cd2b320df430c8be51fae23fc9b7966502a2251c36a885f10ca1e9438e8b6910e2554459e494786961d8a47fc37903f20d2c1eb48cdab3207f423889111d4e159c35390f90a7e3e6463584811c820b8401594168bcf00741bc86d3188a0b7c2f388cd1f3623fc4a392f70ce60d2c88f83d0928f1b4c12a801d188a0b7c2f388cd0cb227bc16888790d722d0a47fc8d325ee19cc2b893471c89234e33b8879098a132c4d148cd84aa179c4f786d3003a311416f87010d72233446988ff1de255c447f8255003a1b4c62282df11a61c043668e290c320b841bc910b052e56b41a5911b20e923fe00e86d3188a1c04354963f05164422469c7010d4e1c142b8856f298e3912466c47117a1179e00e82d98caa442211bd48f2a462342118d3f50dfd007612a86b306ee007471586590462525411b90db0b660b6442a88d10e3a1a4435d85e70cd64cec46695828bcf2ec49878b928b6729ac71586cf073a0ddc71e919b05e64fe413c8ec910f20e8e2ff82be846f09541189495003a29ac2aa8e2b1a0a0e746a29629046e234c0a985e71de230f435986930d7a060454b92df16c108c62d9864d142e00742d98231074619341bb943f121615ec7cf8593119b38ac32c8d0514d60e741bb86b3266e400c168826f07a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14b62ab852c95cb48bc260843707e614fa56cc6e70aae2332552caa5128f0de4ac84847a67619f434b868f108d18ce27c86530b3a37c44a3863325f52b5e20b8503081e2b3a569c151158f0dcca4548bd8d6a22f20c9d14d032520568dd881511212ade8ef83ce94c70ddcac845eb8bd6298a55ad30d18710cee01382f506752ab60ab8870954b38ac1ce8d0524aa1ee45b790d507a92a8e179839325764fe2379c6f307ad2a5e682857314d52a4609294ff0a112a3eae094da951b37442a78d9494e704949de497f8d561abc53943fba58e0494091897f07f51f7e20087df2c59288e1798fc693c70bcc2bf8373294a0e943dc49db8d9e0e946af49a1852a003a4c5c27d1315266e05095ac92a30e4c71a48dd8f1e1e9435048c982823f9a43cc60d08a618123f2c6a718d51f7697793fe8fb31b4c1bc94648f970de41cc957f294a528c5eb87008f6f131c26487048ee315bc33990e48e8b1c44610471396ba4a1a305c10106f21b4c2d7801d045e389c389874522120a6432286550db6222442f857b104a182c2dd811707fa4b1c46e474586f20e6462282872c823a1c1b586a903a205aca4d4713803a04043699109052a1d12388c02b21ad1c3ea8285148d4344e435088708e1b05ac344812529fe4b1a09bd1c7026e06a2267c1d1099d1a4e72991728bc716444ed45e18b224f5a2d8c6e715a5111e1be951887ff2adc2a883fe88071f942a8945087ff152456041018b5e04040f7c00f045e390a080c101287e003c117897b1a8d0406007822f03de25ec0808d4683df1934007822f2842266c6a341018a522292007c255017e003c08086cf16020ffc6c2801d1a26079ca208d75234207bc9b543ff801e09541ff8f890bc604021ffc255001e02fc6088b0114e2191405f8255001e2c0437a83732c9a3332080c255001e02fc5808c11126a31e205fc64f001e007412a80bf2882100c34986bd11a21a6c37281012c1a2c9a080c255003a003c05f9441088e193c2d885e10d261af446886e902020ffc3278255001e02fca2089a08203040456b469384aa003c327801d017e510422385b1161617846d181e727b62e722d8cd1f25421ba43728caf1a7215fe17983a51f8d111e12a801d001e477405f94410c9e1b4c4688349040a2b9c7004403985e0bfea168d5b0afd02fe0078255017e100c17f8ad91f110bfe20180bf088e193c95082fe888f003c12a85e32a710bfe327800f04aa1acc6d586e510de2344417869105fd100e05f800f04aa100c2f18f888807095400785b1017e193c2f08403088e1af446885e302024c0a2f1c6cf058d111e5388c1c88072c2c35e88d10dce1ba458a8acd15ad02fe22380bf0c9e047c20140bf888e154c12a801d001e053c3278bcd04aa003c47386e70dd2309c05f8be0888f095400785b123ba193c5598b0b0bc63e24ae68b250daa100c43281170fba1474963806907fa111a2f1c00f04aa2b148ee801d029e193c2f18ad7001e095447386e7162a02fe7ca80be8bc70b9c35986e906fe1fa4a7583ef0f36050418a45b18b62007412a800f1a3e1af4852864f0d9e0b1cb398d288b63095400e800f15c62fcc49a8c5c8aff1b6460e44b5a676205c5114403801e09542ee921d1bb50406179810087ff079c79f403b9a8a1b3ca8286ff270215ac6b4400f8076003c2d883ff142e15fc86d8a171442376c1fe8117258e541c25a43ff8b62100c01d800f287e41642bd86e507fd178635987bd0f7e4a543f445b184aa27bc2bfd059080700ec007864d080512d646886bd1715100e25a8a1708061ba486d94c888073a8c2018a2112a2376a25acbd9287e1ba41ffd2a11815003e00784b507fe159617986cf1a8a0b1c1d2938106e622749c890e910f243dc2ff44b5a0b20ffe01d864d001e0ffc50b8a950d9e0b1c20186e924b65322201cae529921b9c66443ff97b21ba436782c71816229495040bfa62a39e495f8fc7084202fc00a81cf02e6593c2b2847b1bf104067e3916d084100ee01d800f074a19441ff854f0aa64164080943f142e2a6a080c54b0a9e1b3c32882c703024e049b981010daa19642c9848f28510ffe01d800f074a0bcc328825514420ff420080690806285c6ed8117258e14741ff84b5272205442bf95f1252e55da2bfc65114420ff46ed8117258e15fc37386e51b3d15fe3288a2107fa376c08b92c7142e1acc468886f0d2645445d090fb173112d63288a17074a0bcc35994e311a24e4434986bd030a406c5d044038ca20ffc2bd86e529910ffe82c803a82034dcc0c292fe8077003c01d81010d9e0ffc2a5838508062bfc59086db2686217c08b882513c5100e56c818126e61b5497f8593292d0ffe080803b0ca21acc50b8ddb1442045c1fe92c71de2234434986bd17422d8454b8ddf17310bfe34986cf0d6615d456c818508e6501488341018076003c7cf8101287e2b64452403b8ca2003c01d8a1705fe154c2a590db0d9e0b1c54c438595ca0b1c75142ff8ca200ec1c28a2107fa376c08b92c7142e53243738b628237168ca04403b8caa003c12a803b0236194412a8a2107fa100403482ff070b1ba4a6442ff954a0e1434782fe870b234435e8bda807750fc4528d450dea159c28e803a85ff1b54b04885f10ce13e49638753103a147408b871b17bd0b1e794827b9f2a37c208dc01d0236) (ReplayFast.packedGroup 6 0x1e5c350419983322cac1658ca1187e1adc302938d1b2a193c40244338d3210cc7e14605833235543028cf906ee1b94aeb8dd8833335543028cf906ee0b2c0cc80b1018a09e416f836b115205ac6ca84e71ba2371426b8df5032a065c97291d9053a376424184731ffa44747d381431dc137d60cc82df0c0a573c67c470f850e31120cccd550c0a33e40cc80c302c64e447a386a9050219dc3804199833235541658ca1187e0b9c35b860519f22a0c72280b30e1e37643dc86e50c8e1aa435c896d2c8237146d8826f09de3fe42c993d31ba906666aa860519f211b434c819920d237626aac605073233e2302d3410c09354e8a988709a9f08bca5b4605ab3237546ec86051b8a365461f86490d6a0b2c6508d4f2c3921ce27788328c0b37546ca8c3f1bb21ad41a88d530c0a13e46ca8dd5059632842b388c51b624b9428e88731ada185c0998de508020e3c7f946058c922a3474488290c09354e27c86e90a7e15542b388cd1ba1353e8a583b91775064e2a8811f144e07940c948058e2e452c5134605a2d62eea165cc3f059618146ea95991bb2164ca428bba8c0b4f4c6a742cb987e1adc1658dd1100a37146d885570c0931962ab854910ea4d3440481d92ad918166ca860519f21ba4466480585962a346ca8117258e181467c8c3f0a4a2eec2088dd50ca24a22165cd4f022e0de40fe81a91da620146a98dc5258e0b2c28e8c6514d9354e6a7837903fa06a40a88db109de3de42978d518a963652402c1171a9e0de40fe95f50c0a33e461f88051016452c3d686a106fa48fc1e94d4f8c0a33e46a4cc3f05d24e346ca8b2b0dd2193c9ad4d418aaa371444a8db099ff09bca6585328c0b1b3c8cd83932642181265cc6b71e05319628f861c97fb191c3278d48970317c4166931c89230f7424884af2ac6025a47dc30902661b8421e88fb0ac6457c21b878b005204ec73848fb970248248d188fb209a3e940a38edc97031b847fd452d89de14b2576c1e50aa2160a4eec01724a125460fc80c68c0b18144a849558d661bc4a1888d08dc71b24371411dab36047491a49478b36183c36494931c920314166912f228524c61b892d292470d0c4a3418983122ff2302c371114d06260c48cff0c0a4d046a747a3ab36575a0c4c189170117360a79489254506263028d4f0cae1e8c6a986470b9a354432d86b701aa0b5c33f884910a6442c3c787e90f8a2bb49ed8189256e44e465c47a38f462e0416b89230f821c7433f864f1a81248e3028d4f0ca62e0488582d7228e2bb23d1c6590c0a353caa28cb90c0a353c00d826f0b9a35445c087a306fa455c6aa861d22e6378c42f822f12451e8e3d19224914f0bcca7b82be8c0b16bc03445cd80d218142e686470cd6354a2e6c6050cb21734453860f1aaa2554424884b1072218436a86910cd6354c314826f126232e41b994869263229c3078d550c0a19645c08bfd0cae24c45ed49558c0a196433f8b8105ae4d0467f49318f261c7433f82d7226633fa453c5cd0b36277479945cd98ca17343078d5521e6217c3c788a7045e500c5fe48a78b9a183c12a8d548b9b195c632859b0c0a28242e693a9045e2ff49c58d550d9253b478946058c0a229c3668930914f181432a80691702255465c964717fa1b4445382451bea08bc8cc87930eee284413482d719fd37d630289dd1ad648d2498c6551bea0b1445346058c0a33fc715860519fe24c403486cd24de1bfc38084c70732097a498cc6517fa091403486cd13fe1c046aa837d126243ca302c06913fe18146aa89dd054608fc12a4605a1ca01a41d889ff1aaa053c97486cd1c0232e432b8605065e5452302cbfd05d201a44ff8d550b361b3491d8605164e44bc1f4940b045e45f270bc6b11c2309f41514e01874a1c026fcc9ff00d1004e009802304863d126d5d3fd1a8a587c0634077802601da6cfc31d0691241e120823f0059180e35882210222190a195c2cd065617fc2f8831f0c0511ae483846b03ca34ca6c6c60f141135a65fb85089acf182c0a74d5f9d7e3b0c2958e769ab7371464882471759351e326941c8e270dcc1cc87132bad336695f86ad24d92b962c990fb100a207c71140a386e631441bb83470a1a0dec66c91230f1610e48af8ae5086e02cc0618c91003231f40ba8157014637ec80b4cd9994231c4644842306ee0d1c30e90b6993708bc47e425f84be44ba643c6b71d3931760ea800a987b02c405783ae987317bc98340cf819e58ca5f0cbd727152f6e8cc8bd7845e09525eac4a5091221aa5e8c36125e12f3e09d813d002a02bc88d4b218392072c7d744bba4c212ec5904bc38cd6229a5dfc07b00f202c49cb4bb7818a475a5d8d37527892bfe0d78aff03592e76a4880c123612dc61628e2905392da69ba847e96bb4e1c88c4b5b8582455a457cbe5115e455a5abcf711d26050c7dd4b55a7b207940f18d028ac710e421b80b30ac52d4e55a843692e346d44b8433da61a049c97d833c968f48bc98386fe965f1b3c1ce959714d525fe353897e964f132c8fa4b25a0fa12cc84146e38c1e1b8a590c4c70b19169e13e85a6963b506ca034b0b8c9e547a0b0c1612ba6455a578d32102c20d9a55bcab707a11dfe3bf8af096033c8c7ff45a18cae168411f85d285471aac73e90f0809b0a8c0264aff838a524256bc6cf0b7a2b5a188c6e70621)) (q (ReplayFast.packedGroup 6 0xfc40388ea101d241c415882ab210e0c4c837407187ba41fc038907101da408c22881471efd15660bf900888a301ac057845087bb1a2484084a9015e15643fa87f30e4e1f343f1872b07ba41c407180ed01d23c64811848d10c618d2228c87d29050f76541868921020abc15882ab20f2421c83783dd1e321cc483d844f151a114475047318e823b94293852b02f61cc48044a8dab9225321eec0df1d4242148438a830d124204227907b006e122492783dd08ee101c13387668ab32a0c34490810192136c24684891e3241ec071907105621562000c6892102420c0008f1901be038c0708ea120e22a3433c8071210e421483f844f17aa41ea546cea100b61a2484084a901921fc48d28acd290501c634490810cf2421c8f0908480031a24840908309522a0c06480b300fe00047e4805d03821cd454640018d12420484184a9019202cc05880ab0002408c073910f1d4241c402d807116574694566ced320111566843844f210901c60188a830d12420406487230fe201c426d86792b92125c843844f20f5115e75080310d1242045418558800301fc3449081210612a45418acd24a6000422b855920fd115e02d8ea12246115c8424acd95061a2484080c901662a363f884db092e2a32542c05d1f912a0e8428a83087a30e454180b3210e2a14546d28d20f52a163449081088a3a84074867920e12a0e21e8689210238ec83e843f2bf241ea53ec3eb0626120420c906f0c4217249739054939f3bd489f9054900b1bf483c4631815e18c238fd483028e472c7bf468981de03ac341c0af1d42408c318d483028e18c231ad4830c6321f47bf46258a0e3dfa302d0091da63f22297d0231d42520c0a391811efd086e10d94ec893f1b3cb1e8fae8857285c5b243e787ce15e421543e78dde378218dcf7d1caa098c7c243118b2a51a20ccc4d9293105660a78d3f19460dfc67d415582aa33e41b98159165630fc35b81991b8a1b9c2a686f512164b4c3228db11b2a37646ea961d10de13bc2c9882f10662594650421384f219da0cccd9502aa33e461f86b706e6056459581991a7a0c44a1e90591bb21b941c38dd1159a147410992d31b62476c18d8ca0870f193c8ce431182b24e346ca815519f20dcc59581991a7a0c441be83a5194218c46e8851d25a636c48ed831b86921812188c15519f236543278c3f0d6e056459581991a7a2a0c76d802b005246b46b684d50426374427081e71ea2081470142139f2a159c9998625145905660aa8cf902b213ac6ec415982b237446ca831107fa18d46ea86b504250c4631a8dd50d6a05646e88d9506220c6c6ec82138dca084c103431b862205645468d95187e18d46ea864d0d6a37440aa8cf906ea0a0418d8cd902d637145dd86e728310c6e26b846d040e384c8ba84b9262e4762188c6351baa193435a819902b237440aa8cf91a7a365454684d7080235b46d881ed06222bdc38f8dc50dca0df453986891bb1084e0aa8cf908da11cc9348dc482b330fc18d849f1b8a1b9c35b815519f20dd46d884ef1aa20564a4593b702a2155429788092a9221d20acc31b093e37146a8837d1b6213bc0aa8cf906ea3284a5d815906ce055467c828127a637645428dd482b30c6c0cc8d3d19420e1c1be94bb093e37146d884ef02aa33e41ba817b14fa067c35486f50e0619142aa8d5105ce1b9c35b812f0de221bc8ae888507ce1e5c8a883010a5e084c01f8158893f0df40aa8cf90bca1abcac0431b833234f435b815519f20dd424f86831b8a05ac18d8d950c9e0fbc0ec93f10ace23aa18dc15519f21b9418d8dd88d071b9c0cc8d3d093e365431a8dd50ca243fc16b8bba8c6b055467c851386ea4b4a24fcd9502aa33e42a585131b8905560cc8d3d187e0554650837f1a920dec24f8dd127a63654165854b2b36371470d856709f236c4aed8349027e1474302c1330c2e3f9a24fc575033234f461f8d4902aa32841bf8a8d1b2a0dec165c6b70dd2193cb1783ef0de246440ec82ca82ab0d440aa849f165618142a8854d1ba2395c6e24605893e2cac0aa8dd9187e0ba43748d950c964d6a24fc1551b2a127c546854b0c6a371224fc1991a7a05546ec8d950c960dec61f86b70dd21bc43cb87ad093e18141f7449f8dd205546ec8d950c9630fc35b886f22a21b3c1be849f100a3504381449f82aa37646ca864b187e1ba40cc8d3d0d6e3c0c42486cf1ba2135c1be87030e02155432c916307661a0a0aad59b165605541be8c3f0332273c69e4155a7020554acd8c3f05d21ba45958cbf1aaa354c952815102ae37146fa8e8922ba1fb408b818309f24b1c2a283fd08da127c6ca4d53987e1adc37491912c5e365265fcc3f033234f49128cbf0f4a3fdc6e84155833234f461f86b70dd20554acd8b2b197e37446fa8f5e997f1b3c61f96290e0636c46e2855509de15340ab8d530a5d055613786590caa30fc54183531aaa05541bd8df511fa32fc1178dd1054a027c01d4df58c9e365265fc37b187e1adc47e8f03045e212414f8d9505a253e20aacd55033234f43678c3f0d6e1ba41a88a83165632fc6e88df51b8a18cc6ea864d11fa21d40aa822f0eb20b44af64df5987e06647ef8d3c997f2cac61f88050e0637146d8855509de047c65f4d55ab362cac2a8854d1ba23714402c1991a7a0df41bf9629194118160ec86a08597) (q (ReplayFast.packedGroup 6 0x25340658725055e0ac4155872b20f2421c83790250c724b4483f4111815e02c405992731e3201fc0738ea1006203b483886892102012484184a91506032482e894d01961c9415882ab0e56421c83792d101320c4c83f405381da02bc05880b324e63c640738ea115061a24840805100a6417483d894d237a49d206cc0490a4e27c406c817b000202bc088817105e604fc78c80df01c214ba09fc267000203640bd8111015e05c41b2906f0106590c83c8d350092420c0e182d102f23a840739023030e04fc7bf41798d12420402490830952000435686a90d5e2a0c064806b00b600c489495bb10ee417483f84970c0641ea06cc6892102012484180010192033c78c807f01b2408c07380ed1d4241c402d803102f204347e4820b015a40240f8809520f21f9c394420b8062462c397809483e3039c75080012c8606540a18f7e821b043492b41798092420c00081bd0382070c8048fc920f20cc497240d9819e3c6434490810092420c2548001150603240ec857701b241e48908fc9021641ec0a08f7f043a520a085c4972aca3b9206cc04921061a2484081d9000202bc06c89bb076641c407480e3a906043409c40d98092420c0db8689210215dc254820a819f1a248408049210612a400080c901be038c0708ea120e2408c02d80cf224241e41d982af13762cac3ae40cf81c2037ca41404981b2042c0679023000202bc06f8f19009205fc0c390091efe40fc09fc04513d5042e06c817b0093012483d8001019e408c0bc86ad0d521a2484080c9015e03a406f90711e3200f424b8ee50e5e1d8433c90870dfa41e41d982af03e213440058a8510ed012600080cf204605e454186892102032409f8ea101d2037c8388f1900fe291c22f907d00c2129c106821d1efe00e404a872900921cd483c82b10215087622f8f14841b061c3124179836a06cc83c91211f9104fe03580d882171bf484340d98d06033e00086ad0d5202bc0738ea1019e41ec005807180e23f22067c0cf201202bc05880b324e63c64344908101ce3a84055927920e2000435686a900163f240dc8679210e1bf483c82af0d12420424b8a8300b619e484380010d5202bc356800b1f9200c4422841d2b761cb483e907f0e4e13042f78a8c819f02bc05880b324e63c643449081092e039c75088450e521f1c2c391350a76149c3a0907e817b3a84038c1430c4900269f7900880030004004907d017a3c64067810b20f61a2484080e920e201c403086892102129c24b880501ce408c074907100fe036439489cf2109042e91080cf817a3c643449081001241f40008a83016602c40558ea1019e408c93c810b210a05e4106813f20f5083611780ab016602c4811927920e21a24840803115060f6c422872d0faa1f3488082a1080e19e4360929125b64c020bcd07120aa0f748de8ef4827f11742e480688217000405580b30162033c811927920e202f478c868921020004246907f0a6e19e48439361242d033e0ec8036817b000406f80e1006d01261be83b301b20f544db4037a0461c7c7504009800202cc84284530be648ba000c0b30002002483e908508a630e421c850b2259002634490812106135c05780b101661a248408577204649cc78c80e71d4200c402d80ed20e212a454180c9108a1cb43ea8727151a25341ee82d310ee156c880842d20f6175c2e4845d0c350006841800120fa002478c80492046039c01b845720fd00de0738ea1006e1a2484084a91506032405e84db0fe61cac42240bd81da41c40738ea100fe0184344908109522a0c06480b3015e125c189907b20de0fac15584810c4202f43eb87830e6e4ddc0de8fc92182402205ec2ab07d6018413b92e7041a415432180bd019e06f40e0900902163f2205ec7271f1a2a32024c03700fe0184344908109522a0c06480b3036e02f492987370fe211443eb84db1d42123424b80e920fe41ec8388049210a118453e40bd806e1a2484084a91506114475080e920e20abc155907920de04fc3fa87f30faa1f8c395821d20fe0f7c24680bd095e11d428890090a4e3f241b18178843b1a2484080c906263bd482a821d24360d8c2ac809a8627125c18983eb20f504fe54186892102032426d848d210a04fc83f445180d6076431844298a0e41ea01bd087006e099e83880e901da1a0a01bc6890cf24202004c00120fa420c344908101c641c4004803700e319e48434037a0fe0f7c070902301c641c406f8ea100c21a2484090831506196401b807120f500de254803717aa12247cb87f50fe646bc13387cd0fc60aac203876708ed01c683f80e1204606dc071907101be3a843449081150602cc058807120de0aac43685d70cee4214916845d00d101c683f80e12046038c83880df1d421a248408071051e0f76750905d1afe4152038c3df010a0184344908109522a0c05980af01621c8c3e880d923a610a483c85d70a2219dc7e486f90c6e002a004c0e1204606dc071907100c21a2484084a9019219e48429087027e41bc155963300121f54038413f86261c2c2f693748013038c8388061019202cc00483db0e6e41ec3eb804f08ba29f2038ca830d12420407190710cf2421c254936101c2408c0db80df1d4202cc0578429109e14442eb8fc90e1641bc4da880f0ac2149c1fb847f0d6200a4367813e8003420c00083dd20fe) (ReplayFast.packedGroup 6 0x69627c8541258e50f497941838c2244aa0bfc34f13b505e615e91fc82bb0d0c531413f848e19f4423884b0d1637b209dc8132a650456535834a82233c5c78e82631c6d0436179889c820f352c5fd8cb70d7a24a207cd3cf19f503de2cf85d281eb07fc0fb94ef27fa031a071d1db2749037e8d195170229036632992b081af1674936823f04823a5423e802c8097012c082819b024d034e1238000819f0154290841881971aac2e18508817b10942cb85de816f3b1c1329096814f280c76340a5909a3a2204dc64d05ae56fca8886971c65025e1d282be812b08bc9ef40758c9a08d4a0c869b27bd01ce32d82d72cb101c6460805b8ace2444167870280a70974366937c80933f0474c8145203d00f65b78c44806f422487085db21b100ceab184748063149c2434009aa0a4412003c4cb018d00060049023000242042c584e1000242042319084800300040198009204600dc0248201007a029405383b1000e21ec018907d07c20a6414b907120ba1e241ee4049800e4734018907d0012408c0e38fc90396420c28884cd1c7614740c4403d800200248118007006600dc0fb887b1d42035c1d8803120fa129c030829900a60f8201bc007239a002481180010066080c0e38fc9000e3a840a18036806700c483e84a700c2001c2668009204600040bd81a1032e3dfc80480f9007a3a8471d814300663f240e380490412016c00490230002071c10481bd0376420c83c839d12b9016e1d88ea101ae020402d80bb24ba41e48388f8b055e41bc894828f20b9016e14d8053852e0a44838905d123e41ba024c0070012408c01e8ea101ae065c80481a5006241f425380610b0e420c37a81bd05360a5c1ee907105221c9cb19906e807b47340034031800e47340038009204600c401bc33f1efd00c6750803120f6002481181431f92071c0869257005200dc2299084806f04f44bf8445086e4ba40344031800e0024811833f1efe050c7e481c7021a113409e897f22be44b484240078062001c7e48037017a41ea018c03720f6000403a400780623c6400490230002071c8e2813d02723b4c7bf802101ea40240c1804900a614942c39083000e41fc01e926480a7071c09e8a8f0a3e3bea024c03720f61174842403d858613148fc4039a65e1d12018c001006e41ec03a84cd0012408c0248fc9038e00c421e8e3b210a0fa40868437027a25fc8964031807a05ec78c8001006e41ec03a8ea1006241c401c905520ba46a48de909e807300f40bd8f19000200dc83d80751d4200c483880d1007241fc1f58f8d25ea2a3201cc009204601247e481c7007a05ec78c8001006e41ec03a8ea120e2034424684a525f200e439686792b961f54843845d0b92113c30d907d0bae474a024c001006e41ec03a80bc807b000401b907b00ea3a84842807108ba00248118001038e080c28f813d24ae187c30e8027004235aa01cc031213e1c9439580d1012e3e5c0bd8575040500de0008037087a111403d8ea0806f3c6424b8009204600e401e8037016e490402491b0806f002481180371d42016c24b924124ea1ccc3fb886b0aea2e740049023079649d43949079006e014c69a828b0de9014e83c80d100fe1cd40df81bb0c09012683c808901163d2c804906f06a6262201ec0391d423c6402487cd00723a8478c803d0093125c3968844807b41c47508497007a1c9c546840520fa114c33c8c39210d00e68428001273100de25584a9210e277c84140098002002475080371f9205048bd8f7e806f3b4c0048ea1000200dc925922120f640247bf817d2392420c01c843d08ca11548408b2501b615dc08591cd1e3100e6000807a806f0024750800100e50026004806b03b2051c7bf94830206533409d400980d6076401b9083028e3dfca4180d30d5e1aa435680091e3200c4029830906620bcc17a90790a0e41ec04d80cb20fa2c945668031210606dc069817f092241fc83c80312106016c024809520de34d401c409580fe486c843809505761c62065c10302723b4c05a900902fe124483f83f10982448c610887920aa486c13a906e8137141c83d803100d610f447b84452246420490f8ed320fe4c34804817b0921014e03581d9028e3dfc8d19482809310a4018923701ee1f4a004c06b03b200dc0a38f7f2906034c02d80e323460734804808103a641e40258087210606dc081830905e60bd497d812707b205ec8718507001241bc69a835300723354295907f07e241f459288f70e2900e61a980810aba0572004d07903b20a24147907107aa41741d9833316ea155c5b94001815602bc00086a900a6408c0048f1901be3a8401c817b028e14bc7bf804b067900e600480cf1e310026024908300a6408c34490810aee12a454180c90196136c3f9872b013600e47bf805320460364057817b02fe0022065c6892102125c065907a80731a2484080492106014c811857709522a0c0648039030e042c83d80cb2aca025a065c0d90d124204059848d270a41fa029c0531efe039c7508001028604347e44053815e02c405992731e32039c750803101da0364024908300021aa43578a830d124204055810722d240240de80530222087c61083d90196572c12185af0b9241ec24b92750f9e101a065c001015e02c405992731e3201fc0738ea1006203b483886892102012484184a91506)))) (q (q (ReplayFast.packedGroup 6 0x1b8c6748e3316c9006e022852900350116022801b0ace1ff4956805b0d5e042a02dc16500364ab42b387fd0d9a2ec2022c04527a6006c022859b0d9a09ea022c5670212006c225805b0a0e05940548f95024e011427c80710bf102a60b2805b00364ab427c80718036159c3fe92f70d9a04c446281cf2416560433d405b8ace006c3fe844b0cea351445d93b700e24ff482093691b56039402d81090d9a13e401cc03923fd01c62b38ea724ee27c202dc0ed01e23a9a00dc51f003601c475380e10ace02a4367805b0cee28b4163862f221502a60388ea70ace02a428e80af132228b2054c131069201c475380e1015222ec0ce80c701d64e8c723419d803602a40388ea70ace016c33886a7021714fc1c785088037159c3828ac90262244435388c525c61a94a03801b069214fc2608be52c720554b1b814e8037006c2b3940700e23a9c23186168037159c56481310e0a244435388c525c614fc0388ea701c202a400d8eac81c3159c25c84bf1dbd02a62b380711d4e042405480e10a3a563c4f840e18216038405480711d4e4fb445d8df7232a4a1a085c5670262038428c8ac912221c1435388c525c658da070c0a900e23a9c0858911097e0382085cea70ace1a9c33d853e81c3016c33b8910815301c475381310ace02a4353896d0a7e231425c819d12161474070964b09c903860388ea70ace1a9c29f84b90df2086446940a980e2159c02d891109f214fc462819d116e18bc37a40719176159c05480e103f6065446285430d4e016c3ee807081c3159c16386a70a7e130405480e10a3e463c098858b0692141c28e81a517ba3dd412a818918e2302457c874b1a1503862b380a91a8a4edc96c89f081bb034408540a981522b2436788bb01ba046403840dd8152159c9db8f950d9e395c28c8df08153083409888bb0ace03847d787030e0a1a9c32c853f118a11b497281c5043e541498480a901ba13340a78155038218646f441c189ba0c6438440dd9f5e0d1a054c5671f5e04c438287030d4e23140e288bb2a0a053c29f930925ca1304236865904ea02a4034861701ba0d246f440dd82aa3e8c26e8c89061e20c495c40a98ace1c1438186a70a7e131410e82a9026223140e288bb2a0a053c98492e508da19647d785750a4e10f41008267069205ec0b580dd01523cb485e90b521460c342538159193a042c84940a98002017c06e857503823f8c77c8fdd095201fc0e180a88383000402f80dd0aea070485989191e4e12a408584dd212632720e0c1c10966144451c855e81c309d409881c9016202cc0708c3d0ace09dc48886a70d4a14fc75c8eae84ef4a1c33b41c9839204c445d856704ee1d3c16784c5075e3a9410042778392083413a81310ace244435386a50a7e23149718277018a099cb1b829d0e22120213bc567122204c42db896d040109d609888bb04ea2edc76c427581da159c38187050d4e0b0c29f84c5043908362b3820d1459099e0cb8426841b159c10687050262244435388c525c6006c75680c507c605ac2db420d898a083410e821f81ce147c9d181310692147430e947c843b22ec2b38feb0e9e50ac462420d898a19c475741658ace28b2098c56702620ddc969820d02ca087429f821f018612e423d84c502e23a9c3828027002a30ac1e295df1c4e0a7210fc16511760ddc485821e84c7413482284411d2d05962b388bb1bca08340b28a6b04c6313c008851f0695098e3f291e4843f159c098820d043a14fc1bb8481005205c409680af0ad238247b2421d8d4e1404a3d8702841b159c4628543046213fc2629599090104662b7860681f3148428e94670a4203e428e8dbb023207b46978c2d268256646e094ad2b7e2eb208cc52101f2147408c420b9b82048611a8bac823336eca338d8309ae206c40b8f0319ce0dcc6dd8e31121652b207cc5210a3a03e408c9467024230d43738717041a207c884820b1769048628e852128ce03e43738120823303e4373852102321524090d34d0fd2155c40b881b1af1046629080f90dce147469b821f0fd21ef49ed8bb481f3148428e80f9186a07940f68ab917f20de42908c230a3a30d44858c17253e15ea07cc1d90dce1474290811903ca07b4286812101f234942ab88cd1a3103e6884890b043a098c07c8cdc84c7152437382e91d1245743f6811718ca06bcac292671af103e607c84d719a5087610e80c318c503e6a4c94d702a206ac31180f8824307943738c030aae233458341198a4214740ec821f0232048481e94b10b660d2a090cda709de1b9c09081170a0a048c0928263158e0996a758c9684c7045c53386e71da64574a7582e5192e0e041d28fc71c710876a588a97069504861b98a67035206bc84c8d8b02a2059c0b180a100123fc46e941198a4214746d384ef14ca29840ec86e719de0ba410e8d8b22ba045c08c811f164604842868263035208440a88fac84c71b9c174915d022e1c5c8a5886f232245441bd86a1275a05447d68ff10a660ad48d5421f8a421474a33421d91fa33ba106c6e70e2e452c43a87590fd2205c10e811f10220634513820d02a20dcca458c971122322210ecb2311222c42106ccdd112233ba105d3d30caa37348b58dd2841351e4a7e41f1823e2c8a0e9c4ef28e90736236815119b106f637394c8837705fc0a741838822060a0dbc4c722dd) (q (ReplayFast.packedGroup 6 0xeee26b854f241a54dc42843b996be2e3c4fb8b4a875f0ebc2529046875f4124256904e873f3edc74681431ed90e3e0378ba487034664022436587324cfc9d9870101620aac10141c5838a065c1f143538a9e58ba1a4c6b523d90cfea178480867b1acc26b82190d1e543a199d14b27e50cc62c883b9046a3cea039c64700e50c668a5886112ce0c0210fc21f0f750c4e9a08068861b19442a7941885ab4f4c30d42b18d6a0ac2133c6bf29cd07ee73f81fa838b071413340bd8d8202f210dd40104350b3e7128b70858f0dec4cd42bf86ea1c3215ec6a529a50a862a582a08373166c6c640ad837202b215dc1cf17a10a0e0458282826304c41cf42b18c921052155c1fd11010aa6aa589ca8543192ca94429b8a9e4cb2002c5a100090a3e05784a28513047c2a8946e84db0914135d3d300d109161228b8515262cd435b80d503ca2bdc5bf42458a3e08965c48225045e09540344225966a2e245bf80d5044a193c4aa40d785e6035c9c7422596fe153c2a58b8300362e1210fc60f128e195cafb421d8c9e352a10cc4d72b1905ce7138172841b56bc64b41dd8b2a22ca035c06b0af656640d1406b834624bc035820d03ba30bc0358225034508360ae8c3480d701ac61781dda682068a035cbcb0346164c3058c351836303c36380e302661484600942509c21004a938fff1fde01ac370850725d9068e05f8c310d9a077410e8219185e2cf40ee81a30af6303c3278bf105ae5444106421d834615ec5f8821d043e30ba10ec1dd017e30c449786570f7637ac11f8d6a83bb02fc61886cd034615ec607864f17e230d410f8c2f0b3609541358b3d045e219416b87770e3a09a4343867f048a509432c94f28347303c327959b287e068c02281dd186a1acc781885f04d507760d180452b3650fc5f880bf186259741368c2f2c0e1ef20d1c0bf12fa30c205fcc0f034630bc05f8bf1167a0b5c60084d50c9e1a1c42987c527a608720d1c1a3008a1ba405f8c010b22303c44191270cb650fcacd857a834702fc600812b185e303c2c8864d09aa1004b1688831056209432c865b0fde21242bd86870caa0a04168863f250e11b4047849a82570dcc96940bf8a4230d405f812b185e303c35d8bf10c9e2cf416b966f168615ec32c9544825702fc1b98521186a1aec5f8892b0c9a068c8b9942110be21944338869045e20e438e87470f8a0b54607800f0bce306c2bd857f050210845e5834901be0b440998e612a1e07747e88661138e1df205fc521186a1aec02286e9051219340d191732842234442f8865045e1c7460783fd0d6602fc24988ff184a04ac2bd92c714e6196432a964702462412144cc2f082214846178c3517e22cf416b966f0af645cc43487c507760114374912b08a61684497866707f6303c612866284f71b1c4f14277887a01bc2ea8ea884d709ac36a4275881a24e2138c37924e20f4c0e58b86844b306c35e8c0f044a56642bd422594620892136c66b22ae465c59e421f981e087c607865904da08348ab882d06fa3d0459e426d8dca188435a8c0f0c9e30d460d86bd0daa59d442f87e90926546c59e421f843e30d4112826b8d7a306a112c5930c42193c36a84952ce9087e2c988832aa9087633393db1679086630795bc841b16bc2c9898f0a4201a2049c64d29b90246239864b02ae586439e9139036a1e4c3c68795106e45448c8875921f614c495281910d3a13d427b827104e6024c0488627096e460a100cec91ce507ee06b811c839351cc96341c394da0c9476541c1976e490a072c22f001d01160728cef0a4201120d2d4850d2e56fa0cec34f044903965b28bdf19ae1b6442f8861104a039408b819d19d238cc11a93a6833b011420881a51345039666b86d910be1e3c5b28bdf12ea33a47ec825481531b847c8404581ca01146778bd7197a2d940228cef015233ac35d86d510ca1ddcaac80e50cae2d9489982d7195902a60228cef0db6217c3c78bdf008a33bc36d804519de03942cd8255045e02a436886b310c20c041728df1033a337a0d2c6b3033b31bc66540a9808a33bc0728c4b0d7e1b5442f878f015101160ce8cad16ca32f40728cd700de011430794e91896332c270813309aa3b9c5e78ffe808b2f7c65e8b6500de335c0728ceb008a108c8398343034a326475e41a5a00242849dc8f150b963fa20cec19d16ca312c1d880e500b633ac12382d7197a332c26a864f0d0e212c3ba806f04d506765b282d7197a03943658cd700de332c26a864f0d0e212c3ba87db04d61124122841b0846488c675416585ae27e2084c23505ae09b4726877281cb03946778cbd19d2332c200865117be26640848165124632b45b282350b7620b43bc806f05ae09b20b2ccbd19d2332c5ef8c4b16ca042e2008651046a24941dc410995aa32f46748ccb080219445ef8b65046a16ec416879701e3047c18340e599962f7c6748651085502a6054825481c324dca9e404599d6312c66b8045084623ea02dc60f2a990116022805a815308bca018bde80e30d1c000405b99ae312c0998faf12ba4d8c8ab8521187232f47f0842319d61b8c3358ce919da3cd45b24045ab66312c66b813306fa476c8ad879b0f3e20943ff804519ae4d8ca038521197a30e47f0842319d61b8c4ec923919d101166258cd70d8a1554290851b0a2e32f434e842319d6) (ReplayFast.packedGroup 6 0x75c7848eff242a455a19fc22906c6066ca9686c71e121e84978887f004e1ac42b9807f010a020c79080c50996131ca50833f033d0d8e11483632b3653521b1c19b00fe08a404280831e423c241b19556867f3cc412c8f1a8453066c1bd808100fe08a40b584eb1e1206ac9cf8f07270e544ca4e8f0b1e0a10fc135c52104d508a60cd837b09f201fc04186c70f3a242c11489410f6214ec19f870324164dd418e8f1e83370dec04080850106066c24484910dea242c148849d127a403c8ba942f15864044757900d022e124c24389868923066c1bd8081010a020c885890b05225354807448980fa066c244809f01420dec6fb937b11d60a442b7848d86d60e9c063448980fa0dec050809f08ba0204042808329aa403c148910a88bb4afc14082fb06d60ea400442bf92f239ec487419b832e066c1bd959b27a61bd41488521057e305428492c709f6121215fc4e1010a020c816908f093a15e450284d513c906660cc851f057e44ca104c2090a650afe15f88c7093a154c50c42bf857e566454342bf92860afcab08a75259221043d68e7b073226ba15fc94303320204042801b149e28e427782bf135e39ec3d58809089b14cc2a58a18857f01f415f897307731b3c17987ca857f066446792ae841313bc51c419987720afc0cc8a4f010a08248758a3884130afc1dc8199149e152424e894310161eb473d92b1135d066622e81990a9212742a4808501020824298855521d601fc8848a6b089a22c2104c08110161d6c3d682891cf608244c6937b116108260428209091225249bd889889132a8c884889e8333021429089210332244a22ec45d143d121e3d38e7a88bb249c0408487132639ec3d5875905121172243c9271546257c0f4845d916a280488443b9857e299403e815d147611741bc83b90a9a22e222eca3b0dea12742a58a04889b064c4ad43b9810201fc0358963146622e218bc5510a9e22b215fc2bf0772250c18b89af1cf61ea43f68ed714310c5e1b883992b260c5c463816b12da4a6c9aa836b0e0239741559574862f154418b43b980fa0ee40ae890312361174226890888bb0204042807f01060bb41ad87a90fda29e2226c93d25610f7e2f895d2877301f40409133093a153c2a88521115a248c9d183b910821eb473d93d300d2255c4c389fb09c205ac26c81331f610ee69e9865514164b2450942bf94ca0afc45c8377140a154c18bc49d0de90afe03e837912461bd44b18a25274604cc29089e5010a19549e984e1140a295c26a84011ffa55f41f5833e856b271400d89c885070404acd8d6684cf1aac27e84f909f6115478082c7005902b61ef860b015a52cc6b381010da652d442f885d0f1e1e6413386ef28aa0a0c7bb82bf0a9e316c02282652b660e2c0998117062e0ad469942bf84ce182c05681010da651547bb8d6705061bbca5a885d0f320f7ca598c55194e1774173838b0266045c18b8d15056b4efc3fd42678c1602b4a5a885f04ce344415a8ca717d6193465c42678c1602b4a5a885d0f32217c40183df1ace0404328844d18b604cc035826719720df40228699057e0a042368d27077213bca46444d889a0ad6080860b1ace0a0c42f880310ba0f7c05681cd056a31620e6d297039a43aa15ac1010da6182c1ba8d67069a037c140828306a21fe43cc83df015a52cc31083b9026653f47e88bef05ce099c18b837d056a592434c87810a761ed47f2855b07191136328810107be02b430586d32be21ba4621837b069a037cabc43df8c1602b4a598d671a3a3434328854f09d64d2c65440ad87be02b21dcc37506d60db41be82e522b50a0e1ba94bf050502b6056844d08ba011462483b921e5117622680ad0dd21174640854f2abd117637480ad0ca21afcab5844d015a19440358a1717351136056865108ba1ba4af8844d02663c42226c6e90d7a359c369966100d62344892838b153a045c64a92c7277e113451b445d815a011436c83b990ce207486740ad8202182c36983b90b2245cc42f878f090e02b4623837b069a037c0998bd91be63f9c446845d09d902b68b9885d0f32217c2c886bb1ace1884080817b015a2f14326838a815b1e94359837f21de3efc4cb944d26565924277874d01590ee61dc84879ae631cc663837f26d90ee6326848707722f62243cd670c9a1af436a88690f8a21743cc885f0f4a18842438bc50773285c1dc4487a1de265c46d884287bf13ac6b3428394e643240b58283251e0db2132c3df00d50346132806a81332c1c68c81e71b1500ce068848d0066026223fd3bb16ad115601586550b5611fa045c08b08a911fe13f845488f700b49478a4288ef313c3794475a876090a230ce010451115e172800f29921b6c11793ab12f5115631e95d10c81114e180806a824f00b4a5f812688a301ac33381e5154d113e5be8aa103ce2ed2224d4c90d361122225c381034511261808a9e885b46fc1eb40078396001a215c2c51c520a7a214c8dd0f35109e37391e8884b1364576441d846a4b721e3c591023e521202fc05f078d106ead18be2882b171c30d440d8b4617bc888863a880f2f9471483ce880b2ad489743fb91a225545e343e38d9e0dcca4583a5290e4edc0e88add0e010f86377889687bf44e402243dd8bde489ca0343db85862d6a02ccfe316ba01621e5d05d17ba09b21e2c24718ed))) (q (ReplayFast.packedGroup 6 0x7643668cc3268206646e4419f8d8e1b340aa934103331b1c36686190332430c3db911e83371b1c36686a50cae174ca558a0883331b1c366861921861bdcb1c4193a9de1dc4063419187321c148ca93b282a73514715839d14d634140a9418f80363732079c4d70c9e48d41fe820712024cea060c39906f21c4c1408e870a2a027c1b581d12a09020e32788fc81032124906407d914a2a7a025c04b01e601f442f818f0daa1aec0cf866b0d7a1ef4a8a837d233e239203ec04b010215fc03e80f303361b52040c07d0f4a03cc36a86bd124239ec4c6407d818206443d2804b031e03cc03e8081010624247df835b12060b9436781990326167412a8e7d0d6208fc87841998322020404187a5031e0d641be8fbf12061b3c432871d11963d9c814419181821e9473d80f30f1e012c03e898703220c04a0182e51292393c0c9859d04aa39f411f90f10d9e1ac20c8c7a51cf60304079822f04aa064c11a88d4818313ac0254085823a08bc18082e500ff07ec9c7404b8322217c3f08199009603045098651010a01fc28e89f308024a120ccc0c101e6063c1d8814f14be1b6c42f87530f4a200c522862b118631040cc40c1809603cc964883b10c21b6a025c04b033e064442f87a501e6020c06092a303310306025819f01e6020c9518e5f256d012e0c8885f1072200c3d280f3031e0ec40a786cf01020214041804b14de064c17983a512d2191c32c862d05121c1c34e8201147d012e079818f0762053c03e82b500960bcc9748e1105e60e5c1b78ec925ed012e079818f0762053c36980c125d20d3c079818f0762053c4a98fc500950306079818f0762053c36982f7038a3f1496b80c12b490716079818f07621b4c1a7804b831e0ec4040807f0106402c78f81c5009640ac7c391cd028e3aaa15ac59b01e6063c1d8814f0d9e1b4c040807f01060e941d582b525d2469c9188d9f1e3e402c0e2804b239a391a15ac0f3031e0ec40a783ab075a0e94079818f07621b4c040808304aa57bc8c3834f20150a260c8885f107203cc0c783b1029e1b3c042808309f237c4974858f14de191c31642858dca1022100c5550a69066e07986bf0d7a256a0c7c0f3031e1b6a0c9c9331cf626720c7c85f031e03cc0c9860b0336397c899419b9072021404186e50c8e18b495389690d3a1a7c0cf865901e6182c40187a50102021404186cd21ca1c042aa837d073214d41ae8993133a006c9e98045206e227a0c9c18f10be064c32687a510724b240cd95990331066e0798e3d0af6285c47a41998af639ec4d4419390be4d0441c87a5126639ec4ce8e3d14de28c44b4418f831e064c0cc418f8336228c07989d30dca191c4df92a1206e063a0c9c57f032506660cc885f0f4a0afa0cdc19910be20e43d2837b032603cc03e82bf05e615fc1cb89d30b9a09f4964819f139a0a8c974419981e61b5435e89be832703cc4a786bf029e1b5442f87a509d60afa0c8c6db01e5063e2a682b481e7066c0428191040203cc45a88b9112622c42a490eb093a202c3d68e7b256e227a079c2010322066403f80f3031e28ec4e28a450ea2464473d899307c6064c4af418f83320804042854d093a063c4e489bf21d6202c3d692b7057d063e2a6849d03320644100818f01e602040428285144a13bc299880b0f5a39ec95b8044850b15340408085148a079c3a8875922a21f0c2c0853081e70204042807f124e243c035892103ce13bc07942018a3e063a0c8c191050a066c00d8909051201aa0c8c285033606640c8820112f20a261b982ba84030c5c0c8818f148a079c3ad875910421f0c1db837d0511064600d8201062e020403f83530f2a1d6419f8eb503210d4e19f896a84030a140c7819b00361b1c1a9804512c60dcca459487074a0bcc2bf93b702de14e4100827908c2127c2fd87b886a7063c3638317050a06642a8849d256e25e452287532be50c5e142819b113e006c1b988b905771bd418b849c850b066c14282bb112639ec3d2801b1172063c36383172be50aee15d801b00d6121c19fc01b023e01aa15dc2850102020c522875123220d641be818f148a1d6c41082899f5e1554aff42858a4e066c0cc8081056a228c4878e7b0f561d6414442098aa658ba0c7c19b118e08240c785510509063e104808500fe063c3ab87ed0036286453c8a64831f06644eb819b118e020403f818e850b006c53242098336231c0cc89d7010201fc527854d0412063e0f1818e8413066c463854d010202143a891510411066e142801b0336293c15d8807106e0cfcacd8a86867f066c0bd850d25924b4c53a42bb833602040428a3909de1132142c19b14ca250c1428a4f067e202c3d682bb1cf626ba15dc19b057625cc4a18a65050a293c2a486e70d6e0cfc40488750afe57f219fc081237628e2142c19b057625cc1428c41135d0a160cd89430d6e299437482851cf50aee0cd89430336299415d854f14310aee0cd86b705762a1c3728a190c964aaa15dc19b057613ac4d742bb833606644eb86b701021ba41bf8977050b28648c883528337066428f819a84531b2c453419b810a01fc041819b04520d8c19f84891e423c247d79407193e578c15d80270226481c1424489a85e0cfc114819b091225043638faf05762da2244c33f06c608a490a9406867f0d8c114819b010201fc041833f03a2) (q (ReplayFast.packedGroup 6 0xf421e818103de02b45cc851f174a596c1288133169d094601e84d90a3e10f42708fe283df02b401e81ef0a3e596c3708b4f173204cc122c43d253213847ff41ef815a193435a83430a3e04265ba8ba507c62d8c37495c5171902b628f803d00de042411a85af0d8e02b407181ef1a4e55341a28d1b18b213641288133227e398a0f7c6c701c600f4037843d048a07bc9b182d304a244fc42d84e125d9094683284671d3107be37081ee848b4a6401e41ef83de4ee42708ee683df41b48e78e9e815b00f403785af087a06041f180ac83031b1c839834314d60e74715861b02d317c4acb40ad8212349c9fb830d1a1d01d66f393b2807b05740b48075007a02b40c081ef04aa08bc12280d51aae350c327854f12a9091632b837304aa2744120823f048a566c0a786cf074a521c82b827904ea096404b424584aa08bc9c5825118ea322c62c8b4f0c9e0912128c373069e480a11cd321021907be0b4803d0302057461981ef01aa34046ab82251a860b5ca2b41ef84aa08bc0f786d510be21943c7871d233201146558b63241a33220f7c985263506060b481810256147465d82e90daa217c3c78bd7060102b603a80690a3a02b20cdc0b101664b12056c169015a36d40cd8d7d28d6193c0f79539299107be327857f191a0cf4821938a833736d49818d9b1afa030632795f0815b01a40ae803d02d2193405680c1033608e42bf8ddb14420ff408b899503de099c284423984723bc4aaf423982fe02b20cdc069015a0304af3857f03361b6c42f88252781066e0b48e43047202b40cd86db10be20e4af3854f06e6521c13784b11d01066e3268169030a011436a83730afe521c42f8e431b72538c1378839069208e42c992ff0c5a123c25840c182d2193450b86e9291e557a01ec169007a4d040cd80c12332085e3cb88690db5066e670860b16c608d4349888919c6284467240c1845e007201ec03d0a3a0c4a01ec15d06260e647a4808306ee00f406086a92c82082c0cd91312765066e367860b0d9a0b44143819b04a236f464694271b7d082e35496411c161b341cc86770e0a27549a440c1807a0e647a494a30e02132c1058c4f018207447a3420b873226f49d940c1850e003a01ec3991e920ddc06094a30e02132c01e94ef04e239140e895fb003900f6a5183990e02132c7a483b9010600f2060c3991e920ee4305808313161aa435286cd2c823b3c1378167018236fc9518dbc81831c3c130407582ba3574060807481f705746ae80c1ab32371c3238c3301f1020e1cc80c1086501d60ae8d5d02d234bc07d8bad041608bc10b80751b8214746dd8d8301064834673884904d71e3c042421798661bbc07c420b975a19540328dc100ea09ac37a407580ea56fc0aa897d262503ee0ae8d5d02d2371c07d8dc1041634bc5d682d711c63cd48b5865b105a1f143bc879727b6467c0da8216841705740b48d5d01f6082a135c37b298903ee0258dc70c8e52b46978a4b186616bc4c2815504d61bc443783110f2e09bc15b882f19ce23cc1b9948719220b9ca01807329d64d5c01f8211047a03ec1f2925e856f371c1358647295a195c174915d2216047c58d426b8cae442c28e945e84a32eacb378ba882d305745ff8c2d167605a460682510a3a01aa128c64f17de091616b833c82d330b459d8c0d0a3a01ac36d886510ce0ddc38e881d27ca1b3c36682bf17920d2c0698c2882c31b1c381833b02c2565a0aec2510a4227840b48d010a3e355c122815d18cd09160348bff03d24f4c57741698a4209ac122852117fe1adc06a826b1a86193c0b488550e3a483428f8d5684d3047c92c42518a42062210ccdb5043235f210bc2692332085c15b83910ede0942169c51f06f216642708ec0854f3e0c153427789b207b4a7291e30f861bbca9b40dd848e0c242e7827680c30fc41fc860c805f0f2403d80e7207203a484a80eb217e03249b88f2f216e018425380791e2a57e40178f93215e3adc9e589a704da0374169953e854f47341bb900127721bcc15342bf8d9e1b345f280e0857715ec11a8dd6856b2824130861c8513371c5968cfb0bb236ca100cd911b5a370420f88090535020e0418d82838b0b7c1708677018e15c4382419f8ade394438241998d9e1b1c1a540e18d8e1b3c1a580e081db196c5de40e1a682038436686cf080e0f443638619241237a2070c0e100361b34367840700021b1c35480ed0bca442432281990c1608046418c4d0dd257c463c419982aa32745ac8bd315d23142076c0e10d9a1b3c2038001079e0f4436380ed193a2d645e982350dea186414a906681db006c07681d90d9e1b343058201190649348d085550e0a27c408c82c31fd5038636686cf080e0f4436380e103fa48249a086191bd206643058bcd27062b147b58a708333055464e8b5917a60f1c56540e18d9a1b3c2038001079e0b4436386b9033215543828659033e182c0e2806b040203845a1864f18ed03860708b430c8e4e2c6e7822f2a790386069966f01c22eca100cdc9175e091c64941c58d9e1b34203819907a21b3c36686c70002067c30581d924124d0430c8de9191a330c641419f82aa356c1068557033d06661e886cd0d9e101c0cc419f9912034c5d141998d9e1b340cf860b038a4d040cc8da8838b1b3c0cf860b038a4d0436681991b790716367819f0c16) (ReplayFast.packedGroup 6 0xdf40c881730c1601d41bc8097003e023cacd91dd0daa217c3f08803019a237402288ed19e503360358c270af63f34608401f80ea0e6404b8379019a007a0c8c17300ea0de404b86d308e207f40c981911bca15ac62793b30e7e0f4a0c8c17300ea11c42c286d30326025c0fe819126ce0a6400e419387423e6a0b9c0751a0a0e740b9847111523514627417380ea29ac1ce86cf06f2025c54b89bd003a074414c81aa81ff003c117878f0d661fa44bd91992b8501d6acc80ff00ea1b3c1ce8a6b1c561ee40588377240a0b0a03ac075012e05ca07fc075012e03fc1ce81738c163e248ee819e81ff003c97b817303960ddc2b681d50d9a01d404b80ff0c163e240c940ff86ee0f4c380809701fe10f401e914110b629b411786db10be1e3c3738b81072e0b94229854908ad05ce366870106ee07140b98b86838b3d0c99789a1127505ce36687010ce64bdc04b828f0ae501d61b88399012e05cc366824d29361c041f180750cb2182c8ee82d11ed62d0a0b9c3710732575c04b817281ff03fc04b81c506ee0e64aeb817384621aa47679641001e0a1c03a8172846343a499f40ff812e03fc715860b1f1207148a49599033f4c0c94040ff838a26b40cf800f04623964388843501fe54aa118c4bf2401067e04b83770586071411886771a0a067a118c2310cde003c121932f189d090e1bb809707a60e740cfc60b1f12067a118c2e106ee0b0c0e289ad012e02bc0618677260e003c22a91f70462090a170c37705c20b0e1618b0485c312fc0e28eb2833f003c1179303033e5322017c02f19ed071633293fd29de1b344d6809706ee0934170860b038a3e2487287010aaa35341e780f502320f5c8c6800e879f182c98186b311de1a0452093c7117d0b861bb839d1a8a0a3c0638f43134244ca0e2c0970c163e240e2424da7fa53bc1cc92831e960a3caa741c5812e19ac305953913de003c11783fa8233313c170811883274c0c7b594c8823315b43af40978326046404b9341001e389c38889612b32083a0c9c379268e0b6408c85710ade4d0400d86d3189e07140fc936f018e064c0708c452a020b3430c8e1b003a139cb1e911d0e2210ec97d823180aa54aa0e2c37904990466acc8118833f25ec9c5815b8c9e31e208cd5a70812025c9a08a6b0c162bcc00d81190d4e1ae436686d510be056c0079441045e10ac468415b90721e949a782310a7e11b41e7887106fa067c0e28eaf24ee056a08cc409012e29ac305934100361c0c37f837d0cb2101c08c934f06fa182c04b934100364dbc0fc9099022e1cf40228c4d199a1afc41386d4880f003ca208407045e10ae9c58b0e881329ac3059341012e2bcc00d806b1822153c7ce92a11839101e57986b30de21eb44738871189908c62a082310a8613fc262848087f315c40b693cc812f0e647d9959306e21b4c07083f90e020d2c17988a70bfe025a1fcc0e127f50fc6776861d0d9a2f0a1f2c64f1f790f3e67888f319e50f1e283946c87731e3c374919924890e061c0806a872f1b3c1d68efd0e0508ae1cb8b32841b113c0aa820d048e31840f38aca8453304c32784d71682546c9a08bf48137026c6d48c1f0452055412a822f04564e2c642422b813636a4114815504aa08bc1dc8d21183e1adc6bb8a2f0db60c6442f87bf0f1e0c1c8cc811719b6035c6d7864b1e725874586822b1b3908a604d8da904524f4c58642299aee154c04d8da90a4206241dc8d21183e1adc32b8b9f05ae56c437492b719b5026e04d8155183e4e245cf409b983e2e7c04d8da50036367437383c72b7d026e04d8b9f079e0f9466d8373074a08a21f2c3b91a4207b451e8c1e879f0ee469081ed183e2e7c11a809b1cde058466d837d0f21026e1dc8d21183e0f3c6d2828302aa35dc2a7809a879f006c6ce83c70dce307cadf8b9e878f152c6bb43b98772307c9a08da9078e05549a08da90c161b6c42f878f104a4664a088cdb1c7a36ba1dccb9f0a4206241dc8da9183e02b4642810b1aed0f1e11a8b9e877314841dc851f1b490ee60c48b9f183e24c49e98cdb0e862c3204dc09b173d0ede3739246875738cc77782be872f513c5e040f7881e03da197c32f06df166c36882f30d623d3c151823f0b4d0cbe19786db10be1e3c12a822f23320dbc1cb8e7f1f9626ac4c4873911410e5e12a823f045e0cbc36d885f0f1e0eaa1b7c255045e0cbc36d885f0f1e08fc1b78e7f04ce0e5a1b7c98506f6095411f832f0db6217c3c7822f2332219438e956906de0eae15183978b361b446b5835d0d610dbe4c089891e8613541b1c2d10d0d0d7635782e5134a1422197c985065d0d66a6c806a865f1b4c29286d105524f4c00d807c855354649fe801b0cd63b34154832f16d10d4e2bf8ca880bf090412a404b8096017a048c04b01210cfe02587c8867b012c8c1433380961cea18bc04b0e690c46857920f216d0c3690c80c302710b7e32786b70a9e1daa169c54d232245440ab8cff25490afeadf823529c10ade712842a84eb153c38b833301e509462a78b0a827704eca2141ef839e07447d741818dc22f72084c6e11db902b61a1839d02c1016602c851f183201ac326803d0d6a1b1c6128c0d2a3e1f7ca68960912fa30a202cc03d015a07bc28f81810212596c21e8b4f174a2e645ba813309b207b402c41098c9a1ad408441818b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x154602810729d201a202ac0d500aa0624083820f015a341a02ac20f031207c4083806929d21eec307859b1bd626e402a95f70a065022107c20b020e01a413682d729ca1f0438e820f13fe087ca40420f8312041c10780d504f6330210fc10703e237ac0c48bfd141a19b210ec64d05ae3934adf87bd10920924343420f841e08bc06a81f1020e01a43dd826d06aa4f4c57a420f84da46643c787bd122a082e083818913ce03546b086cb03e201a46f587bb0407105c20792fb1ab1062608380690d8e07c40c48deb21fa27fcb2e860f0c023c4a0c4c189041603540f88d0718da358410189f726f63302105c20b031207c488482028417041c03481f1043d080e06a8c0518da35840f48af481ab0c4c107810701aa147c68140d58626082c10781070bae09ec67e8313041e32945f480690406035407982df0cb63422107c107041609b416b82030bae0354107827b043a193c65b8bfb00d209b41aa93d315d50876a9d910c841f041c13686b717f60eec28f806a84170c4c034820327a6082c2eb8107115e09b464c81890d8e1b8428f8001040a038c1238b5518a631a48198fb505ae14443b4420baa9a041a101c06927a620f408341f18cae01a20efc255048208fc32b805f0b3e4cf2083c1df0d6603540838fa103e22ff2083c06903be07c410186b30416039c3678d4500361b6c12a803d03120cbc42f8861045e31bc88b878f0602045c17280cb001638e41d2810684174f4c554854d00362ffa101c20313d201a432b820303be09540c4822f0d7a24a495b88de840707c40ef86b301aa1b6c42f8bfd0fd107c60f8806883f34dc44b781ae83e3077c0f886530b3a39fc02fc05f0d9e0954197823f0c3a43c4afb8ace83e3077c12a81f10ca61bd41d88653052609b41a383f128ed07c60ef81f103f22f845f441f9803e077a0f8c01f18a5077e60480690cae077c8858af883bf07e435b80d500d2077c1018d6f03e2359400d8d5d031213bc169962f1a9503ce35b80f2840707e417480d50c8e077c9ad41f9998a04ac03441f1843a0c4c68586b701aa39943de92330449077e2a685511aba006c6b240f38c9e326c07941dda0c2400474f41d1a166473c75e41678d86467c8b2915882c7289c9d7842482b70404562938b156502869c5815b1f7900261ba8087013e028422e816702c60022049c06b008a024c65c41bf95e61fa20cfc57f1a8a006c0cd803a8303003c11788030302193c5558bd91816588460641818d661fa47de9608825b571c8cc956881cf007c0a740c98d4a1aa406440cf800e52c2064cfc70df23ae2029c64f04e9001e1cc8f4b06e2014c00d81fd03fe0324a51870121d2001a064c05303fa379c1b886a91d9e006c37a851d0cae1702029c023003e014c88493d30c8a4b040cf839929460aac38040539bce0e641b88ab71ae244c4acc802300a6564c07087010f720d2c05dc2f30745014e1cc8371041626f2011c5210d8e008ca518aa328e2161c1e6839922ae29fc59095990b123e0ca4d82ab2b2648146b884050192014c36394a3154651c44ae86e107320d441d883650c124e842d2952b00d2033c86389c32372426c15782dd0f0a1ebc1c681bf1ffd008e2908f8303024d8c0738589004648bc096858716421b1cacc81d103be223c0ee841503e202ec3dc41f196421b1c05880c52792422a0efcd051c563d4c55241dd8d8e22bc44781df20b9074613691b917ba141c2de800b25d9060607385870d8e5664096802307861ee49e98d70825b039c01195990a4248bc2c480691f0604b40c088f0825b1b1c515899f0a0602b417e40e78a42501c0118a6b111e1b1c7d783c326c6172c073875f0992327c12e9137260a0efc30d86f50b8e17141e540efa37209b2073d407193e008cacc80b30ced008e59086c729de008ca038a6b1f5e19cc1df9305078649cc0ee93632a8e1b8c07380ef0bde01a45ee892d019e140c8ff4023a9de1b1c09681c504ae008c8f781d10e0227fc1e193632a8e17dc2e58df914562f720e8d4ef025a071412b802b00a621fcacc8587164219cc1078572838b41cc2f88e2a825b04b41a1839d066e57048e4412d8b0e2c84363959903a2455ca978b791eba2e1c0ef8271025a148437086c704be18249d081c4825b2c847ae8b8701ce1b1cacc93632a8e1b8c2f7806917ba24b409641d18b0e53bc59086c7077e4c141e181d103ba02e43b88b270dc6551c59086c70d56080c5fb82c713da14220eecf43018d07461e186e32a8e1bf43639599016607e412f937f038b1694096c587226a083cad5899f02590036327800c833f25b407c8524832307c40354173822e496204bd1e71dcd007e9a0801e811f1b9c3d94075a61a57a200fc07506f2007c0f983a107a205ccab7401f8322025c00f819f137a025c0c8801f03a24d2432c8173011e067c0ec860b0d721b3436a885f10ca217443388390e3a1fe440e8695038a36d46c281dd1b9507460b98191003e023c0cf81d90c16025c06686cd0db6217c42e886710721fe440e81c51b6a36146e594f51b91071640d941518f1067e00f81730fb201d2066c70309961c02047c2d900e9007e00f839906fa01d40b981910db6219c40e885f0c1607641bc80970da63dac292843d007a0334649808f00890336a35857d1986451465c8c1c811f44f4995401f8732) (q (ReplayFast.packedGroup 6 0x3b043708ee6830b05145bd86e120a5059e01a8121007a138402d83790212037c02a8fe30dc209120aecbdd00a9052e01a805b00b2442432b8d7c8213016c9e9805b006a0424551814d184e4c0c35b814b03b207f46da8af71af9052e02d803502120d0c1bc83d705a2042401a814d184e2a8c35b93030a3e0572084c14b01f6016c0368b75024201540378d2b006a346c21186e102ce2ac4084416780da2dd4090805500de4c1c3c5856308722edc68b414b80da00d40a5851f1a4d052e0368b750242015403780fb1a5600d43658d1b08462d1c26c81d081f701b401a814d1a52048402a8b750c1e016c28f84e1253201bc5588ee680db00d407d806d007a01ac0a58b3a829b016401a40e5846a0872036c14d006a016403686e50d6e35f432595c5007a36d2036c03500b2016c0a6959b1b7d00f628f803582ce00d402d825500da0dec32b89d101ca053c01e843d00be170ca29416782ce00d407286db10be209401e857b184e562c6064167806a01b407286db10be209401e81671a5234b4ac58d0e82cf00d401e805b00da03940a786db10be20940b38dbf1492360449f962d1b7205bc6e14167806a039402d803d00da053c36d8865106a191c0b38a411b360c3c6de816f1b6a548416b8ba682df35146d5817f0335059e3238035007a1b6c42f8825142e562c5c641638ca6442a0aed2e10431039632a80e4824310f401e406d803e00d6616814d1b8204846c1814d1b8200f420080351c9630b201acda11b0605346e0803d0802016c01a83750dea30b432a8dc70b2629ec44188230cb2196c3cc882f02aa2594a8a8c9106fa1db201ac05b1b42057464886c506f630b467382e91b0605346e08651149600f437a84010caa371c158859314f613c4279888318be208ca06865f0cba01b401a879904660e2419e415da8ce05346e08d8314a2016c01e819f1a8a371c0cd85931b56220c32d815482b7195c884805a829b195c072d10b00b502b61a580ce812b50cc8cc407389aa015202dc03d015a0254039814d023e016c69781e301ca37040ad94c51b06100432880ad1a5e49649e1960519ce0b442108dc682b701cc0a6811f045e0c1c3ca8747012a016c0568d2f03c656a2072c09500b601cc0a6811f298a360c32792590256339a02dc073029a047c02d8575030a039498f414d812a30b403980ad17de078c02d8575030a02b45f791c1167501ce54c805b029a15d404a8b1b030a1b5442f8aaf00e60cbc0858b14829b025421e80ad162e2d4c58484230c3a0d3c85b4073955e053403940958a3e016a039c0ad011e0404646405b80e6016c0568095195602b401e8bef0d6e2b845a4864f1a1d02560398095155e056c01e409580b601cc04a8073007a2a640a5c2d704ed025635b855103ce025401e84d90f0e160c16b8817050a2d8c5d38bab0dd203cc5c6409580b21adc32681e70aa200f426c810119ce547404a86cf1921025632681e723c615443749607096a0fba039c0ad1a4e016c0228b1300d60d545d2405b812a052c02d8ba500e601646da4073815a349c035815d280608bc08e81b91b7201cc6db415d815a349c3c9878f0e3a1ef48cf837d22ae057432c93531af5016e056809500b2016c6948b75007a052c1f1954d0c1e34ac09d84eb1a59016e02d814b007a058c0adc1e716760b5c9e18c0c8297016c1f180ad179231641ff8c8b169e1adc91987bd0f1e0a140858c8f010a323204ac05b07c602b40ad809502962f2462c8c8b192248cc08087bd04d632320a5c15b012a016c0b380ad011e052c5f0806a829743cc43487c5015a052c9198bee829702b40a5416782b60254056805b1a5e30b46dd92330f7a1e3c08580851b81056e0568c3300b60f8c0a794ad1b8e34bc6dd86472bca00f204ac05b07c602b404a8bef1a5e052c62c4095807a02541ff8c8b1922079c26c905e812b00f4056816705ce056c0478dc11b7619340f384d923c60b444be8421012a05520b3cc2d00d6516435f86d503ce136452c415b97c22eb202dc3e3015a2abc560805b1636052e5f0808e80b70f8c5608a9900b62abc0568ae100b22c54b2e8b1702ce0df41b987a280b702b45708a9915822c640398b1700b2016c58a40fb8a420152056c0ad003e03ea085c2351c9902b60858343165e071405640fb81f60ddc528810b1a0a29ac367839d051e046490283d281f736ec616814b19ce2c6c07d87431759052e1bb810b05e60e4c9fc8a23238629ac71586cf1c723b2405d410b807a007c0a593411b8232446168d8302162eb20a6cbe11581052e28f852100aa056c0a5852100aa05345e48ac103ca047c5a78b5108490536099852100aa05bc5578b3b03ca01bc0a68749104210920b7c0590d8e148402a86b703d22c544988afd0b6209420adc52100aa306463f8d991612289c0f2811f0f2a1d1ca2d8b98829701ac5898c8b023e289c09987950e8e0e3c0a540bf801e08bca2083e1287d023e047810115c624d45f9408f801e08bc184816f02021afc359815b0daa4e2c42f8c1112f6023c613801b05fe02fa0b7c16f01ca4e2a0b7c6bf0612040436a88690f8a053c0b78c37088e0ed20b7c10105ae2cfa083c2f300fe221c0b78a5b082e067496340d586e60bcc3678e17290d01a61628dee80ab041c28f805504da01a45f4820b07762fea034c18901aa) (ReplayFast.packedGroup 6 0x4962067c131006a04a46e680e1283e042461d8b29023e033c69d81e326621d540c6869b09f20c0c9d7871a826303840948dcd021230ec594811f019e34ec0f1813b15a62052094c10918760384594811f019e34ec0f192c10036064c01a88110dce15340c68cf4821330ec0708b29023e3274084801b0326109c01a40e181c233d40a68fa3025200d437380cf1a764b040988dcd28c207b43f48817112236b2098c129006a30ec067816481c304a401a80cf1876059409480351b9a518437392c1266236b40e28196819f29dc1bb80cf073204c41fc8007800e03849d94131819e0624a308a770106375c3728dcd1f464b044379151031e00d2067c1731b9a04c40678b2882e733d496081b9025205cc59441b9a66233d401a81b9165215d4a3086e9258221bc8a8841f1b5906e601a8cf50dd24b046c8829b10120b640c7d50b28b9033e61d811f1b22154c0bd80cf031e16cc67a418fa66206e2067cc3b193a0b9c08f8d910aa64cc41a580cf213a33d20c6c6b707de1d541be818d02a24e4a094d3311b2204a467a818f25820732094ca0f03e20ea41d3814d1bae1b9453b9331188232740c78129187507c60a68dd70dca29dc1ba9331188232740b5818f187617941b586af04f24a6c9aa81298ade031c04f8129022e53ac2a78d9082cb1adc28e80551a761b9c6c8854b26621fa4424816517710796013880083272ca40f281932c3633d20c9c035023e1914b0c81e3226634ea098c189076204c464e8c3b05ce07f41bc857519ea063c0c988191b5a22a4362813306fa10a418a4131826234ea0f2c575031d04c61bc91890dea1b3cb00813083a31adc43741cd8a9e1ba427c88cd0aaa28b4236820707fa07142844173a662364437481cd02e611b45168555119905ce61d86e90a9e081c1fe8173258d07363748200838b045c0dcd2591875065e2ab950918ca0de469d418994ee006c0a9824d006a32740aa8d910106375ca5e8bb881c3313c07080cc829b29dc4be80090afe1c4c0aa82cf193a0d1c0698bb8817f002498a403f8c8e1884960803f1b5a368c6ba86db0a9e06fc42f403f8c8e1b9431086cf031230446c88d85140e333436d801f0d7a4d0c17492a110be344c4948117017e51ac1f387a5157608bc01f92c705a20b5c16d8ac302a24a94438826f04e60df41c183b3053a08f40668197013e1d942738eaf251a05320c4c6470dca0624022806b1b9a0ba436d86bd11a2449442f8865017e4d7c08b88390e3a122c6e483950a49062632386e52582135c2a78189258600d4af8913b19ea155492c8a2d022e11b496383fd040d067605d84d7158e0544a6b8035188216cc96095f128fe2bda0c4c64b0dca57c461d40bb874a2b1c1b986cf04f6455c7d783e30a7202ea0c2c01f02fd035606a85c31e9e1b3c06a83a528a60432083cf4f020e03520b1c65706e60bcc11f827d2972466c129415ba15a42a42959012829f1adcacf414d875e0c5a087c0550c362d1c47840cb87da512a04dc4fb0b4a293202dcd0d00b6032c68e85230196347402a809b0a96059a04dc09b1a3e10040658d1d02b6193435a83492c0a21d444588491a461fbc19c40cb97da153c04d8d1f01961a5c1d58b7281972fb404d8d1f2b7e2dca04dcd0d17da1adc0658d2300b6148402a84d5029a016c32386e50a9e4cec32c865b13fe026a065c0cb02c62b7a065c0cb102e043c02d8de30c2a0154212814d8a3e3472087cd0d0aa62fb4327822f023e061464340cb97da032cacd8ade8197032c68e815b0d6e34343278f3681971adc686864f0a9e32e43f48ca90dce07ec01a405b9a4a016c0a68d1e80b7016c36d885f0f1e2fb4197810f045e46646548abd263e045c06589c101a9016e0a6805b1a3d0536369814c80b700bc0a786d30ca609545b9834d18ae561c02d809a829b2fb4692814d1a461b6c42f8825031250420a6cd252b3605320c2c6e90dca32a42758d2282b71b9c0b3414d95be056c56f81850db6053442f4189846a2dca0c2cadf1a3e056c326800f045e1bac4aa8bec82cf006c01a415b8aa634320a6c6b317da2f8408f828518ae4d0c1a98d22829701ac55c8be7083e308a09dcb2928fe30ecb0c8cf482431b648a781cc821330ec64e8dcd1b5a07a459440fb84220cfa036cc23023e2c42034c87d027213f4284405b9c4a034a017c0692772007c369834d01f6016c07386530b3a39fc0368069048208fc151802f03b6042430e85ed2c6e0a3437a41098a0e44aa017c0550a1217247c98109224600bc2d6858b027a232481c41098ca6252c37a40fb80b601a4073806d045e2afc36d885f10ce1e3c40e80fb27163ef48cc80851c1d03ee369834b09c201541ac806b1d822bb40378a8a81bb0154603921f062101b602d816301cd01a612a805b8506016600f814f00b22f3464186d910be1e3c32a959b256e4f5499c4059803e023cacd814e807b194c10d8068806b016403680fb1a56016c0848c59006a00f469680dd1dda034c5ba403d80b201b407d8d2b007a349c0848c590242015409d8b74806b00d437080dd80b201b407d8d2b007a349c02d810918b2048402a8b75027603743298d2c81f7016407d405b80b201b40a68d2880b300f401a805900b6056c6da405b8296048402a84d302ce00d401e84e10046016c1bc810901be166423f8507030a))) (q (ReplayFast.packedGroup 6 0xd6c0a88a90808f1ac4b27926d01aa0fda016c07d00263dbc32a85a30da21ac401f86d3226613f46f884fb01161154016800f21a2011c28e861f01b9035e146837b001d01f6009803f00f903561b9926d050214f203ec5a30da21ac436d885f008237c427d808b006a3c049af86e701fd00fe197802f0306004e06a807d01ae039c00f80c10da6004c1bd803f1ed6061400d803501ce1b6c430885d00821acc0c4961d1b5633346c78c111aea439c098403f803e010407386db10d21f14432871d06121b4c6e58d3114a6191c16b93db2a36467c33f81b501b6197432f83330f6a0e441a8803e81ab01f406b86db10be010435980d51b96510414240d580fa1b4c00f86db10be006c0dd80410d6627bc7c481be80fb4f4c007822f01aa006c03e40d581ce0cbc9e9800f045e035c36d885f0f1e007c36980d5089501f601a86e701ce1b6c42f878f0d9e1b4c3598185025a01f48cc83850fd1035e07386db10be1e3c00f80c10da6035c19780f104aa08bc06a812d0202095411780e7065e1b6c43086cf0d660edc01a8afb039215eca9a822882031b6c42f878f025a15d435983b91d461122078c01f01ce035c19786d304aa03c406ac23f05e63d3c1b9810715e20352078c6db10ca1c7442f878f003e03c42bd8bdb196503c60788bdb17d6508c5fa40f19962508c65340d78aea039c00f80c100821b4c06b8d39007e34e432386e51a3e15d40ce8d1281af1b6c43487c51229030609280c101e215d4359810d1cfe04740fd959b045e00d420186e70242035c5a68101259a2ce2086c12501820dcc07885750da604a401782f31eae0dbc0b18af1003e1b3c1d281df020e0432094c0c1024a03c42ba86d30252560c5d0801f01ce2564083803482530304092865706e603c435995870db6217c094854f050904a60608b93003e1732092c12901e201045c8854f0182525459f8ddb022e07ac0de8034818301040608b670dd203c45c894952a0504063278b8a818303040788255045e1b6c42f878f23322d7c2a783e481832cdc59886e901e2030459c40f1826e1b6c43086b301e201ac0928b3681e30404007822f0db6217c3c780f0826f040436d88610d662a6c0928a948253010459f800f247a08bca4a8fbc82031b6c43080410d6604049e98b91024b31bc0b3410180822ebc36d885f0f1e09541178513070102f628e802e80831acc02086db10c202f427c8100811713e427d86ab0caa022c13340bd817a0a0a07dc655053e05e415240bd817a003c07d86db10c201043598c410203018c01a40fb8252045c09280fb0db6217c3c78825008204dc7cf857b2b16040402a41378082194411a9139222a2dac5b095f114f604241324129824a03ec36d885f104a0104328850907fa29ec11d857b0d221a5c11a86d70a9e152c0b38bb2824b02f4acd800e8203147445e826481f70104328889a817b010432886db10be209411785bb0802015428e85b50d3e1bac3c788bd08a5010600f8040803b11d400e404182020a0c0c686db10be20943c780bd0d5e0b94acd81290dd21b4c326889b10721acc0928527003604dc2bd89171816164c53d86bd10ae010427884f30a4a10f407d84b0826f1b6c42f878f104a042c1818117172a1422094cbd919a20c0c093c7eb14f50496acd818d017a0b9436d886110be193435980351de20edc1a481250252065c0938cd082531b6c42f86b3031e04a460541278c9a1b4c0c6959b0d661b6c4308035076e217c7788349024a065c1c58d93142a05ba092c0350db6218442e8e8102e6011409b8d72817b1b6c42f878f104a21841bd818d0d6602f40cd94bf02ca099c36786b10b1e16a42d58e2307fa14240928123024d05963268cd11b121b3c1db857b006a44e427c8df1022e05920cdc0bd06f6063432686d3031e390c117819b033e33441c5801b02de364a0cfc0bd06f6063c721822f033e066e50a86551275063e2bd891d033d02f636d8865106a217c412885d06f6063432686b30dca164ca088a7b0082063c0cb8bd9123a245c605801b0d7a00d40c484ef1b561a8c60982ef05e202f20cbc6db10be2094a088a7b00820ff42c986e510ca20d43c7885d031a1acc11984ed032e260c663898900361af40c486a31b560bac66780bd861e196c05e41978db6217c3c7885d0da6193452a913907161af408b8d7713fa4b1c0b7418fa97e1b6c42f86b3050a0ff4432871d1072218436986cf0346065c612817309f2063c292819b1825065e42e885f0d66065c35e8a5483470ff4432871d10be20e4af3852709f2063c2928ccf033710f494e8f8111e5065e42f878f10c2331c6b99139076e045c0c9d2c700690636369818d037502f605e833e831f35a4358418d8afe0a0a0c4c0af033503761a780dc82e71acc1db81a282cb163c95a8e22829b14fc01a413b93e200d209bc59302631af452e41298d7a13bc7fa41098802147402a40e18a0650241a5403980aa59144784011a682147428f83790b3200e4008805503fa0d2c07088a9085a04dc14c861f003a270c53680cf172e141c79540e18ec600e2008c011052e44ca01cc3790b3211c40fe93270356133c09c80390a3e187c1a5927e807307f41bc86f5264e06acafa847123124d94af78c6b08ee313c4548327073600e2067cdad18760384594811f0252507c0678cf52662) (q (ReplayFast.packedGroup 6 0xbc239803508da006c035812b2582027497e817324d228b404280070aaa03fc006c1e7001903e609284eb005e04ac00792c1013a4bf40e281ba803704ac960800f024a13ac01781c5003600d423981c902aa196c849840101f201520e4c12509d600bc00d803508e604ac007809d13ea13ac017812b024a006c01a92c121ca04dc2aa91f2838b193c092409d8a96153c01a801b00d5026626b8124805b0dac0b580990c9e060c7d9809d005a1964969800f25824d6204ed48706d605ac1b382fb11b20264327818305f21aa47d992b70cae1c0400786590b260d24441884900aa46b4a1e8413013a0d346fd9325053900b60169333037f1aa4380402d86e600b4275802f007e0e641d380c70ade3a440c1809905c606f6372865721ca003c96081bb82aa196c9ac402d875200b20cdc46d11e6055204cc0990249001e1b883f90732001a04cc101013204a400d810b03d2048204cc01b03760264086819b001e1adc0c181fb005e0a143de93db011d06ee0cd81b9a682003a0cdc5af031e1adc0c184f90afe00bc37287170b7208d404741838306006c0cd41b5880201520d6c6ab2b6d069637090328347098c02a41a1844211d2067ca0f0069003e00780ce8297003c0a5406d801e01b20cfc00f04190646007819081db003c0764099801e0262068c00f01a103e600780f8833b003c81e4155801e0552051c00f0145066e00794c4832f003c7e9418f801e4cc20c6c00f0a1906260078f60830b003cace4183801e511a0c0c00f288905e60078a1a82e7003c4a2416f801e299a0b6c00f146905960078c8882c7003c66e4159801e369a09bc00f184504c60078cb4825b003c69b4129801e31f2092c00f182d04860078d78821b003c68c410b801e362a083c00f154104060078b0681ff003c5fc40fb801e2f9a078c00f17a5039e0078c6081bb003c5da40d7801e23e206ac00f192d03060078cd2817b003c62840a1801e26c2049c00f16d9023e0078b968117003c5d14085801e2ae203ec00f168901c60078b7c80c7003c5ac405f801e2c42020c00f159500be00780411a7e4d04017405996061202017c00f019e2ef415d80591ba657f400780411a7e15ec0178cfb02a6328c198824d02a900be007801b006a00bc596857b06a246640ab87930f1a089c414915105120df49f4855525ee055202cc00f177a0aec067800f0af600bc5968551177a0694adf8e4b022e138ca564041801e15ec0178b2d00be374c02080cf177a48cc08587bc8083010402c83a505e64ccc01786cf06de08e402080590762041a02fc059008200bc2b24059801e15ec651802f165a01646e981e91b6501660078ca3001e006c01a802f165a1534a56857b05ce57f49ad4041801e01646e9801b006a36cc27795fd00810166007802f27a22cb42bd86b7070e365a020c00f005e2cb400d80350a9a33ec0ab857b05d24f4435b81d125be46442aa8fbf06ae0c14651402f801e01046e98d970a9e00bc67d857b177a4f4cafe82bb11f90106007801b006a15ec0178cfb05d24f44544801106f606249e98d3f019e365c2a582cb02b236ac6d9815509de582a017c04127a600ba020c00f1882328c00d8dd302d60dd42bd8a890dea37dc6cb8e1b0a9e135c02081d900b206b408b896b0f2a20749ae89f080b3003c54483750dea37dc70d8041034207aa020c16b06ea4fc40d5847b013e0a4423c848c805f003c067802f001e15ec01a8dd30a9257f435b83b722960afc5de402f801e52b401a857b005e328cafe80cf0d6e2a246cb80630a9658bc8a5881f29d6454408b804100b24ff40aa85e327b901661ba805907520e9c33440599d0e1c1497b82128083003c01a8d970a9652b42bd82e706ea2a242aa856b1b661b142778f5b26a205440aa824f276100be0078c41006a00fc017854b1b2d00fe00795fc805f003c62094ad006a0dd4a458151074a15ec36781d122a2003c3818fdb1b65007e0078089273626c200ec4f90069004e17986b0801f003cacd8012801f003c009803f0b3a39fc32a86d300be00ba007c51d007e007400984110db6217c3c78085001e08bc01f801d01821acc00f81c9063200d43df8c6f0082085c5ed4041808a329c9198ad0807f00fc36d88650e3a217c3c780130afe016400f801d01820104007822f07024664045403f80b2007c047801d0082493401f800e80b3004c32a86f506e6006c01a801d0db6217c430878f001e2b6c03e403f845e028200ec01d0db6217c3c788610026195436986b30d9e15fc01f8e7f0b3a0954319805f045e00d445281810a3a0e0463794ce807f010400f8bf315661b6c43487c522ce030200ec01d001e389403880590dd208bc88180c10da6007c1a380bd000250fc11595a105ae304c01f8bc480e30dcc485801280b3007406086d30836007c038403f848e46dc8b9402d82da0daa00ec03f0082016400985a30da200b4357801d2a3219ac00d8a4d25961954206407d80821acc66695c32c39007601682f3003a1b6c42f803f0082024c0098f6f0caa0bdc17a82e50d5e219438e80c1003e3774786826f01ae022c374807d01fd022e666920d195d01f63d2878f0d661ba41ad87e902a225ec54891392616387a00ec02d05ee0bd417982e50d5e1b6c42f87a5007e004c2d1804128824d7c7bd801d08ea0dec07d826f27ce) (ReplayFast.packedGroup 6 0x10c2aa8513001e00242c986490dca001c35a815102d6052c05f812103a211ccab340cb813e010c04183a907324e1c2fe816b06ea0e64a5f83a70df60ea40048621000e144c00785fd010e49e400e81d311d253c49ba835f053a08bca088eef06b9021e043824a813f010c2c380830732144c1d383a900860d344ae80070ad61bec00783751eaa1474063809f213206ac1b080cb0b320352021c0070a26033c04183a90732003c1ba834d027a010c28e812f01d6162c07440eb81d64a4a097c00f0c2e3f9c85781b5025204cc09040eb810e02343bd817881d30d3428e80d501d607e206ac6b51c8e41dc08b81b5025203a40904043869a035422d8043133e162c1e340d58b1a147440682232526457c7ba40cf81060e641be8513001e00242c986490dca001c35a8351019e052c0bd80bf00b605b40b2812102b243fc16d943908e60fbc7b1821103c2197445540bf82961b9427780bf08e61c5c44288330aae035205fc1290d8a04ba041c0ad01060024003851306ea02fc0be816b037e0da20bec705001e09bc0bd95150a3a05548768701222648bc1a6963882f7052c2c986490dca1ad438b8fa908e605ea05fc08304de144c00780090b26192437280070d6a1964314883b105e02fc0b5817b0a9658ba0bdc12910e6048205fc513001e00243248593010609bc32c86291076452c003837506d20b9437a82912515020e1ba83670d520dac0b581510a26003c0048593000e1c0c38085550cb237f40948f35011d0026289837502f600bc32a897d017e15fc1408009056e1864997928701060d1c000908d1e5e0acc10a91d522823b120a9d5bf01b9050e08682d7011d04d60f390b8820b04141564115920e0ad2076d341001e063c07681550006107408440ed82aa1644047810902ce566401780ed011656e479e855514d6018a084c01102120212074c16709de1b9c173896b0d8a1e343cc85e10d46456c0aa8593088e00ba00fc0730249002e0ee906d040241aa001c00b003e163428e85ad0016007c2c681170a3a000c535813d239e391a00fc51f022e1474001801f03ee03a4034858b01c201cc7c192ec81d307dc0ff851f0016045c28e8003003e401c535813d0b164bb403980e1824a047c080404ba47e0f5a00fd5f503fa0de49b881a91da6391a005c0110ad615b4001851d022e002c4ae8587054e391a005c0030a3a045c0a9839d1c561b3c28f8b2f080a0cec166825907be28442fd82c90016007c07a80c707aa03a47234003800607fc0fe92050095000e001804b8a3e0452013cee91e9a3a0a001c51f0a3a0ec42ba858500064724769895d03aa009c0108029065a01a491395f901c2051c09a804b1db904d630f8d6b0c39012e0a38329022e3b9c74181c31d52036c253817d0362012c90940e1abf231740709053209a080474b40e18b7a187a001c1170b0a147400185090d4e1abc25d80e108fe04d41cf81fb00aa3a3a09ac1470282399c02a8e6881c3147408b80030a121abc35384bb09fa147c2c29001026a03840a08ff31ffe01547fd4135a772187c1a5846f085a0f02070d053208a015482640038a3a57e408b851d2452161423f8a6d0006147c09a91088007147c08b851d14da01b403980030412050c74781eb02aa187c2cd841702f20382104ce5b04023ee2001c51f022e01b428e8a6d028e05040018e691c4207ac043804f02aa08242cd80e08413147c28e861e81c357a4070410982ce147c08441f59fc6050481a41e7a17a14ac80b41cb881613820d3c201217d010e23180428337072c2fe404383ce007427d819b008642ea0cdc4b92ce1010e0fa81e709fa00740218ed308ca49fa021d0190a56430c8e4819b24fe069c0218ed083eb07d410481e709fa04e47c98fe70286119476241e7a4f6118c0f38209832a147410484bd16f1082680c813b218614ac85d84b916f107d606181f516f1079e93d81e710fa147498c41e788c6066e8b8927e829715242a5810a80b300740a6401b830602140e2800701f6049402c80ff1e061ef40a5801b0dd208248c881c502ce055c7df80f1276a0df4908414b824a021400380fb0dd2016407f820922a2060c2aa800d00d6059c0ab8f5b026d006e00d806a80b3049400380fb0dd2060c0e2814b02ce01ac42a8f03106e205c00e95990af6079c535814d00b2066a0f3c55511c1016636686ff029a19cc02c414b810a052c084c00701f6055c0929599268215ec007813709de0424572414b800e03ec3748183038a21bc8a8814a8037079c00d4055887e0152105c44100a90806221805483f7111402a406f80de01520f8c4d900a907ae211805483d3149c24141e38a4e12120bac52702e9077e29387a0806b150401a41d38a8a00d20e6c547006906ee23e803482e715bc01a416b82d600d2095c501006903e636882a880671294019409d8c260f7201ec03d04b5026e3738c6480fb1ad46a340619ee61f2a016c6e92ae5006e9ed807c800f13ac01781c5024a027409592c1003601ac003803508e6074c09b400781f21b3400386591c5e006c035812b2582049427592fd005a03fc1c38084805b13e43668e2f005e0dccac48c41141e53c49cf806101360b140164007824a006c03584d709d600bc095800f0b2602740b981bb2a8620fc40e81370a5a00d400381c9950203fa0ddc12509d6)))) (q (q (ReplayFast.packedGroup 6 0x7c00d859b0cae1ba442a8c9b0fda174ca0783fd00e60a8200fc6b7030a2614703801f0382386201ec16708e6060c00386e9000a196c47988371d122154042868d143900ee0358005000e00ec47e86e9025a00340178153045e3a2438e810b0dd2003c32b80dd05ae020c0a7940f008d00ee096816f00d6001c006802f000a060c06e82d72952003c292898508220554817865b045e025433f402d8cb2196c06a8700801b0034acd8182801b566c006800700d600140c89258801b19540b3800d0d9a19aca8c85a321ca3c340d6815f14990036acd8167000e0d440aa800d0036021496081570a3a04dc00f8ef703d637fc70a85ad02e90036acc890b031a001c17481552b36060c0b38005001a00b49f0800f1cfe00ec059816700ea52dcb38894a805b0ba435b86e9011e022cb1786c109de4d44169800e801b001c0b3818d02ae0ba435b959b030600141a3800d00e2018c1bf802c801b05549f0800f007a147406980a2801304240354007800a00fc01786e5000e030407d86b7001204c400680450a9e215438e920d0125003607d86b70dca059c2a584732c5e2154417871d11e605540b3854b01f6024cadf82d7001e26140414009807e001c0508377001203b436693fd01ea046403383d6801300fc0178007018201142a7837701f61b9404995bf25a6003a003c007024602b2003c02f008202ec004800703061b940028053000e002435b800503061b943788797009a215441b8875101201b44b58129001a11cc021889511e619642aa90e502a900360b380d1255200340a88555027501b60038009000a060c37294eb01cd010601780bb0012001c0c186b70dca001443a8717103a01fc020819d10360642020c00906e6001c37281670dea195c007859300da047c2778833008101fe00480e080a753ac0b2404d92d60102023c65b02a9010e2398fed000d00fe01f804d0012001c4be81550d6e060c06486e7000a416411780430de2003c3cb8046809b03ec35b803f0182058c0268ad900890136002803f018203ec35b961d2296195437a818d009a003c08f896b017a0c1c07c8d4e809b03042a580fb0dce56fc049403f82ce195401f8053001215fc1b9897d05020adc30c9599068e00040cf903910b20132029c00f02ce00140608045012644cc07d82350a9e04c463d8080807f059c32a80050b3a39fc01f80c101f601142a784d70d6e014c015802903763c3476682b50cb208bc98788490f1e538499d405382ce00fc02280c109ae153c0498e7f0b3a195400280530c823c34766827f02aa196408a80150256033c09f80bc80a700fc07d86b702ce011406084d7012639fc2ce807f002a04ac06780bd2b3204c41a3805305ae383470e8e0480ff11b406084d70a9e024c73f859d0caa001448392351bc60ff424c87ef10a2483498781310cb238acb23826107e100fe73f859d00fd00160c4818f007e167400280bf013e01fe03f926d12fa3a5417c81bb022902fe32781c505d200140b380c7007e063c2ce81890c8a007473e80cb268208bc05f8143060203363c787bd29c900160e2864f01b2027c1748685020200fc0c781890c8a048427782d3019a1e341819199022e08bc002955b296d036601f818f0afe25f406c8129068e00f40aa80d3011d0336327812109de1a14080803f031e07140ab82d3019a1e3456d8064819b031c0cb94d6818f193c085406186ee060437486b7003a4d04485800f031e00bc42a92591052049a02bc0cd0bf900d628f94130069012e2828195026a053201ac02306ee00d4281850700c2184c307816d0dc21b241e8817d133e088c025805724d60f1a02bc6ad09be2932025c30d1c8d00d6030861302da1b84364815d22460ddc39083d10582015c2829599009644b4063930d2c86489c01a40c786ee3d540d581cf036e031a02bc6e106ee015c02581ae80af1b84364861302da05742fb85e906ee1c8428484050dea012c35780b9052a0a2c02b822c8297075c2fe403582f600d2030c61302da1b8405580b1015e02cc0a5850702ba1014884806108ed052e370851f02960ddc05980af016202ac55b806107a1052e37086c928e202bc309860f02da1b840a5817102724bb20beca290be905c605581708297184c364851f0dc2183c0b680ab029605c600a81e4829702cc0be80af016202ac0a5817100c242620a5c0b32432140c0a5813b03a61bf452685a31d5d052e0599219015e17f40a583eb2b3200c20bec0b322fe05720bdc13502b607ec6af416d8dc20a9a0b5d46324d5056609a814b9abe080409ed0b5202a14ac858412f834e3b1205dc12f0a3e02ea097c17f02472a8c00485b2806b00d40e9411d9ffe141c7d5809702822034829411ba03a437c29590dc81ef07c454d40eba0a2413c295900481d342ac760820b216503563668154808f167402393eb0239033e3678ace819703dc6f18065296e046c1f840bf8c9e043204fc64f0181026604c806a806b53c401a4087805223a40f1813a810701cc343407d811a074a030c1f312a1010e373807c80134dec0218375291605ac0a886cf05e601841d28513001e00242c98965276e1c0441c85550cb221246fe810d2052023a021c08307520e9c1cc83750086027ca5f910b019602fc0d593f1275a0a4404381230a4a0db426184c708f6102c83140bf813e) (q (ReplayFast.packedGroup 6 0x2efc00480c3018b011c4ee850704ae02c4062840509d20572061c00900ce391a060c61b00a502de90f81fb0089029e00b8001016e029c2ed909080d701cc5c782d700d502fe077806d89c2011202dc11322a900ee0368065274100b60f8877e804f0024270400f808a011c031802d0012066402d8f1500c2141c282803b2246009c19080bf03a6003c01140bf808a011c031805b1e2a066401680610a0e141401d802700120c8418e807f00ae02840114081a7a611d2013d12325d6498435892270172030c02c8bf7020a009a016c04500b6011c030802d245e10dc96a8f1500520fd41f483f300c610e404080590186077c013402d808a3c54030802d0a0e434a001c3db0005005e00b846a817b07bc00140bb82c2000a04ec09d000502b600b84508153005c5ce40a5802e47f2051c017176d02865908002813f005c8d9409b915e000a04cc0172c55025600b8ae68127596c0014091802e2dda047cf5d0005022ea978002810b50bc0014083a80e000a040d437000501fe7d7800280fb455c00140758dba000a038c6cb000501b6364800280d7005c6884067802e0812032c60f0005018e00b834480c31b84001405f86f648fc0d7405b800602a47d5400f802e003a02ad0a100a74d8c001404d80061b2461c809d0dfe1c04218814a809732640014045808a011c02992ed0096448c28380e88097000c28f8017009a40d4029804525da08149c38505009606540cd81d280a7005c001804d206a071c76991c50a3e08141bd94ae809b011c0228ec1028e358c7c88507020605748e491231da604d409d40478a42000a022c0030a42011478a807900f63e4400a80af027207d2022cf8308d242fa021c06f1d89010600181a30dc2069458f820b206100169148004807f005c1bd81af15fe429c8ff4039abf23c540c94035866a0ef2011c0032a82358c3708ee7028a3ffa00bc003002e00d436f834301c61484afc86e10a0e008c536403580060ddc00b86f5006a14842e29362806b000c01a88d6802f000c00b80350a424d0430d401f92e2000a00bc00320e6148428f801f1e2a01e403d83c90326005c05780b30bfa142487a95991639007e001801f0a4200f40179123080a131c02c80c30072009c08285088073000c00f80c30a4213ec00e94c3007e489c01c403f800650bc013403d8006148428f84e0805f00bc01dc02d21a500be01d8ed500aa3b72016d0d904163b9a00fc003007a148428f84e100064f4c884852106f200bc2cc86df005a41cc00f952b036e318c12f403d8046000a013c0270dda07ec08d403b83f60804866402f80064d8c016c0030a4200d416a400d801a056a00fc3790dea000c0168379003e008c1e9402d805a141c1bc83cd01f9007e001802d003e41cc29083790b32037c28383c314d900b60018521003e235c8af83790a3e1664270812f216d007e00180350a42171200dc6e30005003e0ca8204801b357c105813c8013147c0014007811201f2002d12300b1000e004801f00be001400381370d6e1ba400181210a9e21bc8c88717229600342ba808b05be0afc030800f155a03cc00d401f800e1ba400180090242153c09b93d3001e56fc045401b86fa00b4017401182ee074a004c00d000615d400380050012004404c80850a1e4d0496040118012004400380030aea1ba41a886b70036045c26b8ad9119a2bdc0c98555028e0504292845f08b204ec93e8e6c8037001c0048183000a4962008c183000e001400f400980060034003800506f2006c09282e90012045c92c91390f261e343ca88290e3a1e643a38011025204cc8ad814906fa07642bc836307a50046003812505d200340478011001e4f848b58155142200ba008d3410019002600185750a4a001c00d81250d6e00341bc800500220ff420880088037006c424879b0076000c2a7800d06f2001c3748005007a1adc92c811700220ff42a784d7103655ec250403d800600342ba8007000a026440d88e103b2155453580f105da456c1be8e848077205c00dc003000e003437488bd037100360018007000a00342a7803b0036000c006803d0d6e2b6426b854f1502016a01ec01b0006003409b855711c1006e001800d003a006c236814d0aaa00f440b88e0807b007400d846d029a1554001800d0a9e001c0028cb901fe06143b4401b800600342a78007000a006c01dc817104232e43e280ff030a539200dc4d70a9e1ba400d820707fa064c08b8a8124b203fa00dc6b7039100360a18003001a15d40cb810d000a07b48f1400d800e049408680030dd2003400780e5011d004604d8192801b04940018007082200340178011045e17440aa865b024a05e40038005028640bc0c180a48023001c092810d000646643c787bd02865392006c10d00ca050c11780cd233100260078237011d000e00d9341000e006c004800d005e003ca5480dd000e059c0018011011e041c06b81830121006e006802f000e00ec00d800f258200f401f805b005e006c00792c102ce13bc003803d02ce152c23980051ec6377c8838659031a15540de86f4807f059c2a584730dd258bc7b191510cb2196c016815506fa43942aa88950a6204dc0ab818d0596017a01ec007024a52a4047401b800e00149e981830036007e09282690201006e9e9818302ce001c017800508e600f40aa93fd03d2) (ReplayFast.packedGroup 5 0xc7400980a101de008a013c673098e020a012c047001213840008071003a018402392210a0e009c009832500120092013c071014245e4536401d8002011c03080090072007401e802581de025c007401d8002008400e807106523b4c192832122f2074c1a0808700d1004e0048012804300040128047001203bc270800f004201840388027021e025c19489ca804f000402380611f062ac40489052804b0004023800901de1384010806100e2267c08e917902710086000806100e244ac6f18e7f0405006e0008323065601f2008c063000100360008061005d00060238053004e00040068ad70021004e02b807e80230004004802700e2140c283805503420304b0f8011017a3b4c02280130d62016c81f801b1c8e49cc01f401b817a077c0138071010a05cc4d94011804e000428180c100e200240298011010a022c33981d302fa01344cf816a8023002400080550a0e140c94680110052072c1f581d3008617f48e480a11c8d0046000928d0022106401380010a0601c40d0800900aa141c00a804f239201140208013007d0046000928d0182002402a850302761ff418584e102b1003600080090112009404680ab017213a4281808f00aa44bc021400180a6009c038800d000202ec03f816900f900360448025011a02e4047807700b244bc00640018012004400d80530096027427d8000803713840ae401180122ac406440018036009c1d680210272014c004807102fa000400c809d02d62e1c53480cc8003002403c84e10042009c1d28053001205740269123032600040084021804e008400a802909fa033c022922b0a1101160298027057a17ac013404180ce391c42d85070092010404a80ad046a0242000c0650a0e05742f485f7008a009c038818b246203bc000905c808705640e640278126011c00480bf00a22ac4013800900e60144035800186f602a4022806f0086391c7318e8b0a0e01740d980db02ba3aec2fb85ef000240ec25582b9062e1ca493a923f1c5901ae0138045001201b4037806b1d6101b6004804703e201b2039c04700121384022807301360002039c073017e07c41e28d8680a3002406480b70012019c02380a7016202cc12e84390186141c065815d00820264048905d2b9601442df807503b5029e05b800900ce391c0338047261a141c062843702ba010404c84e9097e029c04840b78012019c02380c700360324723930d0a0e216c0659077014641740488041016e3a2a066c0c900ce02cc72380cb8192019c023930d0a0e216c897815d0082026482e80908193019c02393711e2a01ec03c890d007202bc00a8045055a10bc01640c7808e))) (q (ReplayFast.packedGroup 3 0x1c400a808b00fa004c90c832b013e270a00ac00100120c8c19289c3015229b2007c001001a01c428181a10406356405a8007063a004a006c04700121384000801500320184038800d2246012cb0f8027225e498401583d909f60c7418f801d022e4c3400780811386027c052801302223a6c019806f1dc50076006804b004e45da00ac001001201848e68f83121a00e403d8f1500f22ac40578015055a04e401a802d16010066000806100120084023801d004647347c1890d00f63c5403c8ab1015e02cc00a801901220ab42fe8031006a03dc07540238002009400e8047001201c401e800d0096009c897926124c6) (q (ReplayFast.packedGroup 1 0x270c18d82d10152028c001801f014a017c8108111015a061c0058235012a378c01d802d16de00dc00b4013800200342838503008e003c910801900c2) (ReplayFast.packedGroup 0 0x88001001e0034910801900c2002402385030a0e004c00380050036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38118 : (runProg 6 (evenMask 217) (s38118,get4 s38118 0) p38118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h64 h76 h84 h86 h90 h102 h106 h107 h108 h110 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38118 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R Z7297 u28 28),(R u1 Z3 1)⟩,⟨(R Z805 u76 76),(R Z4523 u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1724,(R Z5356 u90 90),Z1724,Z1724⟩,⟨Z2658,(R Z6311 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3911 u90 90),(R Z7592 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1058 86),Z4703,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1920 u102 102),(R Z5474 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u56 (R Z2901 u52 52) 56),Z6776,(R u56 (R Z2901 u52 52) 56),(R u56 (R Z2901 u52 52) 56)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4254 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5006 u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),Z5590,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6922 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z656,Z4376,Z656,Z656⟩,⟨Z1555,(R (R Z5129 u84 84) u107 107),Z1555,Z1555⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5728 u102 102),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3522,Z7100,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,(R Z7409 u52 52),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z4592 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,(R (R Z5386 u90 90) u107 107),Z1771,Z1771⟩,⟨Z2719,Z6714,Z2719,Z2719⟩⟩,⟨⟨(R u86 Z290 86),Z4068,(R Z7736 u28 28),(R u86 Z290 86)⟩,⟨(R u86 Z1125 86),(R Z4919 u84 84),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1950,Z5501,Z1950,Z1950⟩,⟨(R u57 Z2947 57),(R Z6808 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z4279 u90 90) u107 107),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1370,Z5038,Z1370,Z1370⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5620 u107 107),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3339,Z6976,Z3339,Z3339⟩⟩,⟨⟨Z689,Z4402,Z689,Z689⟩,⟨(R u127 Z1589 127),(R (R Z5161 u84 84) u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2542 121),(R Z5794 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,Z7153,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3809,Z7463,(R u1 Z45 1)⟩,⟨(R u86 Z909 86),Z4628,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1822,(R Z5413 u90 90),Z1822,Z1822⟩,⟨(R Z2770 u125 125),Z6735,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4103,(R Z7762 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z4958,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z5527,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),(R Z6843 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4306 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1393,(R (R Z5083 u84 84) u90 90),Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5654 u102 102) u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3425,(R Z7043 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R Z4436 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R Z5314 u90 90),Z1637,Z1637⟩,⟨Z2592,Z5826,Z2592,Z2592⟩,⟨Z3617,(R Z7205 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R Z7520 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,Z4665,Z971,Z971⟩,⟨Z1860,Z5441,Z1860,Z1860⟩,⟨(R u56 Z2831 56),Z6753,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4147 u84 84) u102 102),(R Z7848 u52 52),(R u71 Z362 71)⟩,⟨(R u86 Z1222 86),Z4983,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R (R Z2077 u102 102) u120 120),Z5560,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u108 Z3117 108),Z6869,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z626,Z4342,Z626,Z626⟩,⟨Z1485,(R (R Z5106 u84 84) u107 107),Z1485,Z1485⟩,⟨(R Z2425 u63 63),Z5688,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3472,Z7065,Z3472,Z3472⟩⟩,⟨⟨Z768,Z4484,Z768,Z768⟩,⟨(R u1 Z1674 1),(R Z5334 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2635 u52 52),(R Z6021 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,(R Z7250 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7322 u28 28),(R u1 Z14 1)⟩,⟨(R Z809 u76 76),(R Z4530 u102 102),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1736 u42 42),(R Z5361 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2663,(R Z6543 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3939 u107 107),(R Z7625 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1105 86),Z4716,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1925,(R Z5479 u107 107),Z1925,Z1925⟩,⟨(R u57 Z2934 57),Z6782,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4259 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5021 u107 107),Z1341,Z1341⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5594,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3317,Z6926,Z3317,Z3317⟩⟩,⟨⟨Z665,(R Z4380 u102 102),Z665,Z665⟩,⟨Z1565,(R Z5136 u84 84),Z1565,Z1565⟩,⟨Z2489,(R Z5734 u102 102),Z2489,Z2489⟩,⟨Z3547,(R Z7118 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R Z7421 u52 52),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z4598 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R Z5392 u90 90),Z1787,Z1787⟩,⟨Z2741,Z6718,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z317 7),Z4076,(R Z7742 u28 28),(R u7 Z317 7)⟩,⟨Z1129,(R Z4940 u90 90),Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R Z5512 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z6816 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,(R Z4284 u90 90),Z493,Z493⟩,⟨Z1375,Z5045,Z1375,Z1375⟩,⟨Z2297,Z5626,Z2297,Z2297⟩,⟨Z3372,(R Z6995 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z701 u110 110),Z4407,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u127 Z1595 127),(R Z5167 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2550 121),(R Z5802 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3594,Z7164,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,Z7469,(R u65 Z65 65)⟩,⟨Z932,Z4636,Z932,Z932⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5422 u107 107),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u62 Z2777 62),Z6739,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z334,(R (R Z4126 u84 84) u90 90),(R Z7789 u52 52),Z334⟩,⟨(R u71 Z1171 71),Z4962,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z5534 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),Z6849,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4315,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5090 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2351 62),(R Z5659 u102 102),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3439,Z7048,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z739 71),Z4443,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1644,(R Z5319 u90 90),Z1644,Z1644⟩,⟨Z2602,Z5838,Z2602,Z2602⟩,⟨Z3632,(R Z7217 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R Z7530 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z4675,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u108 Z1864 108),Z5447,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2851 u63 63),Z6757,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4158 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z4989,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2081 u120 120),Z5566,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6881 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z632,Z4351,Z632,Z632⟩,⟨(R Z1496 u125 125),(R Z5110 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2431,Z5696,Z2431,Z2431⟩,⟨Z3495,(R Z7072 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u12 Z775 12),Z4489,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1689 65),(R Z5340 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2642,Z6107,Z2642,Z2642⟩,⟨Z3672,(R Z7256 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7338,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4538 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1752 106),(R (R Z5367 u90 90) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2695,(R (R Z6563 u28 28) u52 52),Z2695,Z2695⟩⟩,⟨⟨Z262,(R Z4058 u90 90),(R Z7690 u28 28),Z262⟩,⟨(R u86 Z1112 86),(R Z4908 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1931,Z5486,Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6787,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4266 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),(R Z5027 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2207,(R Z5601 u102 102),Z2207,Z2207⟩,⟨Z3323,Z6937,Z3323,Z3323⟩⟩,⟨⟨(R Z677 u30 30),Z4390,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1579 u63 63),(R (R Z5142 u84 84) u102 102),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2509 57),(R Z5741 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R Z7132 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,(R Z7445 u28 28),(R u1 Z36 1)⟩,⟨Z868,(R Z4606 u107 107),Z868,Z868⟩,⟨Z1803,(R Z5398 u90 90),Z1803,Z1803⟩,⟨Z2749,Z6724,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z321 71),(R Z4087 u107 107),(R Z7748 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z4945 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5516,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6829 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4290 u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1379,(R (R Z5074 u84 84) u90 90),Z1379,Z1379⟩,⟨Z2319,Z5632,Z2319,Z2319⟩,⟨Z3378,Z7016,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),Z4416,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R Z5173 u84 84),Z1606,Z1606⟩,⟨Z2570,(R Z5809 u107 107),Z2570,Z2570⟩,⟨Z3608,Z7183,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,Z7480,(R u65 Z69 65)⟩,⟨Z943,Z4644,Z943,Z943⟩,⟨Z1848,Z5429,Z1848,Z1848⟩,⟨(R u62 Z2789 62),Z6743,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4132 u84 84),Z7809,(R u7 Z338 7)⟩,⟨Z1182,(R Z4968 u102 102),Z1182,Z1182⟩,⟨(R u56 Z2038 56),(R Z5538 u102 102),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z3059 121),Z6858,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,Z4322,Z599,Z599⟩,⟨Z1447,(R Z5095 u84 84),Z1447,Z1447⟩,⟨(R u62 Z2364 62),(R Z5675 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3451,Z7055,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z746 71),Z4451,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u128 128),(R Z5323 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2610 u122 122),Z5845,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3642,(R Z7228 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z164,Z3874,(R Z7578 u28 28),Z164⟩,⟨Z1038,Z4680,Z1038,Z1038⟩,⟨Z1876,Z5452,Z1876,Z1876⟩,⟨(R u127 Z2866 127),(R Z6762 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4170 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1254 57),Z4995,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2097 57),Z5572,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6891 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z646,Z4362,Z646,Z646⟩,⟨(R u126 Z1530 126),(R (R Z5116 u84 84) u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2443 127),(R (R Z5717 u102 102) u107 107),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3505,Z7077,Z3505,Z3505⟩⟩,⟨⟨Z782,Z4495,Z782,Z782⟩,⟨(R u65 Z1698 65),(R Z5345 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z6175,Z2646,Z2646⟩,⟨Z3689,Z7269,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R (R Z7360 u28 28) u52 52),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R Z4547 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1761 u102 102),(R (R Z5382 u90 90) u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6653,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R Z270 u22 22),Z4063,(R Z7716 u52 52),(R Z270 u22 22)⟩,⟨(R u86 Z1119 86),(R Z4913 u84 84),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1945,Z5494,Z1945,Z1945⟩,⟨(R u57 Z2943 57),(R Z6796 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4270 u90 90) u102 102),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1366 u28 28),Z5032,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2213 u44 44),(R Z5606 u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3328,(R Z6961 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z681,Z4396,Z681,Z681⟩,⟨(R u127 Z1583 127),(R (R Z5157 u84 84) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u57 Z2524 57),(R Z5789 u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3572,(R Z7143 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3803,(R (R Z7451 u28 28) u52 52),(R u1 Z40 1)⟩,⟨Z884,(R Z4615 u107 107),Z884,Z884⟩,⟨(R Z1816 u107 107),(R Z5404 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2761,Z6731,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z326 71),Z4095,(R Z7754 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z4950 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z5523 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z6838,Z3018,Z3018⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4296 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1389,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1389,Z1389⟩,⟨Z2334,Z5639,Z2334,Z2334⟩,⟨Z3385,Z7039,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),Z4424,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5181 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2585,Z5819,Z2585,Z2585⟩,⟨Z3613,Z7195,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3837,(R Z7499 u52 52),Z88⟩,⟨(R Z966 u84 84),Z4654,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1855 108),Z5435,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2825,Z6748,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),(R Z4138 u84 84),(R Z7825 u52 52),(R u7 Z342 7)⟩,⟨(R u56 Z1201 56),Z4975,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u56 Z2047 56),(R Z5553 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6864,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z620,(R Z4334 u107 107),Z620,Z620⟩,⟨(R Z1471 u30 30),(R Z5100 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2406,Z5681,Z2406,Z2406⟩,⟨Z3456,Z7059,Z3456,Z3456⟩⟩,⟨⟨Z758,(R Z4470 u102 102),Z758,Z758⟩,⟨Z1659,(R (R Z5329 u90 90) u102 102),Z1659,Z1659⟩,⟨Z2629,Z5864,Z2629,Z2629⟩,⟨Z3651,Z7243,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3878,(R Z7588 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u86 Z1051 86),Z4695,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1908,(R Z5458 u102 102),Z1908,Z1908⟩,⟨(R u56 Z2888 56),Z6770,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4181 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5000,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5579,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u127 Z3255 127),(R Z6907 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z651,Z4371,Z651,Z651⟩,⟨(R u126 Z1542 126),(R Z5121 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2469,(R (R Z5723 u102 102) u107 107),Z2469,Z2469⟩,⟨Z3515,Z7088,Z3515,Z3515⟩⟩,⟨⟨Z798,(R (R Z4518 u102 102) u107 107),Z798,Z798⟩,⟨(R u65 Z1704 65),(R Z5350 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z6215,Z2651,Z2651⟩,⟨Z3716,Z7275,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7298,(R u1 Z5 1)⟩,⟨(R Z806 u76 76),(R Z4526 u102 102),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1725,(R Z5357 u90 90),Z1725,Z1725⟩,⟨Z2660,Z6331,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3915,(R Z7594 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,Z4704,Z1067,Z1067⟩,⟨(R Z1921 u102 102),(R Z5475 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6777 u52 52),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4255 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5007 u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5591,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6923,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z657,(R Z4377 u102 102),Z657,Z657⟩,⟨Z1556,(R Z5130 u84 84),Z1556,Z1556⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5730 u102 102),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3524,Z7102,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,(R Z7413 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z4594 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R (R Z5388 u90 90) u107 107),Z1773,Z1773⟩,⟨Z2735,Z6715,Z2735,Z2735⟩⟩,⟨⟨(R Z295 u102 102),Z4071,(R Z7738 u28 28),(R Z295 u102 102)⟩,⟨(R u86 Z1126 86),(R Z4937 u90 90),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1977,Z5504,Z1977,Z1977⟩,⟨(R u57 Z2948 57),Z6810,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4280 u90 90) u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1372,Z5040,Z1372,Z1372⟩,⟨(R u108 Z2285 108),(R Z5621 u107 107),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3351,(R Z6982 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z690,Z4403,Z690,Z690⟩,⟨Z1591,(R (R Z5163 u84 84) u107 107),Z1591,Z1591⟩,⟨(R u121 Z2544 121),(R Z5796 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,Z7155,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,Z7465,(R u65 Z62 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4630,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1825,Z5418,Z1825,Z1825⟩,⟨(R Z2771 u125 125),Z6736,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4107,(R (R Z7766 u28 28) u52 52),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z4959,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z5528,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z6845 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4307 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1427,(R (R Z5084 u84 84) u90 90),Z1427,Z1427⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5655 u102 102),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3433,Z7044,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z725 7),Z4438,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,(R Z5315 u90 90),Z1638,Z1638⟩,⟨Z2596,Z5828,Z2596,Z2596⟩,⟨Z3618,Z7208,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R Z7525 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z4666,Z973,Z973⟩,⟨(R u108 Z1861 108),(R Z5443 u102 102),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2832 56),(R Z6754 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4154 u84 84) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4985,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2078 u102 102),Z5561,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z6872 u52 52),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z628,Z4343,Z628,Z628⟩,⟨Z1487,(R Z5107 u84 84),Z1487,Z1487⟩,⟨(R Z2426 u63 63),Z5689,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3475,(R Z7066 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u12 Z770 12),Z4486,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u1 Z1675 1),(R Z5335 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2637 u52 52),(R Z6023 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3663,(R Z7252 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R Z7333 u28 28),(R u1 Z16 1)⟩,⟨(R Z810 u76 76),(R Z4531 u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u106 Z1740 106),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2664,(R Z6549 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3967,(R Z7632 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1106 86),(R (R Z4905 u84 84) u90 90),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z1926,Z5481,Z1926,Z1926⟩,⟨(R u57 Z2935 57),(R Z6783 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4260 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R Z5023 u107 107),Z1355,Z1355⟩,⟨Z2200,Z5596,Z2200,Z2200⟩,⟨Z3318,Z6927,Z3318,Z3318⟩⟩,⟨⟨Z667,(R Z4386 u107 107),Z667,Z667⟩,⟨(R Z1576 u63 63),(R (R (R Z5139 u84 84) u102 102) u107 107),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u108 Z2498 108),(R Z5736 u102 102),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3548,Z7121,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R Z7424 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z4602 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R Z5393 u90 90),Z1788,Z1788⟩,⟨Z2743,Z6720,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z318 71),(R Z4078 u102 102),(R Z7743 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z4941 u90 90) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z5513,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z6819 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4285 u90 90),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1376,Z5049,Z1376,Z1376⟩,⟨Z2310,Z5627,Z2310,Z2310⟩,⟨Z3373,(R Z6996 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z702 u110 110),Z4408,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u127 Z1597 127),(R Z5168 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2551 121),(R Z5803 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3595,(R Z7165 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,Z7471,(R u65 Z66 65)⟩,⟨Z935,Z4641,Z935,Z935⟩,⟨(R (R Z1844 u44 44) u52 52),Z5424,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u62 Z2780 62),Z6740,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4127 u84 84) u90 90),Z7800,(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),Z4964,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z5535 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),(R Z6854 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4316,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5091 u84 84) u102 102),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2356 62),(R Z5661 u102 102),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,Z7050,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z740 71),Z4446,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1646,(R Z5320 u90 90),Z1646,Z1646⟩,⟨Z2605,Z5839,Z2605,Z2605⟩,⟨Z3633,Z7220,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R Z7550 u52 52),Z141⟩,⟨(R (R Z995 u28 28) u52 52),Z4676,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1867,Z5448,Z1867,Z1867⟩,⟨(R u127 Z2862 127),Z6758,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4162 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1245 57),(R Z4991 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5567,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u62 Z3181 62),Z6882,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z635,Z4352,Z635,Z635⟩,⟨(R Z1497 u125 125),(R Z5111 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2435 127),Z5698,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3498,Z7073,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z776 12),Z4490,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u65 Z1692 65),(R (R Z5341 u90 90) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2643,Z6149,Z2643,Z2643⟩,⟨Z3674,Z7258,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,(R Z7354 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z821 1),(R Z4539 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u106 Z1753 106),(R (R Z5368 u90 90) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2700,Z6611,Z2700,Z2700⟩⟩,⟨⟨Z265,(R Z4059 u90 90),(R Z7692 u28 28),Z265⟩,⟨(R u86 Z1113 86),(R Z4909 u84 84),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1935,Z5488,Z1935,Z1935⟩,⟨(R u57 Z2940 57),Z6788,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4267 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),Z5029,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2209,(R Z5602 u102 102),Z2209,Z2209⟩,⟨Z3325,(R Z6944 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R Z678 u30 30),Z4391,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1580,(R (R Z5143 u84 84) u102 102),Z1580,Z1580⟩,⟨(R u57 Z2512 57),(R Z5743 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R (R Z7135 u28 28) u52 52),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,(R Z7446 u28 28),(R u1 Z37 1)⟩,⟨Z873,(R Z4607 u107 107),Z873,Z873⟩,⟨(R Z1813 u107 107),(R Z5399 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2755,Z6725,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z322 71),(R Z4088 u107 107),(R Z7749 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z4946 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5517,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6832,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4291 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1384,(R (R Z5075 u84 84) u90 90),Z1384,Z1384⟩,⟨Z2320,Z5633,Z2320,Z2320⟩,⟨Z3380,Z7026,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),Z4421,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R Z5174 u84 84),Z1614,Z1614⟩,⟨(R Z2581 u52 52),(R Z5812 u107 107),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3609,Z7189,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R Z7481 u52 52),(R u65 Z70 65)⟩,⟨Z954,Z4649,Z954,Z954⟩,⟨(R u108 Z1852 108),Z5431,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u126 Z2803 126),Z6745,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4134 u84 84),(R Z7810 u52 52),(R u7 Z339 7)⟩,⟨(R u56 Z1189 56),Z4971,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2041,(R Z5540 u102 102),Z2041,Z2041⟩,⟨Z3071,Z6860,Z3071,Z3071⟩⟩,⟨⟨Z602,Z4324,Z602,Z602⟩,⟨Z1461,(R Z5096 u84 84),Z1461,Z1461⟩,⟨(R u62 Z2368 62),(R Z5676 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3452,Z7056,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z748 71),Z4455,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1656 u128 128),(R Z5325 u90 90),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2611 u122 122),Z5848,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3644,Z7231,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3875,Z7581,(R (R Z188 u76 76) u84 84)⟩,⟨Z1041,Z4686,Z1041,Z1041⟩,⟨Z1879,(R (R Z5455 u102 102) u107 107),Z1879,Z1879⟩,⟨(R u127 Z2868 127),Z6763,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z386,(R Z4172 u84 84),Z386,Z386⟩,⟨(R u121 Z1274 121),Z4996,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2099 57),Z5573,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3208 126),Z6892,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z647,Z4363,Z647,Z647⟩,⟨(R u126 (R u86 Z1535 86) 126),(R (R Z5118 u84 84) u107 107),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R Z2449 u107 107),(R (R Z5718 u102 102) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3509,Z7079,Z3509,Z3509⟩⟩,⟨⟨Z787,Z4499,Z787,Z787⟩,⟨(R u65 Z1700 65),(R Z5346 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,(R Z6195 u28 28),Z2647,Z2647⟩,⟨Z3690,(R Z7270 u52 52),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R Z7375 u52 52),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z4548 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R (R Z5383 u90 90) u107 107),Z1765,Z1765⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6681 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R Z271 u22 22),Z4064,(R Z7725 u52 52),(R Z271 u22 22)⟩,⟨(R u86 Z1121 86),(R Z4914 u84 84),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1947,Z5495,Z1947,Z1947⟩,⟨(R u57 Z2944 57),Z6798,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z446,(R (R Z4271 u90 90) u102 102),Z446,Z446⟩,⟨Z1367,Z5034,Z1367,Z1367⟩,⟨(R Z2214 u44 44),(R Z5617 u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3333,Z6965,Z3333,Z3333⟩⟩,⟨⟨Z683,Z4398,Z683,Z683⟩,⟨Z1584,(R (R Z5158 u84 84) u107 107),Z1584,Z1584⟩,⟨(R u121 Z2535 121),(R Z5790 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z7145,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3805,(R Z7452 u28 28),(R u1 Z41 1)⟩,⟨(R Z885 u22 22),Z4623,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1817 u107 107),(R Z5406 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2766 u125 125),Z6732,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4096,(R (R Z7757 u28 28) u52 52),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),Z4953,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z5524,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),(R Z6840 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4298 u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1390,(R (R Z5080 u84 84) u90 90),Z1390,Z1390⟩,⟨Z2336,Z5641,Z2336,Z2336⟩,⟨Z3386,Z7040,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R Z4426 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5185 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u52 52),Z5821,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3614,Z7197,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R Z7502 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),Z4655,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1857,Z5436,Z1857,Z1857⟩,⟨(R u56 Z2826 56),Z6749,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4139 u84 84),(R Z7830 u52 52),(R u7 Z343 7)⟩,⟨(R u56 Z1202 56),Z4977,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2052,(R Z5554 u107 107),Z2052,Z2052⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6866,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z621,(R Z4335 u107 107),Z621,Z621⟩,⟨(R Z1472 u30 30),(R Z5102 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2408,Z5683,Z2408,Z2408⟩,⟨Z3458,Z7061,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z759 12),(R Z4478 u107 107),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u1 Z1663 1),(R (R Z5331 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z5957,Z2632,Z2632⟩,⟨Z3654,Z7247,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3879,(R Z7589 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u86 Z1053 86),Z4696,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1911,(R Z5460 u102 102),Z1911,Z1911⟩,⟨(R u56 Z2894 56),Z6771,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4182 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),(R (R Z5003 u102 102) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5582,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u127 Z3256 127),Z6910,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z652,Z4373,Z652,Z652⟩,⟨(R u126 (R u86 Z1546 86) 126),(R Z5123 u84 84),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5725 u102 102),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3517,Z7090,Z3517,Z3517⟩⟩,⟨⟨Z799,(R (R Z4519 u102 102) u107 107),Z799,Z799⟩,⟨Z1706,(R (R Z5352 u90 90) u102 102),Z1706,Z1706⟩,⟨Z2652,(R Z6227 u52 52),Z2652,Z2652⟩,⟨Z3718,(R Z7276 u52 52),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,Z7302,(R u1 Z6 1)⟩,⟨(R Z807 u76 76),(R Z4527 u102 102),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1734 u42 42),(R Z5358 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2661,(R Z6495 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3919,(R (R Z7595 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,Z4714,Z1075,Z1075⟩,⟨(R Z1922 u102 102),(R Z5476 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6779,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4256 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R Z5008 u102 102),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5592,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6924,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z659,(R Z4378 u102 102),Z659,Z659⟩,⟨Z1558,(R Z5131 u84 84),Z1558,Z1558⟩,⟨(R u108 Z2485 108),(R Z5732 u102 102),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3545,(R Z7105 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,Z7416,(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z4595 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1779,(R Z5390 u90 90),Z1779,Z1779⟩,⟨Z2738,Z6716,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z304 7),Z4073,(R (R Z7739 u28 28) u52 52),(R u7 Z304 7)⟩,⟨(R u86 Z1127 86),(R Z4938 u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u7 Z1981 7),Z5509,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6811,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4282 u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1373,Z5042,Z1373,Z1373⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5623 u107 107),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3352,(R Z6993 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z692,Z4404,Z692,Z692⟩,⟨(R u127 Z1592 127),(R Z5165 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2547 121),(R Z5797 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R Z7156 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R Z7466 u52 52),(R u65 Z63 65)⟩,⟨Z917,Z4631,Z917,Z917⟩,⟨Z1831,Z5419,Z1831,Z1831⟩,⟨Z2772,Z6737,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z332 71),Z4114,(R (R Z7768 u28 28) u52 52),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z4960,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z5530,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),(R (R Z6846 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4308 u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5656 u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3434,Z7046,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z733 71),Z4439,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R (R Z5316 u90 90) u102 102),Z1640,Z1640⟩,⟨Z2598,Z5830,Z2598,Z2598⟩,⟨Z3619,Z7210,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R Z7526 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z4667,Z976,Z976⟩,⟨(R u108 Z1862 108),(R Z5445 u107 107),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2837,Z6755,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4155 u84 84) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,Z4986,Z1235,Z1235⟩,⟨(R (R Z2079 u102 102) u120 120),Z5562,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6875,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z629,Z4344,Z629,Z629⟩,⟨Z1490,(R Z5108 u84 84),Z1490,Z1490⟩,⟨Z2429,Z5691,Z2429,Z2429⟩,⟨Z3488,Z7069,Z3488,Z3488⟩⟩,⟨⟨(R u12 Z771 12),Z4487,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u1 Z1677 1),(R Z5336 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2638 u52 52),Z6053,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3665,(R Z7254 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3750,Z7335,(R u1 Z17 1)⟩,⟨Z811,(R Z4532 u102 102),Z811,Z811⟩,⟨Z1741,(R (R Z5365 u90 90) u102 102),Z1741,Z1741⟩,⟨Z2665,(R Z6551 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4050 u84 84),(R (R Z7650 u28 28) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1107 86),(R Z4906 u84 84),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1928,Z5482,Z1928,Z1928⟩,⟨(R u57 Z2936 57),Z6785,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4262 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5024 u107 107),Z1358,Z1358⟩,⟨Z2204,(R (R Z5599 u102 102) u107 107),Z2204,Z2204⟩,⟨Z3319,(R Z6930 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R Z675 u30 30),(R Z4387 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1577 u63 63),(R (R Z5140 u84 84) u102 102),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5738 u102 102),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3563,(R Z7130 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,Z7428,(R u65 Z34 65)⟩,⟨Z859,(R Z4603 u107 107),Z859,Z859⟩,⟨Z1790,(R Z5395 u90 90),Z1790,Z1790⟩,⟨Z2744,(R Z6721 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z319 71),(R Z4079 u102 102),(R Z7745 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R Z4943 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5514,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6822,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4286 u90 90),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1377,Z5052,Z1377,Z1377⟩,⟨Z2316,Z5628,Z2316,Z2316⟩,⟨Z3375,(R Z6998 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z703 u110 110),Z4414,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u127 Z1598 127),(R Z5170 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2556,(R Z5805 u107 107),Z2556,Z2556⟩,⟨Z3596,(R Z7170 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R Z7472 u52 52),(R u65 Z67 65)⟩,⟨Z938,Z4642,Z938,Z938⟩,⟨(R u108 Z1846 108),Z5425,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6741,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4128 u84 84) u90 90),(R Z7801 u52 52),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z4966,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,(R Z5536 u102 102),Z2030,Z2030⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6856,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4318,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5093 u84 84) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2358 62),(R Z5673 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3446,(R Z7051 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),Z4447,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,(R Z5321 u90 90),Z1649,Z1649⟩,⟨(R Z2607 u122 122),Z5841,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3635,Z7222,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3868,(R Z7559 u52 52),(R u12 Z159 12)⟩,⟨(R (R Z996 u28 28) u52 52),Z4678,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1871,Z5449,Z1871,Z1871⟩,⟨Z2863,Z6759,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z368 71),(R Z4167 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R Z4993 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5568,Z2083,Z2083⟩,⟨(R u62 Z3182 62),(R Z6883 u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z641,Z4354,Z641,Z641⟩,⟨(R Z1498 u125 125),(R Z5113 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2437 127),Z5700,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3500,Z7074,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z777 12),Z4491,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1694 65),(R (R Z5343 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,Z6151,Z2644,Z2644⟩,⟨Z3675,Z7265,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z7355 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4540 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,(R (R Z5369 u90 90) u102 102),Z1754,Z1754⟩,⟨Z2706,Z6633,Z2706,Z2706⟩⟩,⟨⟨(R Z268 u22 22),(R Z4060 u90 90),(R (R Z7695 u28 28) u52 52),(R Z268 u22 22)⟩,⟨(R u86 Z1115 86),(R (R Z4910 u84 84) u102 102),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1936,Z5489,Z1936,Z1936⟩,⟨(R u57 Z2941 57),Z6790,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,(R Z4268 u90 90),Z436,Z436⟩,⟨(R Z1364 u28 28),Z5030,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2210 u44 44),(R Z5603 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3326,(R Z6949 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z679,Z4392,Z679,Z679⟩,⟨Z1581,(R (R Z5144 u84 84) u102 102),Z1581,Z1581⟩,⟨(R u57 Z2518 57),(R Z5745 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R Z7136 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R Z7448 u28 28),(R u1 Z38 1)⟩,⟨Z879,(R Z4613 u107 107),Z879,Z879⟩,⟨Z1814,(R Z5401 u90 90),Z1814,Z1814⟩,⟨Z2757,Z6726,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z324 71),Z4091,(R Z7751 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z4947 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z5519,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6834,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z519,(R Z4294 u90 90),Z519,Z519⟩,⟨Z1386,(R (R Z5076 u84 84) u90 90),Z1386,Z1386⟩,⟨Z2321,Z5634,Z2321,Z2321⟩,⟨Z3382,Z7037,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),Z4422,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5176 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2582 u52 52),Z5817,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3610,(R Z7192 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R Z7491 u28 28),(R u65 Z71 65)⟩,⟨Z958,Z4650,Z958,Z958⟩,⟨(R u108 Z1853 108),(R Z5432 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 (R u86 Z2807 86) 126),(R Z6746 u52 52),(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4135 u84 84),(R Z7815 u52 52),(R u7 Z340 7)⟩,⟨(R u56 Z1191 56),Z4972,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2042 56),(R Z5551 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6861 u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z605,(R Z4326 u102 102),Z605,Z605⟩,⟨(R Z1469 u30 30),(R Z5097 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,(R Z5678 u107 107),Z2401,Z2401⟩,⟨Z3454,Z7057,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z749 71),Z4462,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1657 u128 128),(R Z5327 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2612 u122 122),Z5855,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3645,(R Z7238 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3876,(R Z7586 u52 52),(R Z189 u76 76)⟩,⟨(R Z1044 u22 22),Z4687,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1893,(R Z5456 u102 102),Z1893,Z1893⟩,⟨(R u127 Z2869 127),Z6766,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z387,(R Z4175 u84 84),Z387,Z387⟩,⟨(R u121 Z1276 121),Z4997,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z5575,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),Z6894,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z649,Z4364,Z649,Z649⟩,⟨(R u126 Z1536 126),(R Z5119 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,(R (R Z5719 u102 102) u107 107),Z2454,Z2454⟩,⟨Z3510,(R Z7080 u52 52),Z3510,Z3510⟩⟩,⟨⟨Z788,Z4506,Z788,Z788⟩,⟨(R u65 Z1701 65),(R Z5347 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2648,Z6199,Z2648,Z2648⟩,⟨Z3691,Z7272,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R Z7390 u52 52),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z4590 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,(R (R Z5384 u90 90) u107 107),Z1767,Z1767⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6703 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u86 Z285 86),Z4066,(R Z7732 u52 52),(R u86 Z285 86)⟩,⟨(R u86 Z1123 86),(R Z4915 u84 84),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1948,Z5497,Z1948,Z1948⟩,⟨(R u57 Z2945 57),Z6801,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z451 12),(R (R Z4272 u90 90) u102 102),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1368,Z5036,Z1368,Z1368⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5618 u107 107),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3335,(R Z6969 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z684,Z4399,Z684,Z684⟩,⟨(R u127 Z1586 127),(R (R Z5159 u84 84) u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2538 121),(R Z5791 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3575,Z7147,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R Z7459 u52 52),(R u1 Z42 1)⟩,⟨(R Z887 u22 22),Z4626,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1818,(R Z5408 u90 90),Z1818,Z1818⟩,⟨(R Z2767 u125 125),Z6733,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4098,(R Z7760 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z4954,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z5525,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),(R Z6841 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4299 u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1391,(R (R Z5081 u84 84) u90 90),Z1391,Z1391⟩,⟨Z2339,Z5645,Z2339,Z2339⟩,⟨Z3388,Z7041,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R Z4434 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,(R Z5188 u84 84),Z1633,Z1633⟩,⟨Z2589,Z5823,Z2589,Z2589⟩,⟨Z3615,Z7199,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R Z7512 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),Z4658,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1858 108),Z5437,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2828 56),Z6750,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4142 u84 84),(R Z7835 u52 52),(R u7 Z344 7)⟩,⟨(R Z1203 u22 22),Z4979,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2061,(R Z5557 u107 107),Z2061,Z2061⟩,⟨(R u108 Z3105 108),(R Z6867 u52 52),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z623,Z4338,Z623,Z623⟩,⟨Z1473,(R Z5103 u84 84),Z1473,Z1473⟩,⟨Z2412,Z5685,Z2412,Z2412⟩,⟨Z3469,Z7062,Z3469,Z3469⟩⟩,⟨⟨(R u12 Z764 12),(R Z4480 u107 107),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u1 Z1666 1),(R Z5332 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2633,Z5959,Z2633,Z2633⟩,⟨Z3656,(R Z7248 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,Z3881,(R Z7590 u28 28),Z194⟩,⟨(R u86 Z1054 86),Z4701,(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1914,(R Z5462 u102 102),Z1914,Z1914⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6772,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4184 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u90 90),(R Z5004 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5587 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u127 Z3257 127),Z6912,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z653,Z4374,Z653,Z653⟩,⟨Z1553,(R Z5125 u84 84),Z1553,Z1553⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5726 u102 102),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3519,(R Z7093 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z800,(R (R Z4520 u102 102) u107 107),Z800,Z800⟩,⟨Z1712,(R (R Z5354 u90 90) u107 107),Z1712,Z1712⟩,⟨Z2656,Z6231,Z2656,Z2656⟩,⟨Z3719,Z7278,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R Z7305 u52 52),(R u1 Z7 1)⟩,⟨Z808,(R Z4529 u102 102),Z808,Z808⟩,⟨Z1735,(R Z5359 u90 90),Z1735,Z1735⟩,⟨Z2662,Z6509,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3931 u102 102),(R Z7596 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1103 86),Z4715,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1923,(R Z5477 u107 107),Z1923,Z1923⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6780,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4258 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5010 u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5593,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6925,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z663,(R Z4379 u102 102),Z663,Z663⟩,⟨Z1559,(R Z5132 u84 84),Z1559,Z1559⟩,⟨(R u108 Z2487 108),(R Z5733 u102 102),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3546,(R Z7108 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,Z7420,(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z4596 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1782,(R Z5391 u90 90),Z1782,Z1782⟩,⟨Z2740,Z6717,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z314 7),Z4075,(R Z7741 u28 28),(R u7 Z314 7)⟩,⟨(R u86 Z1128 86),(R Z4939 u90 90),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u7 Z1984 7),(R Z5510 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6813,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4283 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1374,Z5043,Z1374,Z1374⟩,⟨Z2295,Z5625,Z2295,Z2295⟩,⟨Z3353,(R Z6994 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z700 u110 110),Z4406,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1594 127),(R Z5166 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2548 121),(R Z5800 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,Z7158,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,Z7468,(R u65 Z64 65)⟩,⟨Z926,Z4635,Z926,Z926⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5420 u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6738 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4115,(R Z7780 u52 52),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z4961,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R (R Z5533 u102 102) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6847 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u12 Z557 12),Z4314,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5089 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),(R Z5657 u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3437,Z7047,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z736 71),Z4442,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1643,(R (R Z5318 u90 90) u107 107),Z1643,Z1643⟩,⟨Z2599,Z5833,Z2599,Z2599⟩,⟨Z3620,(R Z7213 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R (R Z7529 u28 28) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z4668,Z982,Z982⟩,⟨Z1863,Z5446,Z1863,Z1863⟩,⟨Z2838,Z6756,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4156 u84 84) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z4987,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5564,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6876 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z631,Z4348,Z631,Z631⟩,⟨(R Z1495 u125 125),(R Z5109 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 Z2430 127),Z5694,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3491,Z7071,Z3491,Z3491⟩⟩,⟨⟨Z774,Z4488,Z774,Z774⟩,⟨(R u1 Z1678 1),(R Z5338 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2640,Z6103,Z2640,Z2640⟩,⟨Z3670,(R (R Z7255 u28 28) u52 52),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,Z7337,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4535 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1746 106),(R (R Z5366 u90 90) u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2694,(R Z6559 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z247,(R Z4052 u84 84),Z7673,Z247⟩,⟨(R u86 Z1108 86),(R Z4907 u84 84),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1929,Z5484,Z1929,Z1929⟩,⟨(R u57 Z2938 57),Z6786,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4263 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1361,(R Z5025 u107 107),Z1361,Z1361⟩,⟨Z2206,(R Z5600 u102 102),Z2206,Z2206⟩,⟨Z3321,(R Z6936 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z676 u30 30),(R Z4388 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1578 u63 63),(R (R Z5141 u84 84) u102 102),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2507,(R Z5739 u102 102),Z2507,Z2507⟩,⟨Z3564,(R Z7131 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3784,Z7437,Z35⟩,⟨Z864,(R Z4604 u107 107),Z864,Z864⟩,⟨Z1791,(R Z5397 u90 90),Z1791,Z1791⟩,⟨Z2748,Z6723,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z320 71),(R Z4086 u107 107),(R (R Z7746 u28 28) u52 52),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z4944 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z5515,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z6827 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4288 u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1378,(R (R Z5073 u84 84) u90 90),Z1378,Z1378⟩,⟨Z2318,Z5630,Z2318,Z2318⟩,⟨Z3376,(R (R Z6999 u28 28) u52 52),Z3376,Z3376⟩⟩,⟨⟨(R Z704 u110 110),Z4415,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1600,(R Z5172 u84 84),Z1600,Z1600⟩,⟨Z2560,(R Z5807 u107 107),Z2560,Z2560⟩,⟨Z3606,Z7181,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z7474,(R u65 Z68 65)⟩,⟨Z940,Z4643,Z940,Z940⟩,⟨Z1847,Z5427,Z1847,Z1847⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6742,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4130 u84 84),(R Z7806 u52 52),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z4967,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2036 56),(R Z5537 u102 102),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6857,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4319,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5094 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2362 62),(R Z5674 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3449,Z7052,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),Z4450,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1654 u128 128),(R Z5322 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2608 u122 122),Z5843,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3641,(R Z7225 u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3873,(R Z7568 u28 28),(R u12 Z161 12)⟩,⟨Z1023,Z4679,Z1023,Z1023⟩,⟨Z1873,Z5450,Z1873,Z1873⟩,⟨(R u127 Z2865 127),Z6761,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4168 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1253 57),Z4994,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),Z5570,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3191 62),Z6884,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z644,Z4356,Z644,Z644⟩,⟨(R Z1499 u125 125),(R Z5115 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2441 127),Z5703,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3501,Z7075,Z3501,Z3501⟩⟩,⟨⟨Z778,Z4494,Z778,Z778⟩,⟨(R u65 Z1695 65),(R Z5344 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2645,Z6173,Z2645,Z2645⟩,⟨Z3677,Z7267,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R Z7357 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R Z4546 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1758 106),(R (R Z5371 u90 90) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2713 u120 120),(R Z6647 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z269,Z4062,(R Z7696 u28 28),Z269⟩,⟨(R u86 Z1118 86),(R (R Z4912 u84 84) u107 107),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1937,Z5492,Z1937,Z1937⟩,⟨(R u57 Z2942 57),(R Z6791 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z440,(R (R Z4269 u90 90) u102 102),Z440,Z440⟩,⟨(R Z1365 u28 28),Z5031,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2212 u44 44),(R Z5604 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3327,(R Z6957 u52 52),Z3327,Z3327⟩⟩,⟨⟨Z680,Z4394,Z680,Z680⟩,⟨Z1582,(R (R Z5146 u84 84) u102 102),Z1582,Z1582⟩,⟨(R u57 Z2521 57),(R Z5748 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,Z7138,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,(R Z7450 u28 28),(R u1 Z39 1)⟩,⟨Z880,(R Z4614 u107 107),Z880,Z880⟩,⟨(R Z1815 u107 107),(R Z5403 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2758,(R Z6729 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z325 71),Z4092,(R (R Z7752 u28 28) u52 52),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z4948 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z5521 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6837 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4295 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1388,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1388,Z1388⟩,⟨Z2332,Z5636,Z2332,Z2332⟩,⟨Z3384,Z7038,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),Z4423,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5179 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u52 52),Z5818,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3611,Z7194,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z87,Z3835,Z7494,Z87⟩,⟨(R Z964 u84 84),Z4651,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1854,(R Z5434 u107 107),Z1854,Z1854⟩,⟨(R u126 (R u86 Z2816 86) 126),Z6747,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4136 u84 84),Z7824,(R u7 Z341 7)⟩,⟨(R u56 Z1200 56),Z4973,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u56 Z2044 56),(R Z5552 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6863,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z609,(R Z4327 u102 102),Z609,Z609⟩,⟨(R Z1470 u30 30),(R Z5098 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2402,Z5680,Z2402,Z2402⟩,⟨Z3455,(R Z7058 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z751 71),Z4463,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1658 u128 128),(R Z5328 u90 90),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2613,Z5858,Z2613,Z2613⟩,⟨Z3649,Z7241,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3877,Z7587,(R Z190 u84 84)⟩,⟨(R Z1046 u22 22),Z4688,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1894,(R Z5457 u102 102),Z1894,Z1894⟩,⟨(R Z2874 u120 120),(R Z6769 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4176 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z4998,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z5577,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z3254 127),(R Z6899 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z650,Z4370,Z650,Z650⟩,⟨(R u126 (R u86 Z1541 86) 126),(R Z5120 u84 84),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨Z2463,(R (R Z5720 u102 102) u107 107),Z2463,Z2463⟩,⟨Z3512,(R Z7085 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z794,Z4508,Z794,Z794⟩,⟨(R u65 Z1703 65),(R Z5348 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z6213,Z2649,Z2649⟩,⟨Z3696,Z7273,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7401 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z4591 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,(R (R Z5385 u90 90) u107 107),Z1768,Z1768⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6711 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u86 Z287 86),Z4067,(R Z7734 u28 28),(R u86 Z287 86)⟩,⟨(R u86 Z1124 86),(R Z4917 u84 84),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1949,Z5499,Z1949,Z1949⟩,⟨(R u57 Z2946 57),(R Z6804 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4278 u90 90) u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1369,Z5037,Z1369,Z1369⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5619 u107 107),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3337,(R Z6972 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z686,Z4400,Z686,Z686⟩,⟨(R u127 Z1588 127),(R (R Z5160 u84 84) u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2541 121),(R Z5792 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3578,Z7152,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3808,Z7461,(R u1 Z43 1)⟩,⟨(R u86 Z897 86),Z4627,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1819,(R Z5410 u90 90),Z1819,Z1819⟩,⟨(R Z2769 u125 125),Z6734,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4100,(R (R Z7761 u28 28) u52 52),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z4955 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z5526,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),(R Z6842 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4300 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1392,(R (R Z5082 u84 84) u90 90),Z1392,Z1392⟩,⟨(R (R Z2342 u110 110) u125 125),Z5648,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3390,Z7042,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),(R Z4435 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1635,(R Z5313 u90 90),Z1635,Z1635⟩,⟨Z2590,Z5824,Z2590,Z2590⟩,⟨Z3616,(R Z7200 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,Z7515,(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z4659,Z969,Z969⟩,⟨(R u108 Z1859 108),Z5439,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2829 56),Z6751,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4144 u84 84),(R Z7846 u52 52),(R u71 Z361 71)⟩,⟨(R u86 Z1210 86),(R Z4982 u107 107),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2074,Z5559,Z2074,Z2074⟩,⟨(R u108 Z3107 108),Z6868,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z625,Z4339,Z625,Z625⟩,⟨Z1484,(R (R Z5104 u84 84) u102 102),Z1484,Z1484⟩,⟨Z2423,Z5687,Z2423,Z2423⟩,⟨Z3470,Z7063,Z3470,Z3470⟩⟩,⟨⟨(R u12 Z765 12),Z4482,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u1 Z1672 1),(R Z5333 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),Z5963,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3658,(R Z7249 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3903 u84 84),(R Z7591 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1056 86),Z4702,(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R Z1919 u102 102),(R Z5473 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6774,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4253 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1296,(R Z5005 u102 102),Z1296,Z1296⟩,⟨(R u121 Z2126 121),(R Z5589 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6920,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z654,Z4375,Z654,Z654⟩,⟨Z1554,(R (R Z5127 u84 84) u102 102),Z1554,Z1554⟩,⟨(R Z2478 u64 64),(R Z5727 u102 102),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3521,(R Z7097 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z804,(R Z4522 u102 102),Z804,Z804⟩,⟨Z1718,(R Z5355 u90 90),Z1718,Z1718⟩,⟨Z2657,Z6265,Z2657,Z2657⟩,⟨Z3722,(R Z7285 u52 52),Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38118 ok38118)
