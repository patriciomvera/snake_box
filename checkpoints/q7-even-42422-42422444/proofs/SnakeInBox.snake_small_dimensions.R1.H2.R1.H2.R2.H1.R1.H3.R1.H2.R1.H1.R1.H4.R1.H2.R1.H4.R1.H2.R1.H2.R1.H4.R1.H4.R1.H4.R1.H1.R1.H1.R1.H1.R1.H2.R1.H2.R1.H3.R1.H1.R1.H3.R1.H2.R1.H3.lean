import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s40958 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558434197528) (lf 7674755349754201849888) (lf 57349)) (node (lf 6778363941) (lf 1008908582655574060) (lf 6778363941) (lf 6778363941)) (node (lf 125908377182403) (lf 136354073313400) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 6272586616372495335436) (lf 1957999) (lf 1957999))) (node (node (lf 110511187435657) (lf 119858982346806) (lf 7674728331454972461094) (lf 110511187435657)) (node (lf 103915460059301) (lf 1026926274868150324) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698520779) (lf 16442392598) (lf 14698520779) (lf 14698520779)) (node (lf 2007229) (lf 7305604288900155785236) (lf 2007229) (lf 2007229))) (node (node (lf 11879587985) (lf 125358553784420) (lf 104465953390654) (lf 11879587985)) (node (lf 12550824099) (lf 119860459126838) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 134706148212846) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162407) (lf 8781559987581718446100) (lf 3162407) (lf 3162407))) (node (node (lf 981886983751221386) (lf 7379562404179991855128) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 96111964126363120197550110) (lf 119860459208768) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848296484) (lf 747672310840082440) (lf 195719848296484) (lf 195719848296484)) (node (lf 3211601) (lf 7453205266386399789082) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597573) (lf 112161729863724) (lf 7305676355290286866468) (lf 1597573)) (node (lf 6912663591) (lf 900814491930394668) (lf 6912663591) (lf 6912663591)) (node (lf 8412670172896167501956) (lf 1035953273251348580) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974947) (lf 720652912099065868) (lf 974947) (lf 974947))) (node (node (lf 9887652990688889487364) (lf 123157785665594) (lf 7453277332776530870314) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 126457528238132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 1103496268921569316) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3227907) (lf 6125057704176870785044) (lf 3227907) (lf 3227907))) (node (node (lf 3556941843) (lf 125359358771211) (lf 127557308973136) (lf 3556941843)) (node (lf 135802505339063) (lf 1026920779055136822) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549304248486395928) (lf 6493920521460625080328) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3440941) (lf 87966836064278) (lf 3440941) (lf 3440941))) (node (node (lf 6375612447) (lf 123158993764376) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1026926276613275712) (lf 1581121) (lf 1581121)) (node (lf 13208400242012120989734) (lf 909828288926007304) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457381) (lf 7453277323980437848090) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630585349) (lf 100059182432267) (lf 101166076330020) (lf 4630585349)) (node (lf 162730271342600) (lf 1026943871886327852) (lf 162730271342600) (lf 162730271342600)) (node (lf 44535120453701) (lf 1103473177297993736) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108019663920054450) (lf 792710506137124876) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187975) (lf 123158187737095) (lf 882806693846089776) (lf 1187975)) (node (lf 11745452199) (lf 15033417780) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 1103489672657010736) (lf 16040730831) (lf 16040730831)) (node (lf 3195149) (lf 6494019607249497178132) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 954857689203441688) (lf 127556100227134) (lf 1253401)) (node (lf 136351858475160) (lf 8486403096093294919738) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321435) (lf 891787497707847688) (lf 15101321435) (lf 15101321435)) (node (lf 3473723) (lf 101166881308694) (lf 3473723) (lf 3473723))) (node (node (lf 10625612834976808763408) (lf 1117015863091724312) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115288670369) (lf 123159933681736) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394310) (lf 8191264170624869285896) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3252619) (lf 936833390794637338) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7231862348606289805445) (lf 15033524276) (lf 7453277330577507614758) (lf 7231862348606289805445)) (node (lf 6862972516324592599178) (lf 100064014286900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128106595147913) (lf 1103475376589717516) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023607) (lf 127552744783884) (lf 2023607) (lf 2023607))) (node (node (lf 2214731789) (lf 1117002667811340360) (lf 8191246178216592326704) (lf 2214731789)) (node (lf 106114751783085) (lf 954868686333149238) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322191048) (lf 134705745215550) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3277079) (lf 127555698065428) (lf 3277079) (lf 3277079))) (node (node (lf 101715094446217) (lf 7084369463003828371480) (lf 127556905533514) (lf 101715094446217)) (node (lf 102816351084699) (lf 1026943872825851962) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 6125057697579801018376) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 909835981346619414) (lf 3195205) (lf 3195205))) (node (node (lf 2886000675) (lf 1116987273641361452) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 14228750462) (lf 13624729795) (lf 13624729795)) (node (lf 15906660555) (lf 7231790286609372577804) (lf 15906660555) (lf 15906660555)) (node (lf 3539327) (lf 7231916398394055458848) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548869) (lf 1035911486239457304) (lf 1044949473497317408) (lf 548869)) (node (lf 55528894341157) (lf 918839888643096620) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 136354475966584) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523735119) (lf 7453178237092054122508) (lf 8523735119) (lf 8523735119))) (node (node (lf 900803497552822404) (lf 1026920779927552054) (lf 891803991590617126) (lf 900803497552822404)) (node (lf 103915728511141) (lf 112163608395828) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 134705744920602) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438225983) (lf 1044919785877618708) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1204243) (lf 136353670062200) (lf 936856486981271620) (lf 1204243)) (node (lf 169328347856932) (lf 123159530881078) (lf 169328347856932) (lf 169328347856932)) (node (lf 134154714382484) (lf 6051162634893771505672) (lf 134154714382484) (lf 134154714382484)) (node (lf 3309863) (lf 127553281654804) (lf 3309863) (lf 3309863))) (node (node (lf 1812111373) (lf 8486367048604578218008) (lf 1812111373) (lf 1812111373)) (node (lf 106115691405495) (lf 1035944475413495872) (lf 106115691405495) (lf 106115691405495)) (node (lf 130307766132901) (lf 765686709349597192) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227993) (lf 7453223280784909303834) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597575) (lf 123156846141484) (lf 828759099465662500) (lf 1597575)) (node (lf 127005875298467) (lf 1117004869317623852) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736542807803314182) (lf 126458467958886) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 679987) (lf 7453223273088327909388) (lf 679987) (lf 679987))) (node (node (lf 774698310208405636) (lf 1116994970222805003) (lf 127555698245674) (lf 774698310208405636)) (node (lf 4228259887) (lf 125358553464884) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 1103478676869480486) (lf 5436465223) (lf 5436465223)) (node (lf 3350935) (lf 7231862348601457147924) (lf 3350935) (lf 3350935))) (node (node (lf 117108257235077) (lf 136354475212811) (lf 127558248497246) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 918839889582620730) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 7305577260705321746440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375413) (lf 101166075904022) (lf 3375413) (lf 3375413))) (node (node (lf 4228112407) (lf 123159530635288) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 119860459274312) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726957799) (lf 7453340364479616499720) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424615) (lf 127555698114586) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630683653) (lf 105557411659787) (lf 7674737337554715590692) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1026915281496997932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 1103490769484300296) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023543) (lf 101164465717260) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 1026926274868150283) (lf 101166881636400) (lf 1302667)) (node (lf 16040452263) (lf 126452293746740) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 134701986283568) (lf 14966972615) (lf 14966972615)) (node (lf 3162383) (lf 1044928581970771988) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768329) (lf 819738698689445912) (lf 936856480538820676) (lf 18143619768329)) (node (lf 34638576050203) (lf 119860459159610) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070927) (lf 5903651732698609958920) (lf 14967070927) (lf 14967070927)) (node (lf 3244351) (lf 936845484885409814) (lf 3244351) (lf 3244351))) (node (node (lf 106113677861009) (lf 9150620972045170425880) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933595545760) (lf 119860190232648) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266164902) (lf 1044949471886704648) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3449251) (lf 6125057710773940551712) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 126452897726516) (lf 855785095410728998) (lf 319495)) (node (lf 24741897609229) (lf 116560715268148) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 1103472078591655956) (lf 128107132035209) (lf 128107132035209)) (node (lf 25233924184) (lf 747678904554274836) (lf 25233924184) (lf 25233924184))) (node (node (lf 3288473609) (lf 15034056715) (lf 909823887658270768) (lf 3288473609)) (node (lf 97318457409680) (lf 8486367065097252634678) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322158224) (lf 134705745264708) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195163) (lf 1044939577087213588) (lf 3195163) (lf 3195163))) (node (node (lf 101165338624136) (lf 981884784525885464) (lf 1071984268622544976) (lf 101165338624136)) (node (lf 846779546229620890) (lf 8486529196882861523002) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876195) (lf 7305649318299359805448) (lf 1876195) (lf 1876195)) (node (lf 3211591) (lf 1071967769371164694) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 7379517379178834346028) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 136354073247864) (lf 15235375299) (lf 15235375299)) (node (lf 15235375275) (lf 666609716570521612) (lf 15235375275) (lf 15235375275)) (node (lf 774702701744422923) (lf 792721501253402656) (lf 774702701744422923) (lf 774702701744422923))))) (node (node (node (node (lf 286739) (lf 94567060111404) (lf 6494001601647080685604) (lf 286739)) (node (lf 94569074278532) (lf 8412580083304722071596) (lf 94569074278532) (lf 94569074278532)) (node (lf 117111747289221) (lf 125358553677924) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911055) (lf 6051252709085342334988) (lf 16040911055) (lf 16040911055))) (node (node (lf 221195) (lf 100064014286859) (lf 909818390100131878) (lf 221195)) (node (lf 130304007577741) (lf 1026930672914726964) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 134700912541728) (lf 130305886871693) (lf 130305886871693)) (node (lf 1720444884026638398) (lf 828750302298767380) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 82814444134824463330082835) (lf 125358956118027) (lf 936857586492899398) (lf 82814444134824463330082835)) (node (lf 169328347742228) (lf 1026940574022533174) (lf 169328347742228) (lf 169328347742228)) (node (lf 14899888326) (lf 7453115184498247565320) (lf 14899888326) (lf 14899888326)) (node (lf 3522857) (lf 909811792090447894) (lf 3522857) (lf 3522857))) (node (node (lf 270357) (lf 954873082366459928) (lf 270357) (lf 270357)) (node (lf 105015911309487) (lf 1026940574693621824) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003074085041039229092) (lf 7453277314084833198088) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244383) (lf 7453232287984164061210) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335443) (lf 1026915279751708683) (lf 7453277329477995986980) (lf 1335443)) (node (lf 1035927981061849222) (lf 1026937274816561196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512067) (lf 1117019166458445926) (lf 13490512067) (lf 13490512067)) (node (lf 2007251) (lf 7453232280287582666764) (lf 2007251) (lf 2007251))) (node (node (lf 918828891447050372) (lf 900825483422728199) (lf 7674755355251759988778) (lf 918828891447050372)) (node (lf 7449468971) (lf 15034171444) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 1103492970520854566) (lf 6375989323) (lf 6375989323)) (node (lf 3547567) (lf 6494001592850987663380) (lf 3547567) (lf 3547567))) (node (node (lf 116558232961156) (lf 1117018059967332363) (lf 891817185730150462) (lf 116558232961156)) (node (lf 1107989974220161190) (lf 8412580091001303466042) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122060489244826) (lf 8191020976244990836744) (lf 122060489244826) (lf 122060489244826)) (node (lf 3506485) (lf 792724797103849494) (lf 3506485) (lf 3506485))) (node (node (lf 12819112095) (lf 116558434123800) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 1117004871196672072) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608413863) (lf 882780299661443080) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342703) (lf 7453367395972985421850) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074084997) (lf 13691346996) (lf 1044949473765752868) (lf 11074084997)) (node (lf 102816082665643) (lf 864791188308672564) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166948361) (lf 1103503963624030216) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523800679) (lf 7453367388276404027404) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 105561572507659) (lf 1044939578966261808) (lf 1433735)) (node (lf 4362477615) (lf 954865387798216758) (lf 4362477615) (lf 4362477615)) (node (lf 1513254010252492816) (lf 134703329247300) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3293455) (lf 7453277320681902964756) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233365) (lf 116558433517592) (lf 936857580050448454) (lf 48930482233365)) (node (lf 1414162721943142426) (lf 123159530913850) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025113761) (lf 1044919785072312328) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375425) (lf 111063023042582) (lf 3375425) (lf 3375425))) (node (node (lf 864779649745617040) (lf 864785690750517292) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1597507) (lf 123158725115976) (lf 1597507) (lf 1597507)) (node (lf 136904835915977) (lf 5682263784414951669772) (lf 136904835915977) (lf 136904835915977)) (node (lf 3187075) (lf 1044925284241145888) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 8456142859) (lf 936849888703545382) (lf 1630343)) (node (lf 11068262641749675245580) (lf 1035930175722176564) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1044945627757707400) (lf 134700107235348) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9445854497302812360888) (lf 909808493555531796) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5436219409) (lf 136353133158520) (lf 936845485422542896) (lf 5436219409)) (node (lf 3691421747) (lf 954873084379725878) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 134705745281094) (lf 14698586323) (lf 14698586323)) (node (lf 3391773) (lf 7674737328758622568468) (lf 3391773) (lf 3391773))) (node (node (lf 3959676955) (lf 7379535382582227583000) (lf 3959676955) (lf 3959676955)) (node (lf 12953559213) (lf 918844288031850560) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 1044925282630533128) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 130849266401302) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 8412535047308448284716) (lf 15235080355) (lf 15235080355)) (node (lf 1459205866317692932) (lf 15034056830) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 129757540335786) (lf 738667307118805004) (lf 129757540335786) (lf 129757540335786)) (node (lf 837753102634795032) (lf 127555698163744) (lf 837753102634795032) (lf 837753102634795032))))) (node (node (node (node (lf 1106053) (lf 837764097751072812) (lf 7674593222366639472676) (lf 1106053)) (node (lf 1026915284114751620) (lf 918844286689673260) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7822338331541218279556) (lf 125359359737956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 24696963152) (lf 7231844329804901122060) (lf 24696963152) (lf 24696963152))) (node (node (lf 1269899) (lf 112162668757003) (lf 936839987864404006) (lf 1269899)) (node (lf 8707709976289488486564) (lf 14228750388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 1103478676735262756) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303889002688) (lf 7674566191972782178324) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013756563) (lf 136354072715384) (lf 936859785516154954) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 1026943872557416502) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830104774) (lf 5682263782215928414216) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260715) (lf 792721498568917014) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 9150485864056349065240) (lf 1302559) (lf 1302559)) (node (lf 864796144299327646) (lf 1026943873228505152) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892455) (lf 8781442887394336833544) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 7453250302382673575962) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 1116987273641295883) (lf 855785095276511268) (lf 1089541)) (node (lf 2617548809) (lf 123159933452332) (lf 2617548809) (lf 2617548809)) (node (lf 15503777987) (lf 1103463281693196296) (lf 15503777987) (lf 15503777987)) (node (lf 2023603) (lf 765688908372852748) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 116561117970443) (lf 999892582073565226) (lf 647199)) (node (lf 11879702699) (lf 14630764596) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 1103478677137915946) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 7453232284685629177876) (lf 3227913) (lf 3227913))) (node (node (lf 10256524826167014998022) (lf 126452897923174) (lf 1044946176975650878) (lf 10256524826167014998022)) (node (lf 136902151184537) (lf 918844287629197370) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 747672307484508168) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 792726996127137814) (lf 3522871) (lf 3522871))) (node (node (lf 14966841503) (lf 1117012564556840984) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744817) (lf 1026937276695609416) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726941383) (lf 891787498916200456) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457393) (lf 7674755346455666966554) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221601413) (lf 14630158347) (lf 828755801064947750) (lf 13221601413)) (node (lf 12550774955) (lf 119858981683252) (lf 12550774955) (lf 12550774955)) (node (lf 128106595147973) (lf 1103466580496564236) (lf 128106595147973) (lf 128106595147973)) (node (lf 2040055) (lf 909804096448970764) (lf 2040055) (lf 2040055))) (node (node (lf 1695919) (lf 123158725189704) (lf 882802289893998640) (lf 1695919)) (node (lf 401453) (lf 9150422830154240180278) (lf 401453) (lf 401453)) (node (lf 123709085556937) (lf 16443572408) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195157) (lf 855785094202769428) (lf 3195157) (lf 3195157))) (node (node (lf 10330573015638421454856) (lf 1035911484024455192) (lf 1071984267951456326) (lf 10330573015638421454856)) (node (lf 103916399583387) (lf 1026940574290968634) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752589668512) (lf 828750301493461000) (lf 140752589668512) (lf 140752589668512)) (node (lf 3506497) (lf 104459510726678) (lf 3506497) (lf 3506497))) (node (node (lf 1008911880453030032) (lf 119858310578220) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13356277955) (lf 15034122444) (lf 13356277955) (lf 13356277955)) (node (lf 128108541542600) (lf 6272559594774731063308) (lf 128108541542600) (lf 128108541542600)) (node (lf 3383707) (lf 747685504979615776) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899151881) (lf 900819990092513334) (lf 1071957877524906022) (lf 4899151881)) (node (lf 97318390292645) (lf 112163071459380) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 134700912082966) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105589) (lf 6125012668180596998164) (lf 2105589) (lf 2105589))) (node (node (lf 14026940557) (lf 14631469191) (lf 1071984266475061296) (lf 14026940557)) (node (lf 3959873587) (lf 8486403093894271664182) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 1103512764549021776) (lf 1728707) (lf 1728707)) (node (lf 3211553) (lf 7674755343157132083220) (lf 3211553) (lf 3211553))) (node (node (lf 120409073868947) (lf 1008908581313396760) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 8486403099391829803072) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 7231871349203642138632) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 828750302701420570) (lf 3244363) (lf 3244363))) (node (node (lf 1351717) (lf 7379535393577343860780) (lf 1351717) (lf 1351717)) (node (lf 117111478853827) (lf 136353133084792) (lf 117111478853827) (lf 117111478853827)) (node (lf 1941677) (lf 76971719704588) (lf 1941677) (lf 1941677)) (node (lf 900803493189844999) (lf 7453367399271520305184) (lf 900803493189844999) (lf 900803493189844999)))))) (node (node (node (node (node (lf 90117) (lf 116558434230296) (lf 909815091565248544) (lf 90117)) (node (lf 3557072901) (lf 8412553061706957799468) (lf 3557072901) (lf 3557072901)) (node (lf 117111747322053) (lf 14631469182) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523735143) (lf 828747003226963980) (lf 8523735143) (lf 8523735143))) (node (node (lf 684626317392527492) (lf 123157517230134) (lf 882796792335859750) (lf 684626317392527492)) (node (lf 95119232770189) (lf 1035933474257109044) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 16443572246) (lf 14698537163) (lf 14698537163)) (node (lf 1941693) (lf 7453178241490100633620) (lf 1941693) (lf 1941693))) (node (node (lf 14027071633) (lf 126458065379430) (lf 127556101013566) (lf 14027071633)) (node (lf 12550824083) (lf 123158994010166) (lf 12550824083) (lf 12550824083)) (node (lf 134154714497220) (lf 5460866824533992112136) (lf 134154714497220) (lf 134154714497220)) (node (lf 3211559) (lf 936830092259754004) (lf 3211559) (lf 3211559))) (node (node (lf 2214813717) (lf 954868684319883288) (lf 2214813717) (lf 2214813717)) (node (lf 96114251527134608856825886) (lf 119860996079680) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 128108474425541) (lf 1044926382142177288) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244369) (lf 7674566195271317061658) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1138823) (lf 112161729118219) (lf 7453250307880231714852) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 116561924161580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1117018066544164964) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 1044923083875680268) (lf 974899) (lf 974899))) (node (node (lf 112709673787525) (lf 123157785698362) (lf 792726998811541546) (lf 112709673787525)) (node (lf 1433647) (lf 13691240500) (lf 1433647) (lf 1433647)) (node (lf 1062963875027648652) (lf 134701180977188) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3252619) (lf 6272631656766815633428) (lf 3252619) (lf 3252619))) (node (node (lf 3556974613) (lf 126458870685798) (lf 122058139484248) (lf 3556974613)) (node (lf 135802102669479) (lf 1035927978309894198) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248486395928) (lf 828743704423596040) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3457325) (lf 127554086502422) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 1035940074682630168) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 1035933475868033088) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777123) (lf 936849886690279432) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539301) (lf 792718202718519322) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483134469) (lf 102263641554996) (lf 127555698196516) (lf 2483134469)) (node (lf 162730942447624) (lf 123156846067756) (lf 162730942447624) (lf 162730942447624)) (node (lf 48933166964805) (lf 1103478674856214536) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040053) (lf 1044931879968833548) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 123158188318784) (lf 891813893100847152) (lf 1302673)) (node (lf 12819226795) (lf 1035953265466703924) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 1103490772168654896) (lf 13893198023) (lf 13893198023)) (node (lf 3244301) (lf 828755799856988180) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768341) (lf 981879286967664664) (lf 7674737355146901635140) (lf 18143619768341)) (node (lf 1116998273120780440) (lf 9150485882748046737466) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123710025195727) (lf 909801896485765128) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 882802288551657494) (lf 3522875) (lf 3522875))) (node (node (lf 106113677910169) (lf 123155503890456) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695665) (lf 1026940575230492744) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394278) (lf 1044946173351772168) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375481) (lf 999883785980543002) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1105927) (lf 125351036878855) (lf 792724799788285990) (lf 1105927)) (node (lf 1417261) (lf 864793387331960884) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 1103478675124649996) (lf 128107132035269) (lf 128107132035269)) (node (lf 2039929) (lf 1071933684510818316) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 109960223506504) (lf 1044943977012838448) (lf 3288473613)) (node (lf 106114751766673) (lf 981890284097372214) (lf 106114751766673) (lf 106114751766673)) (node (lf 8265082710607389065360) (lf 1103490773510832196) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293463) (lf 1071957876316946452) (lf 3293463) (lf 3293463))) (node (node (lf 101715631349897) (lf 7379517368183718068248) (lf 1071967769371279434) (lf 101715631349897)) (node (lf 855787295844221098) (lf 1035951072080609338) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6778806339) (lf 6272631650169745866760) (lf 6778806339) (lf 6778806339)) (node (lf 3227973) (lf 127556636950550) (lf 3227973) (lf 3227973))) (node (node (lf 3422871587) (lf 94566456131628) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 15034171596) (lf 14161600707) (lf 14161600707)) (node (lf 15906463915) (lf 7305577262904345001996) (lf 15906463915) (lf 15906463915)) (node (lf 94567060045835) (lf 7305703374689027883040) (lf 94567060045835) (lf 94567060045835))))) (node (node (node (node (lf 155659) (lf 1116976279532273688) (lf 127554086961184) (lf 155659)) (node (lf 55528894275589) (lf 954868685662060588) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111478853765) (lf 15034122366) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523735087) (lf 7674539165976971395084) (lf 8523735087) (lf 8523735087))) (node (node (lf 900803498022609030) (lf 1035927978913873974) (lf 8191246172719034187814) (lf 900803498022609030)) (node (lf 97318390243469) (lf 116561654906932) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 1103472079396962336) (lf 130306155323595) (lf 130306155323595)) (node (lf 1720444884563640414) (lf 6051252713483388846100) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1543675923) (lf 14228185214) (lf 107764488273988) (lf 1543675923)) (node (lf 169328347856916) (lf 1026937275487649846) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967005383) (lf 6124949611188743929864) (lf 14967005383) (lf 14967005383)) (node (lf 3408169) (lf 1071938082557329428) (lf 3408169) (lf 3408169))) (node (node (lf 221205) (lf 9150449835259330035736) (lf 221205) (lf 221205)) (node (lf 106115691405487) (lf 1117009268706312256) (lf 106115691405487) (lf 106115691405487)) (node (lf 128108474179749) (lf 828759097586614280) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277145) (lf 738675007189975066) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204363) (lf 123156845395979) (lf 7010555471708161441828) (lf 1204363)) (node (lf 127005875364007) (lf 112161729789996) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106405347334) (lf 136354072608888) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1666396739890462770) (lf 738667310608580620) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 918813498284261508) (lf 1116994971498381370) (lf 7453340383171314171946) (lf 918813498284261508)) (node (lf 7449485359) (lf 126458065109044) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 134702523793446) (lf 6376005711) (lf 6376005711)) (node (lf 3449251) (lf 7674584206371291693076) (lf 3449251) (lf 3449251))) (node (node (lf 83572884127876) (lf 15033491582) (lf 130857454469230) (lf 83572884127876)) (node (lf 1107989974287311026) (lf 954868686601584698) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122610245001371) (lf 7453151213295266594824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 909817289648668694) (lf 3391797) (lf 3391797))) (node (node (lf 6375596055) (lf 1026937273474383896) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 123158994157640) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777095) (lf 855758701897170952) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457383) (lf 7453340374375221149722) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630814725) (lf 109960223064116) (lf 891802892078989348) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 1035922480751755308) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933166964745) (lf 1103492968507588616) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523817079) (lf 127555697999884) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 1035933476472012864) (lf 127555698294832) (lf 1433739)) (node (lf 16040583343) (lf 7084387493895012302902) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 134705745100848) (lf 16040714439) (lf 16040714439)) (node (lf 3211535) (lf 828759098391920660) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233367) (lf 837753097467363352) (lf 1044949475913236548) (lf 48930482233367)) (node (lf 1414164371814629418) (lf 123158994042938) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967070879) (lf 6272586614173472079880) (lf 14967070879) (lf 14967070879)) (node (lf 3277119) (lf 96762929217558) (lf 3277119) (lf 3277119))) (node (node (lf 123705863905425) (lf 1116976278928293912) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595480224) (lf 1026943873765376072) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870067985174806694) (lf 999873890375893000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473785) (lf 6493992592248802672672) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 136348502523956) (lf 882806693175001126) (lf 581639)) (node (lf 26941055082509) (lf 119859250151476) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249747652) (lf 1103473178103300116) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905775456441) (lf 792714901499068436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5435957257) (lf 125358016880740) (lf 8191264192615101841456) (lf 5435957257)) (node (lf 105564995960976) (lf 9150449851752004452406) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229187940496) (lf 1103512763743715396) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3244315) (lf 7305793440084505690132) (lf 3244315) (lf 3244315))) (node (node (lf 101165808427144) (lf 8412535036313332006936) (lf 130857453863000) (lf 101165808427144)) (node (lf 855786745484361882) (lf 1026922978078392378) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789635) (lf 7453223270889304653832) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 127557308121110) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 918834391084875820) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 14631403646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130857723248842) (lf 8191020978444014092300) (lf 130857723248842) (lf 130857723248842)) (node (lf 83571943833624) (lf 1044931881311010848) (lf 83571943833624) (lf 83571943833624))))) (node (node (node (node (lf 548883) (lf 94561490010123) (lf 828753601907441700) (lf 548883)) (node (lf 125355869642914) (lf 8486367059599694495788) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907840311429) (lf 1117019165653139558) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911023) (lf 6125039685380314759180) (lf 16040911023) (lf 16040911023))) (node (node (lf 352267) (lf 864793387331960843) (lf 8191264187117543702566) (lf 352267)) (node (lf 103915460010125) (lf 1035937872303685684) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 134705744969760) (lf 130306155323589) (lf 130306155323589)) (node (lf 17249018081) (lf 7231844334202947633172) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094675) (lf 125358956437604) (lf 108863999901766) (lf 10403094675)) (node (lf 1499191) (lf 1035947773277290550) (lf 1499191) (lf 1499191)) (node (lf 16510599378) (lf 630578720528236552) (lf 16510599378) (lf 16510599378)) (node (lf 3162411) (lf 84668301131798) (lf 3162411) (lf 3162411))) (node (node (lf 270349) (lf 981894680130682904) (lf 270349) (lf 270349)) (node (lf 105015911309471) (lf 1035947773948379200) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003056068993060733092) (lf 7674638242969750470664) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277151) (lf 747682206444732442) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597587) (lf 1035922481355735084) (lf 7674638258362913259556) (lf 1597587)) (node (lf 1035927981531652230) (lf 1035944474071318572) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007083520195) (lf 136354475262072) (lf 127007083520195) (lf 127007083520195)) (node (lf 2007219) (lf 747674509863337996) (lf 2007219) (lf 2007219))) (node (node (lf 253969) (lf 900825487650652224) (lf 909820589123387434) (lf 253969)) (node (lf 4228243495) (lf 125358956118068) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 1103496269055787046) (lf 7449731147) (lf 7449731147)) (node (lf 3383707) (lf 828753600833699860) (lf 3383707) (lf 3383707))) (node (node (lf 116558434312324) (lf 125353386295396) (lf 1044943977952362558) (lf 116558434312324)) (node (lf 106115288719513) (lf 8486367067296275890234) (lf 106115288719513) (lf 106115288719513)) (node (lf 122060489179290) (lf 8781316786604770230280) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522869) (lf 101166210138134) (lf 3522869) (lf 3522869))) (node (node (lf 14966595743) (lf 123159933288472) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 112163608838216) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 1044942874816839688) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375473) (lf 7453376403172240179226) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221568645) (lf 14228185140) (lf 999889283538681892) (lf 13221568645)) (node (lf 11745468587) (lf 900819985864507444) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 134705744773128) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523800631) (lf 7453376395475658784780) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 112163608395783) (lf 7305793455477668479024) (lf 1695879)) (node (lf 401455) (lf 981886985562439734) (lf 401455) (lf 401455)) (node (lf 114912858317001) (lf 134703463465030) (lf 114912858317001) (lf 114912858317001)) (node (lf 3326223) (lf 7674638249566820237332) (lf 3326223) (lf 3326223))) (node (node (lf 48929945329673) (lf 119856968400920) (lf 1044949476047454278) (lf 48929945329673)) (node (lf 11584834533905444192282) (lf 1026937275756085306) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 141302345375905) (lf 6051252706886319079432) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408193) (lf 12348751894) (lf 3408193) (lf 3408193))) (node (node (lf 1008894837821472912) (lf 900814488306352172) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4765294659) (lf 1026930674659786824) (lf 4765294659) (lf 4765294659)) (node (lf 136904835899593) (lf 5903624713299868942348) (lf 136904835899593) (lf 136904835899593)) (node (lf 3219847) (lf 6494001599448057430048) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 837769590141796363) (lf 101166210547750) (lf 1122313)) (node (lf 1351106279510458380) (lf 1116994970222805044) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1044949476249747592) (lf 1103503964429336596) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1153058410315284664) (lf 81369766215700) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731940489) (lf 136353133035531) (lf 1044949474571059248) (lf 9731940489)) (node (lf 3959857203) (lf 981894682143948854) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 1103512763877933126) (lf 14295916739) (lf 14295916739)) (node (lf 3440925) (lf 891794095985967124) (lf 3440925) (lf 3440925))) (node (node (lf 3959644179) (lf 918836588765986840) (lf 3959644179) (lf 3959644179)) (node (lf 105565801365676) (lf 954873085050814528) (lf 105565801365676) (lf 105565801365676)) (node (lf 15504007331) (lf 6272640657369000624136) (lf 15504007331) (lf 15504007331)) (node (lf 3490121) (lf 127558247759894) (lf 3490121) (lf 3490121))) (node (node (lf 12013887651) (lf 8486322023603420708908) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 1117018065604640868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130857051963562) (lf 765688905285681164) (lf 130857051963562) (lf 130857051963562)) (node (lf 837753102903230488) (lf 7453340377673756033056) (lf 837753102903230488) (lf 837753102903230488))))) (node (node (node (node (lf 1138821) (lf 837764092583575563) (lf 747687704002871332) (lf 1138821)) (node (lf 125355869642884) (lf 954873083708637228) (lf 125355869642884) (lf 125355869642884)) (node (lf 8412634141899923931268) (lf 126458871365734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 24696963120) (lf 7305631306099873546252) (lf 24696963120) (lf 24696963120))) (node (node (lf 1400971) (lf 116560715268107) (lf 999890383050309670) (lf 1400971)) (node (lf 8707655931444491223180) (lf 14631403572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697860) (lf 134702523777060) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3162371) (lf 720657310145576980) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 14630764555) (lf 111063023157322) (lf 14161240211)) (node (lf 105015777091763) (lf 1117015865104990262) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426767385) (lf 5903624711100845686792) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309867) (lf 101165807435798) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 900803496814116888) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299262110) (lf 1035951072483262528) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808136231) (lf 855785093397463048) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 765696604954247194) (lf 3375461) (lf 3375461)))) (node (node (node (lf 872488965) (lf 1116987274916986924) (lf 891813892295540772) (lf 872488965)) (node (lf 3288653833) (lf 1026940573351444524) (lf 3288653833) (lf 3288653833)) (node (lf 15503843527) (lf 134699301388296) (lf 15503843527) (lf 15503843527)) (node (lf 1859795) (lf 1044928581433901068) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 116561118584896) (lf 127554758049834) (lf 647215)) (node (lf 11879702695) (lf 125359358771252) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 1103492970789290026) (lf 14027448523) (lf 14027448523)) (node (lf 3260681) (lf 7674593213570546450452) (lf 3260681) (lf 3260681))) (node (node (lf 10256632912558071889926) (lf 136348502573176) (lf 936853182003937342) (lf 10256632912558071889926)) (node (lf 105565532897432) (lf 954873084648161338) (lf 105565532897432) (lf 105565532897432)) (node (lf 192420910841886) (lf 792708304429301768) (lf 192420910841886) (lf 192420910841886)) (node (lf 3359035) (lf 909820588183601174) (lf 3359035) (lf 3359035))) (node (node (lf 999903581619609754) (lf 119856969007128) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115557171377) (lf 1035944475950366792) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941351) (lf 1044943974328483848) (lf 135805726941351) (lf 135805726941351)) (node (lf 3482023) (lf 909811793030365210) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 14630871092) (lf 7453250308979743342630) (lf 11074183301)) (node (lf 11745452195) (lf 123157516566580) (lf 11745452195) (lf 11745452195)) (node (lf 110514274869385) (lf 1103469879031496716) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712130743) (lf 1044946173620207628) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842271574581133446) (lf 1026930675263766600) (lf 7453376415266868084784) (lf 7600842271574581133446)) (node (lf 4362477613) (lf 837769594705231926) (lf 4362477613) (lf 4362477613)) (node (lf 114912724066449) (lf 1103492972131467326) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162391) (lf 909828289731313684) (lf 3162391) (lf 3162391))) (node (node (lf 10330573015638421438472) (lf 1116976278525083672) (lf 936859779073704010) (lf 10330573015638421438472)) (node (lf 105015911276715) (lf 1035947773545726010) (lf 105015911276715) (lf 105015911276715)) (node (lf 1153045214564843680) (lf 7453205256490795139080) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522881) (lf 999903577189629974) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 123156845461548) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 125358554316900) (lf 13624713411) (lf 13624713411)) (node (lf 1117020816129425608) (lf 6493920523659648335884) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408255) (lf 1044926383752790048) (lf 3408255) (lf 3408255)))) (node (node (node (lf 79791760533807327459983364) (lf 900819990360948790) (lf 7453340380972290916390) (lf 79791760533807327459983364)) (node (lf 103915728511147) (lf 116561117970484) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 134701180551190) (lf 13893214411) (lf 13893214411)) (node (lf 2105581) (lf 6493947549655459119124) (lf 2105581) (lf 2105581))) (node (node (lf 10805715081) (lf 14631469195) (lf 891817192172601406) (lf 10805715081)) (node (lf 12550856883) (lf 9150485880549023481910) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 134705073340504) (lf 1728659) (lf 1728659)) (node (lf 3244321) (lf 909808494495481876) (lf 3244321) (lf 3244321))) (node (node (lf 837756402512576650) (lf 8412553050711841521688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356211759) (lf 9150485886046581620800) (lf 35738356211759) (lf 35738356211759)) (node (lf 195719848542276) (lf 7305658325498614562824) (lf 195719848542276) (lf 195719848542276)) (node (lf 3293515) (lf 7010483408616565243930) (lf 3293515) (lf 3293515))) (node (node (lf 55528894275619) (lf 918836590108164140) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571876035) (lf 15034171604) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676941) (lf 127552744243212) (lf 15906676941) (lf 15906676941)) (node (lf 900803497418096664) (lf 7453376406470775062560) (lf 900803497418096664) (lf 900803497418096664)))))) (node (node (node (node (node (lf 155653) (lf 123155503964184) (lf 1044946174962384928) (lf 155653)) (node (lf 6778429477) (lf 837764097147093036) (lf 6778429477) (lf 6778429477)) (node (lf 125907840344261) (lf 125359359688804) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927759) (lf 7231817308207136849932) (lf 7449927759) (lf 7449927759))) (node (node (lf 7379382255801213173892) (lf 1026920779659116598) (lf 7453376409769309945894) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 1116998268757737524) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698504387) (lf 1103469879971020826) (lf 14698504387) (lf 14698504387)) (node (lf 140753864851644) (lf 7674539170375017906196) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 14027202705) (lf 136353670029432) (lf 891820490707484740) (lf 14027202705)) (node (lf 837769598262853778) (lf 1026932877441138742) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134154714497172) (lf 5682227753418909384712) (lf 134154714497172) (lf 134154714497172)) (node (lf 3227943) (lf 1044949472692011028) (lf 3227943) (lf 3227943))) (node (node (lf 2214813709) (lf 981890282084106264) (lf 2214813709) (lf 2214813709)) (node (lf 96114251527134608588390430) (lf 123159530963008) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 128108474425509) (lf 6494019600652427411464) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342673) (lf 720660608680460314) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204359) (lf 116559775629323) (lf 765702102512386084) (lf 1204359)) (node (lf 100617059360931) (lf 119860459044908) (lf 100617059360931) (lf 100617059360931)) (node (lf 12027628456416746422278) (lf 125358956331108) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 811091) (lf 6272631652368769122316) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 1026922976333217803) (lf 1044931881982099498) (lf 112711552868493)) (node (lf 3288719403) (lf 14631469108) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 134705745002532) (lf 1695823) (lf 1695823)) (node (lf 3260675) (lf 6493992585651732906004) (lf 3260675) (lf 3260675))) (node (node (lf 10182836929063844724740) (lf 126458870415371) (lf 15570763864) (lf 10182836929063844724740)) (node (lf 135802505322663) (lf 1116992771602710582) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549304248486395928) (lf 7010429355525432049672) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3506477) (lf 765702099425329174) (lf 3506477) (lf 3506477))) (node (node (lf 4228112411) (lf 1117004867975446552) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 1116998269160849472) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643271) (lf 101164197281800) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359079) (lf 909828290133966874) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630618117) (lf 102258474123275) (lf 7453340379872779288612) (lf 4630618117)) (node (lf 162730942431240) (lf 8486529189186280128556) (lf 162730942431240) (lf 162730942431240)) (node (lf 40136939708425) (lf 1103486371437723656) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 909828289194442764) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 123158187737099) (lf 909828291610361904) (lf 1433745)) (node (lf 16040452267) (lf 1117018059967332404) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 1103492971191943216) (lf 14966972619) (lf 14966972619)) (node (lf 3260685) (lf 7453250299084138692628) (lf 3260685) (lf 3260685))) (node (node (lf 13745439023113) (lf 8412490000317058220056) (lf 891820484265033796) (lf 13745439023113)) (node (lf 136352328261784) (lf 900822188511789114) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321423) (lf 74772696449032) (lf 15101321423) (lf 15101321423)) (node (lf 3162431) (lf 891809487940616214) (lf 3162431) (lf 3162431))) (node (node (lf 123705863954585) (lf 8486529178191163850776) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197630113) (lf 1035947774485250120) (lf 141300197630113) (lf 141300197630113)) (node (lf 8781695141208057757862) (lf 8781559980984648679432) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408249) (lf 127553684307994) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 125353386082356) (lf 1044931881713664038) (lf 73735)) (node (lf 26941055131685) (lf 900822184887795764) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 134705744805900) (lf 114912455598217) (lf 114912455598217)) (node (lf 25233924214) (lf 720657306387398676) (lf 25233924214) (lf 25233924214))) (node (node (lf 5435957261) (lf 14228750347) (lf 8781541988576371720240) (lf 5435957261)) (node (lf 864788446912544912) (lf 1008911881861595190) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 941365585509941392) (lf 1103496271069052996) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326231) (lf 7453340371076686266388) (lf 3326231) (lf 3326231))) (node (node (lf 87971199090824) (lf 918834389742698520) (lf 999913472794493008) (lf 87971199090824)) (node (lf 855787295844221082) (lf 1117015865373425722) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6778806307) (lf 6493992579054663139336) (lf 6778806307) (lf 6778806307)) (node (lf 3342661) (lf 936859778536783894) (lf 3342661) (lf 3342661))) (node (node (lf 11208532131) (lf 6863008545114027376684) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 125358956970084) (lf 15235342531) (lf 15235342531)) (node (lf 16040878251) (lf 7453151215494289850380) (lf 16040878251) (lf 16040878251)) (node (lf 109960223064075) (lf 7453277327278972731424) (lf 109960223064075) (lf 109960223064075))))) (node (node (node (node (lf 286731) (lf 83571944439832) (lf 1071944679627096096) (lf 286731)) (node (lf 125905692565667) (lf 981890283426283564) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 1035953272848695396) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438291535) (lf 693631314334793740) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1138699) (lf 1116992772206690358) (lf 1044943976341749798) (lf 1138699)) (node (lf 130304007577765) (lf 119860189790260) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1103478676466827296) (lf 114912724082829) (lf 114912724082829)) (node (lf 1720444884563640382) (lf 6125039689778361270292) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1812111379) (lf 14228111371) (lf 127556503666756) (lf 1812111379)) (node (lf 1387137825643986964) (lf 116560447389750) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577716423) (lf 6272523563778688778248) (lf 16577716423) (lf 16577716423)) (node (lf 3424553) (lf 720660604922314774) (lf 3424553) (lf 3424553))) (node (node (lf 221197) (lf 864774699795087384) (lf 221197) (lf 221197)) (node (lf 106115691405471) (lf 116561118478400) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307497435301) (lf 7231916385199915925512) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293529) (lf 6272640667264605274138) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1335435) (lf 1026915279751708679) (lf 7231916400593078714404) (lf 1335435)) (node (lf 819750800901554310) (lf 119860995915820) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736546106338197510) (lf 1117018066946818148) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023669) (lf 1044925282898968588) (lf 2023669) (lf 2023669))) (node (node (lf 7527046280383705464964) (lf 102263037575179) (lf 855777393594843178) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 136353669906484) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 1103489671985922086) (lf 7449747535) (lf 7449747535)) (node (lf 3482023) (lf 738671708655091732) (lf 3482023) (lf 3482023))) (node (node (lf 116558434312338) (lf 15033417739) (lf 882809986475393086) (lf 116558434312338)) (node (lf 1107986675685277862) (lf 981890284365807674) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 120410684874907) (lf 7674512142180183867400) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424565) (lf 90165859352598) (lf 3424565) (lf 3424565))) (node (node (lf 6375858207) (lf 1035944472729141272) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421873) (lf 1026932878649098312) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777063) (lf 7305793433487435923464) (lf 131407277777063) (lf 131407277777063)) (node (lf 3285391) (lf 855768597501820954) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 13691314228) (lf 1044943976207532068) (lf 9463472261)) (node (lf 10994520702001000833034) (lf 1116987274044571692) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 48933703852101) (lf 1103496267042521096) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121147495) (lf 7453340366678639755276) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 1116998269764829248) (lf 1071957878195994672) (lf 1695883)) (node (lf 1450033) (lf 7379535399074901999670) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 1103512762401538096) (lf 16040845519) (lf 16040845519)) (node (lf 3244303) (lf 7231916391796985692180) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346057) (lf 864774695634239512) (lf 127556502880324) (lf 48929945346057)) (node (lf 1414164371814629402) (lf 1026932877709574202) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708908190) (lf 7453178234893030866952) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309887) (lf 127555160375318) (lf 3309887) (lf 3309887))) (node (node (lf 123708011454617) (lf 819749693805723692) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933327044768) (lf 1035951073020133448) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835916005) (lf 127552476348424) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506553) (lf 7453223284083444187168) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122439) (lf 136347495333899) (lf 891813892429758502) (lf 1122439)) (node (lf 11068262641749675245580) (lf 123157785034804) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 936859236700815496) (lf 1103478675661520916) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 141303956185273) (lf 101165002047508) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288604689) (lf 126457528508518) (lf 1044946176036126768) (lf 3288604689)) (node (lf 105564995944592) (lf 864791192469504054) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 1103496271203270726) (lf 1728595) (lf 1728595)) (node (lf 3277083) (lf 7674728321559367811092) (lf 3277083) (lf 3277083))) (node (node (lf 828750302635262088) (lf 819738703521300504) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953559227) (lf 1035930177333149754) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 7674584199774221926408) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 122052099637270) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 954863188103839788) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 125359359623268) (lf 1613893) (lf 1613893)) (node (lf 130857723248810) (lf 1044916486805815308) (lf 130857723248810) (lf 130857723248810)) (node (lf 83572212269080) (lf 909828290536620064) (lf 83572212269080) (lf 83572212269080))))) (node (node (node (node (lf 548899) (lf 819749699241558060) (lf 7305658340891777351716) (lf 548899)) (node (lf 1026915284114751620) (lf 9150449846254446313516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 126458065305702) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407076245678) (lf 6493974566855176880140) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 614411) (lf 900822189115768890) (lf 1044946175365038118) (lf 614411)) (node (lf 130303739076749) (lf 1117002666804314164) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1103473179177041956) (lf 114912724033677) (lf 114912724033677)) (node (lf 17249018049) (lf 7305631310497920057364) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013707411) (lf 126458467762187) (lf 999907981276201030) (lf 12013707411)) (node (lf 34638307581975) (lf 1117012566570106934) (lf 34638307581975) (lf 34638307581975)) (node (lf 16510501062) (lf 1044912088490803208) (lf 16510501062) (lf 16510501062)) (node (lf 3195179) (lf 999883785980035094) (lf 3195179) (lf 3195179))) (node (node (lf 172045) (lf 1008916277894905880) (lf 172045) (lf 172045)) (node (lf 7084410014100092207262) (lf 1117012567241195584) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9003074083391570215076) (lf 792708307113869320) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3318163) (lf 6494019610548032061466) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 1116987273641295879) (lf 792723700276658212) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1117009267364134956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893181639) (lf 1035953267077333092) (lf 13893181639) (lf 13893181639)) (node (lf 2023651) (lf 1044926382410612748) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 112163071459339) (lf 1044946175633473578) (lf 385041)) (node (lf 7449468967) (lf 126458467762228) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 134701315194918) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 7231871355800711905300) (lf 3178761) (lf 3178761))) (node (node (lf 30238247673875) (lf 125352782102539) (lf 7674755366246876266558) (lf 30238247673875)) (node (lf 136902151184567) (lf 9150449853951027707962) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410617757850) (lf 720650709317632008) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359031) (lf 909818389160312854) (lf 3359031) (lf 3359031))) (node (node (lf 12819095707) (lf 1026940572009267224) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744825) (lf 119860996145224) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407143526567) (lf 7453376393276635529224) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408241) (lf 891797394520850458) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000375941) (lf 14227505163) (lf 127554355396644) (lf 10000375941)) (node (lf 102815948431523) (lf 112162400288820) (lf 102815948431523) (lf 102815948431523)) (node (lf 12101460473106039095304) (lf 1103512759717183496) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7986798647) (lf 1044943974596919308) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 116561655423048) (lf 7453367408067613327408) (lf 1433759)) (node (lf 4362477615) (lf 1008908583326662710) (lf 4362477615) (lf 4362477615)) (node (lf 123709085573325) (lf 134703731900490) (lf 123709085573325) (lf 123709085573325)) (node (lf 3490067) (lf 792714904183635988) (lf 3490067) (lf 3490067))) (node (node (lf 48930482233353) (lf 123155503284248) (lf 127556637098054) (lf 48930482233353)) (node (lf 103916399648939) (lf 116560715825210) (lf 103916399648939) (lf 103916399648939)) (node (lf 140752589668560) (lf 6125039683181291503624) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440961) (lf 15570763798) (lf 3440961) (lf 3440961))) (node (node (lf 1008911880453079192) (lf 112161729183788) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5033730115) (lf 1117002667207360584) (lf 5033730115) (lf 5033730115)) (node (lf 1117020816129425608) (lf 6051198665889813790732) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3416479) (lf 828753601639006240) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1677795333) (lf 864791193073483830) (lf 999900283486847014) (lf 1677795333)) (node (lf 1351104630041640972) (lf 102263037575220) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1663051) (lf 134705744871444) (lf 1663051) (lf 1663051)) (node (lf 1121531563521933496) (lf 127553281114132) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805715085) (lf 13691240459) (lf 999895880608448560) (lf 10805715085)) (node (lf 3557187619) (lf 1008916279908171830) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 134704133767248) (lf 14295916691) (lf 14295916691)) (node (lf 3490077) (lf 8191246162823429537812) (lf 3490077) (lf 3490077))) (node (node (lf 10404224882845061103626) (lf 954865385784950808) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1564735) (lf 981894682815037504) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 6494001586253917896712) (lf 1859779) (lf 1859779)) (node (lf 3162443) (lf 6051252716781923729434) (lf 3162443) (lf 3162443))) (node (node (lf 15235113123) (lf 819749698637578284) (lf 15235113123) (lf 15235113123)) (node (lf 1459221259480481796) (lf 125358016807012) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941733) (lf 792710503452557324) (lf 1941733) (lf 1941733)) (node (lf 864774695634010119) (lf 855771896036704288) (lf 864774695634010119) (lf 864774695634010119))))) (node (node (node (node (lf 1204357) (lf 864785690750451723) (lf 1044926384021225508) (lf 1204357)) (node (lf 1368103) (lf 1008916279237083180) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 136354476015736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 202317522141232) (lf 7453205258689818394636) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1663115) (lf 119859250151435) (lf 127554489614374) (lf 1663115)) (node (lf 8707709976289488486540) (lf 15034056756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936861435992506508) (lf 1103489671851704356) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3187075) (lf 1044923084412551188) (lf 3187075) (lf 3187075))) (node (node (lf 945853788618653843) (lf 14630871166) (lf 127556906319946) (lf 945853788618653843)) (node (lf 101717107957927) (lf 123157517156406) (lf 101717107957927) (lf 101717107957927)) (node (lf 189121973256216) (lf 6051198663690790535176) (lf 189121973256216) (lf 189121973256216)) (node (lf 3326251) (lf 855771894291628054) (lf 3326251) (lf 3326251))) (node (node (lf 2214846487) (lf 116561923997720) (lf 2214846487) (lf 2214846487)) (node (lf 864796144030826654) (lf 1117015865776078912) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012121219142) (lf 882806691161735176) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391845) (lf 1044928582373425178) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409359877) (lf 94566456066059) (lf 909828290805055524) (lf 1409359877)) (node (lf 3288637449) (lf 1117012565899018284) (lf 3288637449) (lf 3288637449)) (node (lf 8486430125394151096454) (lf 1103469878763061256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859763) (lf 828759097855049740) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 119859652853771) (lf 1071950177185234986) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 126458870415412) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 134702523875376) (lf 14027448519) (lf 14027448519)) (node (lf 3326217) (lf 747678907909849108) (lf 3326217) (lf 3326217))) (node (node (lf 10256632915856673923078) (lf 774702702281457688) (lf 1044949475510583358) (lf 10256632915856673923078)) (node (lf 136352328261814) (lf 981894682412384314) (lf 136352328261814) (lf 136352328261814)) (node (lf 192422991355934) (lf 101164196741128) (lf 192422991355934) (lf 192422991355934)) (node (lf 3391803) (lf 93464394285078) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 1026943870544150552) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 1117009269243183176) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143297191) (lf 7674755336560062316552) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539313) (lf 1044946174559731738) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221666949) (lf 15032811527) (lf 828759099599880230) (lf 13221666949)) (node (lf 12550791339) (lf 1026920777309929524) (lf 12550791339) (lf 12550791339)) (node (lf 128107132035271) (lf 1103472078054785036) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023655) (lf 8781559983183671934988) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 1035937874518523976) (lf 7674737344151785357360) (lf 1187857)) (node (lf 3288702993) (lf 7379562420672666271798) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556881) (lf 1103496270666399806) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211543) (lf 936849887495585812) (lf 3211543) (lf 3211543))) (node (node (lf 88520954912905) (lf 83571339853848) (lf 1044949476315889738) (lf 88520954912905)) (node (lf 105015911276699) (lf 1117012566838542394) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589553824) (lf 720650713075810312) (lf 140752589553824) (lf 140752589553824)) (node (lf 3547567) (lf 127556100014102) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1026915279751774252) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 126458065944678) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093896) (lf 828743704692031500) (lf 136355080093896) (lf 136355080093896)) (node (lf 3441023) (lf 7453250305681208459296) (lf 3441023) (lf 3441023)))) (node (node (node (lf 84122371432581) (lf 112162400952374) (lf 7305793449980110340134) (lf 84122371432581)) (node (lf 97318390292621) (lf 119859652853812) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 134701985955862) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105533) (lf 828747003763834900) (lf 2105533) (lf 2105533))) (node (node (lf 11879456905) (lf 15034122375) (lf 909831590682116158) (lf 11879456905)) (node (lf 12282388643) (lf 900819989488533558) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 16443572312) (lf 14698569923) (lf 14698569923)) (node (lf 3277089) (lf 8191264177221939052564) (lf 3277089) (lf 3277089))) (node (node (lf 981871590588432522) (lf 9150422813661565763608) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956087) (lf 900825487046672448) (lf 69823350956087) (lf 69823350956087)) (node (lf 195719848542244) (lf 7453232278088559411208) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342667) (lf 7231844337501482516506) (lf 3342667) (lf 3342667))) (node (node (lf 3557138469) (lf 954865387127128108) (lf 3557138469) (lf 3557138469)) (node (lf 117111747289283) (lf 125358957035620) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676909) (lf 6051225687487578062860) (lf 15906676909) (lf 15906676909)) (node (lf 900803493189845003) (lf 891800693055733792) (lf 900803493189845003) (lf 900803493189845003)))))) (node (node (node (node (node (lf 286725) (lf 1026904286984699928) (lf 8781559994178788212768) (lf 286725)) (node (lf 6778298373) (lf 7379562415175108132908) (lf 6778298373) (lf 6778298373)) (node (lf 112713432342661) (lf 126458871316582) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927727) (lf 7305604284502109274124) (lf 7449927727) (lf 7449927727))) (node (node (lf 900799099506311300) (lf 1026920777309929483) (lf 7674737338654227218470) (lf 900799099506311300)) (node (lf 103915460059277) (lf 105561572507700) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043708269824413548682) (lf 1103492969715548186) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826975096895) (lf 693635712381304852) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 7674638256168252833928) (lf 136353669906443) (lf 909834889216999492) (lf 7674638256168252833928)) (node (lf 29140480991253) (lf 119860995997750) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098995421161226388) (lf 5903588682303826657288) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260711) (lf 999880487445659668) (lf 3260711) (lf 3260711))) (node (node (lf 270363) (lf 1008911879848329240) (lf 270363) (lf 270363)) (node (lf 96114251522628260181950494) (lf 1026937276158738496) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 125909316706469) (lf 7453250292487068925960) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178841) (lf 1044923084815204378) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335431) (lf 119858310512651) (lf 1044928583044513828) (lf 1335431)) (node (lf 127005338427555) (lf 1026932876770050092) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 1117019166055792742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 6493992581253686394892) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 1035930178205564986) (lf 909828291207708714) (lf 112711552835717)) (node (lf 3288719399) (lf 15034122292) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 1103512761596231716) (lf 5436465227) (lf 5436465227)) (node (lf 3318163) (lf 828752501322055700) (lf 3318163) (lf 3318163))) (node (node (lf 117108257235091) (lf 136354475335800) (lf 130854232637528) (lf 117108257235091)) (node (lf 855785096552530086) (lf 7379562422871689527354) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610245066955) (lf 7231790284410349322248) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522861) (lf 792723697592205334) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 119860995751960) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 116561924390984) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 127555697967112) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408231) (lf 101165405241370) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483200005) (lf 102263909990452) (lf 855774095059959844) (lf 2483200005)) (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1103489669972656136) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007253) (lf 936849886958714892) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 1026926277217255488) (lf 936849889374634032) (lf 1695889)) (node (lf 12819226791) (lf 125352782102580) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 1103496269726875696) (lf 16040714443) (lf 16040714443)) (node (lf 3326221) (lf 765693306419363860) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346069) (lf 9150359763266782461976) (lf 1044943978355015748) (lf 48929945346069)) (node (lf 1531963) (lf 116561924276282) (lf 1531963) (lf 1531963)) (node (lf 15101321375) (lf 127552475807752) (lf 15101321375) (lf 15101321375)) (node (lf 3211583) (lf 909823886718533654) (lf 3211583) (lf 3211583))) (node (node (lf 123708011454623) (lf 9150611964845915668504) (lf 123708011454623) (lf 123708011454623)) (node (lf 7121298999747529801888) (lf 1117012567778066504) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076843046387410583718) (lf 936823495189987336) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424633) (lf 1071941381092212762) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 125351036878859) (lf 8781442903887011250214) (lf 188423)) (node (lf 26941055131661) (lf 112162668757044) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 1103512759985618956) (lf 128106595131529) (lf 128106595131529)) (node (lf 206716307161176) (lf 738671705165316116) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214731785) (lf 14631403659) (lf 7674755358550294872112) (lf 2214731785)) (node (lf 105564995961004) (lf 8412580088802280210486) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322190992) (lf 134703328460868) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3490073) (lf 855765298966937620) (lf 3490073) (lf 3490073))) (node (node (lf 101165808427156) (lf 954863186761662488) (lf 127557308186704) (lf 101165808427156)) (node (lf 855787295844155546) (lf 123157785591866) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504023779) (lf 828752500516749320) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 111056580591638) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 7084369473998944649260) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 126458468597862) (lf 14161633475) (lf 14161633475)) (node (lf 16040681643) (lf 7674512144379207122956) (lf 16040681643) (lf 16040681643)) (node (lf 774702707851493400) (lf 7674638256163890004000) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 548875) (lf 94561490010119) (lf 1071984265401319456) (lf 548875)) (node (lf 125905692565637) (lf 1008911881190506540) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 1117018066141511780) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503584176538181550126) (lf 1044919785340747788) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 106507) (lf 100064618856502) (lf 7674755353052736733222) (lf 106507)) (node (lf 103915728511117) (lf 123158724673588) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 1103492970118201376) (lf 112713566560397) (lf 112713566560397)) (node (lf 1720444884563509310) (lf 6493974571253223391252) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1812127763) (lf 15034171403) (lf 909835988728627270) (lf 1812127763)) (node (lf 1387137825643986964) (lf 123159933534262) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135254830104774) (lf 6493884492663606050824) (lf 135254830104774) (lf 135254830104774)) (node (lf 3457321) (lf 855768595756695574) (lf 3457321) (lf 3457321))) (node (node (lf 2214764557) (lf 918844285347495960) (lf 2214764557) (lf 2214764557)) (node (lf 106115691372719) (lf 123159933616192) (lf 106115691372719) (lf 106115691372719)) (node (lf 9003074085041039229124) (lf 7305703361494888349704) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342681) (lf 828753601236353050) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597579) (lf 1026915282100977708) (lf 7305703376888051138596) (lf 1597579)) (node (lf 1035923583015338118) (lf 123159530799148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113812943986883) (lf 125359358984292) (lf 113812943986883) (lf 113812943986883)) (node (lf 2007267) (lf 828753600296828940) (lf 2007267) (lf 2007267))) (node (node (lf 918828891648401546) (lf 102263910547514) (lf 1044943976610185258) (lf 918828891648401546)) (node (lf 4228243499) (lf 14228111412) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 1103490771497566246) (lf 5302214727) (lf 5302214727)) (node (lf 3514795) (lf 1044925283435839508) (lf 3514795) (lf 3514795))) (node (node (lf 954846693886673028) (lf 1117018060974129252) (lf 7453376422963449479230) (lf 954846693886673028)) (node (lf 1107989974287311014) (lf 1008911882130030650) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122060489244874) (lf 666607517547266056) (lf 122060489244874) (lf 122060489244874)) (node (lf 3473717) (lf 127554354970646) (lf 3473717) (lf 3473717))) (node (node (lf 10805829787) (lf 1117009266021957656) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421857) (lf 1035940077903855688) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805324288199) (lf 7674728314962298044424) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309935) (lf 8191210137324945391642) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000343173) (lf 13690634251) (lf 909817290588504100) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 837769590141796404) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535120437257) (lf 134699301928968) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147447) (lf 855760900920426508) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 105562176995392) (lf 7453340386469849055280) (lf 1302663)) (node (lf 3288719405) (lf 918836590779252790) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 134702926594110) (lf 1712209) (lf 1712209)) (node (lf 3260687) (lf 7305703368091958116372) (lf 3260687) (lf 3260687))) (node (node (lf 18143619751945) (lf 112160387006488) (lf 1044946177512521798) (lf 18143619751945)) (node (lf 1414164371814563866) (lf 119860996030522) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 141302345490641) (lf 693629115311538184) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 1071953475719790614) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454609) (lf 837764092583641132) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602263833815416992) (lf 1117015866312949832) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608659657) (lf 666609712141336588) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539321) (lf 738678305724858400) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1368199) (lf 9060728884) (lf 909828290939273254) (lf 1368199)) (node (lf 1351106279510458404) (lf 1026922976333217844) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8560226109437932765320) (lf 1103486372243030036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1153058410315284712) (lf 855765297221779476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5436088337) (lf 126457528238091) (lf 8781560002974881234992) (lf 5436088337)) (node (lf 1466419) (lf 918844287360761910) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 134703462678598) (lf 1745107) (lf 1745107)) (node (lf 3326235) (lf 882786896731209748) (lf 3326235) (lf 3326235))) (node (node (lf 1269787) (lf 7084387477402337886232) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 1116994970625966138) (lf 12685107373) (lf 12685107373)) (node (lf 1892579) (lf 738665111585325064) (lf 1892579) (lf 1892579)) (node (lf 3293511) (lf 15569977366) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 981884785868062764) (lf 12013854883) (lf 12013854883)) (node (lf 55530236715075) (lf 136354475901048) (lf 55530236715075) (lf 55530236715075)) (node (lf 130857723052202) (lf 8781316788803793485836) (lf 130857723052202) (lf 130857723052202)) (node (lf 819738704125280280) (lf 101165807894560) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749693805658123) (lf 7453232293481722200100) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 864785694911365164) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412670172896167502018) (lf 136353669955704) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449747505) (lf 828750301761896460) (lf 7449747505) (lf 7449747505))) (node (node (lf 1155211) (lf 112162669387834) (lf 8781559997477323096102) (lf 1155211)) (node (lf 6936768500368374268044) (lf 109959619084340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 1103475378200330276) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248821441) (lf 7453205263087864905748) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161191059) (lf 136354072559627) (lf 127556637884486) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 119858982273078) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16510599366) (lf 666607513118081032) (lf 16510599366) (lf 16510599366)) (node (lf 3244331) (lf 127553683800086) (lf 3244331) (lf 3244331))) (node (node (lf 1279039888104259596) (lf 8486403077401597247512) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 864796144299327662) (lf 119859653361728) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9003074085041038983332) (lf 1044931879700398088) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342687) (lf 828755800259641370) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7158066364012550996100) (lf 1116987274648551468) (lf 1044931881579446308) (lf 7158066364012550996100)) (node (lf 3288653861) (lf 116559776301100) (lf 3288653861) (lf 3288653861)) (node (lf 15503794375) (lf 1103458883646619656) (lf 15503794375) (lf 15503794375)) (node (lf 2023635) (lf 7453250294686092181516) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 116561117970439) (lf 1044949474168406058) (lf 647185)) (node (lf 7449600047) (lf 136354072559668) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 134705745018918) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 7305658332095684329492) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 1117019160485757030) (lf 909831584239665214) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 864793391492759610) (lf 136901614297241) (lf 136901614297241)) (node (lf 999919527894007962) (lf 738665108095549448) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424567) (lf 91265370996758) (lf 3424567) (lf 3424567))) (node (node (lf 14966579355) (lf 1035947771264024600) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 123159531028552) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 7674737322161552801800) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441009) (lf 1044943975536443418) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074117765) (lf 14228217908) (lf 1071984265669754916) (lf 11074117765)) (node (lf 11611234467) (lf 116560446799924) (lf 11611234467) (lf 11611234467)) (node (lf 114912455614661) (lf 1103463281961631756) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712130791) (lf 7674755338759085572108) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 116561654906891) (lf 7674728336952530599984) (lf 1695903)) (node (lf 4362477613) (lf 8412553067204515938358) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573321) (lf 134704134553680) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178773) (lf 1044931880505704468) (lf 3178773) (lf 3178773))) (node (node (lf 10330573015638421454868) (lf 1026904284635496472) (lf 1044957172628963398) (lf 10330573015638421454868)) (node (lf 103916399648923) (lf 123159933567034) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709957996704) (lf 6493974564656153624584) (lf 123709957996704) (lf 123709957996704)) (node (lf 3473729) (lf 909831583300042774) (lf 3473729) (lf 3473729))) (node (node (lf 1008911880453079184) (lf 116559775694892) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033746499) (lf 14631469260) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093924) (lf 6124985642184786214924) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359103) (lf 7453232291282698944544) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4899086345) (lf 864791188308672523) (lf 127555698212902) (lf 4899086345)) (node (lf 1351106279510409228) (lf 900825483422728244) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1486230763019452426) (lf 1103512760522489876) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1153058410180968632) (lf 6051225691885624573972) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 11879456909) (lf 14631469063) (lf 127555160703024) (lf 11879456909)) (node (lf 3557187603) (lf 8412616117599299239990) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 134705745363024) (lf 1794259) (lf 1794259)) (node (lf 3178785) (lf 1044943975133790228) (lf 3178785) (lf 3178785))) (node (node (lf 120409073901723) (lf 981886983549173784) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 1008916280579260480) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859747) (lf 828753600028393480) (lf 1859747) (lf 1859747)) (node (lf 3195211) (lf 6125039693076896153626) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 7084387488397454164012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1459221259681832964) (lf 1117019165116268646) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1941709) (lf 909804095509020684) (lf 1941709) (lf 1941709)) (node (lf 864774695634010123) (lf 1044939577892519968) (lf 864774695634010123) (lf 864774695634010123))))) (node (node (node (node (lf 1335429) (lf 900814492534374444) (lf 828755800930730020) (lf 1335429)) (node (lf 6912598055) (lf 9150485875051465343020) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172895966150788) (lf 15034171518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 24696717360) (lf 7674566187574735667212) (lf 24696717360) (lf 24696717360))) (node (node (lf 1155085) (lf 119859250815034) (lf 828759099868315690) (lf 1155085)) (node (lf 8707709974640019669132) (lf 125358016593972) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697804) (lf 1103490771363348516) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3195139) (lf 8781370836397368541204) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 125359359058020) (lf 114361558040656) (lf 1220629)) (node (lf 105015777091751) (lf 8486529194683838267446) (lf 105015777091751) (lf 105015777091751)) (node (lf 189124053770264) (lf 6124985639985762959368) (lf 189124053770264) (lf 189124053770264)) (node (lf 3391789) (lf 909815090625380374) (lf 3391789) (lf 3391789))) (node (node (lf 4228128799) (lf 119860458881048) (lf 4228128799) (lf 4228128799)) (node (lf 860289795624386718) (lf 123158188245056) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13208400242012121219110) (lf 891813890416492552) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424613) (lf 828759098794573850) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483101701) (lf 100064618266676) (lf 936849888569327652) (lf 2483101701)) (node (lf 162730942447652) (lf 119858311184428) (lf 162730942447652) (lf 162730942447652)) (node (lf 1646665) (lf 1103472077786349576) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 7453277316283856453644) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 119859653468224) (lf 855785096081817648) (lf 1187979)) (node (lf 16040468655) (lf 136354475212852) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 1103486374122078256) (lf 14966989007) (lf 14966989007)) (node (lf 3178765) (lf 8781397857995132813332) (lf 3178765) (lf 3178765))) (node (node (lf 10256632915856606773254) (lf 7379472332187444281368) (lf 999903577189843006) (lf 10256632915856606773254)) (node (lf 1116998273120780440) (lf 1008916280176607290) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1576329145188204574) (lf 855758700152012808) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3440955) (lf 127554757672982) (lf 3440955) (lf 3440955))) (node (node (lf 4362346521) (lf 1035951069798907928) (lf 4362346521) (lf 4362346521)) (node (lf 106115557105825) (lf 116561655349320) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805189808295) (lf 909801897425715208) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359091) (lf 8781559990880253329434) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221798021) (lf 15033491508) (lf 7305703377987562766374) (lf 13221798021)) (node (lf 12550758563) (lf 1035927976698888244) (lf 12550758563) (lf 12550758563)) (node (lf 114912455614601) (lf 1103473177566429196) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781943) (lf 999876089399148556) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 1035937874786959432) (lf 891809489148756016) (lf 1140957193)) (node (lf 532529) (lf 918839889314185270) (lf 532529) (lf 532529)) (node (lf 123709085524113) (lf 134702925807678) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227927) (lf 101165002588180) (lf 3227927) (lf 3227927))) (node (node (lf 101715631349909) (lf 6863008534118911098904) (lf 999910174259609674) (lf 101715631349909)) (node (lf 105015911211163) (lf 119859250708538) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 1044923083607244808) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 909834881834975254) (lf 3178821) (lf 3178821))) (node (node (lf 2885984291) (lf 1035922479140732972) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 136353670594680) (lf 15235326147) (lf 15235326147)) (node (lf 136355080077512) (lf 7010429357724455305228) (lf 136355080077512) (lf 136355080077512)) (node (lf 3473791) (lf 765699903489130528) (lf 3473791) (lf 3473791)))) (node (node (node (lf 110511187370117) (lf 116560447463478) (lf 7453367402570055188518) (lf 110511187370117)) (node (lf 130304007577771) (lf 123158187737140) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980291) (lf 134704133701654) (lf 13758980291) (lf 13758980291)) (node (lf 2007277) (lf 7231817312605183361044) (lf 2007277) (lf 2007277))) (node (node (lf 14026940553) (lf 125358553464843) (lf 936853188446388286) (lf 14026940553)) (node (lf 12282388627) (lf 116561924243510) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 134706147213400) (lf 14698569875) (lf 14698569875)) (node (lf 3326241) (lf 1044946174157078548) (lf 3326241) (lf 3326241))) (node (node (lf 981886983952621706) (lf 837753102030815256) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823216705591) (lf 116561924325440) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603336999258325028) (lf 7674593206973476683784) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178833) (lf 7305631313796454940698) (lf 3178833) (lf 3178833))) (node (node (lf 3020201989) (lf 981886984891351084) (lf 3020201989) (lf 3020201989)) (node (lf 125907840311491) (lf 126458468663398) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906480301) (lf 6125012663782550487052) (lf 15906480301) (lf 15906480301)) (node (lf 900803497686532120) (lf 1044943975939096608) (lf 900803497686532120) (lf 900803497686532120)))))))
set_option maxRecDepth 524288 in
private def p40958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x244986530f818e0364174530d821e0c5492b530b80760282984c0c705d54c16253806507ae4c12983c065260b1124213530389961462980c065089210aa369c6d301794bfe38b87c10dbe4bf6032814902714bee06180d505d14be635c8782a5ef1b2405e52f586920e0234ec06500f61a7435a52f387420baa978c065029204f23a5c7ad0e9548de05e923703814bbe06192ed81aa0baa975c26305c94ba692e86eaa5cf0f4c254923d802e02f491e869e8e371e5438d47638f821d8a972c1e705391dc63a78770a5c70ec4175526da4da02f2970c05705064b7e0f38210a5bb1b2c05e51ad817a13448d686c8a5b74aa41d452d987620cc296bc31f07954b560f2924ca5a7057c1a252d18d721b0a967c10f026d09261a482488f7301bc3dc52cd857a0e6a965c09304914b2694e92c7847e1c3c3e5472b8faa1caa962c2d707514b0e08083c1255d4b061bc83a4a57f0c2c08f8164a57b1f6c39ec7d50e794aee92e86faa41b1eb438c430fa41a0c3a95cc10105d54ade3c2874f0d8d4ad602d812aa567037417552b181ee0a2c17252af85760baa956c09701ee0a2c91752ab839a1572954c7c70ea94a9e2a684c90a294a9615d822ca5471cbc387c7bb0e1d4a7e179929f06154a8693a830aa53f1ccc3ae87cf25391ee615d87b8a53b192c332529b849648c69188716a533193c33251fb85be0e9239dd1fb0e751f1e3e487c68da31b4405e529785e60c2a94ac2f306994a4e1798308a52306d41cf528f85f20dfc1a647d78fb21f5c90746b385e61aca946c4c101b54a2e0798202a5130794108522381860324911528182c64a028c1c163230549ee179927aa50f01a43678707017a18341115285849602f491e87148e271f4438952838f821c12940c3b301f6074293fc6fb0d731f0435c527d80ce04e292bc06724ad49ee18491f3069949e63ec873aa4ef0c2493ad20d0cc9473e02791ce8e571cac18446c18fa61b02939d1810f3549c6381926f8fa61c52936c6c90fa21afa101c09704051aa63b880bd0d521b4a935c6cd017949a605e84270d9a499e3e0876a8e131c243ca876ea4cb0f5c216526380a246e2930c09d24bf12ec06d525ba4b602f292cd259017949763e086dea4b71b7c3e086cca4b31b3c8e58136a4af02f436686a38d461b7c09f5255897e1462929c097244549463e886da8407013405441ff83fe081c10189dca46b019c91a524f8282020a912c0bd244a1ad2926c2c700de0c7c116524b88ae106a924c4610a29491e0d18136a48b0b1c19652438b9e085a34ec69d0db604e2380c7d10e01490603680828dd31f4c37447678fa21d9a91fc0bd0d9a1a8c3b58424a47b1f4c365523b876e0e6a91cc0bd246f489437b5235821e48ce05e86cd24631a8c36f8138a45f015c054522d82c2020a915c6e10f5a1c1a914c6db0fa21ad236cc7d30db1489e22f850e8d4f1a9c384421b809a020a109c213003e086a0bfc09902fd48963e886c8a447015405452218186487e062839ea43b01bc16387b983ca08b2044c06d01111ab635687b8a4370af48d75219804200d4108519b80a6466a8c1c0fb01050e663259182872f0e6406a83968e73191c20185028d631ac439c46b3869a1cec35987c30cc947ce8f9873aa42f191c339521583de07c432052138c8617443375211a3fa482690487d6a41f192c347520d8f8a482e3ea872a8d571f1c35587550749482635987c30ccd481e16683a4a40b047c18552038cb6190c34a83350ce548063258666a3ff471c01b51fd8ca61a3a8fdc6b30ea20e9a8fcc3a7063247de3a887358fb21cd2396c72d074e1aac3aa51f58fae47ce3ec8728a3e30bc418546e785e2088418b46af8d5e1b9a8f7c6ab0e6e0c62379c6f323db1f2439651eb858609828f4c5fb081e126a34dc3f1002e1d7c3e8869a89d717dc240849a89c3138406384eaa3cf194c1be8316a3cb00740198418a3c707a40f38368a3c301b407e8082a3bf045409551a987c246a28eec5a50c81476e0958031042d47661b78368a3af196433a47458fa21d128eac3710d09474e2238dbaa3a301c432e843ca39f01b407d815d010900060048005000212a42238425027247363b691cb8f5a1b822d7c43d0b4a16bc32051c9819a034c01b51c783d207ac32045118cba144403884c3087947160af812aa387196433751c1899a036a8dfc6350c76144a8dec6570ce9076607d806d02c6020a0eac1d9018607528ddca1506de2cd28dcc06d08d2021a33bc6430ced46de2a884bf09d146d617580d503ad46ce03680fd010d46c60368467010d46be08083c105d546b63e8877ea3570afc30a51a9813a130c24345178a2e18dc28851a78aa61a128d2c54f0d09468e0d981d103a6468634b8684a33f144c288865d2339464e04e83db2325467625e807108ae0f6421e5191897a46428cdc06d01fe119404351998366154425f854ca32f01b425e845f0879465603680ff08ca02128c9c4890976121a8c8c45f09d1463e0f68260a31b19942be918b8f8a1e763ea879ca31318c48c3c5ff0d09135e26b84df01b5461632585cb0c02460e332868d0f8646063ec87d6a2ff046c0be517d8c7618dc2e385c1059208b28bdc64f0ccd45e627984f5006d45de3118308a2eb0b6c30f517385f20ddc1a5517183da0b0411a516f85b609ba8b6c221047d) (ReplayFast.packedGroup 6 0x25423b424d812609323d2c64323851e7e3e487a88e6f1f2439b470d8f921c323ccc7c90f3d1c7e3ea871e8de31f5437846a18f821a823c4c7c10f111dd63e892f68ebb1f443ba475b8eba1d6a3a1c75d0e851cce3ae87328e4f1d7439347118eba1c42088c79902211dce3cc87728deb1e6437a47a18f761eaa3cbc7bb0f4118ae3ec862a8f2b1f643d2474f8e9e1ec23c9c74f0f2d1e3e3a7878e8f0b1d3c3c247658e9e1d923c5c7950f5d1d863d687928dfb1eb43c546d58f5a1bf234fc7d30d3d1a963e987608c571efc31541118daa044200bc6a5002d1a8635080168d3f1a7c00b5375869206941578380a48f043c0339246a38b016c8e2537381e6013492052a580de4a92940c1b125014dc632b9212a42f196490b51eb813647aa8dec6432379477e02d91dea4c7017c8d8519181fe46428dbc103236d121e04e84868163025c05840ad812e02b22c8c6450b2108b6037822c846b01bc11a423180de08c2117c06f045d08ce037823284c3026c130518f8136463a337c6430cdd14163238504887b01c421e408580da0212045c06d011502ae04b80aa8153025c05440af812e02ba2c7c6450b1d165e32285968b2719142c945958c8a1652284c6470a11140e32385028a0f191c283408780da021a338c6430ce119d632186748ce7190c339517f813245fa0bec09902f905ee04c817a830302640c051b380a246ca8b8c0ff24c5425e0379170a10b01b425280db0596425c25684b721094dbe2fd8684a6db356c9b5c1851a214da669581891a214d9e9ad905aa6cb15d401b53638e5e1c8e3dd8722a6c308ec6a6535f82aa424297fc497234d4bd607a8097015602a40e892f50bfe0dc414c52f581ea025c05580a903a607442ff829323414a6e2ff8298a49f03fc2308fb909523eca38ac715245b06140c18de48e2b38740c48e968e0b099c1328e2882731a5c1b89186810704e4041907b219e3eac8558f570d963fcc38281851c991c167d5810f03460244101804d01e601b49278704840703cc101470583c20a9c034929a8d9708dc8228051017b076487e408381063e8483090a11e8e02440d28349021e01a415981e1062a4d82041c6db010602f47cc8e37046e408c36581851fb91b2e02892fe817b02f47888df71ea21b2c36fc1851e3d1b2e99682371e5502f60f0809300d20aa40d4831526ba4bd47048f8101c6099c1d1824b0e2e1c543e087d30dbe1c1436587472686088c05e83851d061664252860d009e3e947df922d018a185297ac3150352078404982a90692093c38b87150f821f4c36f8747245e4bd40a083a107460cec7f6535da6b208dc8c1d18300a23e229acc31503520784049806905520d249b1408380da3e44718818503123f5c75c80fb009e05740415231896a4216847845f21091b6e03680f3009a1a8c9188f991e76493c0d2804d245e1b6c3e886f725fe3f7407693538746070297fc1d9214d48c691892ff1e214d3602680f300da493a97fc3150352078402680f305524b3c7c092ff0f8248b47d252ff812603cc38b8203049548b6034806d0dbe4d0c9168e82a59f01348c1c06d23063e92918c1e101260aa41a4824f0e2e1f0436f804d01e601b4927804d01e601b49178f5126623c7c0c1922d1ce148be0d28069062a4b3a351c6a31f211d2608786ed80ce48c2351c04d01e601b49278f35021e019c0d2905b069203cc15492310e9104e609c935883b7024437641398d464d34830905b1afa3e4479a8349034a043c09c8fd703063ae497f805501260aa4127824d03b6077c1318211202d04e603282a901ea1d2438b87c10dbe04e23a4c093012e093c12681df04c648bc80b46e1a6aa0694032834901260aa496786e10dbe1eb43e087190e92093416b92f4a69b4d349a982b300d202440d2935f0692078412787170e2a1f043e986df0e8e4bd49a383a126ba3d1c967814106754d760d2806926b94d7e9ad90a08d474d64351934d20c2416c6be8f911e6a38c41548093069206940878267049a1c5c3e086df00ca04e609c9355829a4242351d35526b202440d2935f20c2416c6be8f351c620aa41a48065021e099c351824ca6bf0694048806905664d7c8508f47069207849b1c10f26c3093c351c6a30e2d4d7e1598069034a02449ad834903c2093c38b87c10dbe4d7611d8d43021e04fa9adc23b1b0d4d6683d90cf26af08ec6d453559f224d4e6a6823b1f411bb60ba86ed049d4d460a690b2a69f1534906c4f70a691bb690686eca69b0c547a3823b1a854d2e08184e48e9b1e543a653498e0a1f043a45347a18a0f3611d8da0878f0f3433e83c6a68b41bc18a8f508efb1d3c3be51e180a247829a1c10b028604da9a0c0f705d54cfe19982eaa67b00cc20f533b813206dc993533983ca085a99bc1e504294cd621b85148d9f02f436787ad0f2614ea8cac05323294cce0368051010d4cc602681d8a65f1b3c05e532d80a20762101c26304054cae2308086a653041425e80daa64f0414992c4bf01b549b693680a0a6470afc175476b8126495a366c0bd0d9a1f043b59300a6431d9c35a531f80ca02543549304a63b1ef498dc75d0eb60ea295dd2bb03814c663b487778fa61dda98bc09b0572036a364c0bd0d921b343e887c10d6a1dac03d800908494c5603782bb01b54c4e22784d0a62349fc0e0530d834a)) (q (ReplayFast.packedGroup 6 0x43aa77ec4a5095a036c16590ee8e0b1c147cc937302c605847ee8ef983063b12382c04d01e61c147c88fb900d2078404381d91f023c440ce820301e20a94049824b24de4b747de84a908c23eca382c2a501260134079806d012e020c3e886a300d20784076937302c24cac0cd926f0e0a4b7274bc2cb0c293706181812a9b6b025c0498db51b8137160a58dbe9b831b4438d932a9b6b129425584a9095a37046da8dc5037201c47b04c8f82c24902382c183094a3be425584ad1dfa3c040dc8f608d471f44041823704761a8c3828c8f1ab63f347f6900500a21c540b083208e0b08ec0f082a51d2e3efc9a383b30e0a057c19d824b1a860c4c38b91078346043c36d4e979d2e3fe672281891db53a5e94093688e0b099c382932d1a211a8e11d823703c201a415280930d46356c7e68fed200a03cc0269373010e05848b8926308c23a5c78f90011ff23fec08681a326f51a8e0d880f5220e0ecc351930b82820742887d30b1a85441e07a823703c201a41528093268e40f488e804d1f7e021c8b892631db63d442309119220e04340d1910f26f703c402492e68d4703d40d883b30d464dde0af81d08d4708ec0f086a302c64ddc6a15379804e08429bbcd2b021a0a949bb82d904954dde0d186eca6bf162410c535d9e3e053480153598d0a17ec1095357a38e08629a1c4cb07b210f2995c24b04c602a2994c05124814c2e0a38dbea5ff0f4c213526d81564bfc0eb4497892e02b28f4c1a30537043c93e429785361a0c14b41eb842207ac2f851df87b2116420e50958efe1342842c05701ea0a4c0544f658bee1a127b0c2cb01b53d7e7af8f65233a3d823e8c08324da3f5c8428d7d26be4c7c8428d7d212a08f480b80ed054a015c3e8826303063ae483fc7ab042600c483f5135876a44d283fc0a9026202c407c91e88fa3405c8378f35021e424498586b50fa2001c125871724ba1ec23e8c7d100f6114c84747d180ae32c407c80a901560a54149849520fe1a1422883b50cda01ec19e86b50626494492343218fa2477c0958585022e1904190866b06814216842931f830a38c2842c09701e642149b953138b1612541ec841aa617043c92887b0a60f114c84852fd87b21072918c5f9053942160a080ed03360a940498f3500ce043c9189017266642149195231854a09940ef90938dda092a842d0850372424c2559230a4db020c9368e3104ce038c9838d7d20de4c2c0af92fca61b497493e530b876638c401d8f3506760c4c848814d248e1b7436080a0a60f3efc97ec1891d714bde3ad83a6a4db020c0d8926d25ee3ae483792fd202e015c1898cb106420c6c9988f351afa0514074803d248e42548e586bb00f610fc848845108a641fc84792f50b16125420d52fd847a41bc9988d7ca5ef32c4365906ea5eb0f7c1ee8640a50f069c3ba526d810632c41978d7d047a405c83790950766015c07a80a9052a0a4c34291358cda0cf2867c2cb07391b2e0af91348d470ecc07a81b103a10cbe998906e8107020c351832f0d963e848508e3f219e49960c28fe4a19f433c0f081891da20abc1a48313034a093c38c874b07020e847df93471b22057c11c903125a642ae32d91df06613efe07d815d1eaf013c92046cb865e1b2c7ab8e371fba06147cc4f578d961a8c153832f00d2020c189809303c242ac38b87190e364a0c3a58223046e08ec2cc8f571f563e047048f891a9a3ef41d180e1033e45c41c286d11f72182425284a91f7e18547d980c508c24cca7abc6a301060c4c0f082a7065e42ac38b823b046e1c643a5925d0d960c9c9b692651fe63d5c923814b226d49969ba83a107461c548028fcd02c2013c3e883450ba60222855c24b2156099c70446cb8d461b2c11b823b2046429c9968d868e0f1c1c8e5813e8d971a8c197808306260c9c3658fab1e224d749b046cb83c20a9c855871724ba08ec93286cb1b51499611d8237034a49943708d42a4cb4cb49ac8f2aa157093c125834904ce3932197c6a301060cbc85551db8292491a855c313219e3e840d290a106920abc0f0824f0e2e49743708f46865f0cbc35190ab26b544e627492ff09c944d602a92f4a25f198419850ab8d460cbc85580828e8f093c9378746a1574d5c18981e1054e08ec6a68d4306920694087824f0e2e1b6e92e813e865f0cbc36d8fe51f42060c768937302c2431236dc6a3054e0cbc02680f300d2020c18986db1eae42ac7d58ff30346043c04980ed046e4dcc0439045227205048b88461026e44d489791cb09524cba197c04d01060764193c3270c720cba351c08306263e4483d905b20c20d2415781a50d4638c4133824d0e2e497479a86e1821e04fa351cf9120f6416c830808306261a8c6be86e11e691a8e83d86a320c1475e047926c8d67193c35951d3856a4a1a2d7c0710b5d470e257931e8a2314442894249812609228dac0eb26251f66159930c8fab12c493247d38c86475a3e8c05b23b51f2608091b48f8306749a147bf80e24caa10dc0fd04351eee03893288f63067497e47af89524c1a3d6c08f26151eae02d82108f53114c8e9407b80ca01ea050c08f0141092e049824a82eb02440ba442980d610a2213c06b084d10960358424885b01ac216442b80d610aa111c069044504fe033813e8277019c09d413d80ce04f209bc067026d093e049824e88ef) (q (ReplayFast.packedGroup 6 0x41c1829b1a9a03f415e913905d5460e6e28f80a2bf03f4647513987623e9214dc29b01fa03dc080936c85370a6c3828da0a1d70ec40d8937726d13f5e87582e485370a6c6e28fd721dd44d62b4858ea1df06147f64fd7813e3f5a86dc18903a2057476d429ba1b60a6c7228fd78e2a323e0278c8e85371c1487782ad03c23f5c131824b0e2e497414d8f50a1df066c0d18f1ea1b706c415e92811ea20ab40f080690346436c72250eb84c6092a86dc06d0126025c94580db04c61294942438380020e0c07e80f702024db46a643838aa600041c18fab1a9a3c448758e0921b63e04877818f1d0543be18a90eb1c12436c7c0819f21de3e248f081611f4943be15681e104d2092c876c71724ba04f2875d0db21cf3e0415681e12516098c125871724ba3c4403483150f823a0c10d8fa4a1b74b3c7048f11062a06a486d8fbf1d05436e15681e1021604dc36e926f049609a48c143838aa60e0c7c890d5855a07840c28ff30692093c38b925d245e3c7a849c2bf05d13e4615681e10312428405ecf911dca013c05e4f91855a07841a4824f0e2e49749178fbf1ce13da61dd82ec870700042a982ad03c23e4486a90a1055a07848479093055a078404980692516098c125926f25ba0e0c175421b80da058410d438383c20ab4945826304961c643a5871724ba0a4484983a126e60e0c7f981831dca058487e4383894a0ab41a4922f0706396c3048f68a1ab154c15681e12142154c15681e1211e0ab40f0928b009a098c125871724ba076487e922f1ea13e462a982ad03c200047c890a19b520d24127871724ba48bc6a14f91855a078484782bf1f224a2a849c1a503363fca847ce4d20f70d241278df720c31c5c82dd25d245d3f5e94580a91ab601540c18d2a9f230a442f74eb9857a4ae22a9cf910aa638c4000818503123f5c75c810120de0f040af81d101aa46ba818c55103ad405e1d083c1268a4dd26e2c2bd0f930edc1754553800203dc8378705000203dc7c885531fae060c75c80550152098c1978d7d255a405c82d81df20f60abc124871724ba1f240878f348f931ec479a4553865e35f4000906f20b63e4465883c10aa6423c07587c9243641ea3e4d2ad202e077c1578349049e1c5c35c8dc48aa703dc3e482ed0aa60a3c14886849b8b4ab480b803f00f63714983908e9f670edc15e92b09b8b10fc07b8cb107820bac17680d9051e3712197cf91065e3ecc98f8fd69fcb0af41468e5a9f9b0e7417d83688e0b0ec43824fb39f7e3ae40c48e308e0b0af4175432f80023e441978fd70e0a41ba7b0c38d01b53d1e15e81b9264d3b460dc83cc9cb7185471fc56f0be1364627787388e930f4c212470580da086c0b081831d71020e2fc829e8003000404190c48d97017c20c40838002020c85346a3a5ea107234ec4cd1d2d0f3616591c0864315a42f8408380023e9404181850d45020e0008fa5000239143658001079a4d340414203a2c612e48af408380023d4436586a30406066c15381e10e92092a000c0830d3a00048308fa11c7e49947d08e3f250236440c48ed102be331411c903121da016c19040018d3a1b2c03482a70e0a03b40008f991c12024c0f08267049649bc788819d25ba4d84704818f1d06013c0b092410112493c7de400184760002729c2f30695394676281512165000600081851c6d000600081851bee06140a58e58800300040c28df69b6b03fc8dc400180d20a9c0f082371b6a00140cd936b0002099c84940018072066c72d8e2922e2395c91681610112118472c80011ca536d607681851a22396c7148df722e2395c028819b012206f40878db50112058438a4db588ce118472892e71ca51c1636580830e0a3e0494093608e0b1b2c04186a30e0a3f723e8c41d0bf6127a382d28126b51bb635a925123d11b2e7c887d120b51a7604187050dda41847d090a11b2201a40f086cb1fca3ecc6da90e7047240c48768f610d3a3d1a7b0c0570082435424a858b08c6106c01a82168d3b043c7d980e703361a74048819b021e3ecc7b090311f9a43a283fc30924161d4c1d24fcd88a2112c86a90db00ae4c4a7d9c1491e8d36d6073819b1e8e0ab40f0810f047240c48768db50d3a010486a858b042636f613190928d973e8404890a1198a06c407a83b30d963d1c76881a3028a00f46de82392062015c842926c9ec3117423190db21aa0f4c93e8efda396005a271c4bd09c5371607a91389b7b03d41568069012e439c0758dbd00f61ad43ba8efd095201c486d4dbda1ce36d622990e88ddb1c1437693668d9706c436546ed8e0a020c1528f6103c21bb407c8237047635ac6a68dc30d46350c16c824b1b8a35346a1805718961c5c92e9247062644d40548295852a0a4c34246ed9ec207843828db501ea08dc11d8d6b1a9a356c0cd81831a56350c0878dc50dd90ed61da86848ddb350c02b82a50dda36f41254f018b5618526dec26320fd36d67b081e100d20a943828083046e08ec6b58d4d1b7a015c351819b01e236d277fc15502923d9a382cf01009a03cc04187051f324a047ee924102c23be2382c04d01e60a947b081e10e0a4cc47c092410282058474182031e22042c125819d0dd91c16382804d01e61a8c9b9808702c211a40c18efe9ec31f447c847058e0a3c067d0937302c605847f281831da13bf62558efd0372) (ReplayFast.packedGroup 6 0x1f548e6813e9c530aa41d183809c3b191410b4dc58ade17aa6dec2a907461b443a683808643038c1904da9808211142138da1a64201ea6c3cd7d21be11448694d7d888a112c86c4d5b809a02aa2a4c54909ee14ba6a1c5ff094114a6294917e9a2303f466dc053236132ee282841e990f13dc2a0852e8f93044c3a5c1af02f5154e0728321808a02820edc5f5064102f60bd817f023614ba000c001017a076c2a9474781b213922a9cf3b0aa64d446c345538aa63f74853915f1ca1154e7cc90a726621f2471b432f820a0ba20edc32f017a154c0ed47198aee4d9238ac5b30b7219022a9ceff26b90cbe0ed80bd065e3c440a68fba865f000405e832f0aa6040497681012615154e15681e1076e0f043a390fc892f04040e8429b81aa07420edc32f017a00040ed829b1ab635346d084971b521c1407b936a892f350c0f082ad0692093c38c874b062a06fc9ba429b800202f424b81410535125e24b8f811d06050c7884497a69a1c520edc32f055a078405e81410002040424b8fbf1a9a321c0e882ad03c206640d88da91a860d2408781da892f125c8878d2a892f154c0a084971f49321e1db8da90e8f0d243a390168aa7154c9a68ff88aa7050424bc10119750efe1f283e30c810cbe05e832f1afa4d5479a429b81fa3d5a05ec0010aa60a6c05e83bf1b0e037c71b8239255a408a1dfc0bd00020efc24b915f214d125e7ee8ef91f310efe05e829b01ba0efc71b80e52162429c0b1808b08d242d21dfc0bd2662429a05ec29b0aa6000405e80df077e321c70443bf853602f406f80eb01ce02d406e855300020efc70e8e57092e336c7268e4503620edc9bb4cdb83c241ea24bc4971c9a0edc66ac2bd1bed125e0f08349049e1c5c92e922f24590efe14d80bd00020efc07580e7092e40047f686df857a0ec46fb449781ba37121e2d2f508310efe05e8553053602d4000823924ca470466d8e2920890ee61e283bf0d09086e25e843c817b0a6c06e8553000202f46a6821b1f560ee470480e123050ee602680dd259e3e040778fb923723ef210dc0dd0436382407280e11f723e047d28163011611a47de421ba59e439a05ec29b01ba154c00080bd0dbe086c1dc8d1101c2356c8758da08773457c7df8f00875b13bc281421b8dbe086c6d08d43021e0af41d881e1016639c210dc0dd016a371410d80b31fda03bc88c821b00aa125c1d682bd03c23d440878dbc875b0eb41dc8cd50d09125e14884968dbf39749b486df1dca3c0672280e11fd93b9636f81b1076e037486d8e449cbb39746958da1016604340f082bd0762350c738d30d016a037438b8fd69b7b36f41724e5d81ba371436f816726e51b7e1d882bd256502f6000855305361b7c73880b5023e02f486a8e5c9ce302d48af8e70817b3e4405e8ee51b411b7e2a9829b016a1b7a65dc3c125da074236fc1e11e021b7c1a4824f0e2e49749178cba9e033e447728e5d83c239747384ee583c239c4998908e9ce307848504e5d9c8a4a2c131824b0e2e43f482d8f5099773c7c0c18e708dbf3b940c18ff28537154c000829b0dbe32ec85382bd1f320ec411c9023256238dc7808e5d1d893c0611c902307620af49588e3703123e6272ec3b1030a3f7408081b126ed32ee14d90a705363e642a986df1976000411c90231c5238dc72e818521563f7272eccbb204638a471b8f9903123b12714c0f71ed11f260c481851d8a3efc7ee46df80020a6c6c390a71f32457c36f8ec5031238da36fd15f1d8a01340ec81831fb90a6e2a9800103c20ab414d8fb1057a1b7c3e48e0900763e941d88df721da01ec35a87131cb937de08282ea8f931b7c15e82391f123e941d892b08dbf0af4714819b0dbe3fb408087c88dbf38a40cd81a304723c0436f83b11c52066c0d182391e020af408082e504c60784156824b0e2e4a0c35c8df71ebe486a780cf01207a3ecc7f64f0187620af49588f2a9c530ab40f0806924da08e47148e451e0204048774fe588b210f2780c2bd05d60edc8774e299c520ec415e80930da21c6c72ecf01049538a63828105018e0ec471481851cb93c0613182e69cbb041408080c7057a401480084ad0952401c7808ffa9c530af47148e5705ce12b47f28e5ca50312ac3ba526d857a08e49a083b124cb4ab481e51f781ee494a7d8d1f71f563ec40d48f109f630a6c8fb80010aa6321c7d88faaa1db3ee42298fba9f633ef411c8f891c1200ec15681e121da01ec35a86b70e261a941258263042615e42c583f71f6143b67de82391f120ab40f08f11062a43b412582630426162c7d884511f7542ae1e090aa990f03dc64382391f123da47d2524f87761a128fbc553000247dc07b8101249e49b4726524f855a07841a4824f0e2e497491786dea3ef0a6c2a98239000247dc927904521fa3934932926d830a3fca932c3c103123b94855c15f25a642ac19d524f8002154c14d823923ee0ab40f08349049e1c5c92e922f249e1b7e36f8df6a49f154c15681e10692093c38b925d245e1c643a592830d72000414d823923ee48b480b8f5f9ea237dc0af803b067601ec1898f670446114c22584510b323d7a916cdf72437062473851f7a3ee336c82290fd1ed30a2c02b80ad24363da49ac521b87860bb28fbc2ad238307841a4824f0e2e497491792ad1e5544e62fb85f0870747dc1d2429b8aa6)))) (q (q (ReplayFast.packedGroup 6 0x3f62a3fc06f00da51fc69c81531cd151fe037806d029a051c68f547d80e251ee277851490ff240c110887ea8f3145427b854ca8ef37dc87a54758d4a0fc2a2cd4590fdd51ce2b785c6a8e34cac06980cf00e2153432c84f70a2951aea35806d28df36940a58d3ca8db050c69e546b80da3562a34d4690292053c73654699d22051478d47078e0e088aa33c025003204baa32c6030d15518e1be91fd28c30e94a2fc75b0fc1517611b8d96a8b7042c919545984422022a2bc0d101820baaa2ac36d0795514ea068800a8a307f4102882ea89f08ec11c9028a89b01c403785670b8d512e00c8027042d512606980c109d1511e00f822ca88b1aec3b68449084a002403d54438bce17a42e04e29833e38a2a20d1970cc20efa8fcc1a3034a47e2a1fc3d308861092a1ec04d01e60212a1dc7630ef150e68e4843ca86f132c21e48a7813a026c3008603114e50d62b785f2a86716c49c354319fd608ec7ed542f8c2215bc2e0542d891e50ae1ed8486a853485411646e183461b82a13c06703561b42a12c3b3077a0d8aa11c0f501510fa627c83e90c81508608a801f0255507e29591a8a83b0ab4111541b835204fa23cc4790a9150660798086a82f105402d8594a82b155499584d6a827073c26e855aa3630db48d854119552048c4d5540f80da07340b2540d8246214aa05c20103fa2192a04c06f045e00b406d54078f8a1e742bd540586da1a12a01c4ef2803198432051d58d2e47529ffc04f01114ff632d93fb8bb219ba9fcc4f70a5e42c428c430fa7f21e5c2be86210c4e0c3c33253f98e5e1f2c18693f78c4619929fac1b105854fce24084a0a7a7159c9e9508f8b22163c02f908ea7e315a412985eca7df198428753ed806e45e4282812703a14fae1fd840d006d4cf600e933ca7d30df41d34e3f813a026c71f53e7859a186a9f2c7a30e2208fa9f1c7990f6d4f862b384370b8d4f7e32b93dd8d2a19c29edc0df27b300ec8eb53d7881211c27a0cf4120ba0c5485f53d5a152392c13390ca8fa31f4424e53d38b9e163a9e8c2010b014f3e04e80990a654f36016822ca79713642ae53c9a3021a329e3c6010d194f167488e7d030a37729e1c30b27831ccc3e78666a77f0dc49dec64521554eee04b809b053a0a5c2fe93a2a7731e5c39753b785e2048c18553358cba4cd293bc2f124ed3e5674581851ba93e361bf83989a973e347ca823b1a954ed69ce809d0136033406588e70bee4ece72d85eea7631f149059292a75b027404c93aca75f200c0918856a75b13c429a53ab803600b410853a985d60a5a2d1c5a30c814e9e14e80cb017e0baa9d2c5670c814e8e00d802d042d4e8677381891c9d47be8f787dca73f13a424f539d813a026490652d1807601ec96887aca737193c17c837723f14e6632c86729c17063c0c18e0aa72f39249cac1851fdd4e4e32c86950ce54e460c48e20a71f0b040f6822ea71b48a409b538b85764e1a9c4c4ef0a06144c28a84c91fc907d60f981f50c814e1e0f2822e87bb0f74277841f0b9e10627f2c3d91fc94e1607180ed1a0d4e0e07480eb20654e060a6813ca6ff03dc13e80aca6fb06d41af817aa6f71944346537782024dbe0d880daa6db0f04173536b82024da60d980daa6cf442c227911ea6cb0ae41745361897a13929aec1e704c14d6e07d9328a6b31f5c3e1518b8b02462c332535589f214341f286408d47017c35153518c364d3635687ca9b43368421253479bd205346e753458be617dc243532b80e2145a992c10301ea379a98fc05b025d4c4e07584a724654c1e00f801d06090b0e04d82c301b54bb68d492e78bee17b2967c35d072d4ace085810f1ba14ac615e839c89330f6402c8499015a17f420f523380ce48ca956c05f0b16085a948c05f006d49b60ef8269259549962b8865f0c81496e17183710bfe029414e522d854a077c132824aa4370364063822f003e021a858c4c3216148460ce925b027947060da835f05860e52176c0f701590b9e17680c505cd46e68f68754a3630e2417d8362a3070dfc9085119899a46aa887c5610af943be2cf90ed8f2a1e6a875c6950d0904ce089817a825b04cc00e812ca1cf100c28450db8d261e9286ac5d30f49434e281863b0b1d1ce62788738a16b0b0c1ce50b187c210f2855c5fd0d09429e32190a18bf21a12210c1fd04e9105e20b80210841423e1ed8418a0f7189c2bd505b89e2141a1a7c379069d40c604780931e21405e27885049ff7192c2b484810a5e3fec2f55007881e141a802c4090a11400634b85549ff7180429c868a9ff30bc41be83189fe718ec2c8858f00be0f7420c4fdd89de1412492c4810a692456207859491df23bc49289151faf12046434fbd8e7e47b494b4fb98cc20caa7d9c25923b13ec62b485ea9f5f12042974fab87da140a7c8c6610a253e062b680369ed30b0c1cd4f5f8c8a4dba7adc4f10a053cee79d830a9eaf0fb42bd4f518ada15ac01b4f3b8c46199a79ac4f10a5d3cae27b85309e3f0dbc3424f15a5520e9a788c2db04e53c0620485029dff09642f64ef984b20d8a1a8c2f306a10d4e17c837f06a53b96161835f252139c604b80f501b5397600e82109caf01640554e5180b6085a722ce5103463912728ce511e1e06ac7d74e51835206940d68f149c9b040c8184e45834e06947ad4e378366040c99247d580ce) (q (ReplayFast.packedGroup 6 0x112c6be8ce3223e361e8d7855c99c710fc222844b19c6153c03680250032361c82f86851b7640540b5812aa02b03446b54d8799c6034c06880c1221637dc80a84e49afb1b143f1844b088a01bc6c39083047635f26c3c6c50fc6112c0378d87213a08ec87b50499e9608ec79b4d87900a1b143f1844b00de009c6c39063298208e481a4d87900a1b143f1844b00de009c6c394c1047a406a6ddc551246a448a6c3c23b0d8935a610483111a934ee42c04ce3a92a339a3f1c8051dd61b142a78071004e1f8c6988d4919c611442299143298208e48244ce380e24e1488947e380e21f8c8aa86c500e21f8c775880519de01bc84491130a9e03440138ce30472412c11d87ab1ca2361c2fe8d6b0d09338e03887e3100a1b140379089004e530411c904a8fc73bac40286c51ad2154421f807100da11443f194bd220a05aca3394cf01a6030427247e38d8a114477588050a9e10fc0388ce3228e33c46dd905f0d0a1f8c84594ad2265422e0388f6300de423418a887c8fc701c4037908d04721f8c826505f81a60304a244dbb80e201bc8468025003208ec871812b01a2030499f4d738cc24e22671c6c508a23bac2a7843f01a60344060807109ca35cc6718dbb1b0e37dc80ac3bb230e0ba26ddc07100de08ec83e4d73818210fc06984e51dd62014362854f004e5254a6084931ae60b3411d90149ae71a14038806f1b760eec6b94dbb80e201bca2b8d73a0be08e48174d698a9e01c488a92350ab1153e06880710d2e35a46b98dbb0a9e37dc8704dbb80e2515c86e845321bd35ce34b80d10892112c6b9854f28ae43c26b9d47722c935a60378d690892112c11d909b0a9e42626b4c07100de08ec845854f1a911b16775880500e201b401386c51ae652bc6dc8d491b6e36ec2268dad298235a49c2869728ae08dc6c754af9ae601b401394af1b8e37342208db1298235bc9c2806f00da360434b9457046e3652a57cd7300da01bc0138447088635fc6e48daf298235b49c2869728ae08dc6c9546ba6b24a729c2c55d246b057c6e1c025003204aa6b9c07100da367c6d284471b451b16775932b00e201bc036854f0aa21b146cf8d7702d651ac9cc880d1016192c94e87c310024604a5f868b0b362022362c43f01a6030436284e49a1736ec2218db28d8b20143628d0a9ad70eec6fb4d0b804a00641d681308d8b201436287e3804a00640138e51081e04c2362c8051dd64cac2448495092610fca4a94af0d8a034406087e305d601b46cb47e3900a3bac9958489092a52bc2a880cf004a006409587e30a8205f23f1c06d270a05043f1807100de01b46bd82371ad11f8e037806d1a8e360c6af8dc31aa20a9c0ce8095095e48d2362c5510a9e50143f186c5004e47543d547e380da46941dd8d968d8b0e8416686c506e20a82362d4d500da4e14068807100c6009c13087e31a1635cc3628d691a6e35bc6a98d6b033a535c25792388d8b01bc036804301421b1436a82371b02355469c94d7829606740e04d7380de01b415382a51ae5342e036806f1a1208dc68554d581a201b4013826304c2534468482651a19534e93a91f0a95f201421f94aea9a3099c1358d62a95f52bca67c40f297e520c2ea54af804a006409854958052006432386450839512624984e4a783034406082e89eff4f0494b4ef5887e177a775c8fd28e2249ca3e885f1256198494e88831c371f1490591f09a9301c40379089292a421a698d15308a64552402c80500e201b46948d311de2114c7794d3180da01c44028d291dea10fc7bf8ef308a23bac03885511d2a00a400c8fdd0a821064a5784951d0206146f14805900a112c7848805087e34c4a24844508923bb46a48e1b1d55352603782391d7534c621f8805088a112c2248f071fba15047818029003215447778e9b08321254a578de9030a3a1a402c06d1a622014a388d2f088e110c6968d491a4d20160368d31100a534421f9449299d534603694d102c9201603694d3088e110c6968d271a92201428d89269a9301b421f8029003215047ee94d10832346c24a94af1a91534e0368d2ea9a31544a67cd2f088e34b2a66c76d24ce472c935800b24f9532e2b38590a99318ec31a8514a8bb51746c147738ee61f32a63c5df0bba159c2ca54c581a203042ef85fd05d1530e2b0857aa983162c72854bf8cba51f22e4d20b062117162e486350b8952f6892944b8896445a884c44522113dfe21f94489c37162ca254e079c0e3dfc0c48e1a9c0f063c0c18e06a00f13bc80354bb8c961a2aa5cc4810bd552de18a82b324211aa6354842ca96b0de490754b387ae11daa58c1a3246952be067802502f952b606880cf07560e72a55c83710d6082449754a98e561f12a53c205252534166828d1b1a93340c683c1851a3134166828d0703123522682c18f03063412a52c2090b01528ea4e8d9ea94311242278eeaa93f34a42208d26a93b11242279104a9371ad43b38424a7bb196c19a93dca15742ac10b507f85e241faa4cd20b0ea6525e16f83a89b530f4c6d4501580e201bc0368d7b202a08f482f549580e201bc036844708a635eaa49c0710a29524616f88b290eb0b7c43a548f846e08e46ca548da21e522e9dc8308a8f3034c067807128f152261ba8330a90f08ec0a98ea4a90b34ec0a38d20a9071964a3e548180de01b46c08f370292) (ReplayFast.packedGroup 6 0xd9ab14c301060600da989c0952625589e16d83a4ac4b0d8c2f28640ac470bbc32593c2ac431914180856d0c8148166c884e88c53173433a44ed89da18a4902561f85de0c22b0ed4610d19586e0fe8308ac334d4494e56178c061862ac3c5fb2b0d48169028506ac2b07f4ae156138bf61652a7dc037060253eab08c2092c17192cb05560f881e140ab06c40f0759582e94e872ba31a1f14313872aa917188ca455609aaf619a2b03c3750d5554dea9b9016ac0b4ee488756038cbe15cc32056018c7618dc11485caabff18f41b155fd85f6500aafdc4f10a06405cafcc3db2bef017420d55f5823e47c2af9c2fb07220d8aaf8c11f202d57be27895ed80be016c28355eb8c860bec32d8640abd347b4ae155e783fa09ba355c6ab0cc9579617d836aabc70df483f55e1840a41faaefc7990ea9577602f841c9f9b05f47e68366abb71f1409185c8abb3007c95255d78cb60cd419447958f2a1f0aaeac5610c9a46327c0c5970b22104c7c0520786ea481aae9d3b90621574617d865f06594fbe27b93eeab9f14b432053a58cc24e92ae6c10b292952a6a54917aab9746e418855c98cba10dc28755c78c9a1992058c057016157160e68558ab870bc418455c186da43aaadfc4c701b556f61b682fb07120d92addc54f10f156e602b80aa8e5b0df439655b7899e1552adac4ff02f214c2ad9c205221d4bde97b87e09f9b05f47e655b1a3b256be1b181b502f952a617894a8ab5b029c14e55ab8ace56a632e8640ab4f195c2e549bd837e26f2ad2d57b0ccd568e093811cab43035c1ce559f86e243aaacec1130255566e3e48558ab33153c47148e18a9e2382459c54f1165565ea638596ab2b03fc04344db89b6036aac9c6430d261a12ac8c4f9006d4b6e96d8666ab1f194c1be868cab1b19742e5558ba8ca31de63b87dcab1313ec01b5587880a4f4aac2c10309d11cb639691f0a22b173488a54658ca25192ac1d10f0c36560611b859eaaff29dc1be8a52aafb070c19c83c8aaf717243e25579806e0c0cabbc4fb0c8155d627d811caae746e41d45367a6ce3692ab8c021042d47ce0d783ca861f081418750eb8c8643aa1a8c35123e64a4a9acd3590ccd55be26c8554aadb4604ab2556b880a165270dce1b22f555a678a917aaacf104caadc20f0b2931de3e3929c98e7194c1be955a98df31cc637868918ed5596301937aaac706bc06d521180ce4842425c54f1095558632c8640aabf0ae4175555d8cba1772379c6f3062123562a788d4aab70884a745559835e075aaabc6031f195556325864f14c1460e32991829ff717dc7fd551f8092049282fc65120bd511607594448fab06ac3ea51c381d6470aa75c1012a3d0f3604b83cca49f17e4a7551478086451a402c069249d1f8e3f18804aaa7069c0ba54038c8e500aaa8c10526c14dde15e937684930abc124552183de5482a81c05f2a05553e25394f6a9e306dca78554d836e52f2a72c0f729c9552e15f91aea7e317e49f8554986fa47f2aa3c0f9015539360d98e4c8f83019c3e047bf81fa1efa3d6c0df0f593ec62fa8fb0a9cf169ca7355458d264e62a0cc04d2831550e19c93928a5306dc294518f8582463aaa0c09101260d42a9fc4c901b554f6266953b858a036aa9cc20904e954de08f8310aa6b1f1c33255338b9a19baa98c1e5045954be17d8328aa5b08142be552b8bee213aa94c201221d549e15d8232aa4b00c400e82168d931b24001800f1b41548e7ee841caa430c74118551f8782075aa8ec1e50461546e1df821aaa3315a42fa8590aa2f02ec2155345a68a17b2a8ac61f269a19a2a89c63f06595446914807aa5130144944442987a610a2a87c0f9015d54360dc854ca83b0784a0e54ad80b604c29d0d3a11f594e46a5693911f0934c632f85670b811ea607e82ea8d8b1b146e487a91b991b163628d30aa171604a84d3e30c350f3603680f30799541e915813caa0b013423494189ab703cc6ad550384f2162ca80c1e7042953fe2788530826706dc09954fd81ca12b48eb54fb8c824bd4a7cc573006d48263259208a9ef0f5423b54f5873e0e741b68368a9e716aca1b54f1898a14ac2a654ef8bee15d423f85eaa9db19742e054eb84b20a62a74c6030d1a1f7439b879f062e189c2cf50ef8ac2443c30190eea9cf18d4317863b242a0aec11752e9a5d205d2a72c27d29c7016405454e1889a011425483d3287e51d43b4523d8122043c0d1923ca9bf0f4c25485530d8653769338424a9b7014c2338084a9b3074c8ea81d0a80f19342b094070cc94826904868aa9ab047c7ee54cf8d5619a2a5ec52b02f91466318862d0a3152560ce9494a95f47342164e31811e025471854ad831e060c706549581da48caa3bc6370c7e0cc2a24c0cf018207429c4c19d270b042c93e5379835649f2986c10b261923e600c93788a9f23e42a7524f8126078434f5235a8e2249a47cc11f246a3f7447c523580e2405c28b854111f9461e31d8506a2cb197428c514784d6028288ac5670b1d438629d90dd8f261b92846c75b0749422ea2b83c38786493a82fc6030b394056301837d26f53bae7758d9f08a24412775c44b088636722a7c54f0a724caa6ddc6970d0a0ef42ac4d7d8892447a671c453222120168a3845122a91f8e222844b22991b16225844922cd153e06888051dd61b142a787e30892))) (q (ReplayFast.packedGroup 6 0x220e9a6866490bf01bc31e8635065918ae179862a9053482c17984ed0c551b2617c8377062d171e42f89230a9e236436485c70b9e247c1029471124e582c49546c9a8e2249c49186c90c0218e432f888312563e341cc963911420dd441488c386de3be22e3c92300e201bc46185c692471b2406980d10c291b26364923491fb15843ed87dd0fbe1e743cf86ad2b051b26364975b124624ac32686650f8646043e2920b0a9e2364301956506ea58e441490f910be4a5c949811f03f2081447e891f081217f48c38594a1f320a4450836d21bf3bfc12c95fe9dff17e477f46c9aeb61b22461c07129911b2646182df01820344175892321f25d7410f9471124e1774326843f0cca1f2c3e186ad2302437c364892aaebf0cc431f85148d9301c403694650c0655948728f4f1b3218740d484b5029a1b22baec92311860b7c06080d105d601bc83386031255437e16f807121be166c30d50f980e201bc87c90e30b364192badc07100de5d662b7958caeaf16f4b6a557d8d2a55f2877c65121dd51162549444a713050c9c455678bfe559a48ac5fb12290f360dc83cca49f0dbc927514781c6451a9f9c5f727e5554622e9550974b17f45d256698cb61a4cb3454b780d252da92cc06724b147e60cd91f89b7b067c6de54cd80ce5332a43c239290d5d5632b9532aea7113c020807a9b430524a22844923961ec400980051b415d4604894b0ae9f01448ff5573aae64a5aba6c2e305c2036aba5c04f01095d26081928c9e2b3c543325747857e4daab2fd65f2dd53b7e76f8da5028a3d4aba2c05301115d0e2f6918f0b955d066a78f8b04723e4ab9fc3792c395cf604b809d09415cee04c809d0a695ce63f18dccae6f1454b768512adb35b44b6c57359f2218fc7dc57338c6e18e408e5107a20e1baab98c0f301595cbe2b584010b1d5cb62cb85910ad61062b95c37914c95ca60a781431a755c9e3308514ae4b18f431a832aae4716ec32057218a7215624afc37912bd5c7e0dc839aae3b197c2e34ba58ada08342c84b25964a2e92b8dd0690472366ab8cc2fb2d895c5ea4486aaac9b1984b26509da0aa373411c909cae2b581c897546d8a823caaa34d4691ab251b4691571385e65c1ab88c40f09455c3eb828aceaaef1974abb570d8132026c1b456e986f25ba2b7ec09d2df95c2e0dc8364a04b40948518e4104d240d2812d02504ca09ac71c50259c56099c812570986fa0de44f2570786f20d32b82d6d1280313dca005703a69e14cab80c2b9057e17b2b6bc5690b225b5cb7fc05f0b1d595e31e81e92cad39760188e5ca12342446df823b21d15bf61ed8036adf35be474d8d2f029239cab7dd27d00161dd2b7cd6f71a8a053c79056f7828605146ae43e787ce121ab7acda5219208ec83956f3ad8a3ee4b78c2c7045d5bbe7d183a31f095bb6264843c9ff3194c7fc4b2596de0ddc59256eb86f20e9ab74d62723724a4ab73c10f2929573604a84b32b995b0eb618ee6adcb197cb688640966b5aec59a56e386f22b32b60c03d00f5513eb608d67289e404ab70c1fd047d5b7e0fe9292adbb06e428b56db818a030c1cd56d98cc255dab6bc5690be24b7c2c856d185fa5b5ab54c06f01a25aa2b60d6d12d815b5e17f8036adab0b2411756d3a17645041a48fc4966b2cd41bf8aeaada308f411b8d76ad9f369c86596cd847641dab65d3eb2d93198427d82ff0c815b1e29c96a2ad8b19841964ad9ab1e2b6434656c3ad863d624bfc37712fd5b0e0a28daaad834174a278d8aad7f0c1497a46c981d601ac36456bd96560dfc57056bb86fa2b661bc8ad8ad73045408b8640ad6f06c41cd56b589f20faab59c33706515ac617982f115a95abe2a58530a7634ec494e56ad85be518ab55c3792ac95aa6067839b064d5a9e2e487b4ac67199494e9632a0ff0ddc83f56a586fe4612b51cc7729753d861c58f60ad4317e48ea4029803200a40368071083e11b2b4fca7b2c222e32b4ec37d07315a6e4a8851b15155a6650d851b12815a5e32e85c2ad2b35241845693818a030c1ce4a29840228a2b48c5392a915a3e32f85c2ad1b0df41d2568b87da501ab44c20122dd56de29c95b6ad0f08044eb5667acce09dab42d45f0d195a0e3bb8780a427195c349921289ab137426a80daad030ff4281548ba91615f2b3fc65d0c8253e62b894f8acfb0ff428353598c964d62b3dc71f0ea559e616c8244a2db1e8c388916ca7934f243d9567780f20912b3acb0f06fa307aaf4c2092bd159ce10289e2ace30b7c30d566f828a3d2ab36d2dd0eee553ab35d54923ea570ab34c3370ce5599e39387a2a63b4c7430f566585b645d4b31d655074959869f1861eacbf46e418544db8442167a269c4d309b559761f683acacb703ec0455659840a0bc4a4652a7a54e144ab2bc58f00be0842b2ac6ad0ead594e16f8a06aca3180cb1c564f85b2186ab26c4f90c81592e9f5858eac930c7c1b150b586d242d41b2564785b6186a507c2df141d591627b8640ac7f159cb1f5643859208b22c9c5670b2559061998fb8ac7f10dca76563d803e00d420c53a58c8a4e92b1dc6530d1958e616c9618abcf0b64af3563785b209baa74c65329d158d6178864f062d58ce3268ac8a73f025c04e80bf019a4e7a3fdc54f0ff558c6b148362ac5f192c327864d164558b61b28367013658a2b15c0990136) (q (ReplayFast.packedGroup 6 0x31e632286430c8e31e41028c0e98f331e432286330d02191c1028901170e304406d946b06ea0de45a9825106c549de327927690af1e3c61d9493039607140e6864714f6190c3238aad0c5a18c428985390a2a132431986810c8e215c55780db28d60de41ba8a6904ba0d8ac23c48f1cad2b16562820113c1611655d820113b5290610281fd1481610e31383088f1f30ec08f878f02c911ce2eb847298f307f4322864718f160e632286430bad60d622e85deb0670f2c19e5831af4a01eac04c62d0c624924c06478fb01260d43c7580d8c8a190c2ef478f98760504c1c980d18f64e24372878f306210fc28e580d98760504c1f843f30666032c20c6e50f1e1472c19c64500a2085c0f38213306660eac1fc64500a2085c0f382130d0219fca0c91b3053960f63b38786b07718b43188514b073191431686311926322c1098051042e079c28a98338d0219fc23087bf28320a72c18d419031e3172c04c6790aba19143219809306250642ef818f18c960c661d8141087e11a4c06c51d0f0e49449c48c82b01319143218c9308d2177a63cc205146130eec18814702a231e4c1894933012191434086470cfe30ec9b9935b01f6022cc1998352822603cc0681d101b260e4ba682a0b073191c0919686b06b19143238c05040a2a9ac19c0fb011660ccc1a5837886e175a61dd83102a6051c61d5835a4824d6c0298c9cb0674dcc9ad8c5d194a11a42308ca129c2327ac18d8310c86191c4d758318c8e2544bf886450c8e26aa990d3212ec560be24680f909761392c16c259236160ae82f9465084614e428758298c5a18c42a58512b01b19e4c0680dab04f33a402f9810b04b1e3c37f58238ece1d7ac10c48f083d607e24a8e56b03b115c22e8ce8b03706a49c2581981d65d4ac0bc679302b07142a385589e2b193c78a4e37b01e524c31686311c6e036ac09c05325f96046322864725f9603e31686310366144ac06c5452829602e5568123135d602632393ae9213190c3238908a92718b43189492aebb0124bae58078cbe0cc2c02d6972b1a10dc2ef58038bf260062b785ecafff08149d844db8caa136abfed0771eaa0c5488157fba5465b82b12c3610a525892bfcc1132a995fdeb5c8036afeb14d4099852eafe7082439557f1840a1caabf7c1f923195fb62fe8590afd703ec0e957e9889e4362b6cd6d9006d5d1e2669746acc359842c057e7899a13146e2570b836e5c2abf2c4f707cd5176bf1945d1ae15f8ebf1823b047240dabf1d01d047a41927b9c1a3034e3dca6a0c0651a815f8617a830a9427285cab28a129a83019c0358d40afbf08dc6c150e5895212b487257dd80ca03a4152932eafb7079472855a389e20bec0bc95a2afb313bcb9357d78c8e1a12a1dc3d508ee50ec1f95731809a5cc2beac4ef1f215f4e7ee95cf80ba140a7cec37f05f20d2a7bcd5cf06d1385e7ce8f791c2d5d262fd8596a8bf026c16297489f3b063c70b4dff831e060c6ff4ba3812602447ce4ae997462ccc1bf8ae89efb067c07786d29c33195411086c8990b517c9f44c5b8aaa040c2ac4c5998b632140c78c5898b706240c18c5a9c0b38140c481831c313816702818f1ef93a067408de2afa33a346eb57cf9bd23a1c0c28e9aaf9b39fc0c28e929d033a540c28e809d1b39e40c28e8c9c2f385c0c18e029ef306247bc57cb83fa080456248839106187abe4d7c914ba07f44f857c9840a08044e653cda79a036abe3c23b1c695f1601f807aa8df51bc0aa81491ea55f0e72e812aa9a353440aa81491e955346be18d3aa91b53440aa948caf87052c6ca54d19ade052c69b5021813e40948108d65089640ba810c26729a2112c81057c1846608bc1919214af7f00c40954d499a920c32bded6b902555eee8e38e50af73184c12d85ecaf6f017409557b583ea0982bd9c1b506be02f2bd8c4c528555ebe2258f08af5b07b42d6822e8433162c10c57ab855248da787c19f1e1d5ea618a813caf4f4854ba057a58d765e8e37e851caf4300ec03d579f8186035c272434d85f20d32b94c1b702f5582eb0597291a41380604980911c015afe01a80332d7d4aee0ce92baaf3b0674bcd92bba57604dabcdc1431bb91d968cd855c8d8f1d94363579980a2085c10885fd0b1d5e5e349855caf2b159c2e68590af2707b4160822caf2354c402880c524815e3e07e92aeaf1b117c043578b89de144aa30d56505be51824e1cb9f037e270abc4c2bf261246aabc3c44709a1560e2fa9582a9170b24119472b8e561884a45472b8e56199210cc05f04315e162628486af0718fc31c8512a7c718649f1857aaf03197c2b785c2aeff45e4281577d8f421f7abbdc4850a5d5de627d8514aeef49e41a6577580be5bf2bb9c6930cdd47be32991ef23f938de71b84bd0a1d497e0d780990206497abb8c5ff05cd005e1ea804b002d48ee0d8923aaedf4854118576d8b623f92bb5c1ab27095da625a943eaecf12a4a1f576581360b0406d5763895e0f5c2125761835604fabaec3d308860fc2badc0f9097612340558021090d582e0a781491cd5560e2b485ec924f249c3a9548d82923cb29a6c20529194a5635d807aa4ff15bc77f52359f7a0d328fad1f5252d43e6aa48ef9a8be5baa495c6591199249e39e92949247501c403491fa4fe01ea46cc0cf004a50140bd48a180da009400c813102c9) (ReplayFast.packedGroup 6 0x62f607d98bc8e0f06a40338315001a49ac92b92830022088a006c00b001a1c1ac73cdef01b2031425684b70972379c6f18deb087210dc2b793450a8213a2c72c3a30da21d341898e2926ea373c1a38dd102924964084817ab1c716b46f65229a4524bc2c70cc57095212ac6f1897f1bd5637e0a48dceb1bb06ac6e758db9bba4b546ea57a99b9e0674b7d84691bd95bee8cd8de101fe021c99995071baa378c11b8fef1bba376c3b686df23965ea46ef550780a2375411b8ddb1b9e377407e808b02c6374c0ce81411bda077403480531bc20084a798def056a5bec6f386df0436377c2cc83152a0e088ab7dcdcf033a022c0a08de901de113425684d10f061dfc92e96fab1b311842d8921b0879635e00d809d017e37946f6808708d2379c230985f1bc5635603680fd01b5634e0cf82a90ee963466e8834702f54bd604982af24d54a4697a9290b0bf62dcc2f52f3a5e60702c2fc0ef094e37a4bc3985f0f055eb615182a5054e0aac6ec8dd72f5a37bac67c23d1bb5633630b8ddab19703ecc64c23d1a05631e0f681e506de020ac60c3b11bb962ee2568deeb17362e46eb8ddd265a08dc6ea58b9a87e37bc16485ad045e007cc5c543f9b9e50fc6ed98bb318d50fec5d8d111bc212dc6f4943f0ede1a9c8f08dd531920aecc6058c99bae0ad42cd81dd0446377418a83c11d72377ac63c0fb011611a4c62c6171bcd630e234808ab1834ae4c5fc3c11bb962f604598bb82c63772c5cc1d91bb962de2238de8b16b06a46e758b3896e10aaa23d447010d5766aec8086b1635e4cc57c31f1bb962b622d986aa3830c4c6ec91c11ba162ae11b823b1bda3754681861722e2379ac54c19d1b9d629e6e98107033e3b446ef58a5847a3752c51c3a31bbd6286933842aae13340c9e2c44b1bd1452630b8dee9fdf166c1e984b70859168e2d485a29e371164a794e17ac4e46e4b0d4dc79b8e36c422491489b8f11042228dc6976f2edc28d89a89643385c9e24ae995d22db41bb8b2295af2c845d0837716d528165028ae706fe2cc2502c37d06f22b5a4c6c98d13ce27dc1bf8a16931b5c244fa8377140925fe285850d242925b64af897f1319257e4af896c9ab33fbc6ac814d1e352c9659a8b24a2f745ec590589f95ca0dfc5974e65829a054c0aa8e64a3b30dbc8ec4df19be209a41328df49be337c41338f26b13b5b447dc589b9282048c4eb5899a396005ac4bc64526716256010843cb127042c92c570d81265c32c48c6dd24de0922c47c19d02794b4606f92d0b11b0154098582180b219143239820b1171e04c44c77708ed621e02e8130b0430f6cc1058858a3e33f2c41d38f27160a7ac40c3451f7161fe321833d19b161f691994cd30f7004c2125879a08641dc11c8da6a3b347640da8362b0ef07142ab57c7838a15624b0ce432f8e34524afc95f12c150c6a188d5eacaf595c109587583f2493aad3c56f2b4d61ce1bc837d15a961c608c817aae9703fcba556e386fa5b8ac37cb0d16aa0ddc5c6586d81fa61ae0298086b0d303f404555a989de56a23e8c099013a14cc9d68097005e006c8db87d0b0cf027404d809906d618fc29a57cf8bf6619a9c8d3912f9d619e207973c990b3214aa4586588120eb2b81c0cd0192027404c9702ae1b0abc92c565f84d2099c752543586da5c3271fc5f91c7d3e5604e809b28693dd6179965e9cef3e5473b4e119c223dd40c48e8ab0c71914c30c5fd23a9617e9339762a73f17ec9cf84052e793a0617d970c9c27026c04c82fb23b1381e0c48e129a0f341c68d4d0d9c0e3a02684cd0d30be34241328d0eb0bf099c1348d64b0bb499c2134d85813602646b1c36d06cd34366868d6304d636127c0c5fb1f0155ee102957b2539616e01a8033060961662fd858ea30f103c8c38914b0af00cc27e97298a6a5ca4297585586de09f415e8369036a036a12ac36f2c5a0954b18585389e25a02b16c03702f258b2c28c569006609641818eff03b647642638179090d613e04d809d03b5556e2fe84152ab5613612c836f249e612e14f80f7015561262b6820d12295a161bc96852dd5048617b81210615249e1bc89272dd5609e32286471982477c6614c3b98a630ec67b5585898e3a5a63cc449089e31e2a75c5391f5d31e6c138cf098771124678478f83623ee228fcc3b023e18b431895850a3e05a49248cd88a3f147c3c78c79301e53aac1bc4350a2931e663c95850c8a18b43218631306e1452b35c0eb01d2331a63cc78f1876058c63c81410c86314c6418ccb007a042c074966aab0b1e3c61d8ef502c66034629803d18761e3c321851f1dea31e40a08c830216561467b80eb2cd701ec35a9251303604ec670831307660cf2ac2c62d0c62144c28a84c92b0931e628f878f187618b4318843f0a2a144c2648ef502c631e462984532b0a33daa49c10b0275078e0ee81e306113bd632286430bbe336263cc6450c863bd242bc4a90855147e31686310a2614e428a84c910ae1e3c61d9493039607140e686450c661a04321864718f2147c4808c0f170e304406d93b12cd651ac5a98b0b06ea0d8c16083308a3f30ec3c781cd038a072ca4988570c5a18c42898515099214e463c872b18761e3c0e681c50396524c42b862d0c62144c28a84c90a7231e432186470282191428f8b8b182e1e1cb35812124a204ec64198370bbd))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc25f943f1ba601b403b98f51bb6635c06d93151e8e0afc6eb8ddf1bde067cb7dd6fb1b9d63d68cd917101fe12fc90f8de300da01dc6f083d3088663d46f2809d01b65eb4a1f8dd301da37546e7819d31f212dc6f782c9046e375ac7cd4cd084963d690f8de31bc2110cbd6943f1ba603b404a84af1b9e0674c3e521fa43e00846f68db511a700843df8ddb2f5a50fc6e980ed07c2379404a83d91bc2379c24e84a71bd2113426888d30efe62a43ba521fadda487cbd4cdd72afb16c46f6551180ee0a8c15597a8a43f13246e7850b2dda1664036807718ae55f46f39511043e37b42d285ab0b5e37bc15a97510e0e37446ef950701320d7404396e5243d5ea6c6a8ddaaa2355f46f384ad2a2155f66b595119bde53cc6f654b78d4e50726b5d43f2f52374a03bd4b71a0601dc21f8d6b1bce030c6f4986b089a3782a5bc0771ad6379c1f1c4531bd1020eba98de080ef37a403b8dd71ad6379c04184ab1bd606e46ef8dcf062a06cc6e981b72566087c0a595112575020e0cc83e31ba6020c6ef81b51b9e4acca578de9308249f2041cd6b1bce087c04194b71b9d544606180d507420e8c1758ddaa96f01dc6eb8d6b1bce087c159870687c735ac6f3821f00ee375c0cc943f035e06c46818dcf1ba24acc6ef809105660c549a39258843f03ac07798f4810716640418de3043e340c1f1853788c237b21f1d43f1ba6020c6f18d6b00ee375c06b80c3087a42c401083d907c6379424e8085012a05046e794b71bbe06d40dc85371751087ea888077043e375aa88c5990106378c06b95111bc23f946f65511a68e35ac6f380771bae01a40cc97530d6a08849288775001604dc6e747d988821d22041cdcf1bd235ac6f384a900ee375c0418dd3287e06bc0d88d031ba2377c07587d8810735ac6f38447095203bc04194b18dca474e3c284d09ad735ac6f64083829601dc6eb988f010663e26b5d1d31a0650fc6e980771bae315ca588ddb054e03b46b554b188d2035c06180d505d237dc27481392f3d35ae8e98d0308d2030c6b5922f8282022a6b5d1d31a0611a403b8dd7245e37acabe95110122002c6e881b51b9e377ca5883151ad548be6e781b71ba206e46ef80771bae0c549178d6ba45635aaabec4b5320a378a6b5c0771bae474c68191711baa077423480c301aa088c11b85991bba022c6ed8d6b1bee55f42ee551180ee375c0348199265e472c6e791d31a0650fc6e980771bae52c495981b5296e377aa58c19924f9474e8e98ddf036206d46e98dcf256652c48e587b0a96337b48e98ddf037237acc7e8dcf036a4acc0d88dd301ce5444a588de3320a374404880771bae01a40cc82391baa64049975905897212c46f799051bc9640603b8dd701aa0ab41539900a963474c6ef81b51ba202440d88dd301ce06e46f58dcf31fa01dc6eb80d5096a08eca588ddb055a376411c98ff1ba9544621f84631bc20104a889378a3a7474c6e7590587c253cac81c23b1bad474e9a380771bae0c540cc813d00ee375c18a82b30332035c06a86e323961d343538239047637546ed8ddd065e37dc8d782790742374c6ec838501ce024c0f0941d23a616648d58deeb20337646ed98ff84f20cbac7ec1b131be374ac7dc48909c963e618a8ddeb1ef03b407498f59ba650fc6814083833206d40418dceb1e762bc6ef58ed8b6208bac70cdcf19b750fca578dd281074acc93e40779b9e336c0418d03268e01da66dc0c301aa08b400f8cdb02824904c58d3471a05336e06a822d006a01dc66d98d91bd9336e06a823331c6378c06a822d003e030c03b80872f26376404981f1046606646f784b7056253b421f943f1ba611a46f380ef30f9020e0418599287e374c6f685ad0b6237bc6f18cdb295f052c6f44cdb896e030c66d8de1062650fc6e980d53162379c234808b295e377cc7980ed1bba376c1998df6b16312dc1e980ef088263cc2138ddf0eda06d40dc91cb25665d846f54083818603541178233003e00d41899241010e05040418deca78b12dc6f74083a87e374c66d98d908d237a46f08de31bce623c8e6976680ef066406a8d0300ee4e1c117938f046637540418dd9062608f46f780930562376c6e78ddd31620c7c6fb93c51bce374cc7080eb035e4acc92c40779b9e37b42d68def0b62378c25b8d0300ee340c06180d5045a07946ea823d1bb60bacc58cd031bba08f46ed83c107624f146e940779bc637bc2cc8199062604f43728771085610b403b800f0026496415b82b13162377a041cdd5047a37b40418dda8ec31b943b8842a8a7f5da429f87610ed94f166f68d0301ce377c0cc80d500ca63b418995312f2608cc6ea8dd90b6216b46f18def096e4bd435c93c52f8963b66f68d0301ce377c06a8c5731da375411e8ddb010637bc15b98f31bc616c4117938f1bb225fc0498deb09724842041c0c301aa16b484982eb271e0dc404158f383320adc25b98f1a99a484404998ef801e37642168599271d63b66f68d0301ce03540f29433270e378c2cc85ad1bde12dc6d492ad1bc163ae13c82e8b1d30c4c11658b1b1623762c5ec2a9056e376c6f7810509824c52980c599260162e60d492f4a67f03f499f54af858e03fca1f8dd3033a466c0438de1003e0f4c1178599295e04f2a1fcded317a378ca1f8def317263a2c5ec461317963a66ee954b1bb5) (q (ReplayFast.packedGroup 6 0xc546e98ddf076e125a971d4af1bb60afcbce8dcf03560e54084923324ae0524bcd83151a064b8c6ef54af9b9e06ac1ca810931ee08ec681943f1ba662ac6f79295283752bc9195295812602546ec85e71bc9487e0b7973301065de23eac0831bc6373c0848025005601dc06e821f01b6379c25f84bb1bd61f546f24537897a379a041cdcf010614dc6eb8ddd062a377c90f8d03062601dc94a941b1bb655f61d8839ca837487cc715295857a08ec6ed4537aafa14da90fc537086e6384019801d243e021c06391d109f6144a66dcdcf004a00ac03b92948a6f00cc66d843d0a6e644c6f352959e8e04146ef9315062a375a29bccdb1b9e0094015941b1bd614dc0ce81a91ba6377c9bb8ddb0c2e1a746f74537806614dc6819347043e373c084927d252a472c25686bb1bde5d4c6f08f1b1bd914de0198cdb0a6e10f2a0dc21f0066336c21e8dcf035612ac94a85371a054a560198cdb087a10fc6e7839502124d1c93e92332396000c94a4cdb9b9e0e5408484a50992130c25e8deb1bca379c0d58095043e48cc36dcdcf19b662c2041cdcf072a042404184a50992130c25e8deb1bca379c0d58095043e495a041c01d0106506c6f386db2b2a340a36dc6db1bb600cc041843d04765ea236dd41b1bce00cc041843d004a00ac03b86db020a1eec946931731cd506e0198083087a16646e78395043e506c6f58de9322a340cb7d9911268e114c6ed86e3239662ec35386bb1bae645e03d8007800e088ac8ad43f243e052c6e956fbb222472c9a386bb321e640aa0dc21f0066020c21e859909f6373c1ca810918ae06ac2559257012200346e88dd7023255d2041d41b23961aecb7d8d030106375cc5d8ddb3226379c9a3990fb1ee5d4c6f0976d1bd962ee01880770db60aecc874083adf6340ca0d91cb0d7608ec0418ddb016e1b6ab7dd41b0dca1e14a1f845f08b6374c6f38de92df6376c36d932f3175020e6f6845d08b24d1c0418de6a837373ca0d819d1ba650fc68199119b9e04249a3813aa837373c084813e8db7373c0338395021200ccc8882bb057a0ae46eb8ddf1bb206a404986db24d6087c6f3941b322711746f6541b887a1664a0d922ba4565072c88cdcf072a04240198025005601dc62b80db31aa03740808d031ba605240ce813724b2472c04880030d76374403d8119023610fc2d78decb21f48a46f785bd045d64361ca81090062495cc85c3130461642616485bd320f08d418986e08dbf1b7c6ee58f39bb6638e11d8d02af3b0094015807701ba087c06d84c11bcd55d62db85bf0c810e561ca82a3006208b41ca95751bde0adcc795723827e4734bb15575872a0a8c01898e3045d1bbe2da9722872b375c1568dd90566377c1ca835f006600ac012801d2c5255d21cacdd7054e376c03b802b05461bbc1598ddf004a036c1568dd9056a37bc0188c5723d6179417196c907291bbe6eb82a71bb60acc6ef80b50546042403b86ef073e48ec1cd83131ba60e841d8979d1b9d1bbe15a8def098e37942658de307ae13346f582ad1bb20acc6ef80bb02120d1c1af8dd12aa61bbc3be8476b1ff0194255821f0eea1dfc8da588b98ae25fc6f581f11bde07b46ec82b1012612b410f803531fe10f4bb684611bc2340c0328dcf268e06ac9129752a6db12b46f2936d07aa622ac7fc4c30be562d62eb8decac030bf4b009602a45312b425b84b31bce378c6f2809d0f751ebe0d481490f5e48a4c53c21f07c70f8c03d47af8352019c10f80030012001401f81371baa1b9492e938b0ee216643d78de30b7a37bcc3dc4ad056e49aa965c0691bb2024c35a8775100b62d46ef432f8d6a1d9c35b843f0dbe11742318ddf1bc6378415983d330f637640f0880502120cbc15f8def096e166c213432fb0f6376436f8ddf0d6a1c4c03b832f04c64b2c12498d0b14705ec6e8587b857263fac2ec5390a2d5d9e6f08de307a612a4035809d087e087c03b84c52ece37bcc3d8dd3314601b407e98d5262a4c5c15e8dd71bb2377c2cd819f30ba4bd2c51c4cf08d961ee267943f08d95d9e26284cf00ee0afcc6a846cadf71dc46f096fb2ece378ab7dc43f043e5bec6f584ab09a15bee6f69149087e06f410f84cf099601c416684610b563f9468181071bc20554ba986bb0d7a1b543c2936d013a629c76898a303814db610f8de5094e1342997c4cb00ee0afcc6a801b0f7e37b2971c2cb01fa4b8a980d43f1ba611a4082808b00ee01b4c6b928d1bde4c046eb943f1ba60504c7a8deb03425bea980c10508d2022cbc795d906663772946c2bf25193ae611b8dd522e237b22e2c3d3096e110c2cc84270ee21af402087091ba63ae46eb85c5258762ac6ed4eb980820f4c25b84430b32109c3b886bd1d72376c074934700f53ae622180410e124b0c6e9470981ce055403d45c58b32108c300943f1a06041462b8dd70b8a0ad411c8ddd1baa1b7c8d7936d051a09e41448ddf01b237648d381e109d2118c6e78de1062a088c3848fee8d9b1b340d681a11bbe374cc608eb88d9b112410f84b700d60ac4049932f0da6472c3b893010d9a166c6eb95270626373cc3d97608d9b024c15884b700d6087c366530180d6087c3698771260164162cc842ab2030ac412558fd8b3263f46eb82bb2a4e0bac1748371310617f42eb83351bb963f62cc859b223237bac7acde91bda) (ReplayFast.packedGroup 6 0x16646f68077065e37bc2cd8de3097a1eec22e86cd805e10f229bc59905764e2c9c795270a6e379c6fb82e906e20a7c2fe9203316914de2cc8ded271e376403b923f1bde0aeca0485371bc6234c68186cd31fa37aa91fc2bb21260bac1b885f9310514de15d88d31a061ebc29b522fa42a08ba915c3b71ba5234e4698deca437021c90d9894a43f376c6ea8fef857263aa714c2e904c664026b5ce2902f5234e6b5922b1bde3fbc6f1846111a653ca7f7cfef1bb65eb46b58de7043e50fc6e98dcf1bd2003e254819d0296111c90f800f30f948ae7f78ddb1ad6631290fc14b088e487a7f7d43f1ba6635c9158fef1bdd48ae6b58de7287e374c03b932f2456378cc2f8de49fdf34446f080fd287e374cc6b928d010e48bc0108fef247e378a7f7cd6b1bce37a422684ad043e50fc6e98dcf033a108cc2f83d331f23fbc28b528d9a2235ac6f3943f1ba611846f1985d30be37acbb38de49fdf379426295109ad735ac9808dda9ad73fbc1978def08d203fc9178087004263646b54fefaf5a63dc1978def08d2373ca1f8dd301fe48bcc7a8deb097206746f18db5003e014ca668de11fde0f4c6eb842d0b32642cc78523fb1b2541c6eb522b898e0afcc6a521f833a63e28b2c4a908824bfa845cdef098e37942668deb316e0f5c04a806b043e12940f68dd9054a637491f47af8f5e132c6f68f1bb11663b23d7cf1b00ee50223a2c07709921d1415d8f1b28111d162648c571bb625fc6e79347321e1ad49288231045e0c4c163813d0352377a09fcddd0e8a376c157809331be039c18987af1b9e379c9088105057601dc2529229262a04fc6f74745855e024cc6f98a901ce0c4c0378065001a01dc11e8ded1baa63940f284a50e8a487c03d91651bc2017c845521f894a01bc006803900823784845d6fd2eda37942578de28e8b0e8c35a908b0e8a38a61a38e28a2cb11446f4508b801a01dc35a874526ea628a78dd5270202374c0828de71d7337743d7c313063e373c3d78dde8e0f12dc15598f71d72376404987071bd2112c96a8ddf1b9e4d1c0d4987c9d734e3c3834d6b9ad6375a66dc5690b291f566ec819f25e91dae2d58fe529e617541f285f50b290cbe6f6876b01fe340c1978ddb0982640c06285ad0c291dae6f6832f1bb6130403b85bb1bae08ec75c8d028b770b242d69408873f0f6478d432f9bda130462b8105057e0e7c19784e51bba04146fb83c30bfe0ba2197c5ad1bae4c04681843f08c637a46f080411bba552c6e98709065e125e11c8dd4873f13048d54395b17e374a192c5f9054102e6082928c8107340c04180b91bb601bc6eb8ddd01a2030462b82391baa0ba4146908a810704fc03b8083057e4c9a09fc00d005a006c017809d1bca37b42578de30b561174a1c40b980de640a041cdd31a06376c0418149016e02e4252823b1bae04fc6ef83a3064a0c4c95d81c11bd2185400286fb0b7a16b435c8de32f5e1c22192cd03010654c4c52413f9ba6340c11d8dd70106315c192813f29e237942578de30b7a25fc117413f80ee020c9598dd1027e0d1cc57839e864b129403b84d50d3a16f42dd8de3095e3794bf28514827f02e497487b081070b24c81400d80ee00ac01280331b9e020c6f1921f1ba2003425284b7096a12bc2548def1bd637946f3852b090e4664a788dd309aa13646f482c9057e052c6eb8ddb31ea638a006c76b1bde125c6eb800d1bd60094015813f1ba650fcba398f2827f04fc3b58def252a00346f583251b9e0e54084819d28351dae0068deb027e0c9490f8dd10106378c6e7839502120074012802b00ee1dac6ed933b1bce1f546e9819d1b42340cc6a80fd098a49046f28141012a48ca3eac13f001a37ac3b58ddb1b9e125c6eb8325072a020c6f1859b25c51dae24b8707b156375a09fc4971bae020c6f18dcf072a04fc3b58def0b361c1c6ef82bd258504fe06c84971bae00346f580831bc6373c08480b3043e63dc6f38ddb19b60afc15c813f1bde3764371859b296d1dae24b8dd71b9e0e5408482cb058a377c6ec81a9062a1daa24bc497243e374408d811918ae19743ea4497892e0aec6ed98f71b9e0b1c6ef81a905823764049990c892f487c6e8811b00660074012802b0062315c116822f092e5b923eac641092f169c6f64325804a00ac03b80dd043e036c25f8de6801b00c40068dd7092e0b1cc74800d1bae125c1638dcf0356020c6f1921f1ba2046c08c8395021200c462b97610dca1dc43ea9257012602540078dd91bca10b42cc82350bd20c9432047d580621f5224bc00d1bae00c424b916531ee376c15d87d58faa166411751659bbe45940418de30212373c24b97610dca1dc492e800d1bae06ac90f8dd10232019c1ca803124ae4bd40078dd9085a0b042cc8fb9046945960418de30212373c24b97610dca1dc492e800d1bae06ac033839522ca495c97a98eea2cb487c6e8811b18ae63dc6ed82bb2f8216643ea4497801a375c18980830a72487c6e8811b00624594118400d9b9e003418a957d1bbd0036a578ddb0106378c24b8def0b3648ac6e781ab072a04243ea800d24ad55f6a578ddb0106378c24b8def0b3648ac03b83132afa3772915cdcf02120ae415e8dd91bbe0c549159760a5c71c1c6ef8ddd07624ae224bd4af1bb6373c0d58395021201dc15f979d252a48cc92b92e30282))) (q (ReplayFast.packedGroup 6 0x234c6818065001a01dc6f39325020a374c6ed91db31a236f21e1c8d31a0600bc06080bf001a315c13f8ddb1bba0c7419198a5072b0794948427f805e234c681810104fd0cbe1898dcf1bbe06a401780dd018e234c68180650db608e411d8dd51bda376c0828de70023089c3ba926b24b21ad4941800500225d4c03d82231bc211242cc8fe51bc5089e01781051bce373c06e88d31a06024c0058dd9026e540c8e58de10d765d4a10fc27905cd04fe25d86cc805f04fc0178dd711a6638a017c13f005e0b246f798c5005e0b246f7813f11a6340c10f823d1baa37b46ee845d08c6378c6f48de10b8a1c1a10fcded027e315c10f8de30b62086c1f282272a3a5934a908ddc844f234cc528d02843f234c681821f005e0b246f7813f047a37543838ddc843f00bc1648def027e089c4698d03047a37546ee92ad1bc217146f4402f80de04fcc7b88d31a06019403b821f1bce49846f28095005e378c25783d7047a0cbc6ea8ddd1bde4e1c96a82ab0b32377c6e781a90d5100be10f8de700de01dc25e80db005e37b42d8845d0435087e6f6813f043e0e162d69148843f087c6f1813f059a01dcc66822f2116502210fc5b11e3616c403b84cb281104fe4698d031bb637b409f83951bce087c6eb82bb0b621eba10fc3951bce376c09f807100ee122c10f84ad094e37bc6f282bf013a036a10fc48b1bb604fc0388077043e37bc15f93b501b5087e6ed83850786376415683951bce087c4698d0300ca125c049926b25065074368871b0da61d3c0f08427057a183c127837f1bbd125e6ee8ddb0e0a2012245c3c31bb2078415688d31a060e546f3821f1bb604fc03280d9094a13242658deb1bde6374213c0930da21c6c71443c391a6340c11c921e872b376c03b8ded027e12f41e18dd7072a01c498b8dd903c21174274832f1bde55441c282e72ee2098c2138703085b49bcc80442785ce234c6818239283a375418982891bba564c19e43c3857616c4a0443959bda04fc25e845d18ae04e41978def00ee01c498b8dd9056255441c281e105d20af41e18ddf0916124c6f28de109660f5423b87790ef64a0c38d878b283a093c1bf860e827f0e146f68de3027e125c1978def085a0e5427285bb096e234c68183c30916124c6f28de1088a11dc98c84268b770f5c1e98de50d9a37821cac4631bc20f4c4698d0308c637840208de9087e12dc21387710d7a0e5209cc4e5027213a2216d23d1bda125c09f8de311a6340c2dd8de50d9a37842228de31bda04fc24b85bb1bca1b346f083d3065e37bc25b838511a6340c032842724ce1b7c21682eb1bbe374c15c80e70fa91b3623198fa885b378c24b832f1bde12dc6f6813f070a234c6818c5704721b7c1738dd51bbe0a3414491a709d2118c6f48de11b9e0f4c18a81a9085a47349c045bb9bc6125c1978def096e0e141eb85bb084e1da493782eb05ce0ae41318dd903c264022ddc8d32e11125e09f8de3070a01dc6f387bb1bca16ec6ec809b262a375c8d78dcf11a6340c24b91c305661b3224bc19d0352125a2ddcde3070a379c91585bb1bae3fbc6e745bb848e1eec09f8ded00ee539c2dd85f2a4571eec6f28de31bce48ac91ed2af1bad48ae1c288d31a064c143b4926f03c20ab48e193231bde2014c8082bd25d51eee6f18de70952234c6818449043e04fc1c280650f7646bc6ec82eb057a377c40298a125e946be03b9457262d1eee09f8077013a4c546eb8de3070a1eec6f78dcf1fde179c6ec4fef8952234c681821f00ca37741d88ddf100a0c5497a928328391eee25488d31a06112410f838500ca0ad411c8dd51bba0f041d88dd31bbe067c7f78dd925964bd493384270012637c03d46cdb182377a29bd7930f720a7a13fceb91ba504fe06c82e9094a03644698d0300ca003403b82630a6e0bac13f828d1bb2375404981df0472375c6ee91af0762374c6ef80e7033e04fc15786d1254a1c6cc638249314514de06c82eb0787315c1e18ddc892f48ac6ef43858a6e375c2cc8ded070a4c8c6f7859b1bc6125c85886cd1bce55448ce8d4305cd1b366f68385264637bc29b8dd70b36378c2cc8497216237944698d030d9a37847f280d905d51b362598041089e50ec2bc85d8892f10fc29b8dd71bda0e149918def056a117422c8de71bc2125c03b8071262e234c68180411bce087c29b8dd7095a1b3404e80db057a4d1c965807a8d9b4db46f344978992130c6f58de5012a48fa1c2c5371bae16646f688d31a060e1484982e91bde036415182bd0572166c6f18fe51bc2010424b85d92162076a24bcded11a6340c21f845d1bce37a410f84ad25960e563848394870b14dc6eb8ded11a6340c032807705c21eec6f3821f070a125c6f1807108b2378402086cd1bb2024c15681e1247e37ac26480db013202746e88de5094e0f5491e8dcea47f11646f088d31a066374c7f46cd80e201dc21a9316892f14dc6eb82e10f76379c1318ded11a6340c25498fd0d9a376413c84968d9b37ac10f88d31a06019404982ad03c263046ef81ad25090e1629b8dd705c216646f688d31a0617641c28de30b3637bc11c8dd504f246ac26381da870b166429b8dd70f76379c03b90b10d9a13241c284cb1bdd0e166f58de5094e025410f83a111a6340c03282b53182377c34481ad0da21d3411083848d9b01c436680da8f77) (q (ReplayFast.packedGroup 6 0x36de02c83db091e106a6d7c4bb31f536b631b95128e9f1d3c6e3844b088e110c6d7474f8e9e36b4228844d1b6d36b68a184531b591d3e3a79144a223528c88855078d261552a81c2c70465492e1ec924aa9ef15e42eb54f18bfe0d84ad69628a9cf1c8c13b54cd856a088a9efc5d127bd52e630096a2a96f04a42058506a95f4e3c1b15489aa52577c962546f8a521452a1fc22903ed50ee2679796a8731944a19c60311fa5192a0dc3f90a054d469a88664a813159c48a53e78c060e629f1c1bf2dd54f1e2ff8f1ea78b158426d538d89de4d1c2815151a5525baa3a7c74f22a146f62e891bca6af57bc9ab538b8b9a4f729bacc5b09ca1552414d40707da571c3e288290f854dbe32e85149bc30b646f0536d8ac25194bbe905ea50b17c42f582c50c293c969e486188e8b180c3a24df381264a126f8cf251be237ca9b2c4f10a82321c1ed8510a6c73974a565347a33e155299dd85b077d4cbe12f81f6a64b574c8875323840a574ca96531586560cb4163922ea6033f5479981491aed4bfe16f931a8f3755b43cd52eb89de3f74281805d08360f6428a52e987120bec7dc52e384424172965c70b0ea608fc1d2821d2911336e2fa8cdaa5871c2c12052b3946228d4957d7f113ad4a9610492958f3a482cc21857ca523157c31093c70bd94a361f292818c7624920acc06700ca056291fc7db0fc2482c39e875b252e5bac0c19706a47b2e2c4c1922b866e4e62914c7a506793ca68099039062a3ca290fc54f11c20e6447151db8292052c6894da1895236828e0c2f32d2946be27884812fea141a1f1c56907ca17ec66d93f300ae0a0c1f151498b5a522a854c4052e91423676a8d2f211708ec75e4f39896653da792c09f1be23c941358f388537031414d5061935a048c55550278d2e50127f7c4b5084a60f428e4fd386ee0dfc5be4fc98976121a78dc1e120c2092276fc1172b213ae62a28557097a145a736c36f04b26144ad84e3b8bf2567a714c0552a8d37be08981af02f937b607a8deb80aa02aa6f4c5f1053e131ca164de78bee52e26f2c03504c20b14a774dd1840a37441884d558aee0f926a9cd531aaa355c11c8fd29aab08f411b8d549aa73f2c6a9823b1f91378e02880889bc3180ca8495289bbf599c2be4ddd8bf209641b7829e9bb72acc4ec95291569376633282df258d375e32d86749bab10442834dd3837e048cab94dd1a77215fa6e7c4f9087214526dec67d302936e62b884390b8135ae02d805102d1315e62b8c029ab3151c28b4d3da20642a41a48fa89a07192c187cab918063f7408f8c57061e309262bd60d17d525be16c96e092db01e46d3495facc6186a469c033004204aa402c12315491f5604e806f059256fa3ddc09d098a4da210fc21f1c8638b41328e3a8f5f136425143c986da0f223c5cedf0f1639b40a98d3c8f1705340a38d228ef75b542f6474f9b8e113c6dc47458ac24f8a383c06f07291c16a378d588dbf4d8c18446db8bfa1652369c6371e011b3630095828d53047c7bf460f85be42322e2c37d2c4d16ee2fc9803053218049f344978bf209642f8448ba7e60ff4213c0370aee097c1f2c48122710f8e05480f909d50f0e07c80a8870b12ac0d68774865f0b2c9b7427d822605f2113c95f12da0df41bf896e843f087c8528269206d087e1358267204d020e077928080ef185426385f0805f03dc13e9364802311ec006c5f71b89002e00588d31a0600346eb82a705660ab411c8ddb1bbe37646ea8ddd0762087a006c00d1ba6002c05d802f017e234c68180770022377c15498bd1bb6379c75c832e8023002c05d8010801b00bc0808ddb00160aa46ef82a71bae632cc6d400b801a002c0418de3005e031c0628077245237bc6f685ab23550036005800d1bae234cc79400d805e234c681800d1baa0e140418de311a6340c25584ad1bd637bc2de87448107373c01788d3095212dc25a8de7264a37bc0418dea801b079401780c5045e37b4a1985ad278a378a005c00b001a375c008d8af1b9e00bc06e80c511a6340c119921d1baa08f46ed8ded020a04042d88de71ba636846f1400d8016373c01780dd11a6340c032823b0472376c6f68dd51bba041408083b11bce374c0a4819d00221dd435a800d000a48ca008cdcf005e04046e9819d11a6340c0a4809301224704113400d805e037446983e31a05002e6e7802f01ba031c4698d0300ca377c0d4800d1bb604140808de71ba605240058dd7062a08e46f680111ba9002e0068ddb0016377c197c8d31a061ee46ea803f005e373c0808dd3029204146f381a901ba0194bc98dd925ea1ae4c53400d8016234c681823d047600346ea81e51bad09fe062822c801b00bc06288d31a0608ec1168dd68017377c01780c111a6340c006832f1bae0f0c04980951bb237940f6800b1bc25dd46ea827f070b379c08298ce84ff00340498dd903da02546f2802f01825dd46ea827f1bb6234cc64400b8786002c00183131b9e06a401780dd11a6340c1c28ddb020a04046f38dd3089e05249c6807a870b0f0c0488dd10126376400583131b9e06a401788d31a06003403b8385264a374c0a481370dc61d346b543859bda0e149c743c38626373c0d4802f01ba03144698d0300ca49ac933925d07ca09fc1e18ddb1bc208f46f68dd528664e1c6f1859922c90f966e7802f01ba) (ReplayFast.packedGroup 6 0x225c3748f070312397cbad85ea8dd31a247858f710312042ca498e630dba0a1c37490bd0692554a5cdd7830a2e3f0c7d68689044e3f1c3308331112f16f430a46878cfa15645b681b1037a04b444b8fc31f5a3a1c3438689024614f4b428a7a912f19f42ac8b6d2f06145c0d88199025a225c4028ee71e0e0de41bf83490d122b8c7638f0b0cc20cc40f69756912f14f47738e73021e2cb40ba837d220d14f60918a6882e7061c1b783710cfa2e6c0b984790aaa15645b68199036226ec0918ae5025a2e5c7438ee71ce63c1c5a783770dc2437429e4173830e0dc40b989bb037e2e5a0b9cf250cfa225c2ae836f030e151c0bf8b9b06e23e14048817302e22e5c4dd81231d364a5c096873109de140cab686af232655440958f2102b6400c710811501be305c6e98c3324ae0c4c1bb8c769e4b061c1b78b5e98ef0e5c7fa4c3385460aa41cd8ff4982f1a0425784b31ffa403438a919c912f061c1b7854717360dc4340867d0d06536407a889716bd2e7625391d6912f151c14d839b02fe15145cb8897025a31dc005818d1d0d225e0de84ef0a0655b47ee812b023e04545ce88971856196486d976515d219025cecfdd023e13bc28182f306ee2c5c330833128f65db43d28c2b1a064f0a5cdc18715712db662d81d10ab12cd633082bb06612c6e07f98c295d316947f24ae589de467c2814987837a5c8244bc3a70ea61d5490587c71e7511e6340867d0d06316c2ac81af29b1061e1b8836f030e11e433e86a92ee22dfa23cc67d06de061c354946d02de1504643837108f213dcb9d86810d065dc42898f910aaa316c2ac932b237e145c324865d099e467c92f874b07c242c41299701003a11742f680ab0b1e180414b81f9112e305cb5d8f24912f261c44b8f24930f261caea8ac916da2ba493d4987940a2b1c93d8b6a8d53566c7ee4187966a0dc41b784790d5219844c38b1b0cba2e740c38b9b165e555c5724b9d966a0dc41b784790d5219844c38b1b0cba45120c3d6b130e613dc0c38b631696140cb0783ed280e2d820c3c927252e3dd439481872eed249e0c8818b124d2cd61b8836f08f21aa43308987163619245608b67173e2c74b5883772542064478a4b1b98662cd455f8b65173a2c6cb58923f0a723cac7ee816f023e48d2906ca63251e29428a2cabd14da555c52d498786de2d44354866108f219746058c09180e555c58446a98d52261c6054c77824626c24c3c6a909ee6054298837106de261c4e184f7202e047c4699145022a14545cf8ac116ce4a5c905875317e20e9c6c8837506ee5bb4bcd8b1c930f0dc41b79815241a1aa47ee85c7023e261c5cf8ac106de2d9c58e929706ee1ca490592790ea60d343ebc187074d1aa627b98150a62483423c837106de1aa43eb8b9d202e047c2e38539157e2d9491f8b1b130e5ea44e04987a02e13dc281805d07b65cec34097050cfa15dcba747d788f23022354cc770c960dc41b78b2f14fe1f5c5c286a91fb91f5e1b88c7706de6054340867d170a2cbc27b85310a72483480b8503023e0f6c3eb97530846261cc32843717324db45cd498796ee5d9c28d89868faf29fc1798ae506160dfc3eb872898ef13dcc0a85310a720dc41b792bd18ee599a95ec4f7302a14c429c981f296a0de417992bd0fb61f84905875b0616060c1d3581f86de60549068481169560561b7816f2fbe14e40999815303e0dc41b7985b30ae405c5c2585ba02e2a9ac2bd857257b52d495e9712b0af405c5a8581f86de5f7c0999017181560561b797df026611e480b8c08afbf13dc28957dd9ed20a5abdcc0e101415dae340976aaf5f0ddc1a6447988f25eb632c970989ee1504289447986de11e433e8bd90cb213dc1d68fdd0f4a5c24bb297f525d6130c21b8fe488f3196433e84790cdd5e76bd68b8488f30dbc23c56638c7a4c5223cd79d08f211f432c84f70d025d2c2a5892530e2598aba5c4f72e955e7623c86590cfa4dc4bce87a4af5b0de45a857a9837e3dd2b25c63d05fe592abcec4f709025e7428a57a186f25182bcec6831fca117424d579b8d0255d419856af8972544a0ebc4f72ab25abc0eb5151a2a24802bbec12312e95d2eba5852ea47f0be491f9548aee311f464385410aaa1364ba5576baaea0cb2bb3c4f71fba5d3cbec97f52a7642c2bb2c6590a295d4e27b9726ae1f0acc1579058912f0de41be88972e1d5d3e27b973b1fba566c2e395d8ae9713dc28857338c721452b84d86509ee19641d68fdd0f4a1004bfa85cd0a225bb428a56fb86360e5a8fad1f529695bde0c196eaad2b0de49ac566794da29fca5a8ac095af5e7c0bd455ba8da15043a5855a940b281456b56638b5e1452acdd46d0a82566ab01c1330e96155aaecc127025200da007c0ef001d574e0a5988ea5e3067497855a98c8e56a223ec47d30ad571611e97deab7f024cbee54b3895e52caad8c6972b89375e19b8dd68fb312a43ec4db98cba36e2ad6c0fd2bb156562b997b8ab23037cbd0523b857a48eaabec1472ed555ce0379764a26b17d489a4e01811e3802ab6c4ef2fa5554607c981eaa9701b4ba754df8882537aaa3c1472ded54ee17e9602a8271a5ca095513a1c24e12a88c5eb0be2132ca9d44e388ae138aa84c0f5015547fe02d91fea9470aec9b55145825604b402e8f5aa28708c41178313054649626e3c1612e95)))) (q (q (ReplayFast.packedGroup 6 0x316c0a0818706e2145c8df847919aa069e87a90e9034e3d2a000c1730cfa005cbe3932b0ab2316c0b7818706de0dc41018517237e14ec25e847927ea0e6c16380008a774cac28b84bd27ea1a0c8df84750be10a1e85c8f3d034f069c3ea420382e619f400b85590282061c13182032eb60a1c149853b034a1c544bf879121721f5479e497fa0a63cb43eac4b121c247a23c8c14103be092438b925d047a47a46a281631ea51c56859904f1ece077cc4891e88a7744fc89b81a7096214ec3c8925d23d23d62101c1730cfa005cbe3932b18b605040c38203227e069c7ac8517237e47a423c86e5226e1e4c113c4b10a75080e0b9867d002e5f1c2ac8c5b0282089c07182030e2a3d4c15497510962448a38ac2030cfa05cc00b97c72656316c0c38517237e446c23cc67d0d061c52101c0e30552069416681730cfa005cbe3932b0ab2316c0a081870d06057c0b18517237e12f41018479067e424438ad26107c246a4ab782530bda184c10d44799b9608ec84d420381c60aa40d282cd2ae60a5c0f2975725da080c19f81891e0d0cfe04884b10d9e5d440328d4484073d9c1019750844f0aa40a08e5f1c92058c6fc8d1301d25d4425884b90476396473187d51c65005e23c80171c9205cc2a880170cfa1c540b5401788f2154400b82271c420a4c1478fcf047a3fa2113c1730a8e11e400b814106de0dc4131819b01ce089c6fc91e90dba497493786fb03820cfc720827b051238e471581df047209247198e4f05760e6a19fc23d074638ac72792d5047638ca113c55102e6005c03985470a8a059403282270282061c1b783710cfa1a0c04b975b050e0a4c1478e29311a554407c93cb004a042406d897f067e30cc1cb82c72456531cbf14c3380ca02447ac9137215a411c89691e907aa077c01f8efc92ff0244851903521d243647a581df313247a219fc0e703360e8c0e0823d0df63cb492e91e8802f05cc2a88479002e047c2a881730cfa059419f87159ab64f2ca0c40178282061c38a91e92396005c4bf81611a260a1c1498d8903be35ba4bfc00b050e0a4c76381df1d59005e38a810f00ce024400b816112fd005e689975b052655446df8d6f002e36c24bfc09102de4e44bad82932aa23bec75680171ddd11e62a8817304c64e540c284788e2b39cc0b08d4488f315440a08f2123d21b74360847902c21eb46ae4687a3ca621a23cc09f067f05bc9c8429b8cc24914c4e422782e60dbc1b88263075a19f49c685511fba04cc11381611f4e0eb47ee867d271a154411381612aa2392433e8fdd02c24e342a89394844f5544277868102d60a6c11384ef00e214348ce83d9067e15bc320433f82d6049c0a096fb08f2576490a81f5067d11e6016809b060a0c7419fc33f1bf2393c71c8f1b1c650cfe19f81851e410cfe0c28ff51fbe3c6c7ec429b82d604cc09384ef053614348ce83d900e20cfc23c802d060a3f1418e94c12e8111e609386812bb247fcbd3433f8bca3f1214dc4ef044f5d94bec833c82e7061c1b783710d0219f413182272ada3f741d6812b1b86234c018802b022a044c0b98f13053655443438e0d03263e1214dc067075a55b427785550aba3f042a3854505364fb4738839b26d6037407d8e0d1f5a3e8c6a782a9035200ec5ce8fbb285636448eb94fd09523f1c7da8715087905ce1138fdd2ada04ac08a802b0062234c6e1818706e219f4131847905361a1c2aa85470a8a4dac9f680fb02e60cfc2f2c4ef2b5216949b7433f8aaa15147ee956d025600c41d684ef1fca5d94a3d8661067e08d4b7a417386e2098c0c382271fba370c23c829b0cfa05ccab6812b0d0e15542a285471ce20dbc1cd8c170062234c01593ed01f64dac08a83ad09de17944bf8c33285636445cd843d1a8245048b390f71cc237348b582a9007653f25cdc56f2b5125fe30a8b9b26dd179606e868308ea25fc72d86150bca56a24bfce6112fe182c8b54c33a1d2458c30b915a92ff25fc60bc1a503463d625cdc6810e2a18524bfcdcd00ca00ec5ce91668d0f466457244799fba55b40958115021200ac1d684ef0d0219f42ac855d0a8e464c8ca955108f214348ce96b90e2a159c92584d505461a1c79090031aba388403381a3182e4f6a343c091030a066c6fc8e591cc6344c8ed84b301ce48ca23cc3ad0aba5544277976528f6198419f9396844f0dbc0c382270a8e05fc09683710cfa1a0c23c96db07363da40e882cb0aba4e44bad85ee88f30dbc0c382270a8e05fc2a2812d02e60dc4340867d0d06098c23c855d29b2037407d80f502024e844bf8ed51a5e1a1c845497f8a7a0de453e88978246260a29ec53d2efa252a343c6811d0e39cc76a8f031a5e002c0d28067055200eca7e91d70f5a3c2c25486c31de649744bf990888f30dbc0c3817f025a1a0c8cc9391012e5d6c1438293051e03e423c80db0d0e0b242f746e99f0a3c4c7dd8fa31f8e050cae646878d0e1ba47c58fa3046e3e4a374c1831f9e3fa411b8fd88d0f3ab476a82371d7911e6096806d00de514c8464227825a05cc0c3836f06e219f423c85550ab22db414d80d703621a1c5cd8091044e3d649d08067021e47a4bad8287052655448e59137215a411c89681df002d089e1b8836f02e611e433e85550ab20a6c5b680d70362061c3438b9b237e5e0c28b812d0d06089c18986610662) (q (ReplayFast.packedGroup 6 0x2d3a3c7c033004204c229dd56d075a049c7a8853a8e2b1c545ac957b14d51c5653a97f116d509361b8834504990a6e140836f06e211e41b8824d0536072c1a2429b86e20a1c1b781870a8a0a040e880db05122d3a149c5d728b90a1e1b781870cfa15545728b4e850309341b8867d0a8e5f1c1a2424d8cfa09342a385592f061e3a126c2870cc20dbc1b886812d520934277956d1fba0eb4469853b2da25324bb59314849b19f41b8828700022db41b7818702fe1a043418263025a14f473e829b1a460194149855d1dba536407584532db603d40808ed900163b2c0d282a900762e7476d871505023b0c12687170d721e2c03d47159d960a5c2f386171dc50a4e1b7853d025a1544748818500160a4c1478ea7047a3b2a14dc12d06de061c0bf853d1cfa0a6c38a804d0016061474847158cfa157407f924085371a0434180fb29b10a1e330836f06e21a046de88ab0e2a080c3c8863f05fe5e0c28a8a830a8a0a1c06d829b02d1080e00c802500da080a541c16702d625fe0278130915719f40e5855d01fe05aa3c8cfb92d8a0b1c1cd47158cc213bcab68fdd075a51f4093853b29f2598a29dd4030e2a5b4200bc7910cfa1a041b8836f030e005c29d8fdd023e2cb41798b950fab340c9504793adda53223c8c371030e29f238ac3d92fb11796b5c91fe8a770eb47ee956d09de196486d95452eca11641ec85132dda17342d285e525d65ae4095922b02be0c142ae81f5232644e219fc65921b655141df845d043616c4c03833a854f184c6e24249a8ca2a0a0b9c36f030e2d3a00bc18706e22e0a000c18706de0dc433e868302e636f400085550aba15140e5801708f2092429d82a716560a26065956d1fba0eb4bec815f07b20a22153c68306e20dbc0c381731b7a000433e85550aba15140e58017245611e4124853b0a7205fc0a082a7172e48f49ac920906ea18049f8825330060cfa374d1a907ce145229dce7101b61eec24f88e688f31984037807101a214541cd9476849305cc6de80010cfa15542a2855d037a005c915824906e20dbc0c3817f054e30048a88c02867f175cb69429b85360084218808685370dbc1b8829b1ad601fc02696ed04560c9c91d97dc854f19840e5956d1fba0eb4a3e97d902be0f6414d839b01b60c9c04d976d2da509260b980170cfa48ac33080010aba072c2aa85451b7a0dbc1b88249023e057cb5482872ada0eb4bec83d905360e6c06d832b108e22acb1188ae8537032c144d6d105350a1e1b8836f02be5aa4143923b07363da416396c505fe6234a568296850f057c3409725064e5b24ab98131311a52b400d94a3052d09260c3836f044f3f745a7401782e619f4000855d037a15542a2853906de061c6de817f02820dc43408263072e005c86d954502be058c7ee822704922d546428ad0849314e41248287161a0ddc7d6913b1eb236ac8f480eb007a472c35d944500f66064898843f225a142c7f283d90b9a16bc983841c850f0de4b758fad22763d646d587530ea202440868c1701d61cf48c086910d1e12b4311923305620d2a124cee706f20ddc58b422782fe2cac5cb8ae306fe3eb489d8dab06fe194c17c91ef0d1e043c0d191e90fb61f748e5873d0e6e1aeca22834b062e60648988247055a08e4896839f15d24bb49899045034f017c2c591de802f19f41cb855d037a155429c8017044e2b2c53191bb166e0bc432781a726b1089e5698c8514ea2dbc17895690c9e4f0c08f8248802f06f400b822706ee55a487c8c2a844f005c1138b1684933f74c374227ad2a2c5200bc01715da2bac528864b26b20bcc0d3d3c3023e3f74b5e4017802e057c7ee8b9723062e2a00bd10106fe2e5a000c36f030e05cc6de817f00023e9c00b827b06de061c0b98dbd02fe00047cd828906e2098c1138313049248ec0d342499e263e2c0ef81411f0a4b340ce8fad027a0abc36e926f0495089e1b7818702e636f40bf8001002e0a3c144810506e219f41cb81a70ab215149c881612e8201bc15d93cc834f00040b9836f030e36f40bf801704f63e6c7d682af051e3804706810502820dc4726815f02c64cac7e18e871e26145c8df8e451a9e606c033847901be49740d38fba840704c40b4401786de061c0b98dbd02fe000400b8f130cfa0c4c7d181410d02098c7d3824904060a1c6a7823d1f160a541138e0d035204f436e86c10f59089e1138fa6850f05040b181611f0a3a1c076810b2575092615482a71f5a0c7c7c9420386de061c0b98dbd02fe000433e82031a9e058c0b085591f0a5bbc743818f1f5a3834bad83cd0dd1080e1b7818702e636f40bf8001002e3e8c0748203044f3eb418f823b1f25080e1b7818702e636f40bf8001002e3c4c0338661062605041b8837503525bbc09e81cb1c9a49749958fc30a2e5e0c8df84bd066211e4ab98fbb1f3612c497a401782e60dbc0c38dbd02fe00047d180171f4d069e258926a802f0dc433e9229002e353c0b18db502c201349c84017847a08ec7c58f93050254c416498032a390006101800102e619f400b97c72656316c0a0818706e2098c28b91bf097a11e40d3827b051e0a2417582a30492089c22f919b1a864dd2124c715226d089e0b78e45050e25fc0ef822723d23db46fc8d4501be0cfa113c6dd0dca49bc3c98249044e44fa101c00102e619f400b97c72656) (ReplayFast.packedGroup 6 0x5e4c9c7865f2885047627f811c9b131184c6c85b1006a486c062822e9ae7026ca9e4d6b81224a1a1aec1b506ba61c2274c0c301ae13a26aec561040a15fa6a8c5750aee57626a7c36d06c51e4e3c991be84ff09fc0434d4580da013cbfb4d43840259ca6a0c053083d34f6b2f800a9a4b0e5cb1490b49a4747348f44d1381260a949354cd5820a13a263bd4b326325d8a62dd2a3048930ce12c9582982f4bdcab24b9d893e538c24d4b6f840a5814a5349b3898e50aa0c3c481001905ceb07863b122900060c3800102e626cc60e4aebaa3210142ee49b3936600040c3836f0d0219f45758bfa96af15849914aeb8f4a2dbc915865909de0eb4bb28aeb2d7e2d5a5b7c4ef1fba0eb4bb28aeb11a62d5e22c96ec87070ddc1c18e1895d71964bc549b382e600040c389b318391cee1bb873b2f5d26ce000818706e22e3c33e93710002061c1b78ab11366048c5ab8bc1252e01e43978aeb0e1e30641028ae896db526418849b3800219f41b78187156226cc91587a50b9a2d5c5878c1906ee1f52575c67d2ea92ba616f8244924f5c046fb47d585be5782158c4ef0a065f6456c97d482e7249c15882f302e6061c3ea4a8382ce2a0c01884fb022a4cd4b794ad987b25bb2539c4ef1fba5f64aec83d90a05261eb718b44924f061c0008ab0915f5b4401b8577280522ae2e794ca900b1774a8c471581ca2e72216c12312e10ac60c3836f00022d5a143c40519b509368c985ea82e7047c00081871fba2fea00bc33d02cd00060c38017050e10b40b983770002047c7ee824d0562093408f8fdd100a1c543e29298900b2abc1bb82b1915e1cf4158834c8e6f131c24342b185f2193c8fc8183100a5a1464296af2735093608f8fdd18010006216801702e60ddc17c836f0002093414381870e6e2adc18587292416460439a92790ea645cc1a695411856194c7ba8ad92a923fe496084b90562052cb734737885a005c0b981870cfa1cdc45548af8cfa1d4c3ed83a7130e52d2455c64f06ee3c5433281bd0f8615648c08539296a2ae239bc2f9044f0c2c39987cf253105ce216818706de19f41438017044e1cdc0b98b5f09de0eb49a3853906fa51aa453c5450ab11cde5b78a730e5a47c40de87290ab24604b48422786de061c08f8226885b005c126836f030e0a1c5698b17085a14e452c873723ea2c52216c67d0ab206f42168737823e3f74583442d9eea2962143c24d030e0a1c58b8287002e061c2168ab906ee1c543a991fa8e2b0be4905830b023e3f74601442d9e4a0a1e86d8659049a005c0c3836f06e21a0433e82630e2a14e42aa8559271a0a1c28b81bd0282117428984f904361734453837d074e1d4c3aa87510e7a1cdc8c0958f169e194c1be82f90d9245cc947831903c247a421686dc914f2d3cb7587532416295c949820516151c561b7824d21b61964340867d0e2a13bc7ee83ad271a145422c96bf0a8a3f941cf85af022a0c140fa98028e2b005cb568714913f11442218d288e2b0dbc1268017030e1c545a78a59252e482c423c7530a751c56568892714b11a462a38f90869334940a68e6e851339940a882818296345a126c24d0cc200040c3836f06e219f414081411b7a05fc3488fdd075a51f49c697d907b2151438a8d73233a10f42ae843f1b22116c14481cb02be14746f5839b01b60c9c3c386fd005a026c92886bb0692383cac88d508693641c7ae83491e7d1c56140867d0d224e342a297d9075a0f647ee81270cc251f4ab684ef06de061c6de817f245609341b886810d0610dca9d80372dfa026c05f80cb1cb60e6cbcd863d0e2a1544272960d300a0c748cd816a8e2b19f42ae815f064e63b469e4691850219f4915824d002e061c34887150a7214ec3a89181296a300238ac24d002e1a441bc82810cfa48ac0c38559037a1c5460047f387365cd23c8c3790e2b0e9c954929c8d23061c601429b845e4e3c15d82968503093400b8001030e0a0414d869118051ba64d88123155d1a460c38001002e0934140829b0d22602c374853906f2483c3f0875b03225baa374c3710cfa1ba2348c24d002e0dc40c3800105020a6c33e86910a721ba62ac8b6d03625e0cc4046918dd21a444a846e9a3ea5ea44d7429b8cc21a0433e84ef2ada3f741d6811f02565b24a3d85130a721514574829b0dd247d44dc8f75037a05540a5855d232a351a374c9530d230de40df8ab71df2483a14dcab91fba047c94b87330f9e30ac681866485031a0433e82812ada3f7414d834b805604aa140c1871806061c126801706f2269c14080170cfa1a041b882870a7209341bc834b0a770b7c960434b8ea61d4439e91810d221a3c30086230696091cc014281850211e616f8dd285035184555424d830e0dbc340867d049a48ac140829b169d0a1e2aa82870ab10cfe1f090b129e6600a14dd22b21b61984277956d1fba0eb4a3e85132eca234c22c85452da216ba143ce4d2f06145c5b681b1067d0a0600b836f0d021a0c04d801b0056027405f80c90196033442387f30256536409181bf115e229c72d8e9e849b061c1b7889f030e0dbc5ae824d06e20dbc140828708f219f414d855d0a8a14ec0b280ff01b619f42ae80ff0cc2061c34182530e2a5c042f8975b0dd20a5c9e593328e2b1a0431e94c90ade510229dc36f049a0dc41408479023e061c1b787150a76))) (q (ReplayFast.packedGroup 6 0x2fc704803109f609fcb6895751c47621463a4e09846a058404380c70a1203fc6c480c3017e50640b185bf00da00dc0f78e090a26388c2a095750cfe128c5ec4e23aaea05f462ccc5918e938260f685b70b7a36c627b9344846b116c1ec8db11c12425c21e90b12686036411a81f10be53826711845b00a6362405d806d07b237ec2df85bd302213bc7048127242a3e5401b4e2388b65d12704cfdd1bf7107420c85fb299536c6029845b010e0f6422d8053302201b405f80c72da210f411485b710ad02ee036805103ca625c05d808704fe02fc06293871b6236242db839507b25b626dad00b1cc2063c7844db183ca014405d827f010e02fcc4b806d1a6104f61e9916530460fca08dc11b027936ae04780951c11149e29384c507cd1d863b0927c8dc34734ae940bb83ca02ecb6a938f00a21b82698c6610a2a532431f88569977129c26892b701412e8e8bc85068f730f4c3dc4857ac9a5b6205dc1e500a2490c05d47b980d612dc93447afabb2141a377c67b0ab913fe32084fd89fe13f22f2d33509f2562227ec4fd006d16d68938617219102ee05d81e5072b014410b85672f310c8e2ff87ae826f102410b410f833a052c09b40bb88ce01440f282170176043c1918099012e39d478b81891bf50c8e19182c92a620794028989700da4facb6a85b52d910c8e028989703ca01b41918ba3045e032c10b85872d950c8e0f2951d08b6014410b858729d9043e05d845b233610fc0f28323021e5e4c3dc822d2f224874a8e82c902820e547ff932d222d0e562cc80670dde12a42f2842b24ce215c7648ed7072a3ba242bd81b1fee4cb488146ef9e0a44f48b4981b023712dc3b0410f8176116c8cd843f00a2625c0f2806d0626046c782916722a6051ca4982170dca163420287712ec6457404e96fd2c96043a08dc1e500a2046c9c796d50dc3560c10b439581e262e208dc43f0b320e5408d85e58dca1dc442b411b974616d4189832301760144c4b81e500da1b842f2935b0282085ca49811b1d11179674e900b0216051c09d4395974616d411583230176116c028989703ca01b47ff91551dee03ec996821707f6163420283950be2027426384872c9636d208dc3fb01324fac08d96e4872b0fec0a3865f0136179cb2593eb2dca453c195811b094e3b447db8f732a26455a191c0bb08b6466c21f83950dde0c4c191938f0b3217943e086e50ee232ec0c78e5505064a2a65dc59910ad17967848ef709521d84ae94323887e466c22d83950dde06f405d85e50646478499f816686474a2421f919b08b60e5437785e5270e197c2cc831301de06740de80bb00a201b471c858d197649040a0816725aa390408587c10dca1dc41918857215e44cc8a784a72e1932ee0798081053a19f41b8866f068a392c647c18f1dc12e8e32f80bb08b601446988e330b824cdc2ff863b0ae232ea2f2c43f2336116c1ca86ef062603bc0ce80bb00a201b406282a305920b1c15d92411c4639040a083230bca042c8b0915521764504257970c8ddf03bc0ce806703ca5e4c3dc822d243a547415182c90b32388c2f29155217645048b584a901266284c3d45e581de0674033800f215e44cc8ac8093074612b491c94d6872b067405d845b2336079478291530286042c1ca97930f7208b485b90f305460b2404980ed246612dc8b44395a33610fc22d915301763c149c486e50ee25d8c8ae805100da0c8e0f296fd05fe625c10b8405021f36ac6d895828177466c3778e4f072a02ec0158033022e0c8c08785e502c244822f2c11705fe07940289241018a39649c3432380a2625c0f2806d0282052c9209125018a39443d59387064617f42f2410f8176044c37783951c9e116c21f81e500a2043c7db81851caa03cc6f58405042d043e084819d062604dc372877101de044c0f284a9320a4e3c5d19142817701b40f29775072a393c18986ef08b6466c21f80511cbe49040a08e490132032c9c385990176454c8ae84af1cdd02ee05d808d013201449208141191e0e5472783130dde116c077810f222d02ee06593870b32025c04c8051248205041ca8e4f06261bbc22d843f0176398c737c42b0eda472cae992471f89398e72a81851f6d043e0ce84a9001e49640878fc49c47388c8714e5f80a207940368e62872b0e5472f4e63817e392272fcf4d22be3d5272cd3a5042d0e561ca8f5d25aa3d521cac6ef07460aa40cf80ed1c9e116c8cd8051312e07940368f6b1ec612a40358f551cb23944647938706460c742b380bf2d720e5272cc051018a0b049208f3f0282024c91b4e4f88b60794036951d22fa4cd2711d0f3001e43da377cfbf0dde05847f846ef88b63efc7ff919b201212a4028989703ca01b48f0979124824dcc7f58313017e031406e8e23270e023c724810905fe044c08b8f231f0e1bbc0d1900f0556495a724d3eb042d38ce7198e389c8b014410b4e419dd23c247828ef71dae0aa40074e3980a24ce2719cd3108b64f4a2f2d4cb0ace1792715c55d03661552710c5691c330a9c9424e0fa95a621c2ca4e0d892e131c77f4df980ae085a6e9c2cd30e9372e0e581069b870784156824a834b17e42bb82570bd9066e0cd81a3033a06a47bd419b9b86066c0d28f1c9b873c3c7864dbf86de09649184db580de00dc117822d09fe4e926d8c4c72daa50ac27f86ee9b57) (q (ReplayFast.packedGroup 6 0x1bca64918510dd0bd6324806f06ea601c101c63f0405018e324854f116601c4037884b00c6081446d82f50cbe159c2e582df0c020bdc1ba980705f622541bc88e285ef257c45942f581a6192419b88e11096018c2ee854f040a236c0fe881f0bfa07e4459806f00da5714bf694cb0c7a18d446e83310c9a581a031c0d30c92212c19b88e10a9e0c4c00c8027109a214c46e95c70c9a1f143e5879d24161e8418492930c4e0bbc17a82f7112a238c0319519042221942ce885f0b3d21963008c3290bf153c46e806f0b36487c3f2c375225d018e2a7884b0fca01c4037806d00c6006401388db042e35748268d71203a3cbc02083d31cb21a7c36e976090a7153c32f944d2fe2236a426c8b301a61924425833711c201c42ee82df0cbe1cb4184920b259618fc9b7472d80de0bbc31197168c9319242a788791166153c99585392d5a238a324c85f03f21924459872d05be214caf1890a8e5b1cb4069884d00e201b49eb485f81a20304175885f00de01b4a2e485f8e5a034c426c5d306791cb639688a11b222132113c2f1044d2136396806d02ca047c324807110be0fb423684cf11660b7c30f87b5241647c4426485f91d61cb4069833d10be171c349855d099e2194a6188ec90cb22cc3ce87b505be187a396c0d302be3f7432488b3037a050416f83a90eaa1f1c94c890510be1cb4481485f8ba224aa400c5ff05411cb600c80250262034406082eb0a9e01bc39682211d611cb6037806d04423cc46ba9063021600f429187870dfa494435d927d0e0b02cc03d46ed8dda5642324c5c700e2145c2a08880840701c4b9340d390be034c3828203101620041d694bf30ca0fb44918808840701c410197d90e5a080c432885f1c22047c0389865075a51eca5f83ed0c924a841788885280e222a432c85f30ca0eb4a5f886507da501c434472d80da05ac70880d310d606f408f88b3119e24ec396888c9cb3166cb51470580da1c1406780c12615395631f97329c9f04bc3c5485f90be01c4bec8e4f0ff601b43c594671c9f080c42f8e4980e25f62447c06d111d217e036885f111f05ac38287fa90bf153c43c88b300da06f442f87fb0f16047c42591f124161d4c1d3837d11c5217e2a7887900da05a408f80d311c2193ca69884a81a701bc0698dad10be57acb5440d3911e034c4598e490a9e393cac787df0d5a59c2727c07100de180430195a711b939260699598911f034cadd4875a906519a069c0d101820bac45980cf00de0e7444787d30ba20344069861501820bac724888b0c0621d48664e4991660344067839d01820bac1be8e48911f223c16f8f409c930b7c85f492b80e201bc32b9472919f01bcb8c96a8919b01bc036944e916722cc46748cb9bce18ec7d748b3916601c499594c90a7251e4724892a918f08f46c048b3916601c499594c90a72392446690db0d264dc42e988cb2872231a724ce472b16232a723c07100de52e4ac64e4184be0da271cc2591f660d9c31e82fb0372433c77f4e3389e245fa70fc64106c25ed2708c06d02d138262f585f1058a5ed26fec5d3081219bc33d90d29a8b1914b1095789483191cb5c850123fd16fe2b681e50b2116de00083248a23013c043427f948261120f7c1ef1ced08b61168189030a3a62116c00b0306387a10fc0992ac507be708818f030637f20e1c1ef0456087c07e978f05d2021c00d804f0a2201b421d974d0386059a10fc1ef04560c4ca0c85110b7a3624036821f045a03ec7df81b1010e006c06d84a5097a132413f45938cf2155213fd12b2196392c7708f5504fe44a4155808f021606ac92b422d83de08a428885b70b7e36242c98cd90459164e288816684ff09fc72380f11c7909fe07180e5218d087e10f85bf0b6e14440f782291f7218cc1168166846b392c0c78ff0845b013c6a280bf010d087e0f7822b0a2201b407d8087003610ec9b4973483df14442de8d892b5a087c0f783c7039a464470441ef8a2216dc163822d003e00c40f780872b5203ec0988166843f56b4a0c8d8901765e4c11a8511043e0a5c2c9827f009e432c28482df14153826890912b0c2e432a2c9cd890b2661fc2de97930b6e16fc6d892148b27036406394468a2316dc2de8e09003e14442c99793045a03646d84c598d2e15622c9c16106660cdc62c9419017608d46c485932f1e0a5c10f8509256531662888e0900fa50642de823518b21a0c6e284c31c6655cc2518dbd09d131662888e09003e01f4199822b249a50640b181610b7a02ec11a8d890b26142462c867b1c720b946e28e330946133c7208e491c9e07f41008a809c9f0b6c98e8e43031e3b5a724cfd11d5e063c7164e41866e4aca71cc67b28323902719c4c32fc93166318868518b217e48c74c598c621a1431f83650a52156428485f717b11446704801d003e36242888e3318b25e4c18e95749c6716fc341867d0cde55d418e8305280a0cf262cc5111c12007c92681630b7e3624719867b2aea19bc18e95ad30651446704801f249a01f400e801b2832058c0b08d8900da1a043198e390a220d8c0c08c588a23506434086330cfe382400f924d003a16f4bc983331c92463c1b28dc52a9a1442724c6810cfe390605d978f054138e631986810cfe38cc1608e392e5214bcb85953e9c73130cc1495729c6716dc2de85ec9c1305846c4806d010e) (ReplayFast.packedGroup 6 0x641a08e4e804f171c01486970c8e0a4c0cd8141004601bc0368341004e2334c3c94c50772223a149c0231c9223520cdc19b004623520cdc5c7004600a40cd829305ca0ccc32795ba85cb00a41498fdd0666047c2a7884b29a621e20cdc0230ff5034e17d83890661034611b8c4081830884a7440278032009c0608210819f17e42f640238046171a060c02906e200640138e1d215501c61b890a0804701c401180cf0182223401483710d2e009400c8341107e0bdc09886472fe21a142fe88848183033c01180290666034c060880710165fc43f540c18046033c014833301a20064012812b00da066c06084731cce34741e081491d15066e7ee940c818300640148333004a04ac060806f00da066c05585ff23aa30e411c8c6a833717e4014837100de475415086330c5a4b62069d8630051033e06780d18046009c00c8e1d0052618410b40cf80e2033c14987ef00da009400c812b0f15033e466806d00de0a4c014802500320c9c1db8389025651a440587f10fd62034bff929f100e4014a29402381a20304037806d05d223e4a2788f900e2008c06780d101820ba4014806d004a006441b94ab111a0b641998f271aca04ac069880a819f01b406880c105d200a4067940b03365fcc41f82e506663c9c6b287eb028a1aaa0cdd40b005201b40128019110a0b641998f271aca04ac40380d3828a11ca067c8112fe220ba011c06f00da034406082e911f2008c00c80a900e200a434b843f004e19144558685280a23641de83ab04c2354c0cd80d3019e20da069c029074201b46848df101a6039c95d81c1000a247a067c029102a204441988190666193417987e702464a82011c0d101820ba401480250032009c0118211019e0734095872d08e6048ca29880b200a5fc4403472d804607f4a2885fb104111ce037806d1d42347411d8ea4819f01bc03680d101820ba4013801904221cb434180a900e200a434b83cb1aa60644067833308e5033e01480cf00de01b40128019068204ac1c4800b02f6341c746823903dd0bdea078028804700a401182f7023e503c06880c105d201bc0368019004e1fac10882e52c16354a011c029039a1aac01194528e5b01bc0368019004e513c9af96ce8d57034406082e900de01b40128019004e0844172812b0cd73ac469082391d490bde34180d101820ba403880290d2e0f3c17b8473a79621f217bc0d101820ba4014806d004a0064199812b0fd60b94b058e8e85cb0b64408407180e20c4c1728539068256c401442e580e20c4c014869706820734a0793cb023e23c494c87c50f86482c8c082e523e221ba172c64f0052562c907868b06ea0dfc30091f110d2210c1b6927f27820f2a038c2930cd60b94995880d0a72562c17b8808804700a434b80d1019e01c40368023282a6194a5f855108e519ae149880b05cb0064036878b004a04ac149c02900da07340b5420380de51fc75e40d380da37c40a48d088053034c0144063acde3b52014c06300da00a46b7820328ae3652014c0290476515c335402980c600a4068806f2902406c95c820320c50a2669c82371a6d018e0319449051108560a9814d1cd5034e01382150032085c17280630d56034a144c21505ca00a403180d300da009c3a8872d05120a4a3a8d457005201bc0368d5329a205540a5948d046e34e2396ce510d57174c1a24215a8ae018c06780c103a201b410a802911660b7ca688d56842b00a40698025042a1aac0a281490e5a19ac76a91c51fd11cb62a794908d5701bc824421591660b7c014814d02aa085478c466b805201bc335814d206a08e4831466b80de3c9c11c8f3085eb3f446af82391fb50b96037806d01a20304175802900c6034c45982df068a0854a1888752c150856031944880530344060806f00da006401386ab00520bac172945d0bf20852172c2f500c61fec45985d110120b941ba946110190b9601485f905c90c6e83382391b3100a603187fb0d560bd418d837500520b9617a80630d56201c06987fb11660344060807100de01b400c80270fce0b9410a82d704025174808866b0ba25d7ca2c431b85ea018c355880701a61fec45980d1018201bc0368019004e1cb43f382e5042a0b5c100945d202240ac33585d110125164887831b0f3a4b2a396c2f500c61aac3fd80298c8601c4000932b2906196428a94710d2646948c480288d571aac069806328e20d12355c0630ff60bd4324c5d321b516762a093f885ef01c499594c90a72391a17ac063068a034a149c06d1cca34d40a38d1a840701bc036823d046e3602031c0270032034c3248063042e0bd419b80d1018201bc03682eb0525018e32486610c9222cc03782df00c6482c3a9820280c70bdc03182f501a6192419b8937116601bc177833106ea518449d40639166018c0698649066e0bdc43582f5126e01bc03683090616586c0fc811f106e05942fe81bd292e1d448c0859d06620dd4ab2893a8b3b18f42ca840912090bde17a8649116601b417b886905be1cb42ce87c50f9e1d6ca4b81bd24164afa2ced29d12710bde45982df2b8e1f3c3ad864900de080e1d2837504060cc217ac0630c92197c17a85cf28990bd6069864905ea0cdc45982f7125e0b7c355864b12650bde45982df01a6192417a833711660bdc4358205074a4a543a942f785ea1924bf8865f00e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21beb15886e87df0fbc2b1857a9d8f260c28d8b729d8710e4b5a49b18a3626c244ad39d11293abe16d92c09d4f3a1cb21963e85db19ec33e829885170a2c1764e9f8d2e4aaa74ec4f70a82572274dd8651b222fb274cc1cd02d9381e282941b11b114ce0bb8e070a6618fcb854e0782ee14d26ffd7d11bfe381c7bb4e91960652a454e4e8f89f21452744c5290a2d3a1e32e93e09cfb15049c64dd39ba60a6212ac66304a935166a290169cef17fcbeb4e1ba9aa386a73ac5671cc539ce46c8fdc912b13dc44a4e718a3626aa737c3ff30b139669c78e589cd713ec7084e5188023942731c40f30b139864058c849cbf3e442a881649cb7161c42b4e59845e0aec14c43b587560ed2728c567082a0e4a727c6450ad25b22724ca6d06f229fa3bdd38f0ef5391e06280aa9c7319f4a574e118cc25cda4dfc1bf137d374eadc829c9ae710546b1c84d2805165e6f197450b2d35762b587929aaf0aecbe04afba02e2bec7ad4d53a71e4e1c14c4d51afa604aa6a2c4f12fe934e606180c70a9934de32384f10c8134c6be980368727191c405888487230e441c980da9a4b341c282850307fa2362683c4f3101623642088508990b236428240a3893e14bc05184fc97ab0a646fc829c883755b420d83ac90f713c443d490589ae241406d4bd385f60e24195432f83960cba5a1c54127dd0f261c483c895f70fe446c4af9a52646e4960492384525c7243dc64726ad1cee1b790de8d6713e444a42558d6621ec39d825505f22be43238923204e17dc50c961115112be650d961115152a460c98276943b121424b487b8d66287439d82f904aa1f2c35685f915222be457d887b204e2f3257cc5f917561a5c8ea8af910f52bee12c925b0bf20db493f8e3f0c0218443098e5b0c36214c23f82cd1a9e23346b14af984b20db493f85bb0c02186c1cc82cd06ea36fc1e58af780ae5422548c7cb0d5a1f143ce8603221e374c30d487b84b20db4319862f06c6383477f838b0c291cee3598a9115ee0bc432592a1023e3f745dc46b39a0e2f4a12ac2f904aa1cec94e87c524161acc53b91f116e6047c80b8b748d674a743e7875b0f861cd48c0837d2b1e40541d286010d6649dc11b96348e772a5c1788d37177d1ace35985c513a51ace93f8a928d53482cafa8fdc84ab0be457e8af710f62bc4529961115e627a45778255003a029c245425590f61aa41cc985306ea0952354c6010c0649fc57c42f98d6634945ea8b43178e2f3c17c86970d510be657d8b7b069a1ca417c873b03220c2c54a434d86fe460493c91fd0a7234c41a6473b990a1cec29c8d3182de53fa692c6b31a4a34c417c8d3706fe51ac29c8a1d0f8a1cf41a6816f29fe482c17c818b06162a3269bc64f152e4a8408f9017179134c66928afd14a64a7caf88af29a4b2b34532864f05e24a84af88b3c9a0f5fc454b4c4185be5a325d1d7932d2d29ce30098048d671acc5de4a41848e4a42359cb3b177e2bc4545837f0d66062c94f4a1d8cca4a743278afc930f184430980da927324e456e89391fa62c9a49dc611285e130c6e24939930e0ddcb718afc926f0a748e38df8926745b4a9448298ac21934414492f8bee5f5a495c2cd249d1d1e062874683a3031c06b81d092472a3cbf98a1c923f57ec79a490b8bbe33f2482c1cf0ab9240e07b80ae91f34ee46ae401980322902478c019174523b600c8d72843f006410f48eb803234c227fc01909fd13f600c84fc90af006442b47af80321eba2f2c0190bc9238e00c8d5091c300646a248dd803229ca457c019115d236e00c91fe91b30064aec48d580323492467c0192a21233600c94f08f7700643dd48b380323b7a450c01929f1225600c967e911f0064930488d80325dd205cc01901710cbe00c832e91170064c2a425580320952442c0192dc9220600c962c90ff00647a8487d803255e243cc0192efd21d600c945e90df0064b18486b80325d32434c0192e8d219600c96fc90bf0064b82485380323d8226ac01909a9213600c96d089a70064269484b803258a2421c01929f520fe00c8f80906f00649f5483380324fd2417c019262d208600c936a85870064161481f80324dda40cc0191ce1205600c8ed0902300647a3480d80324c9a06dc01901b5135e00c84d6806f006401b480b803245e2404c2092b964b12403c1bf075102f605e85328ff715bcba147f18e4658da3f7c2470bd91fae2ff959e8fcf1c8c3cb916f0afa091c2af85ec8f170004342475186de38e2396c3fd0e3310441db46cd84b257fc24b46ab881e0f8a2e3c415282e141a245c019091610449f9454f8a9e0d7c492454f8bee12041f285ef0ade1a72239cfaf0c7611ca1aac019309e15a47b2835507c511ce24083e52f6614ca1aac3e50826097c1aa84fe884f006427e977b006d0ede00c841b124a05e421343278c820bde00c871885cb0b7c4af4293a58a5954b2342038bee50120cdc2470d9904be2fd84a280df0c7cbc94029803217e46df8259092e17bc31e91d901710096080955e804708a4b4740198046520c46a80190052008ca4185c72a8a0cd4909887e803301bc00c80290046550c0129483025e514c101406f8046171c99585390052551419a95430d2a1fec3f7880d2426435432988092866201a036c4452101009e1e983f08047008c470819b004e0a4c0a0806d004a) (q (ReplayFast.packedGroup 6 0xc142ee8f7b00a64232848c3dd0002336c2fa95190ad2613c331955b08023eec12b80370812424284dc257034a076c3088486a12319142b48fdd2aba5ae281cced117c301646ee43dd99b617d4a8c85690c8a42441ee8be107fe104c2408de70b5240e427b8e08a07315a4c2786451096426c27f4be199b6546484885cf215a3d1c1738663067a513cc35969317c240e2856d0912a323d1c1ee82e70cc60cf42e785f519b615a4c278401289e5d1480b88d921360dccbeb8fb70d310f76848951905ce3d1c331833d0b9e336c2b4984f0c8a0f74a0483ff0826513cc359693207242b47da50af8cba21f281cd03920d208dc85f50ad8cba426c43e43ddaa32424466d85cf1e8e198c19e82e72146513cc3580c728563ec42d4805307ba145284dc301213542ae0fe9276a1232014a8c8663067a3d1c8484b9d8902379c9428fc309822e72402c6631009428e2d591a91f61426ea8c8f47265d42669c79648936326c45df5091aa32336c23382e7289d4236b8d9038a11706aca895089ab063ec413080d92855421e12b8de889a7134c25150838b4a5322840c09b012e02fc06593a8a0f74dcc8f0829ca0cf49c46e1476580a607643b2504985be4122829c26f2cf6589a138c2d904e1413e8ec817ca09b0ffc781428b80ae0a2a824c2d91429135e26b855c95d72bac66d50478bea08c47a385be9e5f3cbc0a68d70a08b0b649a8503f89aa127a7edc2591fb540ee20985949bbf15846ef4e059c0a5f340054e2984ae3eea6f6cded1c521572459c8b30a25406e76880551bb93a8e69e8ea2a01b157c7ab50038abe3eb27ffc5610b3d3ff626692849ff35ebc7fa9172963b2c74c39989e9fef59d45c74ff5848e05bc9464fdfabf635127edc369036a09f2432c56903ee21927ecc5451dd93e6e30088ca8b8715bc973918f0b850e761b1839d036b0d8c0da836897c32f847cd8b7e9fa742c49a185ea9fa3118c2ae4fcf88d2128a7e3c541084d27264e4860313953f1606c95a09bcb13e4ab04b9f8aea37947c34b1d96ce2e7c1bb8b1c9f87031406386149f8309747c3442f87c210bc9424fbbb0960a627dbc5412e953ed6c3796bd06f20df45684fad8bee44e47b885ea9f4f13642fb84a29f471a4c3394f9b86fa2bfa7c9d6ed2f0526fe0198f92931326fc4c44f93890a5ca27c5c5751e6e472430a4f8788fe44e22f7c4c50bdd11ae7e491a908d5152624185489ed758bc33243bf877e14527b3d3430d89335623f81da93474c3c66a496592ca08844d14d7f9afe3d9a6c6cf6b1b1a114422990d69b1b364c2268d8c9ed73dac6ca4f85836e145a6ffcdff1a093e0632e91dd0a29233e2b485f5119d1f8e3f197389ef715bc3594e7f88a234126e6cd0d1a0a1114702800b1b9a061473f46b3aaee1acc01b4ef1a16250dc7d84eeda8564a1274ad4a11dda11147784e93a93e34b26e6ce93088a3a526e4cd1d046e347a6d9cdcd1b6611442268dc89b6736cc229914a9eef00cc20e4f7382ce50f26e6d14d22ce113c6e64dff83de08e46ff4d9f9b3e44926bec5f70941338e6718d7c9e8f5e4c8a495829dd741cc0a68f329af73bac7a34d799af6110c6bc486599b621940ed4d7f9ee635fc22890809ee7114c2268d789afb444c6be8da480ef01dc2f64f71858a09827b6c6c505f13cde2f685ef013a0bda6b7d00b1b9a05247b748c7918e523c6b7823b2069231e83188c72035051602e841c80c7051411d8062828b3af40a28f369ed75fa48784f679ece36027b4d03b089240fa7b3d083089e42626cec58b1b393d8e07092369ec3114422591049ebb3d746bf84471af53d762258453210d3d667ac8d809ea7430c86084451b1501b60368f529eb3420c222908883a7031406a81d29ea735fc6bc84411af501b6036844f089241f2036c06d210d368e01e803b0015342e07381c08fc71f8c6854d9fa896369a4b0d431032625826ced1111b3a44246d14ce399c6368c2238d9e99c7112c6714f5181fe022a7a3cf4722153676a4e84411b393d1e6d2844522253d06b78832c9e7f1c2c1224f3d8cc25c2279dc9a70a362ed2796c87f1ac51e563ca866495234b1416b81fd1521244e9d6891288fb0bec23e884c9e57499445088849e4b5c4cb7b92969e43405c7ad811f07da41ec9504f1d83f209d278dc4dd0ab93c66be79187122a049c094887e9e2f026c04b93a69e2b50641504f13a30e103cc24820f11e13c3e04d8097053d3c366c8936507593c2e34c93bc9d4f173c7534f07a83234441504f0586ee5ebc0c18f149a0f5f3cc248d072c1d3c0e2fd94c72e911aa632786a90cc93bf61238f9c9df70814ae14ef382463bcc1884ef98cd21f3c3ad87cb0e1e0b5c96281fd048a053cb044ef780f259e2779c23d02b53bbe0fc940890f3100443c4ee980f23692354c6a90f893b9e102820113a139267248ac09733064496249bd937a2e626aec5671ab931e621f8c789d9703bc7654da181ce368241fc56b107d3a1e2e78e8695f74eb457d40238ae6008a366c36f0d9939be2a398768ad715ac7374dab812236aa771c4f32cf93b7e1af96249bd337a42f64edd8cb24baa466c35711991dae265876a9117025c4454edb89ee5fd276cc0ed31a5020e0d080828a7f12d429f448ba75a122a440d86711013b462fc984c9d9712a4bc34e37820638da764c5f52dad) (ReplayFast.packedGroup 6 0x1804b6349ffa53a1f1439e8f8d1f3a1804414c24725cd062e94e87c51df21a5c39e920b203620a453891f12fe6047c0c5928f13fb27f480b89fe94e34a743e1904f21362ad41a68a70a1374a743e191810f961ab485c504f9556555c5344829a53a1f0c8c08ef914be5fcc4f989ed1052279252fca5914ae297ca3284f129d5406e34b85f706da409cbeb862f173a3f068278aa49e57096493f861307393be67958a550c9e1e440fc918b07da3be454c4f2b8f223c860fc872a9b970c047e04bed8f8a1f3c905873d0eb63c92582c7e12b1d1e463c883c517da372c1e287911e422c1479e8be4960b3f7408f8791078a089c5824f21878a1e4454f4c8585f64322594c22716312b7e0008372937f18142cf49b18c8e13c4a9d8afa90a3091cb4447918f225fc4551479195be192c56b86870f2226c44288f21203613c49d682fb0c8e27544df95a32fa63cac84d49bfa53a1f3c3ad894f037e4b12428ca792fe628223c8cad70d0e2ca486787912fe221445338a9b06f213c44df8399190a18040d247918d0e2b5c59497f10f21433e94e87cf0eb61f1439e920b219e275479289faa19f4a743e7875b2c220b6c9608a6696532e0453c8b292be24a7a864c8c3240e493a3c8ca67129e06fc3c848858ade221285fc60327892b7ebf88adf15ae2a6c52a864f0cca1f0c3e7875b15460d341be8a672c4e26c44ea4adf8d0e2b7c3278a7924ea3bea85ed793300542ee11b91e6a173585cadb94649687321c8588b429e434a743e2879d1e42406a84dd01b1eb65a2c550504fafe628b280dd29d0f8a28949528a9a9bcb190c6f24fc18aee4cba4dfc4f1137d233ec2788ce9cd700cc7354e218bea38826b9c5731ae53e1e2ba8fc09dbf15d47c344f389e65a02369c6d31bf937a61ac8ede814702fc05143558c8a0d522a7c5f91bd1109e9e7842688e7153c2394e2181b23882785c1132c05233604c88cc911703dc4454d579aae0cc2768c11f0a1126c612c8ed12072406c00e802120b63c2c31e904f1f651a1e34389b09e17125c706848697b709642dd46878d0e289c78597f117b541063278b0c87930ccc1e44f0b8d0e2a7454c8a278c8e5a82343ca272fe22a8c5138f0b144e4104343929d0f8a1e749e883ed1df141065138a992c224aba785d6110d0d2fd63118f0b0f69289e1e28a2717e93c2e905961a944f0f145138bdb253a1f149058a9f17ca07f4a9b4bdb878a2f6a77ccf5b1535372e1e28be197b62b5ebf88a98936326c4bf88a9c93630f145f64687afe22752293cca5196e08e462944df89be02046e543dd97b65fc454d43c587ba0ebc3d78687078a159c36d90810c8a159caad84011362426c72843c5878a1ebc34385fd0ace1b6c1d797ed07ba00045f08de92146094cb9385170c7e149c56b90b897c3197c33180012e123c2a1e2c7af0ace1a1c36d85fd11560f7432f864505f62f841e24ec78c8a4eb42788f5b2a7639424d8d3ad09e22212343d0410cc61a1c1d787af0bea0d1466d88ab2e8a0b9c77c96991d8e26c416d864b1106362c2298ba69df30ebc33186870f5e17d41a28cdb11565d14173951907ba197c2b38645289e16c42d687fb05f650045bf8a99134e3be4516468799b61ebc2fa88ab0d0e58f4a8c83dd17b2613c2fa865f0c8a5c24851851711d65f9c2a397b100a6388406d81cb02c942e628b971f225d32ee0728cba8a87150c2418f34900b613c66d8e4f1e591ebe4029865100a0ac41ee424d89de1eba0e8c1d10a8a155c260824c9fb34264198480597b2613c66d8805081a0f741fd884d2a3211642b485f50c8a50047ec8516a11308a41984fd18c76598a708c4ef08023842796c41508023cb279dc33325d135ce17e943e9ac73f7427788d31c210ebe1ee984f19b615a41d784011ae52c0e112807695af16b47d843af97b2336c1ee8d630bea19148ea8b030cc60f742fa86450d2e336ca8c9027075e173c8f28ad721110ebe2fa86450d2e1a14c2786630bba10341fd8fd1109a0ebc7dc4b038bea191466d951916061a5c34283bd1fa12c0e1ee8333160617d43228cdb23ca1a5c8138ad71e7541068208cda9607336c581904187ba358e2b48415309e10046b14b038bea19148ea90bd0bea191434b8cdb2a322c0c2338fd107724102581d0b906da2c0c66d8697217542f634b8cdb2a32198c85c836d077a3f448448cdb2177479456bd46d15ae156a581c5f50cc6546466d9089115615a477680d900ee463c58150898ad217d42ee963d21121844309942b04c217c285cc5f50c8a468285bcf8d2123066c7ce4e7d94ea29c480a8a62960717747768467261e231a1eecb0315fe2c0c1ee8e7d0c9e0bc433287c52416424434b961b277e288a848cb0317b139f654c8b039cfa2c0c8488e7d0c9e19943e2920b23e2047c80b8be2a167539c39750919cfa2a72846c65d2f7941068208da5047a432273ed8651cf93c1e2fe82a09cfb0f747ee86970cc6336ca8c85010bba39f4851936e87bb198c1ee90911e0e00043228fd70d323d92783c66307ba424419e8cdb2a3217d420280011e0e3d1c2b490ad072e42342b48cdb0bea0f748569091081e3ed205ec4811bce125c94284cd01ae02f2856c36f04b237a2848c3dd2a32336cc2786450cc640e41cb9091067a3d1c85684671f6a4232856c33d20720e5cb1e91e51f6a))) (q (ReplayFast.packedGroup 6 0x130430a47afa30e1eba7edd06d096a41d2489c6e90c064182480c913120119c62e686709f8b402480786171fd53e0e7ab8afb0a053a1630895829c1707841568df2845b08b47c1822d1c163a127ddce052722110c6864fafa71e5bc41b14fad8a06100446c483f974a00dc107883e9f47198442693149f1b17f410784152b2d3d5e2fe856d041a165257dc63b2ab6202a527d41909391ce639c8afb09e2007c8e38a4e94eb198453a487990f2398279ace3304fa1412782c65b1f453be62fd85691739303e6078c230e722fca76dc56900ed3b0624097289d2b3c641e24e9395b60ac2740c40f1e0539f602f80369c0f18046e1c5691bcd34f60f2877a96470ffc209884c943b15d450e8fda961b175c81b47f385ce177c81b40c9acd2033406580c9013a0264915867d269e3a043f94b05840a5a1a576c20513bd2b6e277953b11b92b46102820113b12b2e0058d3d04d63b02543c201040a24f253ac2ff065929c674a8e9294c7234c77143eb8ade10e423f83fd07d51e6e3cd94c294c34f24b234a5f85f6230a528d2732985293e0fa8fba942f120427593f31f5a007c1e14a13930e4b9a013d823004d0a362ff828d0f2127fea0c933313ef03fc25149f589f200da4f9c1b3254d27b66c882b0880f029c203832293cb5494a5649cfa9de00da4e6cedf07fa11fc14184a0931b18fc42b48cb9016381a445c98700211f5e7fe85ea8b7711fc01b44338c024d12217c433085d126e1d388da891753bc973825f006d0e9e01a957086ef084c343434d89023512124c17902520f0c24541719ff2379c3a186011609028e77184f120b637541db400d81463be4006817104925fcc1a69277044e07e408f8319200628da1a6cef9014600340b882490c9e028c33297f30f9e1d6c77c9277044e07e408f831903224fa4506901714150c661b78259249e377476f8097014e212c4378fc5111509263278249150e0c644f1847315710c6633287cb0d5a1f143ce85f72c8e3e348ba86010902133c6f3900d0935092632786650f9e1d6c3e191810bee0c6412c82492d1a0df416692912fde493a18cc64f0cca1f3c3ad87c323020924aa4968d2b1e14e416d860111962762124ca7b14fa12042788f3514e214e42b7824882e3003477c81712fe60c644fa8473162d0c6677c80a3001a05c4bf98319253a1f143e7920b0eb60d341bb872b032207e449583a886ef0c2c18882ef03f243221a6cef913da27bc84d848109e214bc2b7853913e50c664f3847315c505c677c955514c219943e19181209e15bc52f400d81460d34131800d06ee193c1138665023e1f143e7873d0eb605c4782831916aa405c5af431983224fa20b8c64f0cca1f143e18735044e047c1d38171171a405c5cb41718e7a482c9db82f10c9e0dfc7ce928f2c6a0c646e18171261a1c5a1d3cb2b202e2cb21bbc00d069a0ddc3da87c5253a571c59180010e562c340fc8b9b1fba16ec0f9811506090dde1bb83a715a62c5c5f6929c874f3be424083a7253a3b6c3eb43a7a4160ddc1d38bed252e047c3ebd01716190e9e3ce8ef915b62b4427891af201a29c21bbc0a315da2b2c94e929f0f8a1f3c08f920b0e7a1d6c57090171f5d00360518ef92aaa19943e287c30f9e1cf48c0875b074e1f5c006837714d500362408ff914ea5a740068e7c8faf2a1c531920d14fa27fc0b79280874f028caaa86650f86460477c8a5114c2293c1bc94b5073214e430088cb14b10d360518ef91eae19943e287c30f9e482c39e91810eb60d34bf9898d0fae089c4e68191074d273650b89f7142615bc4ff47d793ea279c79289e4869b028c7ab86650f9e1d6c3e2873d0f863be44e6834d14fa273c1bbd7af06ee1f5a1a6c73d069a3fe44e7c9cf0b8a29d21a6ca8714c60d3453d49cd94a229845278eaf13993f066ee90c9014e212a7d7cfaf15c50e7612c839c9f5f2c5c7928ad29eaf192c3278f572aa93e36bf98ab88e5b13c439684ea8147028c7d78f8d144e5fc45604f8dafe23e327d7cfaf1f82028cbf98a429f833ebc0518ac09f5f3ebc7e080a32fe627d432794d3023e400e80b8a3e9f833be47d78647014617dc8138ef92aaa19943e28ab90f3a13c424091af2e520fb401890030af53ebe0518f8d2fe628da7c6c0a3155d3d5ebf989f49df7482c77d4a698eba4252347c0f1235914ce053840727e50036300800c8a0f180493f44738902125c366863b08e5062e12c88c31c1a496c42940a38146062cbf88ab081473be494e87c323021f143ce864b0902028c28384f11e6a29c429c855f0d1e5a8c1ba86010e763d5c8d7450783164a743e2920b16123bec55340a383163be4b8184810bee4a743e586ad0a0e15bc00683e514e2180427896a3161214e47c68b510c320db4299825f099e028c4c345079df212040c585f7253a1f0c8c087c50f3a192c5ce863b0abe15d42bb8faf0a721a3c1ba8a690af60fb48d78d7d0a0e0db402a888093e74a743e1918114be5fcca3289f294d34a743e1918128ca301a4fec62f14e1062e77c85f703164754317869706e246245388a27253a1f149058b071df62a920c5d29d0f8a3be4905818b0ade3f0484d89ff14d247c4bf9811f13f929a6534901b14d5426e77c904f2fe627b480d89eea09f296452b901b89e229c27e0c6970bee0db481397d70c623f04538cde71f5e) (q (ReplayFast.packedGroup 6 0xe624d4cb8502f22c245538c0b06fa2f642fd8f2528c207e4bca8c068c530f8c2b483e504ae3fec20984fc82f305e44d48b25180905e60bc8c09142e18a46024a1782f230245ec8bfb0c8a17ec9cf85671816285c16c8a2f2ace11f4a004b2597b22fec2b48b9c942f2f645fd96190c0212046e249a982f23024314d7f1154d05e631493dd02f2302c5fd8b8505be30145ec8aa7040a2be45a88473100f084c17390368c53190c4038bd90c5219b47b246298c52480c51782d902f2301410082e7042640a2314cbfb17b211cc5ec8c0b0fd62e140bc8c0516a24224553417997f6201c5ec85fb181643ac5c2939f0c5215ac4d48c0728c20dd4bce8aa705f60d945928179107e28ba4d4c5fb0cb6190c88a856716465912314c643100e2f642fd8685181643ac5c2865b0b9a19b4603946106ea5e7417d86292a5d201e55389a9100e301c5928a1697ef07f416b8c26964b07f416b8bf7180a2c94613c7b50f7a304e38f920b0eb609dc188818f25892fde6f08c0a964b2f645fd8e072c8d285e4038b8506e20db45538b5105e628bc6038bd917f6586c39787972a523be46024807900e2e141b8836d154e302c5a88a2f142e30149c58c0903fa4ec250bcb51145e2f645fd820925261cbc3cb93d10afa0fb42af8a16900f201c4d4c001145d201e32f826307420dcc403826307420dcc17d868117f6159ca004807954e3014bf88c0905ae4a9438587532dc20e94403821d06ea26a419b952e959726440918a8a919b5c046e9473b97ee30c46138f0d18251b361b888c304b21cec3668edf06ce131c8d588cc948f0dc42fc82590e761b342638a299f8646ac6e9496f85b258540fe90b291172c940068a0490eb3d9c6d942c98b5a0b249c3486faafe2a5a406c52b2f09178e4ab874512b914b653f82db13b50f265658ea28727007cbdf42e9830a392a0e4c2130a5e32920bbc36d2362097c17d81771f5e0e24897417785f60e24b2091b104ba0beca1a982d2b7a0e241b6920303920ba40bb867f0c8e19e43228dc5158a084c30889870d0e0e4c1e483ca872700bc082849e82ef60b42b782e9039205dc1c982130d0e17dc81382fb2b522fea1c9d82d05f60e247d88ec90b5a601a174c2e90d2e480c0bb8c1c85d30db41c495bd305a2b140e481770ade197c8d8825f05f650d4901817d04fa45fc198801d006619041c9867f301637142d68c74839305dc8d8825d05f650d4c1695bd07120db490185e30bce14b4174880d0d0a2b141e5864501b637bc3dd821311161a1c0e4480d82ee15bc32f82fb305a0e2490186790d2e1904a3b821d183a20343e5870f156225bc51c480da53a56a4605452f90de291a296d1b10bc605dc2b7865f04ba0becade80c30a5a19e48bf86408a5b031c06191b105f650d4ade838906da1a1431886470c8a05f429680330a9a121c99a81cf09aa3ddc1e5802f094514b632380c7018605f4019848728262fea0e4c6450426191cc05880c82ef15bc32f91b104ba0beca1a982d2b7a0e249018d3702f205dc29784810bce5534241852d01b64e9432082130cf21e440e4980b025a20366348c6f1a86291a297c4f72b7a05dc32f82fb0ade34dc8d8825d286a60b41c4836d240614bc9d286410cfe19e41098dc52fce261c0e4812d07920f2c017880d093e1e44c058c691452291a1e4c12d0cfe040443a881901f6127c3c8980b18d231b411e8c38839307241e44ac5a5f647ca523d7cb148d21be1028ac48ce7198c82683c4831715a4ab3864506de11cc12c8eff092e3354437884b2b0a3ecc0c591d91e5645fc44246298ce618a471c46718cae19c281cc5fd0ad2096466d90ad07ca40e286cc4ef0cb20eb42009736a1af173486d50d385b20884bfd9614a19f0dd452f5089840a2be25fad04517ea593a3ccc2052c6e1c848f687992c36189ca964f2585be578a508c2df142118de31f86372111284616c8a108e871d6c39987431e49432654b929316893f361b782591f9942e6b958a76a137083c1068036a0a70cec32d83449aaf18d431e8d572e49413e425836aa01b1104806500f8cc25d7a806c6c30ec6499c1e9916507e61664a7b4ee79dce2a040fe8a10a013145428b84f71a713f9e23397449fc728c40fe8aa89ebf025c04e849e9abf052c0a68d5e98b3142c2d747e39b66086c3f14a5194a251925cec5f7017a2e724e6c20d0bf6273446c8f1295f30b7c57c48f98bf655aa470c4ef08021054470439d91f2529a165c36f0ad230cc12c95671dbe21bc42582cb07392ede34b8f5e875f31645538c59176e2c246058fe3180a4a743e1918109ee3f9c5a893b103f23fec1d74fe78c8a31645db8b0918164a743e191810f961e8433084f705f650049d2855f3056301a7f1d7ff2c222d44c168a2e976f31645538bb703f249da5dbc313001a30145db82870d0d31662a08c588a1b143428591c69fc334d4b41954e9e9309e41094e659aba584a581c0e31a251dee9c78b030ef534d625391b49a37054ca438281829a39a20a8d6f91cca0a04aa381511a690a0673282811a35385616f82d9141537d670a8f451e9237d4a708f429c2b052c7f38e151fc253847f1500385ae414a012c0250aad34fe06c930886935b0c1a48153028e34fa7fec08b163603ecbcb4297af26549c14b4f77803a3dda7fcc60305250fa61f484868983) (ReplayFast.packedGroup 6 0x374032803b20e60b3c38486b524a21dd41bd93811e65000e70380dd01e603dc07a8d7720ba3f541d1819f20e60b3c001871a859f05549888708802b005471780f51faa0e146bb832120e21d7483c82cf20da368479942cf859e41ac00a8e2f01ee0e141cf96ce8ebb0054717832120e203dc286471b82aa01940cf8ed918110b3e83983851aee005471780f51faa055407b905d1ad60b3a00ac3851aee3bac534906b017e031c00a80c50e363f54410905d070a35dc703832120e2564496886b504ce1d7482c861720f2179caa7906e94d302fc0638015018a1c6c7ea882120ba0e146bb8e0714d24b44131826b04ce404c82c805f2a02162c83b4b03894e41ba534c3850eff3bac6bb471b870a35dc01d9073002a381c38486bd0f0a381c190907101ba030c0c784d11d66129c6d94385802a381c190907101ba030c07980fb1c5e3f541c2906b031e3acc63a906f094e29a4aa7460782963cca1c2c38520da00540638cab07b2116c62c9076870b0c8483880fb1faa41cc00a8ecb0f021ddc0798e2f01f60e147ea45b384fa3e3a1c2c0c3031e52cc6e142cf81e635dc8368e0701ba010403d86b5064241c4041c7670fb10056190907120ea381c2d9906d0efe38bc0418fd501f604046bb905d007600548378385059e32ea00ac60702024174047832120e212ac70380dd0bce416415280150e36509c799401584ce0a94035824b002a53745818c3183563cca041c08f00d60c8483884ab1c0e03746188083212930c6303832120e212ac7038c311aee03f482e82a520b239f43c192670bce5d8c8374c31864241c42558e0701ba3d5c609c03b1c0e1ae47514607a0f2304c82e80fd020201ac618832120e212ac70380dd0c0e38e47abc78309a138e67038d13a4ce62ca618cd7700763f54047832120e2381c04186b51d451dfe2d9906d20ea1dfc83780f31aee0c8483890751fc241ac83783d701ea3f540d080f720ba01ac19090710956381c06e8c3120b253746894c3180b203dc079944f050654042c58ec88eff03d47ea81a101ee4174035832120e212ac06e877f0d72344c30b8c308eff03d47ea81a101ee4174035832120e212ac06e861720f2179c82c8d131c72499c3bf4e3981ea3f540798d771c0e0024751477f9c0e0c8483884ab084916ce71c90750efe16cc8378f571aee03f482e82ab054a30c661890789eaf35ac82e8101064241c42558e0701ba3d5c7b3d1d30d793d5e7ea803b1c0e3a8a2d9c32120e212ac7038e7d0f061e0435c87770d8216cc82e80f7020203f47178fd51aee00ec751c70920e516ce190907119560aac152907920b23a8c71791472026079caa7906b073e017cb668d7701f616cc6058fd48b67031c05f83d908b600dc21e91d10b665ae2751c2cd01e65b3c83c832120e20e7caa7906a9cfb381c190907101ba13423bfc77f1c7338bc07b905d1ad70c84838861720f241dc2d58fc28eff0c848389075095603740478f3300ce06ac36743859aee00ec032905d011e0c8483884ab1c0e03740628cbb09a2098c133877f289e41646b5838526ba3e3c1af90689c0f0c84838907308a611342238d7720d641b483b80fd073e371682e861720f1370e7598db398ea41ba609c3210c2e41c2286c61720b90c8606e810501f203fc7178d770076143483c8c13064201ec69b96f48643143483c80ff1aee0c8469b90729a734df47c74d3788a2112c8358cd5a0ee0e7c8364c75830a3e3c08994bc8643041482e80f91c5e03fc6bb850d20f2304c1908c6fa5a2099c618c5e720b10c86837932120da1adc360850d20f203fc6bb80f91c5e041482e96cd073e0c848354c1381fe35dc0818fd502aa41ca286c50d20e50c8616c83208a1b1434835810520ba0aac07f8d7700ca03e4717803b011e040c7ea80dd08a21c2435a8c1320ea12e40d08774982703fc07c8e2f02063f54286906b1aee00ec22887091826309e0c28f8e98271ad4082905d055603fc6bb806501f238bc04781031faa037460980c3018a02fc25b84b320da41bca0f852b09aa34e2286c10520ba0aac07f8d7700ca03e4717803b011e040c7ea80dd0a1a41b425b907308961c2435a8c138eea06747994c0b831e3aca286c457020a417415580ff1aee03e4717808f02063f54655907302aa302c799850d096641bc24491930a821382286c3d9017e5254a2781090a1a39f2605c0ff1aee040c7ea810520ba0aac03280f91c5e023c06e90750972068436745bf8b7e590a604c6f701d2301e16f81c097f731d434248518e3e21442f64bd9abbe54a25d2c1fd2dd12e1616b81fd0f8a304c3e74b258caa0df4301961c92670b64100893293534f94a94468d8cb65aca0c3cf57174a174cb1e417982f218046058bd917f6180c0c38c0682f305e44d48c05001a30246058bfb16122f642fb868d16a211cc51795c1170a563c3f0875b181605e42e28b088d1b194c1bf868c935305e45848c0b0ca62fec5ec86450bf626a45928c090d2a50145a8837f184e1a3634687db0e7a3e747fa928e984f2f647038bfa964b2f645fd8e0717b2302c0bc8b09184e0dfc5a88b2517f652ec29c95b507c615a41f2825f0826109a613c1791612302c3298bd917f62c948fe868d0a723e6a592c17916121f7450bc7c7253126a6605817916122f645fd8b8506fa26a46048dc30c02)))) (q (q (ReplayFast.packedGroup 6 0x41bc28182a3012a04b41e38fd502d60674027808708be41c425380ef2cd90f1e002906b004e15440ae90711fc235da141c0410e11039607280050759039679982830006039471792530bfe108c002906b004e014c65585170a82151c000827d234a3e3c1e8907081cb108c01380e520e2145c2a085470aa209f46138fd485070a0c837800520d641cc1c2c44318ed0a0e0018deb1c5e03948388423004e3ccc1418fdb0aa23f540c297f91f1d0a0e839800520d6110c02987490eda472c37e91e90a463e3c3c8811329590396839800529c241aa002c0e520e200148369073233635dc22580e520e2466c6bb95511c5e014cac886bb0dfa41cc099c0530a390396002906d20e6111c254802700a614743c387890ece1e0cbb1906f0a2e1504262942d1c5e0394268400580ba41cc0138053000600146bb845b010a473c799813320e2155c1c2851d0f0e39bc2a0925104fa0a0a099c0051aee116c2989887004e16cc71791cf1faa181c5728f0d0a8e04ca002c531004e001483884572a8a621c28086072c1e0f1a303c457097a000c27240058b6638bc298805320e6114cac886bd0f0a037c26884ab095a129c83a907920de553404e8c6f1f1e41740c280051fa916ce8398053000637acaa8848f20e241bc25386071aee03ac22985b30f061e0435c877700f6002423b460780ba000c22d80868a63014c001810902263ccc7c781a30a6238bc2d7927d0dca1e142d9986b1aed16ceaa89071000637ac83980eb08a6126a2d7c45920ed14c679981131f1e0f640298531087e116c3768d768a633ccc0898f8f0346045c08a810920e6014c655927d23961aec0c28fd5239e35dcac884530a4341c483b84bd0b5d1446029981925f246d2271c45120e5137e22590728937123c58184d0884b115c9b043f38dee0b440e040138ece4944212801324f90f4669187d8878f177c83b4027804e05e207ac5111aed009e08f805301ea41c483980271e660e141e38d7701d626540b58a8f037a14743c386fd24a21aec8f495912f8a1bcc0cb43c7804e000c288438580061134229906b1aee0174043402781ea41dc1bd906d1b2210fc839907100a6000c6f58e2f004e41ac2338d772f465112013c7d9008a009a1bdc45907590d86c0c83d5054b51d435b40f5875a03d400182a50976139a152c2a5087e03d400184e320da41cc837836120ea12fc273436187ae014c7f74321b07a1482152c4e101eb000c07a906d097a481207ac3ad091241bc25784951c6238bc07a806b20e6000c63b9077054a112ca6d8d76854b3f54799819d01c2014c001812702d6498c688901320ba010c8a3826b0d861afc8eb925d1db20a948f490691a724162141d1e91f1d03d68398053075a125420184891c5e41bc8e78d7708960f5c257949b2b21014e3bf80531faa03d47df8eb283e70b1482c4101825a04ac08b850281eb41cc0a38f3281074e8c24d401581061d7a002c4ad095641e443490748007001407a8e2f01e64c0407a8e2f01e635dc07b905d000641d40028fd5064241c406e810120b20054141944e8203068425595bf0daa301a00ac0f51c5e03cc6bb806501ee41740019075000a3f540d0832120e212ac00a863d0c7218fc06e80c5195607cc1308e1f06b63e3c834809107465eaa07ac1011d6600147ea80f5018604ce0c285b28203001401dc18f1fa9001606380c3018a20640808e2f20ba04cc759803b000a0d760c48f8e80770d7436180c3018a031c40c8e2f01f635dc01d80dd01410d760998eb30186031406388191c5e03ec6bb8e070d7256440a990728267030c06280c7103238bc07d8d770076040400a86390c7e381c1909071017e32ac08a813306ba07a446d83d12d9e085c10885790b16098c83585530d8e0fca1aec0fb0202513a099c10101f6016ca2740f58006005431f8531064241c4001907509560054061811906ba05ec8348361035a41640998e2f01e603dc07a8d7720ba3f54adf83a30daa4c046854133802a0d748348119018605ec1b09059000641d40d6832120e212ac06e813320ba040407e8fd51aee019460992f48267005408c80c302f60d8482c835d20d25c3c0019075035a0374133837b1aee03ec7ea81330746063c0e08eb30282013c6e0437b864241c400190750956037403293d88267000c83a832120e212ac70380dd23a61bfa002c0150c7a18e431f80c51956098c1338004800700541909071000641ac1bd81331aee606435a86bd24a21e1479991e91f1e046469a954d20dd04ce1bd800320d6381c190907101fa03cc07d905d1c5e3f54839818f0c2e3acc83c81330d861e2428e4133802a18e419090711956154c0c282671f1e41646f4813286f71dfc07d8fd500a7181c8394003864241c400184ad0952335483c40059c3e4162001d0730006014c6bb8eeb0009014e00a86390c7e02fc029851507b2212c4269220800b000c6bb8f33064241c470380dd29620dec7ea819d002a381c06e92f10f6247a418980051f1e4b3c1d082ce86f7005470380c70186031440c8e2f2b221ad49288f3323d20d747c74003818e031405f80031faa03ec4108d7720ba0054b66944f03d24ab2001d069037a0dec6bb80fd078e41cc1bd8d7701fa41741d182a9033e000c7178e070c0e023c7b188c11162137c3fa437b833e000c717808f1c0e) (q (ReplayFast.packedGroup 6 0x1bec97940b5800a4e2475940af800a3acc0858027010a41c407781a100a60b540e086fb24ba4de2042d073010a41ac00a906f004e02e404a84b1034202d409f80af1aed02e600a906f012a021483580270962068405a813f1aee0f54029843f08be3fbc83640b59e660014759938924ba1bec05a82a3004e068402981c107420b446fb905c810b001408b8eb2804f06f400a906f000a3acc8398027095e12cc8369079010a02e46bb803d0e121ad4928816a817300548378027095e41b4253907108be02ba042d073000a000c21f8d371aee41dca7980210109009e05c907920e6009c69b8d770506059a013c0b920f2009c834819f20e641d400a906f012a0014759800301ca35dc01e80e7021a5c3c07a88ec81cb00147599075017241e4001802720d207cc0d5815d2e1e23b40db80e482bb41d405c9079099a009c834819f002a41bc04a80051d66014c00187750dee0574717809703063e3c0db80db057e4d4c82e40b98172059e0ae8e2e821b0194147408582ce021205cc10d20d641cc0de828b054a02e46bb42a58006114c225907120da1254212428b804e41a415b819f20e600548378095000a3acc1458d7700ca00f4073828fa44a1c22145c10d20d6009c83482b7037a0014145906d00d60a3caa89070851f00548378095000603bc7be87850936395a145c45b1ee5043608681ab80ce3cca086c01520de0254839802720d2067c15b813f1aee001475981ab021a0a0e21f941883570054837809520e6009c834819f056e04fc6bb81ab03e703bc07090711c5e541483b41ab802a41bc04a819f056e0f540028eb3009249ac3b183f0827f019422880e7244a0a0a013d073002a41bc0028eb3027e41ac02483d5004e35dc22882a50505009e0028eb320ea009c83c83cd0219009e002813f20ea06e40018027097e0b0c0de81ab1022026404b8b2083570054837905920d6417483b9171202648b438e877d1e7104fe0028eb3004e045eaa8810d831e38ba013d07320ea005483780051d66014c001907102ba03bc7178097102a41e40868d77007a009c229870920d61ad435e861700b21c4c3c2905d093602b49bf828b04c6416480981df320104360ae8e2f20e641c483a80051d660434836811720d612d4bae4117a0ee119c057c15d015d04360018097102a41e40dc84c901b60af428640b9800a10fc7b940afa83238ba026c44109524de437287710e9100560f98e2f015e013400a907520e6014c00180ab091a123c838906b089a14740028eb3022e1e1a057c01520ea07cc717907308ea35dc05c83b901d241c482e848d027e0a2c836844b00a655443c8906b06425da200ac0051d660a3c7c781f31c5e000c65580af0922043400a81831faa06cc0b494d8802b02bc0f98e2f091e41ac246907120e6001475981ab002a41b20d5c0af03e638bc08680a7091a0f840d5424b88c241da0d5d07120ee11843df94f31b89043600281f31c5e02bc247906b00063acc1478f8f021a123483880a9000a3acc8398049089a014c02680571aee404cc0c86b70d4a1b641fb82052a3d02be0f98e2f000602bc0028eb3035641ac024828f1f1e043404881f31c5e014c00182630972013402b8d77202601940c18fd50f760a8c129905903be092c38b86b90d4260641e99071027e41b225cc1f31c5e000c05541ab83e606ac7174015802a5d72147c1f31c5e0274001828f20ea131429581b701b655340bf8031003a046405580a911861244128836f102a0af49f88bd4896b1d8c3c18eca851f0a3c83880051d6612ac029908b1e650ee66bb80eb01710a3e0f98e2f08ea000c655848d096a41d46ad950f1aee02e407480e720ba3f542fc83b9051e469caac44b58a565d6a1edc3e1098647441ed954d2fbe05f21edd0b1013a00c400e81191ef50f4600198ac878f46dc83a421faafa4734bb441f3800a0654759413fb05e04ce22e9076817341cc83780051d6635dc01e8053017241c4229807b0d761bf409940b9a0e635dc00184bb0172139c0028eb3007a014c244906b08a201ec35a8117a4a255f479940b9899e41cc0028eb31aee014c05c84d9091a12242848e2f20d611449688991031e3a645b982db263902e66bb800303e604fc6d796cf30f2115c145906d1c5e02e408b8f8e83e741cc0028eb3007a014c8358451306106ae00198468077023c0028eb300a6000c08581ab24660a8c10f803a82d74e2479940b98976000c0ae8fd5035e087c1518c3120e6023c25d809d000a000c0b580df01c635dc82e80b9105e207c83c90690d1214fc83583db2326122480b95831a8105ae25a806b0d9d05760028c0a822f00140c48eb281eb001475981b3036e3f54072c1831f1d009ec0c92f91a6900167998027000a044c0ae4005822e045401980e520da00148359073195610fc2268520804f001483590730006009c21f845101e9009e013815d9f1e41cc029984123d1009e033800520d605ac83a81ab004e37bc7ad812d02ba35dc0f99071095614420f9c7c9000a37bc7ad812d02ba35dc1a380e520da000c25e821f02620a8c029805500b638bc809808f2b22037c35a86cf0e2612e493681f320f1009e0b5907301ca41b4002906b004e014c0018fd50aae0f1c6bb97a505050f1e027978c82d7026403380e520da00148358003099206dcaa6852901b6) (ReplayFast.packedGroup 6 0x4b24b0c8437043a1804a649804815b3b9c16f8053007a02b47738d43253a1f3c98d81bd099e09fc2ab854115a102b6441864b1a8502162cc84ad01d636a4c0c902f0d6a16c438094cd202100f6029821305ce284404280af0bae177c2cc80ad01720504072833d0626037c7e592d302c63a947938d65021600f421f949323961aec03d80b3016e4e0c3b0845d205d037e02980ad14223b9c1d487530eaa1f1c94e86650c46037c7f190171849037e90580de81cb284410982e720523b9c1d487530eaa482c3e3929d0cca188c07280df823e037a072c2130f22439c60840b984260d148148ee7016a0ea43a9875524161f1c94e86650c4602e46c5815301bf0c2c56340b9887e119c58d846101bd02b605785df010a284410982e7015a0d1481480b502aa3f8c6c58467075902d64a281fd12ad02b605785df087e175c0428a1100a6084c17380b501ca02b46b280e71e4e10fc05c870881cf0104816846308b240cc8178da11e4d02b60ff81bd02ca03d406e80ef01c2039c6c98d0f04fe015426c80ac81eb10fc2cc80f5021a045c69d8d991b1e16b4ae98d750dc61b940ee86a70ee2545c11141178e1208e435a9251022e16b4ae98f4e822f574c798410d8b5616c418d40f5887e05042cc80f51a76067408d84371b1d03d60a0843f0b321c2411c86b524a203d408b810d0b624bc47984117896e574c6d48f42821b1c2435a9251021903d6928843f08b203d4086d2f11e8903d63b38599316503960de82130626193c19e8665205205b46c587cb0f9e3b9c08f8065007e039c38486ad0eb6089c35c83a513ba219c0cf904530f645d205ac0af0bbe10fc2eb85991422084c173846708d2118406f833d062602d206fd0292182431c861804b027902d605785df08ce284410982e702c202d479385091fc502d617380af0bbe1184508816108d2119c2eb8599010a06447668ecf1da61b848b240af810a2844029821305ce40dc8658ee7068a0cf405780b501be05840c88ed681bf084c81b945d04523f8c3c889011a4902e635a925125e102d61738a1121960d147f58f4d067a014c10990371dce0c4c0b18d9702820ea43aa87c725a63b5c085813b0472419418f90d103524974033929d0eae1ab452481fd052645d443380eb30f502be1099037015e0ea43aa87c70cca193405c40af815e02d205cca4503fa2b0a05ad0cb1b2e058476b8213206e063c72194192e62439c7f140af837a432c109903700e6019401f80e702ca3d3408f819d2fc6087418f938f21a2429404982af015e2b0c326935111061814229810c815f077c0fe8a450c9a571c95087cb1be6189c3d089be810b284402980851dce0b9c05785df21ed02be21f86690f9e1d6c1d494cf033e1f2c356870f0f8a1c7ca8a861b095a0adc0579031016a01a4b708862816b03bc8d640af81de20b441891ac810b284410982e72069014e1738213209214bc3f98b0d00a641241739029206a0cf4189843f0b3202144f08a15107220d45269295000f1c2c3a987b5048a08fca4b83a50c36187c07382b3033e1824c3d810d2506001a042d04905ce40a419e8345206a0c4c0a0843f0b3214943c686a7010a2ab44d88ab6810b4a943cc870b283a08fa029d049042614bc60787f2804f009c00ad0a9078a0054c328bde807700047834027a76a44d42c68587007620dc01381e70bd9009e01391350812014c2328e9f02f1009e05d9135080a0fec01d909b106e079c2c3845b1d0e014400a86451d9226cc263885f1d2e0cf428b880d0a82413c01340538076014492080bf10fe014c2c798650cf603fc9ad855d02f1014e01d8051248202fc06280bb1d0e20dc2c681e71db500ee322801501763a1c89a84050812161c2c6803b08b600cc28b97790fae203431c84c5285651b408e86990f164d8a01dc645226a1634204803a808f00043eb84c52856152c43580db04a6374a01dce5d23aa05e2013c397163a440a00ac659000b37f486d81788007000c02380050b5e41aa002c0051d66014c0138d77002a41bc0238003007a10fc1b0813320e1000e0138d77000641ac2718003004e0014029850902d22642001c0271aee000c83880eb002a41bc0239077073e41e425980051d6600f4029907308a60212001cf330006011c05a8e2f097a00548379077073e41e4259803b015e41d201dc0271aee037c0028eb300760d7205ac49526c1009e02383d1008e092c8358015004e41c4839844d016a293c5d340b5800a1422013d19b1e6641cc835804708be000c9999013000a3acc0858067002a41bc1ea8049004e3f5404a80b90d3e1b7405a40b9802a41bc1ea80051d66012407283f50216009c7ea805303f6049405c86d681cb001475980271faa1d7c05cd251016b55f41e340859ece01ea023d06d002a41bc1eb84af008e622436e4047802a41bc8368f33016a5d8c21f83d7095e02140028eb3021601ac04a80530006524c8f4981b06263e3c83493332026011c23b87790d42077c7729058816b005483783d7095e62243b440859e6641b400a906f000a3acc0298d77007a02d40429762816b35dc26f906c815f009c8db8fd4810b1db43b891cb0d7a1c149c24027815e021483880ef002a41bc01384b1034202540028eb300a6516c79940af9e660a8c042802720e203bc0d08053000602bc82e80b524ba))) (q (ReplayFast.packedGroup 6 0x2b0453f82e928c10cd62b086030fb61f743ef879d0f3e1ab4a61905f08821862174c06d06ea297c72440b38caa180c059406d85d22af403685691576276c6f08ac080db01b453f82e9157a14b44ed8ac10ca2180c5308b251c92296c17d940302f101b60368a8f078e2afc34a939905d22af41e38abf0d2a276c19a8a5b1266435455d406d93b60b641748abd078e2afc21f806d075609fc2fa951919b63f4c1eb83350672296c7a380e52e8a088403c8d751b02268c7ae43d780da0eac13f95190bea0ba41eb877b1e8d0f5e001806d075609fc1748abd0442296c402817880db10fc1748abd078e2afc10992190bea3bc469e83d7134646cc03680030442296c6ce93dc80db10fc1eb91b313460ba410992191de217d455e83c7157e0cd419c8a5b01ca0884215858b00d90f5e21f89db05b20ba455e83c7157e0f5c19a833914b603946f1822100f235d21ebc2e913b60b6455e83c7157e480c9718a5a875710fc17489db05b20f1c55f83e7206e0f5c2ec83ab1e8d0f9e21f82e9078e2afc4d1848d08ea4f742ec85f519b63f4cc3683e688eb10fc4d182e9157a296ca93822108ea4074c368cdb0bb1123621f82e9157a0f1c55f83350672296ca9380e530d2088403c8d6088eb10fc17498790bb217d42ca8fd307cf3da46b343d793b60b641748abd078e2afc808822114b60eae19a902885d30f1c55f83ab07ae0ba423a8a8e85d312341eb83ab0ade2aec2968a7f078e2afc4ed82e704fe084c1f39035205202e4336824505d21c2c3418850891b0eac53f8ac10ade276c300852d2c8e05e43d987bd23021d6cac78a5b258257f415144758ba20f9e29682e704fe084c81b43d7878e2afc2e686570c8621842fa893b0ade0774a8c91351d923974b2b832709ee0f5c1f343ab95820f1c55f865713b61a5423a82a3091a0cd452d837f05b254cc1e38abf0d2a09fc10982e907560eec815448d878e2afc34a89db0ce24f7c13f8213151e0b64aa180e500f240a4c348d6688eb0f1c55f836d0d2a0ba61748a9c885710fc03c85971b05109633287c50f961c7c1fec6ad07eb45bc0cd964687e3236c80343c787e22aec00683f10cc62aec1e3803c87e30fc41d68aa687e32a741ebc40f02f10f4e54e8ac114b621842b58571031653bc7a382a30b5616a4b5243d1958215a41e6ca9d1562406c0bc43b9957a198c1dc83ed153a2ac48d78178878f2afc2bc8ab1078e2af432f856f158205e443d901b0d0d0f1e55d8abf04fe57521dcd407157d064e1dc820905b609dc0c981950621064e905875303264b121dcc2090e421c8c8f6875717320c421cfc11720710d8612f8d7286bb15ac41f4321a87a022cba289f686370b640fe8c5b2c350a961028d4885470a8c0bc8d9116950a8e15182a4855f15bc80d42a5854a0abc5b242a5969629b45b08b3f054a0c844bc831b14020824952870b1ded0c86aa182a486370dc434a82e9925e05e2152ca6d16c22cfc59782a512f201e4158c20505be091494a870a854b2d8415282b11146190c56d817885632d845368b6302f2597415842d1840a0b5c9528f3e85631584a6a8dd0855f29b4bf88b60854b0abc15242a3854605e2157c2af16c22b545978b1d0faa29b2157cad5165e173416f8b672a3207e4af18a6c854b2d8c53696b126990a8e277960f16950a3e301961885170d147a04287922a0f12072c94f016f03944ad80b712ae58344a840e592a22554143865912ba255c07284cf2a0e14e4a1c895924264bac279956d1fba13bc32387ed173615bc44296b928423704182428792a258344a7425195f6583a072c57909de19643218505075a55b41f685e312b215bcbde40b792ba25544a9866304a20a1c4a680e5016e252a143c66304a217e44a98697129e0dc48ea918913f9039e9f984f120b6039c492425192b64a743e2879d127a0944a94895884a315bc4a789512036254a072c95b129a0394128428383f21e42128c399253a18043e1927f230255944ac424b82ee00320ffd701268107ee9e290ed29850406204900500b604020f9c5172f0616aca8d41df80b65f0a0eed6ff0b2107067d482e91fe106ae7168e35047234520c7c2fb0661060e88090fb0896366a0b5c38d28a902de94e87c50e7a1e741bc80b70c0251ac29c8f9b0f222a640fc94ff02de5c1c1a78627048e15f4ac18a9e82cf1914ad5415d8722579209ecd43149207f456340b5950e02d209dc4f31a6104ce28f8ca2824b048c52b411d8cc62bac1e2411b850e0f1208bc569092e08341079851090a00da086c36d04a20e2c1b340f58c8e0eb4ab684ef1b220ff444282b081cf0154ace40e586ea0df41bc894914be252a06fc64d0f2a167a05cc45108a6598205bc379073102ce16b80af86fa5872042c45108a640b48ce9032807b0b9c10980ad015e0b64814834505ce084c05680af00a600f416c9029067a0c4c3f9843f206e2c34aea8141010a1604816950b2cc21e8c22c8467095a1c448178d65085603ac11f876f0ee20ad435386bd322d021616c80850aca15f43d187110e4e08fc0f09636810b0504814833d062640dc05986210afa1e8c3ce87110f6a186c30f8085048902ce0a09029067a0c4c81b8c9926a2220c30080851f2a3594230807f2c0223aa057c053007a02b4395821300a600f405695d513a2277c16f87f313c6) (q (ReplayFast.packedGroup 6 0x127428b45358b12176227cc1510d72001a24ec3bd2345018e36380c30c12002c28a863f09ee13bc8bf84a500c61274003406380c6178c11d8d271a5234bca708d2c894b162c351449d94e2040c6e643bbb0d25d14a1e808b1bc63d4406180fb0a2a13dc8bf83bb1f76001a1ddc5af046e3a2c756814b8296399a022c65927260ce41a486bb00890d26469812d2dda5e2a0dbd3bd0bb101161dd828100d21a549c992030c8606dc0a883b307820d243048063055208ec6978d17062a06a40228057052a508a022d0b11a56349c00580e3008a129490c821b093a34b42268aee894b098c8eb8715094a34b40818138836f0eec858828127260ce49018643036e0f0430484f90d6e086c25e81030272486227cc05728461fac57b41b7a7260ce414083bb0a1242c432c8689006613e428981b70a6a269a0dbc1b702fa16740bc46b99c0a39fc9c846898c86480c9c983390cb20eec344836d000e086c21e96ed1f26035c28997df22fe0da41b283b10c123634970823b1a091a2628486888d6f12744b24689a67610f475c8178893326dc110896887771a5432c866f27260ce47f280cd018e035c26486890a265f7c277917f034e18241dd83c11bfe126487546898726017445942818cb24e4c19c86430d6e1ae48ce83d905021a24bdb4281a7260ce4ba28d1f1d7a3aec22982808d734e4c19c97450cb21b1c68f8ebd1d6e112c140c281000d1ade32c939306721adc35f862b000e1ae4363d47b02591afec34943d27fe378c7a88eb100161a3c1358ea08d6f1adc35dc08b0112031cc4a46b78d6e001c35d96ed0d725e2c09646bb91a61ae668f82811d791ade6bf821b11a63ad468f84511d790a2614488c68d3f15bc2d591a90bd51a3e75d800b1d6e537c75a46898f265ae2341c4590a2919de1d6845928f519c6a92931e8cd73aa4756844d1d551956b53964e8c573d646bc8451089641f2308c815079518360e58f1a842b4dcc7f38fa680c7018ca428d9480c7085403145e39636040c0a842898c12346c2f18147051118263358dc9047a08ec75046079cf2346411d8e7a8bc7346ca4245bf85b2594a2d9d779006d16be6fa8fe91e96050c76a4597a5260a8a2bac569019e3b6c7e188cc87cf0f9c15145738d26174c33790530ced0f9e072897312ee25d47ad901707da103c08f897b1ad20f9c2a54571892200da2a5c9730a9625d22a8c53d0621152e2a5960d12f5152e4be97f101c914fe16b8201135114b65ec962687cf0f9c295c6430d26000485043e7950e14ac1f683e68a5716043d18733062253544a043e7875a2502003c0e5000e26641f397f107710f9e2b4800713320f9c0fc828713210f9e003899924ee258c1aa87551336192c9d8897102ee260421282df074a433c49f4355a3da1f1c137d3f70611001e003826f2406258a137c0e506aa24fc86981fd2c2a0b644cb872f0ade1c8c356826f048e593c30092e7131d0d5671d80079302039400382f113360df416f8e17127e17e41be8653164a02bc1d289970c021d4c2b7927f0bda1cf477e8970800f14b433e89810a5624fc4b1865b01ca1ff43fc899b07ce25c400383b9131e0d544c9452d930214ac49f89630cb603943fe87f913360f9c4b882fb000e0ee429689970a63180c5fb964e8a5b17d42b486430b9a5e540ee8ec925be3de44c9400783fa0b9c16d85791bc2084c952800720690f9e1f3899a8a57258c4cd85f901ca260429683b9211214ac1b789708a5b266c3ff852d03f22be44b8818b085514b62fc97952072265cbd089708a57564c4ca4525840a0392290c37f2c7514762b48de51de114464ce81231531143636990d88a0307e408f91870789139e0b983c489c715a4731439fb09e0e7a26fc64f2089136e8a485be852f547414b44d388123e0a1f5c4ef07d5032619b80c888eb18d423a44d18c8e4752266c5731245131ebe78f128023184400844b98ade3e2a25ac4091c2102f62fc80bc89671a5c482449bae7a134a248c5f9210d0efe27c83be891b4e747e344758c5e3f4218ec31d213110be2ba842e88570bec08b8e6c87cf24fc5d2898087af4a4c31581f90abe0a1a1d5d29d0f961ab430183992b160a3c1d5961687a72bbc1dc8af1081e3d6c57943d1aa4a05f21dccbcb175a2ee47868bc2875706b425582a90d1d0c5e000959285d303b403682e9157a38ec1dc42e9862e0ba455f4317862e1f2cae3431785d22afc1d58a5b07722af418b82a32aae2b0218bc2e9157e0ee455e80ed0756003455d8a5b0c9e1e840368c330c020884ae384db0f86189c39a8317079b0dd41e3c6cd148d0ee655f83ab001a2aec2b48a5b00da218494c87c50e7a0ee481c84971c1a062c08b83d3090d0ee656082a3001a2aec85b8a5a87572afc076806d305a0eac55e856f079a2b021d5c59907720f4455d42e980da38ec076c0ed153906861c88a5e82e336440bc40ed9582068452d806d01da0a8c2398ab081db03b455e856f14fe05c455841a185d2068430082e514fd06860768abd0ade379c55840ed8b3229fc036826310ba2b0432883c7157e58cc3e287c30f9e1cf48c087350eb60eac52d958f2a92180430683d705465bac96091730d9206840768e0a87af01b4619800d15750f1e0bc8ac114fe0eac52d90150fba1e7c1e38a8f0da642fc55d43c7866a2aecb068a9c8757) (ReplayFast.packedGroup 6 0x480c9c98061067204b401d869500521e9486a8659087e198c1d0808902a203941f392970e5e1c3c0558263000202d400582970182116422e80f9138a25ac11092d11a3d03e6005820525a2091468f82cd0d6e051cac283ca8183002c0a8812525a2341205ad393067204b434a8643052a0004901810d0522567a055c151087e084c05a8d1d1d5a3a2c733819d0a4660946854089808a4e4c19c812d00761a5401487a50cb203e2022c06127260ce4096803b00521a5486a87a524060f04083808900e64dcc7f3846908c24cb40ec8517003e06cc11880c1042a38ec096804501560bcc18d868f044227aa055cacf169a24cc4fd4089805200ec90193930d2a435419c812d0782196432180890426182484b8231242a007c27b80aa81130184901939300521a5486a803b067204b41e080890e96041c1de843f021a5474303816b00161fac0c38ebd1cd2347c0a686ec830f088457f4147828e34820b5d20327261a5419c812d07820ef408686430529051e69986171a5904363049097046208cc14b929b003e391a083d393077a1a543218f6517b90306bf581d304661822055d42301550226018952504621822030d393007600a4060806101120ecc1e3408980c2022434a87a508c24e4c19c812d02a226b2044d20327260db434a90d50f4a19643218125021a02241d8838d028e493a044c36d0cb205aa030d2032726022419c812d0d2a43543d28659042601841d983b10c1203e69b98fe708d2118400581251a1a4e4470294e1045901869c9869521aa084c901808906da0ce409687a50cb210fc6c2806106ca353c56280f90c1211840b540619b0a4e4c34a90d504260ce4096920301120db43d286590c860c0c0308367158a5e0c0be854102f103069c98339025a00ec01480c1020e0f1a0b5c5150c7e3a241b2410780521a5486a87a500764e4c19c812d0182480c1b686590c860ecc1d8838d07164eec927814708c2117421a8853052a041a0a3c5150a2e18fc27b852923c653d49568217050a014423684bf234a5432060d2032726022434a90d50f4a196419c821301820ecc1d8860926e61184092800b042607bcbe482211d1903069c9869521aa084c901808906da1e9432c843f0c863614060806106ca2b1407c860908c20496a37851681f34e4c109833907420f04017930f057220bcc6a80dd02a202d47568e671a3a3a2c0ce8da3059d018631f863d0602145423084590862182443e802f00c103069c9869521aa084c901808906da1e9432c83671a9e046431f863d2f061454aa684610c1244642f94089a12e5484a818d4e808b084c4eb80891d420114301813c8113088452b40459d7e3f0c84982d91d6100ee34a80290f4a435432c93930672480c08f803b008a14248308047282224ccc4d80890dd2244c85f879f0f6e24ac30d4089a7260ce490180470a7a1ba4042c37f0181011634a802921aa4e4c19c920307da535483080472822244c0fd403b823e07e401d84ef0d06142201dd061008e504411090ef0dd100a69c983390d2a480c32186590cde011408f81f10076378c04280890a1241849d78acb008e08846bf862b2162086c99d8029243102262c585d8810b00ec08f86950cb219bc02b80850b160e9ca914085a7261a5432c866f007614d419c8de303e2047c901850920c22b2c02382211afe03e402b959f0151011e092896680771a5432c866f007600040db403ba7260ce401d937303e2047c90180471fba4184c4d82890109011e9c9833926e6027c08f82cd078203dc48194e31fba418408f8fdd3136054473280b51bbe504201dc11f0cb24e4c19c920300760f04c34804705020544830989b010b03948698966808f00ec6ee8659023e0a0434a866f0bb20b8c9da8047010a1fac0c340858d2a196433785d91aba1b6c2fe9203276a190c7e996bf0b65011e34a86590cde17646ae86db0bfa480c00f801d08260c1428e80470a2d00ee34a86590cde021401d85d8810b07c408f865927260ce49018085048e0a040b5828901160224b2d80c5003e051c130416bb13603940fe87f10e5e58544b34147a7260ce432c808503e21a54337864328aa0d7c1ad83bf028e022c063843d1ffa40220a3c11f1bfd021608f865927260ce4140989b204a37c4565814701ca0e4c0fe83e702d618fcbc185152dda00840448d0905b202120b5c65927261a54321836d284a05ac1b483bf0f26190427b917e872707f481282f305b20c6c7138073010a4082140c4ef0a12145456c851283e31964901948b212e08c4119803503e2036421e8db10a29011632c93930672480c0229097046254741199527003e00d41c980c501b210f428a8fdd09ee018c14b80ab879228b2031c0a90156000494d40458d2a1964337939306720a0402286c70776018c24c85350a2a015c9c983390cb21b1c34a866f0c8618fc27784a521d60ef41b883c314e205440034499a4064e4c19c86590d8e0eec30483c10a2a13dc0a8849880c74e4c19c86590d8e0eec031849d078213e47c28dfe89f3145427b917f1bfd12769c993b507820ce432c86c71d1e1a5433785d90b165de428a909b09ee4bec8bf84f880c74e4c19c86590d8e0eec34a866f0c8618240318535093a145c9c986950cb219bc19c86c70b12162c28a852909f1162634a865927f512769c983390c86))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc323803b0cba15bc5cd816b00e900ee1d68155014a12240958db7013a13cc78685ff2ada3f7408480012162175428b854704fa23543a882f90d8a00ec0af8d2502ce46cc248415f8686222c88140a582aa17fc7ee812b02be025c052816f0a8a151c06d8e19054e00ee31a88e3007505be0aa83ad0bfe04ac27785170a2646fc32e8fd282bf05542ff80010c8e127c8d28ae482ab3f740958109000213bc0aa91cf075a061cafc851726de14540d98e4d0c72057c6438def0baa42d47b6415f9fba05541d6812b030e145c72691cf03aa057c6718baa82ab042419e8fdd025604241d695f7030e57e41ef815502de321c5f4416f801a125c1dc8397140a43ec0c19101088e05bc87f41ab828e085a0c3c3d92bed05be07f8eb909c905ae8e385770921054649b8298825736440848151025605ac0068a2717dd05ae0958a271d35059e97282a0825705ac0b381511fba052c1d6840b0256044ca368109001a36445f4416b82ce3f740a583ad081604ac089946d081236445f2416782a2055600086470d3242820a8c3ad0296042427780290cb2145422c833b0ce9052e0a583ac828f00d42fc8577028d052e7ee812707f213bca5b8d9102a2238c0a58e7282a317e4016809b01964eb425c8062829717e41fc8d910002191c12b81a50be2018c24187390cba28a20a3c25700c5005602e8014815b0eb405684ef02ce12d209cc029015a19842778647026e032419b832d242a237209bcfdd022313bcbe983ad002b0054095410f8bb21f4a084c045015b0bf417f956d015a027401b83e12fb102b6022863d05fa0bfcab685f909de17c404d8037075a0f64b934083813a16ea031c5ed0e6e17c2022cfdd008a1984a0185690bf20004277864701063c3cae78326808b0eb400ac4fb05fe007401580310cc200540319779266a044422d8459008a1a4486d80ad0d2e04b420198651bda54942598687071e0cc4bab829b0a5e415c82a8f2f139102b603186612ef2116402290db09f64cd400a82ff006219841459880808b018c00e8031002a011409b812c808b02b40de80630cc25de422c845b084613ec99a85130a7200540968403081204244de89c326da01144c441098f2200a45f740ad80c61984bbc845908ae00ac00e8031022213ec99a8513002a044c0968647015a5b24330977909f6042417f803108ea043c1989757245e074c7e2410f83720ed42f0934e821313ec019801d00565b247d183b11aad02b6323802b003a1984018811109f64cd417f81d52d9202b40dc828b0f4a19f434e934f1f8a17a41b492cc815b191c0ea96c90cc213ec99a80312ef20bfc1988d572eae3f12031c01509f600cc00e802b1c9e051432388851ac501166b78d5f00890056019802b006223640a58e4f0062007410b86612ef211646eb845b09f660dc289802b006200742f280ad006623640a081390666005499e8109045e4e3c06282bb00c616dc01e4109802a10fc17f8031225e06e401e8263000235c408792d1057a4d040d540ad806200ac01988d902820bfc084801d0cc20c4c0fc814702c20cdc199815f2ef222cc264814b087e179422c801502a244bc0dc80ac821f17fc1508bd5014a0b0a056c1f928ba0bd415e80db01ba03dc0d5804303f202b4131909d01424b443618d4724ba043a0a8c1f9003a00c4117938f018a0aec03185b70159052e7278f76828f07e409cc2ff14ea00cc00e803100562364330977911661324bb696f3086e37ea09ac6451646396a092c40d07f6213432284370b9e159c26686b2822310d4bbc89f50a290436a0882013135041e96b83ce81f319746e740c18d2e135a05ad00d0aa502ae0f28df880c30fb48e040478c9217ec19040459a8e0554791403b86921b1a014c6950052195c33785d1008a00ec174939306721a547fe866e8077011c7ee86950cae19bc030803b09ee2a9201dc6950cae19bc9c9833901ca173490186430c8202ac28a85ab0076084c8e38eff060900ee34a86570cde00ec9c940ab8d2a195c33785cd2726549401dc03b011316c49b740618c76169428a4047a7260ce432b86950cde190c05540458052011434a86570cde4e4c19c86432106011c27780611fb9011e34a86570cde17340bc970917f901169019393067200a432b86950cde190c0228089016a011c178831b0182626a02cc417083a016440040c18fd6144205ad3930672190c01486570d2a19bc2e88089025a081405a97451bc63d44b2d8ead0cd63a2c0a58006816b00a405a93930672190c32b86950cde17340228089025a081468e87eb042502d602293930672190c32b86950cde17442e68089025a373c1028d1d2bba349c1098d2f174e2674226889f1a5a10ec2f18138811313bc7ee808928f501d6b5c884b060901169c983390cae1a5433785d10c8601140558fdd27260ce40039203159602d45788205061a1cbc3cb952d0ac615943128731054a01d403288d70d3604d4088816f176a51b40bc40b58c4e4c8a055c12d28f613bc044c5a500c35ae46a840458d2a195c3378643008a13bc7ee8f81023e0bbc7d582a4808b1a5432b866f27260ce49018079040a01142c087a30e66570c4b3404580f217342228451133a17dc022852b02f101162b782050426250482587990b561fba01dc15107820a22014c0290d2a19643d28677008a) (q (ReplayFast.packedGroup 6 0x74c10d809583f2139a02ac71f011e024c0aa8055012a07e413a8822812b07c402ac15503aa015404a840f042502560ea920b00aa07e4768831080ab07540aa80950822336c02a84810e3e023c04980f680ab104438f808f012635f402a905b01ef2444a9c8826812b0754279808d2416075408b81b502aa1c7c3ce808f012607ec31380f704be044c8c388f107da025400583070afe074204ac08d01ee097c478880b012202540f7848f1d060c1c7c44113811a06d407b825f006e0bc40488095023e044c1888215251647dc13e8d4d047a3e8213ec647016617a414396b90cc20a0210ac08d04be00dc08988d9022e0e8405986630122023c6d58e030bd257f41a140f785e2189c059808d04fa0a1407b8e0102260bdc01b8287042a0a02142c08d012202540498f992272044c17b40f7811a11ec2478cdb0502085401b81130152488c1b580c501ed0a0614280b284fb0bc431380b3011a461c13e8281091e23c410a8285801a221a140c0950126408c1838ec484fb023c0498e25060e002a10ac0b3011a00c46e585771ae6122c10e88ef0c02037a0fdc155022e02cc0ea920b0742198c185811f230e00f20f7c08d04be123c0f7825d0bee191c1ac835f29c607ec44282150c6a3f6210ac0c70c2a17aa0f7c117012202547d2942306be53940f741fb822e0e840598663011a39841a141b58c7e0bbc185811f1dc637544254155822e07543e7875b2416023412c81551dbe3f041b7847303f609640fc830905de3ecc0da83d082ab482c0ea8117016607ec1d0815483f740e40fc83110612047c17784c703b30e7c73641d58e7a02340ec88e503aa226c0fd818b11fd07ee0ec87cf0eb621540598f210166045c10a8c85001907660fd882483a33c444184183ac1a243208bc0b3022e1994059864b10e202cc325864f112207440ec818284e704240bc41d98166192c0ec41d183a202cc08f864b1fba2432138c3511159086e43395411149085639e889b03ab550442a41178306075410a80b3001a045c47f8a271241045e10a87c32302023410d8601022e21044388521108a062c42741178ad208543e28271241602340c59039022e07e4b0f8e6c84e31cf4aa0920b016621ccae181f9050e226a119c259031615d210dc2150f8a1cf41199863043509b644c84c7113508ce0488093108221c461983531089086e3e2873d2a8230cc15142158166003410a8831102e15a410d82871049086e3e2920b03f2570c40941f18f2202ca0eac7c50e3e023c049821b03061f140ea873d03e208cc1748a2710a908cebf880b2846304b432397bc83e302cc125881b2a82204a0eac7c503aa1c7c047809303e208c410d88128463618c17441f18f8a05dc0f842158f8a07ee38f822c83e31cf4aa0871f03e2206c0fe81d283e31cf4aa0889b144e0a8a0ecc1771159075639e88672a8205dc45241d3811e024c13841839092060c40e808f0126074c3e2871f0841060e0c180b303a61f0c8c088d103aa297c1ba83992aca07c20eac1d30f8a1cf40ea41d381664a744684183909221dc059808f0126074c40e8183119215a450b872104ea07e414388b883a721dc059808d03a6232450b873f03aa0b2c45a41d3801a02ca0c1c08f0126074a059c183016608543fb81d9024621220ecc0b3030622e40fd808d0122023c462869303b21c9437a8197037a22f445a8f5b09e2405c9e5822fac1e13cc05241d9830602cc0ec881d045b023c049821b85b209ca10ac0b30306212410a887703b22074047896e842b07ec0c180b32cd22312059c1d90166204c0ec80b3105602cc0ec8091011e08543f481bf0246065c37a8759292d08560fd869301660764b348817107a0b7c05981d903f63c94592820511de5d5441840b383f6086c10a81f903fa2104100952b10ce5e5447780b310e1085610a82d7011e024c13687230eae086c42085c510e1086e0ec81fb011e024c16d8f110e461d5c1d481bf04360854036421b83b207ec0fe806c842b0b6c04780931e221c8c3ab83a90e4247b40c8831080db01b4b3480e483b3076448d81d9121e07640c188bd042a17e40ec81fb0d26190c78f9755113a5e84477421583b2060c0488093117a244410a836f10b222741a7873f23da529a10ac1fb0d26429a0ecc21503f624b434981d9042a22b40fd8643278e23d20ecc2150436405c08f81d88437243410ac5f903f6190c0c18215118a1a4c78f88b9069a22d210ac5f903f608541b784732b2623a210ac1fb042a5eb415142158122024c1a7873d108d07ee48b8929120e3c3447941f18a0e23ba0f7d0fd1fda0e8c86240f7811a036c04880931c023e5c07980f7063e352a0ecc1d110e107564499541109106debd78840830700a443681d51072023c04981d9036e0db445495410e821c8ca9c8931120e060c78e8cda83b317dc47941b783b246840db41d98c8e241a0eac1b7144e241a0e9d5392bd21c820e8cfbd2a8106de01489288307023c04995391262103c47941558cc605520b7c12b02f105ae1f691ae82bf198c01e41158af200f2066d7f305d1029602e95f7076e1204bfa40758136027406580cd276500ee323800102560eb47ee956d007617f4b0684010ad201d408a81272aee3edc0e88eec80eb613c2fe909b1c5200da01dc0a5013a05542798f0d2ada3f741d681090002) (ReplayFast.packedGroup 6 0xb9c2df81fd205203f42e68b7b022e18040aa82472b0505560fe916f20061c841ba870d2a5e0874b70411792be43341ba82c92a5d044e08983b9022e2a2454586ab1519045e08983b902ee045c5108b7d03fa0d5439087551521045e0bb929d0f8a1f3c38f875b022a0dd48fd8399140e1804045c08b2b05045617d865f0655044e33181770229043e4e990c9276227e207ec2e70b7e432a046c2050ac24c8c8878191011903de57d8fad0a0903b62a095b081a7485c014833a817339dc5fe408b848e579a033cc2124263062027c2d905be283200ecc1f061e30ac00e8bc9242630a41878c2b003a2f2460186d3184a2ae40029659162d00161878c2b000a00a45cb400595720c3c615801d1792013c6148005184a1584601952d05be4c8c3d1879d023e1d6c3da90e70752187c5f881bd287500161878c2b0cb600745e485d30009013e00e8bc9061e30ac9098c1e808f5fcc612401d803a30ac0238c252fe22ae2023c01d1856013c33487c52416011c03381f92b862ae2033c047003a30ac02786690f8a482c1e28ab9276e300c78c89ba808f00746158b17008e019c1e28c030f5e3c64088406795722c5c00e8c2b009e19a43e2920b03f24a4c5af8177003a30ac02786690f961c3c0fc8067137601e412282df172d019e00e8c2b009e19a43e2920b157207e49498b5f008e30a458b8f3b172e0b7c00e8c2b009e19a43e5870f047e087458b87c524164a4c5af82fb0c9a5c52023cb17008e2ae44dd80790cbe0074615804f0cd21f2c38787c52416019c0fc8245252609045af821d05be034c5cb40678ace007461582871805011e58b865f0b3200746158067008e022a033cb9715720b7c00e8c2b009e19a43e7875b0f961c3c3e2920b292e47ec0cf806703f2022e74a8c0280cf08fc94981e305660e1c9a48222808f07e400e8c2b009e19a43e2920b06662ae49498bd316bd0076023801d0b9a436c0bc8047003a173473a8bea803b00744dd8079184a00a4076401d808e190c0148b9705be019c58b8c1f0d265d546128ab9003a081483f8b5f278e2faa023c43f008e02e403c89bb01162c5c19b810e8117011c04540b9808e3094614843f0bb202e461293dd01db2e5c1588ab881732c5c55c82211df6081496140478bea00a45cb82df017226ec03c8643009e307c3498beb008e1a146ca82e72f1209ecac140b99852013c60f86932cd200a458b8b9704420b7c2fa8569208e418c00189272e02361a027c04f061e30aa027c04f00ce2c5c62b808b984a300c55c82f11fba0eb408f83ed054901f6000823280cf59a460f404f923a26ec03c851b180630ac60f80290d26196486d83ad172e013c61297550b0630a447082df16be0e0c25a8b16809f55145cb833b02122ae41688a3e803b2ae417883a10af228fc10482e704260b6418d80b92069004e009826904d632e2009cc9704ce3262007c0c50c2610f42728f87173d0026a0c8e4b003a030c06e80ff01fa03ec89090cb001e004c03e804f008a3fc47aa819d00ce44947258cd903820f6c88e84a700121be496e82d529ad00263bb86c108ee0024bdc4013803a03ec7f894191c964ffc647400f803a03eca0c9117001e4ffc045400f803a03fc89084a901f63fc407e90cb01ba050489284471eaa003c0ce801307e5013e131826b27aa4b7c821401d810e61ac027910d1dc2007489480ed222e449410f8f5481db00748948087009e61aca0c910d1dc244947258cd901163d54abe86dd0eee06247d481af07b644741ea84b108ed022e11a8ee0803b021c027986b0042007400d808b28323b848868e4b046a06240d98fa9224a05ec0be954d20b644740768385222d03b60d984c92dda036c64381d7038657441c597fd161102ce0b38e4481272c548698a3c812323e41e2408f970e2e34a1c8b88811b4bfc3d14061935e269403089c7081e0f8c4dc40618a4a2694046898b01ca27044d789b90d2e191c10180e700c20f9a046c9b9139626bc4d2808d0a96039404789c70326251c1b783a11cee3c3434c408f935e58344d2408d86f203944d28af928c242240fc873b138e50244d740558ade0f92022c08d00aa02cc02287c50cca188c94e8183078a07e40e986df10e1015602a808d816601143e2929d126a5fc44384055816601143e28055253a02340488093011e21c40c183c503f210ac138408f816601143e2929d1079015605980450f8a4a6494e8890808b023c02a80b301ee03b494e82fb008a2432076c0ed03f2023c07b80b30f22045c1d0831881ef1cf408b809101ee044c0db8844822703dc02a873d0166550494c887281ef023c02a873d01664a7407b9541115903de084885481db015490580b3253a19948bb8870811f1c7c08b808f012603b407b882503fa215207bc0550e7a1c7c059822d10265504ae3881b0cca23bc327856f2bfa205a076cf1100aa482c059826f1025015607b805503aa045c1d080ed022e0e840598663007503de02a871f022e023c0498f111025015639e871f022e023c049954100aa03dc788881a81ef03dc02a81d50e7a044c0fc815502e6086a0aac055040a044e39e95410166482c1888309023e189c311826d231a086a07bc0550e7a55040ea920b01ee206c08995c3021221ca089c73d00aa02cc0fc83c5040a086a07bc73d0e3e02cc04780932a72))) (q (ReplayFast.packedGroup 6 0x22c1dc80a52fe22a3a052c2350116095400287cb0d5a0ee4052824b0bbe5fc454b80df1526197c08789d306ee593c30085c2821f289c54540a5814a08d40458255021e2a2c544834d1519043e00287cf021e2cf400e874316e9043e1dc872b03f21e44240818b01be043c04c82af16f1062e6a28bbe821f001406f8bed16820abc59d40a581160ee411a810f014a2e9c5da847314365fcc545410f8bf217dc50c97f31511029603a823504aa0bec01e82591f660dbc8ec8f351c66405c7ad8a1d0149023e12f8362811708d4047810f000a1f2c35687c50e3e022c0c581f90337593c0cd9636831715a4127408b83fa022a087c2350ad2086408781f9050e286a087c2350432023c0c58a210c9600143e7875b0f8a482c184810f05de05dc5038dd923f608743f24219831608d404780050f8a482c2b4821f043207e41438bbe8433613c18482192191087e047818b046a15a40e180050f8646043e2920b309e19140008e4f04ce07e4106821e84cf15a40e1984f04cd062e0c589d284cf336c1e286730c5215c20c5c08f02122a2a047c569046a023c133864f031609b414381f9084909b6047818b046a099c16d864f0cca1f3c3ad968d177d062e11a808f04ce193c33287c50f861f3c39e9181031609b40be8a2084db08d4047826704da193c33287cf0eb60e8481c893923f509b61d081f9253249dc3e7886f0c1d099e2bc83d2811f08d42bc83d30ad24a64133826d14ee49dc0fc83c5050e023a136c7c323021f1439e82350bea15a40c5927703f21a1cacb8287143608d42b482870f8646043e2873d309e0dc481c8bbf0c52153c1238f9d1675062e4e98a9703162994134d0910a41062ec27818b1511099e2b484df253218043e295830e3e482c12396152c6e07e4127c287151509061be87d4846b2ef45e38bcf1e1a2ec2119c09b013a44e2116c3011c81087e18482ef10ad086e5168aa52fe62ff210cc2ef03b3062c0ec41b7836e1f120e7d2df00c5071e0e781c709aa40fc3dd9000842b38ac259420f84fe165c1744203a7764e8c1468f0e80b3577402c40b981722f920fdcfdd1ce107be01092192e5e15acb9641d7800a3daa0ead29316a906be833941c82fb0df4178875b0e661ac41d290bb2b8502665bf808f813205f45c381e10c8a023c5c485672d92559c45d8b8308fa22520beca7b03e25fc45c5409982fa02645c38a0b011e2e240f082e705b2080453d8213100e4a9481485d10e160cdc0fd8b7282fb02645c38a0b2d3e2e2a04cca0b011e2e240f0856701322e2c00287c50f961c7c356964f0c0229ec5bf88292bcd026604781ef1711023e04786031719023e0478b8701322e2c0be85fd062e05e20beca0b02fa2cacb2781d70f6905f60f0809917162e340478b870b320bec0be8a0b0bea15a43bd964f0f664604ab283750d1a29ec0fe88970ca905f60f082fb01322e2c32d808f170e22ec2b4817c81332e340f08313116e00141cc87cb06ea1ab404c834705f606bc4618a0a835f562c0d6828f2c2e0aa416e84ab035e0e0204ccb2b171a023c5c38a7b276207e42cc811c811f2e342bc859903aa026404741d58ca2180c47e937a8133180c04c81d50c31026630180990c36075610787b4813312ac0d681e10ca2180c18988b7055203c404c874d0702080c39781d51ffe1e9c107c79d2b6629ea0eac23703a9080e32886030ac21e5c3d09581221d037e301856101be0a3c11b95d483c3080c5c381f103c1080e5c681f117162b8432786650f86460445d820314f649dc0fc83c50c522e0a101ca7b141607c45c590ab15c107c60f8817883f759dc4c141f1af5a2e0a0f7d0d702f1078e32b977283c300345c541d7a4165b7c53d41d5a52629ea0e9d72f11b215b42c780190b21074681d83c4836f482c5a78a2d2dbe2a92015c663005657420bec36f0c8a0964706849703163de41f440479bc65d142ca40058cca193494e81b702120eb40028a4b15925fcc25a8c34800b06dc1d683ed1fba047c08486650c46188494e8005008e29242bd87a30e66042418589e2808f00140be929d1e7a011c55c4005836e4a74763800482fb06dc084929d02fa58345f841c3841e559c1e241c1886e18c4b9341b7a53a05e479e8c02824b04949e941b5ac3628820d7c74d0131060e34b937303060ddc0c4c7651f4d060e2e7802682fb30bc0668a4282d3084c3c841558bf65c42045cbf506aa1804390808a808b01141d5413f808a624a08bc045027d045602287b88227011490840fd808a49aa04cc0450da1025e02286a08057177c08981150bbe044c0bb80fd0b4e0bec1e282870bf63c0c0aa8099013600ac05f836b30d6383c1ba80970a3605a44014097812e026433487cf0eb6045c3e88b2082ab177c07e83c51e06104c2d38673301a08a48574117945a589c5c141158b62603432f82fb1cba4eac05d87071af503f62ef80fd02ee4124173815502ee16c4861821d022a0dd408b8a85074a59943aa84490e1a090a0aac2e7209200f417d97191076432c32f8645045216c40aa8cdb1ca228d20aace5d01761c1c7a94117a0920b9c08b81fd045216c4814821901763d4a08bc00320920b9c17d8313068e07f486585dd0b32197c1948117055a50740f0870324de093a08bd029213e4b841af8e3d031a3e7a089c11301fb2a5450f865f02ee) (q (ReplayFast.packedGroup 6 0x4fc5fd97db028708ec65b413f81c2043c22e9884821f0384087847082272f54109410f8c8619142eb809d01c103be62786452a4a191c28f94ad18710386c06800718a6026c67e40dd8c8a191c22b92fc81af017c01786450d02191c33f8213074e387420f849502cd026e2288ce88083010401f8c9c811332046488cf5196a337c6778c71062a03bc15984a9027d01de24d8686805f022404d8077005e18b4319832d0762601a044c02f0c62022404d821d00ee0b3432286430c8e33641e083331926320c06b806101ca00143e5870f047e08144d540d78d0219e433f81490286314c8af8bfa8137191406b8213005e190c323809b0a5e00347f140d780ee4ed401786450c5a190c33f80d70bbe33641a080dd127621aa06ec647302e05e206bc02f013b18c499a409b8c8a190c3188ca5266a177a03bc09b013a34fc33f86811e2e4bbc31786790c8e5c0449398d526824ae429b817909ae01da04ed2ef0c860cf4322821319363b9cbe492b1027a0df4667409b8c66026c15e8b3481374ae4189802f0c8637dc17587a901ba026c0e08007301a324c67b8c3b19b216f41a2831f1a0205046708c83095a0adc089409b838201de3218645000e177c67b8c5318f2149a017c6450c86175c01740698c8a191c60280cd145d00be0878cd90782324c1d88ce1033e190c04e873b0c5e19fc0c5826305c2026c06b91ab00ee34049c7802f029e32dc6328ca500d2010c0708605056e475a04dc10f013a062c1708cd90782324c1d8809b0c5e18cc33f886b00ee230c2a4802f18ca05fc0c28c888317191432181c8821f190c322987f25de0274029862f0c6619fcbc4877b1dfe4b34897409d813a18bc33f970100ee043c3238c15155658445198279040a329208bc64702f1043e04e86470c8a303204ec62f0cfe5c0403b809b013a179c680810f271e32dc15a859b19e242c41f0818b020a223cc0e91971c6e066467e8c531926181408b418b8bce34042cd8cf107c219fc017814f194a08e462998d508b660a4251846a829f19147a4410f8986131428c409d8c5e19fc31686310fae4a1498185ea813718bc33f808b813602742f8406d8a5e31a2003c08b005206d40ca806d011606440c5810f0d26087c0a792930e5e1ca43cb918124f2001cb34975512720ee47298a412a59001e03681b50316053c949920b0ea606540458191000e4f8c5b881f1069a2dd20dac195031601b4087808b164e053c0da9669000e10b40df8b6c836b062c036814f164e06447928acc832b06540c5806d021e022c0a781b52b860c4456e81232cd2001a0dac1950316022c036810f0d26087c321872f0f2e3c7c0f88b75140e3d6cbaa83ed294a0ee20cac18b00da022c08781952cd2001c09181bf029e2db20cac19100da022c0c5810f0d26087c321819507723c7c120819313d1065608790d7011501b60368bbb00da237c5e28baf202e13c41178f5a8323043c04597ad0039062e54b808b0316294c0148a771516022c0878693271a14e4b56418b9516022c0879669026d053e10f808b03f25e540c8410f811601b45e68179043e043c1dc9115081e2eaa087c14f05d2043c5bb8bd100da2f340bc908905460bec5cd410f829e0c4c087414f83162ddc0a78bd0832308141dc414f95ea0df4174817917822eac278960f0faa0ee2087c08b24062bd203ec07500f901b6045802900da043c00e8a97043e022c3218bd10d263c7c5a28bb3177e13c47ad960f07da0e741dc410f821e01b45be806d03222d1417d8a21152e087c0fe81952c9e18040a7872f0e461f9c1fa83b8829f0654b27860103fa0b5c188824b07720fd4ac187210e46091c38687572006053c962419583fa0b5c3da87b70f7a482c386875b258a589c0a7c375029d06460368a21152e0bcc0da81fd16de1cbc0c883b8821f01b40878afc83231c8c1fe410f80da2a5c8698a2080db022c014810f0322294c03689d314ee51841ba8a5f21710646042810f00da274c11a8a64821f043c042810f05e201b410f808b032a27e4ae08a0706fa405460b87db241606441854195821e065411ac21f01160dbcac995c118e62dda0cacb3d16720d3459d410f80da022c08781950052281a0cac06d032a043cbd089f8821f065411a821f0116190c0878251159a08648ea8adc84a3166412897ad011509460458ba9176a4ff4127d8492f9e094211ac08b0d26043e0878178832b01b410f808b0c8657040ca8a0715ba3c7c3498272832b180c328808b28c20b7c30d83750f6a1edc3de879d24161e7c3ad95b3292e0f4c32d82fb03220c2c313859f043a0cc20a7c08b062208fc0a7824480db087c04582352b8201b430182630b7e593c0fe87b50caa1c7c0ca8276846b01b411a824f0c06022c6f0964f05b207f41e987b50f6e1ecc905870d23025b7c18496e12aca2c9c177821d06ea575a127c53100db01b4301865101162994127802914ed093e16d973e80db087c04595c114ee08d430182630116294c14981bf00d9092ea9487a30e66586c177808b0a5a0b44a44853f06ea053e0a7821d0d1a001a11ac6510442180cb2787b70f661e7c8c085a128ca108cc2e421f843e17dc544421f843e17d41dc421f8316087c2fb8b70843f17e40c985f714310866b5587430fc1062e014808a821f042457a40a5a4ee1404113408b846a) (ReplayFast.packedGroup 6 0x18c43168513002600fc33f86810086191410980511c3a079c83d8161005e059c07993a3265a02ec005862d0c66205419880168087012c28f80430096242408f800b007e004c01786450d02190c33f8ca319fa11a4230846719ea33bc673852f05420a64079933126e60b14648814119020674085804d19f6205404485ad1aa5012e00580130c5a18c49248647009604b433f802f0d02017415080430c8a190c036405d80964dcc009404b807e004c34086790cfe05845fd400b802600bc340867f00963c54005404bb07e004a005c0132832004c01f804b02c2010c02e800b0266010c32286430a5d002e0178c6918da09ac005405d8c86191c51a404b808600fc009802f0c8a1a0432186470cfe378ca1e82a1301601740364043809600fc009804302c601942c9805f1ea10196025803f0026010c996802f0c5a1a0433f863100d2603c28782a10532132c162881880bf004c3168631244e164a025c6010a725a8c01786810cfe00fc0098043265a03ec0d988ed0532191c51b93310095010e3238601008614e402f96a30dd218bc33f808b0086017c08f8065002e00fc19980130102180429c96a30c8e20545c6851f005e337c66483a31921005e0098081005e1a0433c8643002e4ed4308406580be147c009802f0c8a190c6648cfd0bb660fc2d68ca3046e32d202fc03f0026191434086790c8619fc02f806502c2177c5fd4065802619fc6f183210f21017e01f805d002618b434086790cfe18c49248bfa80bb004c32381610259010e08b86790ab1010600986450c8e604a01fcef500263364230983a807300143b98454802700e401f80130082010c02e80ef0cfe00bc340864504262f5400f829d2a4a190c323966b047632cc65b85df00be05043388c6b02a632d202fc43f196e166402f8cad30321ad43b39165086e32ba02fc647034e60846578cb1260a04c43b8806518d5017601c867f005e1a0432280130086084c5ea801f053a549401f85990082190c3238cc7188632e46548cbd2cd6332c2ef843f00be3304c1398211992331402e930502621dc463680658d7a5b0202fc599005e190c21b8cc3095245946d4876f02821a9c1a083132839017601786450c8e05040a9867118d900e6020802f0c8a017410981e725c2098c70e805f00b600e46638c4318c63304636844f25a2054c664403980ba079c70e805b00be00e4322821304c64b8401f80130082190c032823b1966317c6568c6b196e154c227900d25a232bc0a986170b5633fa032c04100ba4b840f38e1d00be00e4322821304c600fc3218c4d186e311c30b855318a6315480685ab1891017600980438086019402e8c3e80cb08f40684043805e310c0218c98807f004c01786450c86175c62981431995004e01786450c86004c2eb938f18a6332c070802f0c8a1a0433f81e50225004e009804100d601bc032801300821914109803f0b5a038201fc645042600fa037c013008216c42de8cf70c2e3402032c01300820194035cc530b5a315430b8c4c80cb004c020806519da33c42d6861719e50196009804100ca16b461d800708de01ac070406584c6004c2cc80410c8a18bc31686430b82177c21f806500de01dc67591650ed21b042a9823d18ce02ac65340778c2e004a037c02f2cd6190c67c8ce5055612dc6d481150282335c1a0831f19ba06a463f406580d600fe01f823d194100fe30b823d194d004e2cc8041005e1a0433f8ccb198e310c2d885ad01d6330c666844900f6004c631803f053232f40378cbf18fa0adc0d48115238601dc660403f805e01042cc8c43199616c466185ad199a331c0098c6300f6326487286450c5e19fc09e8cbd007e3304c1085ea807f0194075802f0c8645946d4926702820d0418f860b197e31f40d480fc802700bc6658cc701d601ec64c803f0892191434086790c86191c33f809f054200f429786871ebe026c00982c12f2605e40e381068137028468986c280f700bc322864300d6625c0558213198200e46318263016901dec108cc480d7017cc4b404b805e004c6318c5d04ca3182020c62d0c62010425e92548083035c020806b1945010603d80d7005e0104025802f1932017611d8c94809708f4021c2391951010606b805d008601ec04e809b01ba118c020843f009607b4926807701c61ad43b38cd308523342071c02f0e12323411e8c8a80ef040c419404b858e118c21f802f0d0219fc14c80e30d6a012c21f8709005e1914321867f047a32340d888190a5e01dc01e40e388c61d9c071843f193e10a464e40e38ece10fc017823d198610a466040dd994a00bc06e409d80f6035c017810f0b3260e203dc6430c8a314c2eb809d00bb035c32286430bbe314c6528cfd00ba0522025c02f193203a403d814d18f5010e021809d0095037611e8cca80d700bc627823d1991010e04d80d70c8a190c00380dd1216001c01786450c8e05246218c4518920aa40358443188e105c2448495189630dc257804301c609ac8eb819f035a30f48db8c508293001c017844b047a330a06ecc3f193e112c651409b8096026c32286433069026e6298cfd086e017634086790cfe001c04d80dd00ba04fe28f8bfa8097035c0179839027d01060208c47009630fa09fcc53021f332c070c23d1949035e06b80e1005e191434086790cfe043c22e8c531996)))) (q (q (ReplayFast.packedGroup 6 0x18400e837d00be1a4c03483a528c61d5c29c86ad0aaa133c30f406985be018201fc00b00c20b7c022805f00962adcb348a590d26216c026801d0ca602bc54d8aa50c02349401f8f6480c3013453e804500be012c5ca966915c60bc4030800724262e4c04c86d3269a2e42030c04d14fa011402f804b172a59a457182f100d22e449a6806103c62e4a034c01d00160134022805f00962e54b348ae314fa1a4cbaa8b9321a628342fe80851e3e2cb2030c04d087e29f4022805f00962e54b348ae30d2622fc2bc801d00de17643298b810fb617dc04c95931a4a183401f8601130e1a2c29c97c6808b011403089b5134e267cb078173081e13d495a850880c3011402689850096017c030801d0d2603940c9908912860f9c044899e8097012c034806797fa5fc4033406980d201b40028067009600745f688fb169e0bec0ec8b85145901b6025804d170501a6025804d03c2012c0368b0680cf2a94025c04b00be198c026803b009a013e2bc815e8097340c0268045009629f455980e51d2a07e433287c50f961c7c356804f1a0e0fd44ec404f9536012e025804f049e013c3c8820d008a267c47380f6809f0134b06879103f2013c00287c50f9e482c3ad8311144a2e645c0404fac1a0294580404b809a198c01e8109009501160a08069000e013c03380451b221e440fc810100962accaed8004808b2f5c033804f00d200740038bfd11ee561c0228bfe80cf01a4003806700f63644552407b9536019e027801d024655ea027c07b009e024c026804f14fa048c0458a0d00d2001c02f807b24262e4c1049324809f019c2bc8069037e022c003805f00f6484c0268ad1009e0ea43a9879d241615f4c218dda80cf01a400e81bf011601ec003805f21b6174c0338ff91475022e03d804d00be01a40039213003a022c53e8ab5037e19443018c172d0a0dd41be8a6b14b20dbc32d8f05063a063a045c04d00be05040348007011615cc091801d0d26024c0df8f7516b20dbc05c409380d2001c0268b910da62e0a045c05f024601a40039213003a022c04981bf1eea02345ad4093809a2d5c5c9408b80be1a4c02680891702017c349808900d2001c909808d17cd01ee5f48069000e3644600406980be0134034807b007601a40498095184601345ca81bf0116048c4048a3c812b01a40268093172a06fc0458123012a07e45b6409580d2024c03d8be9087e3a02049c08b024601ec681851b012602540df92db0cce1f143e6920b0d5e3bca04acd03009a2e4404a95a48127146c681808b0246013400680051efe1f143e587cd0f3a1bc490592a50b921ab435781212fc207e41058093037e2cb4506836f003a037c5ed8b92812705640ad815701260fbc04b40938d861bac3d68197034605d2045c07b29aa01a455b8d030a36013453e86670f9a1abc0df807902b501ee552804d00f6146c00e92010f8a1f343e7920b0d5e1d6c04c81bf1de60ea203dcc0100d3017c0348693028201ec08880d280f73f74034c0690246017c349804d013206fc23c9497169e1d4c9058bd7062202240fe8a2c80d3050402f804d2a8a0cec0a081371549017e034804d171e0ba4151805f1832422400e406980d201ec174804d171e022c60c8ff70fa9022e174808b2b8658540fc90391471022e0268b8f24161d4c7fb91fa80f701a4587406d8c9e54d43aa82df2d1a0c3a034c06900da28e460e813902f101b600e82e9009a30745c7817917c6064c60c85fb081e44542988c1a80d3013402f806900da2e3c51c8193183101a602686630d32002c9e38be280bf05e4b068be2809b0134034805f000a00743e287c30c96482c03d808b012628e4b088c1917c605e420784ed07ae05dc1514093811601a402f801d009a024c3c881f9276205dc5a440938016013404985fb309e409c07a807b00d2017c02681b70009024e0268177011601ec026806900be00143e2920b012628ecb6f8b588127022c03d806900be2b44395408b809a216c54d80f51549022600593c680f70134084817900ef002cb50406f840a4a52036c9d9019a2aca035d84f1c9e15a427785c7115d01a6901804c80bf30045f4891901ea013602f8029009a01a45138c1c80bf002c014804d00be308c51e8be9156e082458a801d183a1a5c2fb940516ba0dfc93d818d12dd01a602680291801017e014804d156e2c54178805f147a024cb0a896f05b21cec397809f0ace1c8c3568be92bce561c1238007063601e40308c0100cb17ec2078f1902aa128490c84cf097610cc30e405f80520134c318c1c80bb17f4268404d8016012c00e864b009a05e45838bd70bf654d4813873f0fba09a45a7404d80960134b068b00809b012c052960d1535012e0068b1115661aa45fe40438d2e0852020ca251b2228b2018c5770062097c180822d07ca56ba01fc5770062007c0d2848b06e500be189800d005e02643548a80805f00fc1898227023e00340178fdd182100fe189802f001a2b1a017c64f0cca1f3c3ad8c40802f15bc5d192e680275e4cc00400b80161a0433c86470cfe005c096813f3012004a00bc017002618b43189249002600fc0b08e22802f603477a8013002e371c7114017800e002c00b8041301a33a42268cf6802f001c005980d19e2111c67b400b8c8a190c485800b19fe00bc664801319fa11a430b8cf48017) (q (ReplayFast.packedGroup 6 0x2760058e088137002c42b40998016409a04bc00b2f750256005976e8127002caa5408f80165b22046c00b2c99022e00594008113002c42f408580165ae2040c00b108501ee0058dba80eb002c8ea407380164852037c00b2851019600581f480c3002c9aa405f80161a12016c00b0c81009e1c891ea803700143e2920b00be009c030801b005a01940fc8051265a4ca494980c50186030415191b102564b7a032c02d00c23644343402d80c2009c039802d00ca1a1a016c06f004e018400d805f03f2014499691e12652030c0638075071246c4a2a81e70d2e00b47c883af0a9901d600287c524161542039c06f004e018400d807300a2085c99481e7018a031c07f804323622d42039c02700c24dcc34381790d2e0622037c02700c24dcc02f80050f8a482c949929703f21a1c03281790d2e1d94191810c80cb4dcc85485fb080a3f3a030c663004e0d12016c00b0c762632013c05f0cc60ccc03f816302c2020403280270a2e00b401e811b309e17d496f8e5d03d61314aa6815c805b17e47098a5f04b2068440a85ee804f145c03081790a720184bf88075010201fc03980050f9e1d6c3e191810f961c3c016802708d21bbc0378b31166e4f4ca328b32805b002c29c80050f8a482c331929303f2046c01e85f921020004b9388eb234a00b203ac4650dde01d40058061010201fcb93802d11d5009e03980050f9e1d6c3e5870f004e01be16f91fb04860dd410e900e804f009c598406580be0ccc0b1816100c201fc230845b08be05e42ab86ef2fe210bc03a884d0cc644d401e853918225a8ca35860106ea069410b843700023964897402d805a3954a6480050f8a482c75c8e6f01b60894a3b837505860e44a3581f703f20752030c50908b65f6202fc06500a201bc199816100f6017c8028061042501eec2793a280bf00143e5870f00e607e402f406f80ca4cb417486632652006c1a280c501860302032c065026e002c03282e90236198c5578aa901be2aac1a2869700e2060a032c11b05d20ccc03f816301021e4426c93cb0aae151c33e8663007a420403282532be63b7c176884d259a5e3c89740658cc600f48408eb901b5018646590e7202e051a02fcae914f5006e00d80bf2481017603491b300a6198c00391250b1645c488585dd223e110488985ab0b69003e005800700a601a42c58d7b097a16140238e9902da07140e591a7210a4d2cc2793f315be1354467800104ba003c976404780be01a43318341000e01740728079008d0176331803b000e017c0348de3068207e4774805c80bf001c034803b03f2146cb4d805da4ee259a023cde31b4900ee034803b1bc601a401d8051008e0844029984f1016017433180090bba162c4e685f51eb61a7c9b7405d82c21412023c06903ce014c2b68035007617d4ac1804700c6103c4ff4047807601a402981e90cc613c4023800b0b46177201dc06900a6018402f803b00ba077c7ee403b9fba01a401d806103bd00ee331803b00bf0194030806903f2017c748406580c201a402986630016103c89a85690bba01947c6908d098d0196008840f14c63974037806480c3014cb06805300d20eb403084e10b16161c2c6800700f63f4c362407b800e014c03483ad00c21384c27858b0802021403d86c4810b10042c3801909de405c0b289f30a2501ee8e885b909863ec2030c00b00a601a41d6858b0802161c2c6807b0cc60224c27808510f213c42a191c7067a4744030408980a601a41d6858b00f6017434b81cd1d3e02c445393b509ca21e408281e512c10216c27806303ce21e203dc053003e006c0108415049901be00597cf23a213bc1f8406da53a410433240698016014c2b48287078a336c1ff85fb03a25464c278069109601b46018179253a409c3e781e1160e05f4552406d80162e7402a8de704be13f42d1406980a615a414383c502f23f5c0298569050e01a460181b7253901a60298569078a336c1ff85fb03a25464c27801d00162e7402a8de704ae16a401b84fd09fe04644924065800e0d046bd406180a6001c0238d9e80bf001c28d89a080a7003400bc053002e057a029c01700a600bc331803b1631014e00b802f1615005e0038061002e003473880650f8a482ca088052802f018400b800d000e017c28d81fb12d6047c113405f80be005c70d800d16210196900917a80c30184032805f801a017c00b9017023e3c34594406580c203b40bc4061801a2ff400680171fba047c1138b1080bf0ddc00b807702f200343548b18802f0034554800d0cc6177c02f8ac705d256c429c96a32b1618045618db9002e106a02fc0070cc60d04072800912d9014e55491f11615011e023817909ce378c00481611fb9011e0238663009b0cf40044047a26a466c2b485f51d3e011a025c473073d004e2fa84db002501160478880807f0cd4a324031ab5205e200ec04b00d22fa402580691802012c034801d12320114692806d16ba00fc33e8030807f012c0348919008a017c692801f00c20b7c026803f0c1a02240548a3d00a605cc2b692df17ee0192036c04b00d200fc030821921122be439d8eef184501a600e804500be59a40368b01008a017cb34806d00c21a4c01f806916265d54588908903262b4c04489ee80d3011402f966900da01a4030803f0c06023430d8b1117ee2c1c68389ee80db) (ReplayFast.packedGroup 6 0x8401280230ade00c2012c56f0466031406a82531425008e00f8021000215bc32f80d10bee08ccad4808b011a023c004866300460604013912f0452026c20380a70bbe00ac26a903f0946223402c800d0ade00b4a21850b004900ae33185471f7206ec0298344804f15bc045808f01a2008c0c080010bee08cc04695a907365adcb8f92ef004e095c04d8407014e001c2ef8059064a0e54a5686b8804f00042b7808b0be248c4bad8556804709648ec8fcc8043007c2b795a902f215bc1198009009d007e2b7808b2b5200241ee401382d200262b78663309e17d4004865f1c9e049400983c5003e56a4046802d01161b2c84d8ff300c6428c0f392df00aa1eac02880e1005605dc1a285172fce030c9a58164803f004c00480470bea613c092865f0ade18fc00f884d08725c9a00fc2fb05de18fc1e281f9000a1f3c3ad87c52416393c2fa80212ada070c04e801f00461a5c2ad83091549008e1e281f90612037200fc2fb1f925e7c0bd946c8027002402385f5309e04942b78663002600dc00f84130386074402b805100b607e409784cf004618fc177869109aa01542118e5f000e00143e2920b061202dcb4d80790071008e013802280ab15bc309822b2b19009e26e80110bea613c092865f004e601c11585b11ab21352013d84f004e560c40a80ba806f198c0048047004600442fa984f024a393c034805d00aa336c3398b23015e00dc432825b00d61dac05a8fb11b5a18dc244807b2d6e155a035c25b0bea36b431b8517037202841cd405d8046393cc27856f0b16017417e884d01063b0a02ec5f5309e0494011858b13fe197c2b7802d014a079caca95830b56030c26a96dd0c6d008e0088e4f0bea613c2b79519226a07742b5835d026a02bc764822900461334a3b84890a1636b48008557065e0d12023d84f0012393c02391351e5a05e2023c05d078a011c03595ef02f101ae02e83c5008e01442c585f5309e002409290a309c2030a023c05d078a17d4c278009024a15bc05680470112073a034c5ad0452273a02ec009002605e2023d2190ce5004e2fa83eb00d50026048803b02f2002434b80710bea01a42b7801301220024007858b008e397490c805d03ce4b840368011094202642f383052eb202d4ad8406d8bea01a40f38047039a1a5c0368fb101324d7406c85590a82121a036c0991ee101762fa80692432024400480472b06076c742861300ba03b4243405d839a1a5cc278bb71b7a0302007c047039a1a5c01d85f5226a077403b81ef1d921064244855c8013024400380130bea15bc331833d00ba003c00496cf1b4e249c2299120801f024401d80070bea017403687cf0eb61f2c3878663067a01a40fc856f0b16038c00795830b563d846bd82452832039c70a400f8b1600ec00385f500da1f3c3ad8663067a079c97080e725be1eac70a8051001e3632073c03b03c236fc7da91fa81c7162c00385f505ce09e4071833f03b50176331833d0122001c2fa8069002615bc892858b00ba4d9c49396f481c75c043d48d7a80d322ac03440918ace024475381e51d0d02b6056817881531f8c00340898b0a4eac90c808880ab15a4c27811d023619cc0e88361015100362fc829903fe0a7a001c00d0006015206fc07502f1015602a8ad680070424001409f8a6611cc24080e309fa5fd202ad7f10006198c06f805500021a6404f40e5a746420202ac00d00063f5c02a40e384ae355206fc003019b0344174405582122a92027c0f51fae086a001c04f001a00143e2879d000616041f6857d0abe15e41bb87cb0d5a00746f384eb0c02133c30c40038af2013c006837701c6350c06f817715da000c8c780548007038c027800d1a86037c576857906ee000c1998663040a039c40780cd0bbe364458240cd840e00143e191810f961ab4bc086010c32186c1cc94bb0552571407881ad09564dcc8eb8e348007038c0668d4301be2bb4072800301cf038c0068d4301be2bb42b78579000a1f2c3568663046e29cc30d40e5809e00340bb918f0af20ddc02ac055003903362bc804f001a0ddc10980050f8a1e74331857d2086157c2eb8177019a000c8c785ad25cd033600685790cc6084c82185d7000a1f143ce857d0aca157c2c0910f01c61f2c3568313043a06bc066901f0e061ddc07286010bce1864aa7903c81cb198cc0240cd800a1f143ce910f0f961ab4387831304460b4c066861a81c7038c300804f001a00143e2871f0f3a15e41bb82010afa157c97382472c6d038e00680050f961ab4b2740e1803e0084130806281bb275453c8a671d5e2a8a06dca631b2213c438c80e6816327943c8405380a602c479e801c816305e4029866102125f5427781b3254e4eb4058887b13da1e42029c1bd01b607140e581cd001a00bc4448ae700a6198c06e8b1f086e15bc4c3803d217a563206ed5c725fe1f3a06dc17900a6052c6c8816881af30443258c0d2b8e555c3e1927716a61cd47f183cd0dcd02e63d4978f04a60af415f970128ee600c05c40d3803a30b4643848117e503462ff8074819b0aac15a823e818f5eb400e40c38e9e11b400340c189aa1572005c00b02a102fe0058e9280e3002c03840bb801607ca05cc00b1aad02d60058c588163002c56d40af80162212055c00b234102a600590ae814b002c7bd40a180160ed204fc00b1ec9))) (q (ReplayFast.packedGroup 6 0x6c264816100120bbc2ec85b1118e006400a800706360ba200ec00f04260b64814401b8cb2144a00bc02905cd004600782130252004c32c8029000a13bc00b8161010e14543e990292d2636247948010802f003c10981270026196400284ef002e005400c806f00e6032c09d87468033004c32c84ef28ba513c33685130a2a132400483ad0992004c0078029030e122424984e900be4d3c1ab8372802f003c10980130052005c4638007141e359200bc4ef0cb2001404a806f00e6032c07c88d8802b13bc009800f0cb235b4819823b0a2a414480c85b10bb1004e32c84ef00261e941bd851480270eb4095800f0cb2084c01482e709de001400991bd0fa60254233944e802704ac00786590026084c01482e709de00143368161266a0254a2e40138cb200a4002947b075a116419d87d2801f143400786592eaa17342b380f90cf63f74a0b858f0b220d2c00c400f8cb200a428697550b9a159c33d867d1fba074c2c88f17275500167ee8003075a005400297d91bae116405f400788a6001a005c5410039002603080b4800b550c0644003801e002c010800500061974007800b075a13bcab68fdd003e4eb474e8c87090a15bc04280811fbd0016007800b075a13bc2078f0108023edc00f4003801e002c009801f09e255b42a0800500063c04ba540038046000c0098009003e003c0058025003613c400b8375275a140cbe983ed07f2212c52887450a72133c2aa867d008900960098003001e007c27880090046002c282850307da29443a28539099e3c2ca7f40219e1a007200dc0030046001c01f8539123d005e7d5879a802700740078f0d0015003e009800b1fae005a005c01b001e002c35581788037002c0bc800f0036364427893ad08e62494051872d0492036a00dc003001605e4007801b004208140b591c08007000c069402380061cea010c003157d007e0018be88037000c5b2401780063002009c00317bd003e0018c1c8017000c5f7400980062fe2002c0350066109a001c0090026000c010801b000a00ec0848012800b001400d8007002617e400185690012005c33185dd02f2423c0078fb11c4201342608874800b006c00b879103f2002c00480050f8a482c949817916862d3a00dc0130006613c26985f9002e002403e800b00361ccc3e781d680371e440fc81d50c961e440fc86650f8a482c9498b46802f008c001c0030026006c00b812b161600bc00480d70015006e00980010406002c0018005021219843e2920b004a006c3c880b103f254941d383112822007c03f809309ee06aa00dc013021217e400480030cc6006c09694110bae3b8406f834480370094009810906260004004866300a62a0c013801f0036175c21f8f091b6a3dbc80587c10216067436e802b229a116c24791552e464582015c6a5000601241fb40278026080c001809f17f9009600981090012198c2ed80250f1e0514735897f015100960098109004e00ac0298179000217e406881652832009405c83248057198c00485db000e000c09694111ce23c22013c01302122f82012d419236602ca00fc05302c9002e001801f158e0024561800b000a1f3c3ad801327ce0dd452f8027019a2a7a00fc01f0026002408e820d0ad2070c0058e4f091a007200fc01304e6002e005801f154500862fc807c8017007c54d801f0012002c550955714a9002e009800b0096007c533400b803e1e440fc80130bf200240018ac314ba54940059557059a29bc6df82592b72015c7e18f36803f004c0048003003a007c5618a5d158e11ccaab8a6e803f004c00485690179004e0048003003e004c01289dd2ca22b0a009c021003e004c0018025005a00ac00b8d911fc500ae001800903fa2914ac585390c065f54015402d8012000c9d89277005a59444f88177140500b658f817716d100960108023801215a45ce801c80431e440fc81690012075c3e586ad0f8a1c7c010819b13a900863c881f9003e4ec40b480130012075c3e586ad0f8a1c7c0cd927713f605dc4f5401f802600240eb87cb0d5a1f14905871f0042007c3c8816903f2066c51540218012075c3e586ad0f8a1c7c010811d03f2066c51b40218006304200fc0090006198c6c8803b0bba05dc2718021158e0bcc5b540138012075c3e2871f0cc600f43e586ad023a07e40cd856900263be451680410bba398a009ca23144a13c4af692df2b06180430d82df1411004616f89e68017088496395c6801300240058012801300940048003003e005c00885f70ade08cc00586630cba10dc3fd861300461364021803c8057000cb1c8a30804b002c0048663007a17dc04c80238012000c00f8171002d002e011927f0c0209642b784971c1a0dbc2fc80090006007c00b865d02560094bf2800b059a586460840258ade008c24b836f1c7e0024001801f002e11fc012840701a2212c79540238bf2008c1b880ab004b0024001801f02de005a011c009003e000c50280230c020e6400182e51741008e32e856f003e033cbc980090006005c21b85ca803f002401281690012008c00f82fb0bf2009417780050f9e1d6c3e2920b00ea009c1418308804f000c5638a810a7629ba012c01f05fe0bec31f8ec10012019c2b78233003e0bfc17e863f0275008e00f82fb000a1f14905800904e6083a010c0031492586c563401f803e) (q (ReplayFast.packedGroup 2 0x4dbc27786590052003c003800901ca10e446c812702522284000809700ca0032004c4ef0026196400484f32e6d0026009800f1db9001e003869300164e32003c00f0426049c27780130cb2001400b827f002200740b0800728ba01bc03992eb019604ea003c01309de196400b800f04fe004400e85150426) (ReplayFast.packedGroup 1 0x40bc80c7000500060018fdd000a1964000947b0026003c01484ef2fa60cec3e985d90b4a08c2000c4ef0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40958 : (runProg 6 (evenMask 217) (s40958,get4 s40958 0) p40958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h46 h52 h56 h64 h75 h78 h84 h90 h107 h108 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40958 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4010 u42 42),Z7474,(R u1 Z3 1)⟩,⟨(R u20 Z877 20),(R Z5228 u48 48),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1746,(R (R Z5766 u42 42) u45 45),Z1746,Z1746⟩,⟨Z2825,Z6920,Z2825,Z2825⟩⟩,⟨⟨Z185,(R Z4338 u45 45),Z7607,Z185⟩,⟨Z1107,(R Z5346 u90 90),Z1107,Z1107⟩,⟨(R u117 Z1905 117),(R (R Z6218 u75 75) u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 Z3206 126),Z7061,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4568 u42 42),(R (R Z7737 u28 28) u108 108),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R (R Z5456 u38 38) u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,(R Z6710 u52 52),Z2171,Z2171⟩,⟨Z3498,Z7162,Z3498,Z3498⟩⟩,⟨⟨(R Z650 u78 78),Z4826,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1574,(R (R Z5600 u38 38) u45 45),Z1574,Z1574⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6814 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3690,Z7301,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4210 u38 38),Z7505,(R u65 Z23 65)⟩,⟨(R u20 Z926 20),(R Z5257 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1764,(R Z5823 u45 45),Z1764,Z1764⟩,⟨(R u57 Z2939 57),(R Z6942 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4394 u48 48),Z7637,(R Z270 u38 38)⟩,⟨Z1128,(R (R Z5368 u38 38) u90 90),Z1128,Z1128⟩,⟨(R Z1975 u110 110),Z6382,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3321,Z7082,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z446 14),(R Z4651 u48 48),(R (R Z7761 u28 28) u52 52),(R u14 Z446 14)⟩,⟨Z1374,(R Z5498 u127 127),Z1374,Z1374⟩,⟨(R (R Z2266 u42 42) u43 43),Z6737,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨Z3530,(R (R Z7198 u75 75) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4852 u38 38) u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5642 u127 127),Z1606,Z1606⟩,⟨(R Z2638 u52 52),(R Z6842 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3780,Z7347,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4255 u90 90),(R (R Z7527 u28 28) u108 108),(R u1 Z39 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5292 u48 48),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1819,Z5978,Z1819,Z1819⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6988 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4441 u48 48),(R Z7689 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5402 u48 48) u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),Z6502,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3373,Z7107,Z3373,Z3373⟩⟩,⟨⟨Z546,(R Z4774 u42 42),(R (R Z7792 u52 52) u108 108),Z546⟩,⟨(R (R Z1444 u84 84) u90 90),Z5527,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2428 107),(R Z6757 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3594,(R (R Z7238 u28 28) u75 75),Z3594,Z3594⟩⟩,⟨⟨(R Z783 u48 48),(R Z4887 u48 48),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1649,(R (R Z5680 u45 45) u48 48),Z1649,Z1649⟩,⟨Z2660,Z6871,Z2660,Z2660⟩,⟨Z3854,(R Z7388 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4288 u48 48) u90 90),Z7582,Z87⟩,⟨Z1070,(R (R Z5326 u90 90) u127 127),Z1070,Z1070⟩,⟨Z1854,Z6054,Z1854,Z1854⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7032 u52 52) u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4506,Z7715,(R u7 Z336 7)⟩,⟨Z1210,(R Z5433 u42 42),Z1210,Z1210⟩,⟨(R Z2077 u120 120),(R Z6594 u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3427,(R (R Z7135 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨Z586,Z4800,(R (R Z7838 u52 52) u108 108),Z586⟩,⟨Z1490,(R Z5566 u48 48),Z1490,Z1490⟩,⟨(R u57 Z2509 57),Z6793,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R Z7272 u75 75),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z823 1),(R Z5206 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5716 u38 38) u42 42) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2751 117),Z6893,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3886,Z7436,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4030,(R Z7481 u52 52),(R u1 Z7 1)⟩,⟨Z882,(R Z5236 u38 38),Z882,Z882⟩,⟨Z1752,(R (R Z5772 u42 42) u48 48),Z1752,Z1752⟩,⟨(R u56 Z2833 56),Z6926,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R Z191 u84 84),Z4348,(R Z7614 u108 108),(R Z191 u84 84)⟩,⟨Z1113,(R (R Z5352 u38 38) u90 90),Z1113,Z1113⟩,⟨Z1951,(R Z6286 u52 52),Z1951,Z1951⟩,⟨Z3231,(R Z7066 u52 52),Z3231,Z3231⟩⟩,⟨⟨Z387,(R Z4584 u42 42),(R Z7743 u28 28),Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5466 u42 42) u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6717,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3505,(R (R Z7168 u52 52) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z657 14),Z4833,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1580,(R Z5612 u42 42),Z1580,Z1580⟩,⟨Z2599,(R Z6825 u108 108),Z2599,Z2599⟩,⟨Z3727,Z7314,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4226 u48 48),(R Z7512 u28 28),(R u65 Z27 65)⟩,⟨Z958,(R Z5266 u38 38),Z958,Z958⟩,⟨(R Z1789 u43 43),(R (R Z5831 u45 45) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2947 57),Z6953,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4415,(R (R Z7650 u28 28) u52 52),(R Z294 u78 78)⟩,⟨(R u7 Z1137 7),(R (R Z5376 u42 42) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),Z6406,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3328,Z7087,Z3328,Z3328⟩⟩,⟨⟨Z481,(R Z4667 u48 48),(R (R Z7766 u28 28) u52 52),Z481⟩,⟨Z1389,(R Z5510 u38 38),Z1389,Z1389⟩,⟨Z2334,Z6741,Z2334,Z2334⟩,⟨Z3563,(R (R Z7205 u28 28) u75 75),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4861 u42 42) u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5655 u38 38) u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2644,Z6850,Z2644,Z2644⟩,⟨Z3787,(R (R Z7360 u28 28) u52 52),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4263 u90 90),Z7547,(R u1 Z44 1)⟩,⟨Z1044,(R Z5302 u127 127),Z1044,Z1044⟩,⟨Z1825,Z6002,Z1825,Z1825⟩,⟨Z3018,(R (R Z6997 u28 28) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),Z4447,(R (R Z7693 u28 28) u108 108),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5411 u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),(R Z6518 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3382,(R Z7116 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z551,(R Z4784 u90 90),(R Z7808 u108 108),Z551⟩,⟨Z1461,(R (R Z5534 u38 38) u45 45),Z1461,Z1461⟩,⟨(R u107 Z2438 107),Z6764,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3609,(R Z7243 u75 75),Z3609,Z3609⟩⟩,⟨⟨Z801,Z4896,Z801,Z801⟩,⟨Z1655,(R (R Z5686 u45 45) u127 127),Z1655,Z1655⟩,⟨Z2664,(R Z6876 u52 52),Z2664,Z2664⟩,⟨Z3861,Z7398,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4294 u90 90),(R Z7588 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5330 u42 42) u90 90),Z1082,Z1082⟩,⟨Z1863,Z6114,Z1863,Z1863⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7040 u75 75),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4527 u38 38) u48 48),(R Z7719 u108 108),(R u7 Z340 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5438,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),(R Z6622 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3443,(R Z7143 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z4805 u45 45),(R Z7848 u52 52),(R (R Z596 u75 75) u108 108)⟩,⟨(R Z1498 u125 125),Z5572,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6799,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3644,(R Z7282 u75 75),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),Z5210,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R (R Z5730 u38 38) u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2764 117),(R Z6897 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3983,(R Z7440 u108 108),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4190 u90 90),Z7490,(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5241,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1756,(R (R Z5778 u42 42) u127 127),Z1756,Z1756⟩,⟨(R u117 Z2863 117),Z6932,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4367 u127 127),(R Z7619 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z5357 u90 90),Z1118,Z1118⟩,⟨Z1960,(R Z6334 u108 108),Z1960,Z1960⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7072 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z410,(R Z4627 u45 45),(R Z7749 u28 28),Z410⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5482 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6725,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3515,(R Z7182 u75 75),Z3515,Z3515⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z4839 u42 42),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1590,(R Z5626 u45 45),Z1590,Z1590⟩,⟨Z2608,Z6833,Z2608,Z2608⟩,⟨Z3753,Z7326,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4231,Z7516,(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z5271 u42 42),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z1793 107),(R Z5845 u48 48),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2952 121),Z6965,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4421,Z7673,(R Z298 u78 78)⟩,⟨(R u7 Z1145 7),(R (R (R Z5390 u45 45) u48 48) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),Z6426,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3339,Z7096,Z3339,Z3339⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4687,(R Z7778 u108 108),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1393 u75 75),Z5515,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6745,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3569,(R Z7216 u75 75),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4867 u42 42) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,(R Z5661 u38 38),Z1637,Z1637⟩,⟨Z2649,(R Z6859 u108 108),Z2649,Z2649⟩,⟨Z3825,Z7371,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4272 u38 38) u90 90),(R Z7559 u52 52),(R u65 Z64 65)⟩,⟨Z1051,(R Z5314 u90 90),Z1051,Z1051⟩,⟨Z1833,Z6018,Z1833,Z1833⟩,⟨(R u57 Z3029 57),Z7010,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4467 u127 127),(R Z7703 u52 52),(R u71 Z328 71)⟩,⟨(R u20 Z1187 20),(R Z5421 u42 42),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6538 u28 28),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3388,Z7122,Z3388,Z3388⟩⟩,⟨⟨Z559,(R (R Z4789 u42 42) u90 90),(R Z7823 u108 108),Z559⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5544 u42 42) u48 48),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2489,(R Z6777 u52 52),Z2489,Z2489⟩,⟨Z3614,(R (R Z7251 u28 28) u75 75),Z3614,Z3614⟩⟩,⟨⟨(R Z805 u78 78),(R Z5195 u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1659,(R (R Z5692 u48 48) u127 127),Z1659,Z1659⟩,⟨Z2700,Z6885,Z2700,Z2700⟩,⟨Z3866,(R Z7409 u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4311 u90 90) u127 127),(R Z7592 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1099 u54 54),(R Z5335 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z1868 u108 108),(R Z6154 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3119,(R Z7047 u75 75),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z344 7),(R Z4546 u38 38),(R Z7723 u108 108),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R Z5444 u42 42),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),(R Z6646 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3452,Z7153,Z3452,Z3452⟩⟩,⟨⟨(R u14 Z602 14),Z4814,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u126 Z1541 126),(R Z5587 u38 38),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),(R Z6804 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,(R (R Z7289 u75 75) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),Z5216,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R (R Z5737 u38 38) u48 48) u127 127),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6903 u75 75),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3994,(R (R Z7451 u28 28) u52 52),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4198,Z7496,(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R Z5247 u38 38),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1760,(R (R Z5817 u45 45) u48 48),Z1760,Z1760⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6938,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4379 u38 38),(R Z7623 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,(R (R (R Z5363 u38 38) u42 42) u90 90),Z1124,Z1124⟩,⟨Z1969,Z6358,Z1969,Z1969⟩,⟨(R (R Z3315 u120 120) u127 127),Z7077,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4644 u45 45),(R Z7754 u28 28),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R Z5488 u48 48),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6732,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3522,(R Z7191 u75 75),Z3522,Z3522⟩⟩,⟨⟨Z705,Z4847,Z705,Z705⟩,⟨(R Z1602 u127 127),(R Z5632 u48 48),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2613,Z6838,Z2613,Z2613⟩,⟨Z3763,Z7337,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,Z4247,(R Z7522 u28 28),Z35⟩,⟨(R u20 Z973 20),(R (R Z5285 u45 45) u48 48),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u107 Z1805 107),Z5958,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2957 121),(R Z6978 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4431 u42 42),(R Z7682 u108 108),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5396 u45 45) u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z6450,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,Z7101,Z3353,Z3353⟩⟩,⟨⟨(R Z515 u43 43),(R Z4706 u127 127),(R Z7785 u52 52),(R Z515 u43 43)⟩,⟨Z1439,(R Z5521 u38 38),Z1439,Z1439⟩,⟨Z2401,(R Z6751 u75 75),Z2401,Z2401⟩,⟨Z3579,(R Z7227 u75 75),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z751 71),(R Z4881 u45 45),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1641,(R Z5666 u42 42),Z1641,Z1641⟩,⟨Z2656,(R Z6865 u108 108),Z2656,Z2656⟩,⟨Z3829,Z7383,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4283 u45 45) u90 90),(R Z7568 u28 28),(R u65 Z68 65)⟩,⟨(R u117 Z1058 117),(R (R Z5319 u45 45) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1847,Z6038,Z1847,Z1847⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7023 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4486 u48 48),(R Z7708 u108 108),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5429,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2067,(R (R Z6562 u28 28) u52 52),Z2067,Z2067⟩,⟨Z3413,(R Z7128 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z571 u28 28),(R Z4794 u90 90),(R Z7832 u52 52),(R Z571 u28 28)⟩,⟨Z1481,(R Z5560 u45 45),Z1481,Z1481⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6783 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3618,(R (R Z7261 u75 75) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z5200 u45 45) u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u65 Z1689 65),(R (R (R Z5710 u38 38) u42 42) u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6889,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3881,(R Z7419 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4322,(R Z7596 u28 28),(R u20 Z161 20)⟩,⟨Z1103,(R (R Z5341 u38 38) u90 90),Z1103,Z1103⟩,⟨Z1899,(R Z6174 u75 75),Z1899,Z1899⟩,⟨(R u126 Z3200 126),Z7055,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4558 u42 42) u45 45),(R Z7732 u52 52),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),Z5449,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6686,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3470,Z7158,Z3470,Z3470⟩⟩,⟨⟨Z644,(R Z4819 u48 48),Z644,Z644⟩,⟨Z1557,Z5593,Z1557,Z1557⟩,⟨Z2560,Z6810,Z2560,Z2560⟩,⟨Z3665,(R Z7297 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z864,Z5223,Z864,Z864⟩,⟨Z1740,(R (R Z5752 u38 38) u127 127),Z1740,Z1740⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6913 u75 75) u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z4001,Z7462,Z4001,Z4001⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4012 u42 42),(R Z7475 u108 108),(R u1 Z4 1)⟩,⟨(R u20 Z878 20),Z5229,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1749,(R (R (R Z5767 u42 42) u45 45) u127 127),Z1749,Z1749⟩,⟨(R u56 Z2830 56),(R Z6922 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4342 u48 48),(R Z7608 u108 108),(R Z188 u84 84)⟩,⟨Z1108,(R Z5347 u90 90),Z1108,Z1108⟩,⟨(R u117 Z1911 117),(R (R Z6226 u52 52) u75 75),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z3208 126),Z7062,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4570 u42 42),(R (R Z7739 u28 28) u52 52),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R (R Z5457 u38 38) u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6713,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3500,(R Z7163 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u14 Z653 14),(R Z4828 u42 42),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1577,(R (R Z5609 u42 42) u45 45),Z1577,Z1577⟩,⟨Z2589,(R Z6816 u52 52),Z2589,Z2589⟩,⟨Z3691,Z7302,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4211 u38 38),Z7506,(R u65 Z24 65)⟩,⟨Z943,(R (R Z5258 u38 38) u42 42),Z943,Z943⟩,⟨Z1765,(R Z5826 u45 45),Z1765,Z1765⟩,⟨(R u57 Z2941 57),(R Z6944 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z286,(R Z4396 u48 48),(R Z7639 u108 108),Z286⟩,⟨Z1129,(R (R (R Z5372 u38 38) u90 90) u127 127),Z1129,Z1129⟩,⟨(R Z1976 u110 110),(R Z6386 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3322,Z7083,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z452 14),(R Z4654 u48 48),(R (R Z7763 u28 28) u108 108),(R u14 Z452 14)⟩,⟨Z1376,(R Z5502 u127 127),Z1376,Z1376⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z6738 u28 28),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨Z3531,(R (R Z7200 u52 52) u75 75),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),(R Z4854 u38 38),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R Z5646 u127 127),Z1614,Z1614⟩,⟨Z2640,(R Z6843 u28 28),Z2640,Z2640⟩,⟨Z3783,(R Z7349 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4258 u90 90),(R (R Z7529 u28 28) u52 52),(R u1 Z41 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R Z5297 u48 48) u127 127),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1820,Z5986,Z1820,Z1820⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6990 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4442 u48 48),(R Z7690 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5403 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z6506,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3375,(R Z7108 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z547,(R Z4776 u45 45),Z7798,Z547⟩,⟨(R Z1445 u84 84),Z5530,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2429,(R Z6758 u75 75),Z2429,Z2429⟩,⟨Z3596,(R Z7240 u75 75),Z3596,Z3596⟩⟩,⟨⟨Z790,(R (R Z4888 u48 48) u127 127),Z790,Z790⟩,⟨Z1650,(R Z5681 u45 45),Z1650,Z1650⟩,⟨Z2661,(R Z6872 u52 52),Z2661,Z2661⟩,⟨Z3858,(R Z7392 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z88,(R Z4289 u90 90),(R Z7584 u108 108),Z88⟩,⟨Z1076,(R Z5327 u90 90),Z1076,Z1076⟩,⟨Z1856,Z6058,Z1856,Z1856⟩,⟨Z3071,(R Z7033 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R Z4510 u127 127),(R Z7716 u52 52),(R u7 Z337 7)⟩,⟨Z1222,(R Z5435 u45 45),Z1222,Z1222⟩,⟨Z2078,Z6602,Z2078,Z2078⟩,⟨Z3428,(R Z7136 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z589,Z4801,(R Z7839 u108 108),Z589⟩,⟨(R Z1495 u125 125),(R Z5567 u48 48),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2515 57),Z6794,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3635,(R (R Z7276 u52 52) u75 75),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5207 u90 90) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),(R (R (R Z5725 u38 38) u45 45) u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2755 117),Z6894,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3907,Z7437,Z3907,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4042,(R (R Z7484 u52 52) u108 108),(R u1 Z12 1)⟩,⟨Z884,(R Z5237 u42 42),Z884,Z884⟩,⟨Z1753,(R (R (R Z5773 u42 42) u48 48) u127 127),Z1753,Z1753⟩,⟨(R u56 Z2834 56),Z6927,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R Z192 u84 84),Z4350,Z7615,(R Z192 u84 84)⟩,⟨Z1114,(R (R Z5353 u42 42) u90 90),Z1114,Z1114⟩,⟨Z1953,Z6294,Z1953,Z1953⟩,⟨(R (R Z3232 u61 61) u64 64),Z7068,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4586 u42 42) u127 127),(R (R Z7744 u28 28) u108 108),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5467 u42 42),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),Z6718,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3509,(R Z7169 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4836,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1581,(R Z5615 u42 42),Z1581,Z1581⟩,⟨Z2602,(R Z6829 u28 28),Z2602,Z2602⟩,⟨Z3729,(R Z7316 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4227 u48 48),Z7513,(R u65 Z28 65)⟩,⟨Z961,(R (R Z5267 u38 38) u127 127),Z961,Z961⟩,⟨(R Z1790 u43 43),(R (R Z5837 u45 45) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6955 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z295 u78 78),Z4416,Z7654,(R Z295 u78 78)⟩,⟨(R u7 Z1139 7),(R (R Z5377 u42 42) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),(R Z6410 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3333,Z7090,Z3333,Z3333⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4670 u48 48) u127 127),(R (R Z7768 u28 28) u52 52),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1390 u75 75),(R Z5511 u42 42),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2336,Z6742,Z2336,Z2336⟩,⟨Z3564,(R Z7209 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z723 7),(R Z4862 u42 42),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,(R (R Z5656 u38 38) u48 48),Z1633,Z1633⟩,⟨Z2645,(R Z6852 u108 108),Z2645,Z2645⟩,⟨Z3789,Z7364,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4266 u90 90),(R Z7548 u108 108),(R u1 Z45 1)⟩,⟨(R Z1046 u53 53),(R Z5306 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1827,Z6006,Z1827,Z1827⟩,⟨(R u57 Z3019 57),(R (R Z6999 u28 28) u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4450,(R (R Z7695 u28 28) u52 52),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5418,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),(R Z6526 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3384,(R Z7118 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z553,(R Z4785 u90 90),(R Z7810 u52 52),Z553⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5535 u38 38) u48 48),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2440 107),Z6767,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3610,(R (R Z7244 u75 75) u108 108),Z3610,Z3610⟩⟩,⟨⟨Z802,(R Z4903 u127 127),Z802,Z802⟩,⟨Z1656,(R Z5687 u48 48),Z1656,Z1656⟩,⟨Z2665,(R Z6878 u108 108),Z2665,Z2665⟩,⟨Z3862,Z7400,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4306 u90 90),(R Z7589 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5332 u45 45) u90 90),Z1088,Z1088⟩,⟨(R Z1865 u108 108),Z6118,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3106,(R Z7042 u75 75),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z341 7),(R Z4530 u38 38),Z7720,(R u7 Z341 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5441,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),Z6626,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3445,Z7145,Z3445,Z3445⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z4807,(R (R Z7851 u52 52) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R Z1499 u125 125),(R Z5576 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2541 121),Z6800,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R (R Z7285 u52 52) u75 75),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),(R Z5211 u38 38),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,(R (R (R Z5731 u38 38) u45 45) u127 127),Z1706,Z1706⟩,⟨(R (R u117 Z2766 117) u125 125),Z6898,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨(R Z3986 u90 90),(R Z7442 u52 52),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4191 u90 90),(R Z7491 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5242,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1757,(R Z5781 u42 42),Z1757,Z1757⟩,⟨(R u117 Z2864 117),Z6933,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4371,Z7620,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R Z5358 u90 90),Z1119,Z1119⟩,⟨Z1962,(R Z6342 u52 52),Z1962,Z1962⟩,⟨(R u126 Z3302 126),Z7074,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4628 u45 45),(R (R Z7750 u28 28) u108 108),(R u65 Z418 65)⟩,⟨Z1341,(R Z5483 u45 45),Z1341,Z1341⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z6727 u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3517,(R (R Z7184 u75 75) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4841 u45 45),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1591,(R Z5627 u45 45),Z1591,Z1591⟩,⟨Z2610,Z6834,Z2610,Z2610⟩,⟨Z3754,(R Z7328 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4234,Z7517,(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R Z5272 u42 42),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1794,(R (R Z5852 u48 48) u127 127),Z1794,Z1794⟩,⟨(R u121 Z2953 121),(R Z6967 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4422,(R Z7674 u108 108),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R (R Z5391 u45 45) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6430,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3341,(R Z7097 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4690 u127 127),(R Z7780 u52 52),(R (R Z492 u78 78) u90 90)⟩,⟨Z1426,Z5516,Z1426,Z1426⟩,⟨(R (R Z2345 u110 110) u125 125),Z6747,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3570,(R (R Z7217 u28 28) u75 75),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4876 u45 45) u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,(R (R Z5662 u38 38) u127 127),Z1638,Z1638⟩,⟨Z2651,(R Z6861 u52 52),Z2651,Z2651⟩,⟨Z3826,Z7377,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4274 u42 42) u90 90),(R Z7561 u108 108),(R u65 Z65 65)⟩,⟨(R u117 Z1053 117),(R Z5315 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1836,(R Z6022 u52 52),Z1836,Z1836⟩,⟨(R u57 Z3031 57),Z7016,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4469 u38 38),Z7705,(R u71 Z329 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5423 u45 45),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2057,(R Z6542 u28 28),Z2057,Z2057⟩,⟨Z3390,Z7123,Z3390,Z3390⟩⟩,⟨⟨Z561,(R (R Z4791 u45 45) u90 90),(R Z7825 u52 52),Z561⟩,⟨(R Z1473 u61 61),(R Z5545 u42 42),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2500,Z6779,Z2500,Z2500⟩,⟨Z3615,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z806 u78 78),(R Z5196 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u1 Z1663 1),(R Z5697 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2706,Z6886,Z2706,Z2706⟩,⟨Z3868,Z7412,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z141,Z4315,(R (R Z7593 u28 28) u108 108),Z141⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5338 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1869 u108 108),Z6158,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z7049 u75 75) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4547 u38 38),(R Z7725 u52 52),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5446 u45 45),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z6650,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3454,(R Z7154 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u14 Z605 14),(R Z4815 u38 38),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5588 u42 42),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u121 Z2548 121),Z6806,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3658,(R (R Z7290 u52 52) u75 75),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z854 65),Z5217,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1735 u38 38),(R Z5741 u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6905 u75 75),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3996,Z7455,Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4199,(R Z7497 u108 108),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5248 u42 42),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1761,(R (R Z5818 u45 45) u48 48),Z1761,Z1761⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6939,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4383 u42 42),(R Z7627 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,(R (R (R Z5365 u38 38) u45 45) u90 90),Z1125,Z1125⟩,⟨(R Z1971 u110 110),(R Z6362 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3317,(R Z7078 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4647 u45 45) u127 127),(R (R Z7755 u28 28) u108 108),(R u65 Z431 65)⟩,⟨Z1368,(R Z5492 u48 48),Z1368,Z1368⟩,⟨Z2262,Z6733,Z2262,Z2262⟩,⟨Z3524,(R (R Z7192 u28 28) u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R Z4848 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1603 u127 127),(R Z5633 u48 48),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2632,(R Z6839 u28 28),Z2632,Z2632⟩,⟨Z3775,(R Z7339 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4248,(R Z7524 u28 28),(R u1 Z36 1)⟩,⟨(R u20 Z976 20),(R Z5286 u45 45),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u107 Z1808 107),(R Z5962 u75 75),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2961 121),(R Z6980 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4432 u42 42),(R (R Z7683 u52 52) u108 108),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R Z5397 u48 48) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z6470,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3355,Z7102,Z3355,Z3355⟩⟩,⟨⟨(R Z517 u43 43),(R Z4730 u127 127),(R Z7787 u108 108),(R Z517 u43 43)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5522 u42 42),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R (R Z2423 u43 43) u45 45) u48 48),(R Z6753 u75 75),(R (R (R Z2423 u43 43) u45 45) u48 48),(R (R (R Z2423 u43 43) u45 45) u48 48)⟩,⟨Z3589,(R Z7232 u75 75),Z3589,Z3589⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z4882 u45 45) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1643,(R Z5667 u42 42),Z1643,Z1643⟩,⟨Z2657,(R Z6867 u52 52),Z2657,Z2657⟩,⟨Z3830,(R Z7384 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4284 u45 45) u90 90),Z7572,(R u65 Z69 65)⟩,⟨(R u117 Z1062 117),(R (R Z5320 u48 48) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1848,Z6042,Z1848,Z1848⟩,⟨(R u121 Z3048 121),(R Z7025 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4490,Z7712,(R u71 Z333 71)⟩,⟨(R u56 Z1197 56),(R Z5430 u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2069,Z6578,Z2069,Z2069⟩,⟨Z3422,(R Z7131 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z572 u28 28),(R Z4797 u90 90),(R Z7833 u108 108),(R Z572 u28 28)⟩,⟨Z1484,(R Z5561 u45 45),Z1484,Z1484⟩,⟨(R Z2504 u110 110),Z6787,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3619,(R Z7262 u75 75),Z3619,Z3619⟩⟩,⟨⟨Z811,(R (R Z5201 u48 48) u90 90),Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5711 u38 38) u42 42),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2716 u84 84),Z6890,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3882,(R Z7421 u52 52),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z163,Z4324,Z7599,Z163⟩,⟨Z1104,(R (R Z5342 u42 42) u90 90),Z1104,Z1104⟩,⟨(R u117 Z1900 117),(R Z6178 u75 75),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z3201 126),Z7057,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4560 u42 42) u45 45),(R Z7734 u28 28),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),Z5452,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6690 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3471,(R Z7159 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z646 u78 78),Z4820,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1558,Z5596,Z1558,Z1558⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6811,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3668,Z7298,Z3668,Z3668⟩⟩,⟨⟨Z873,(R Z5224 u38 38),Z873,Z873⟩,⟨Z1741,(R (R (R Z5761 u42 42) u45 45) u48 48),Z1741,Z1741⟩,⟨(R u126 Z2815 126),(R (R Z6915 u52 52) u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4002,Z7468,Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4022 u48 48),(R Z7477 u52 52),(R u1 Z5 1)⟩,⟨(R u20 Z879 20),(R Z5234 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1750,(R (R Z5768 u42 42) u48 48),Z1750,Z1750⟩,⟨(R u56 Z2831 56),Z6924,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z189,Z4346,Z7612,Z189⟩,⟨Z1109,(R Z5350 u90 90),Z1109,Z1109⟩,⟨(R u117 Z1914 117),Z6234,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7063,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4582 u42 42),(R Z7741 u28 28),(R u71 Z370 71)⟩,⟨(R Z1282 u90 90),(R Z5458 u38 38),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6715,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3501,(R Z7165 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u14 Z654 14),(R Z4830 u45 45),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1578,(R (R Z5610 u42 42) u48 48),Z1578,Z1578⟩,⟨Z2590,Z6818,Z2590,Z2590⟩,⟨Z3696,(R Z7303 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4215 u42 42),(R Z7508 u108 108),(R u65 Z25 65)⟩,⟨Z954,(R (R Z5260 u38 38) u45 45),Z954,Z954⟩,⟨(R Z1787 u43 43),(R (R Z5827 u45 45) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2945 57),Z6947,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z289,Z4399,(R Z7641 u52 52),Z289⟩,⟨(R u7 Z1132 7),(R (R (R Z5374 u42 42) u45 45) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,(R Z6394 u52 52),Z1977,Z1977⟩,⟨Z3323,Z7084,Z3323,Z3323⟩⟩,⟨⟨(R Z464 u42 42),(R Z4655 u48 48),(R (R (R Z7764 u28 28) u52 52) u108 108),(R Z464 u42 42)⟩,⟨Z1385,(R Z5508 u127 127),Z1385,Z1385⟩,⟨(R (R Z2268 u42 42) u48 48),Z6739,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3533,(R Z7203 u75 75),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z719 7),(R Z4857 u38 38),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5652 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2642,(R (R Z6844 u28 28) u108 108),Z2642,Z2642⟩,⟨Z3784,(R Z7356 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4259 u90 90),Z7533,(R u1 Z42 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5298,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1822,Z5994,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4443 u48 48),(R Z7691 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5406 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z6510,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3376,Z7112,Z3376,Z3376⟩⟩,⟨⟨Z548,Z4778,(R Z7799 u108 108),Z548⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5531 u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2432 107),(R (R Z6760 u75 75) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3606,(R Z7241 u75 75),Z3606,Z3606⟩⟩,⟨⟨Z791,Z4889,Z791,Z791⟩,⟨Z1652,(R Z5682 u45 45),Z1652,Z1652⟩,⟨Z2662,Z6873,Z2662,Z2662⟩,⟨Z3859,(R (R Z7393 u52 52) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4290 u90 90),(R Z7586 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5328 u90 90),Z1077,Z1077⟩,⟨Z1857,(R Z6094 u52 52),Z1857,Z1857⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7038 u75 75),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4515 u38 38) u42 42),Z7717,(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),(R Z5436 u48 48),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2079 u120 120),Z6610,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3430,Z7139,Z3430,Z3430⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z4802 u38 38),(R Z7843 u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R Z1496 u125 125),(R Z5570 u48 48),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2516 57),Z6795,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3641,(R Z7278 u75 75),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z840 65),Z5208,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R (R Z5726 u38 38) u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2758 117),Z6895,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3927,Z7438,Z3927,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4046 u127 127),(R Z7485 u108 108),(R u1 Z13 1)⟩,⟨Z897,(R Z5239 u45 45),Z897,Z897⟩,⟨Z1754,(R Z5774 u42 42),Z1754,Z1754⟩,⟨Z2842,(R Z6928 u108 108),Z2842,Z2842⟩⟩,⟨⟨Z194,Z4362,(R Z7616 u52 52),Z194⟩,⟨Z1115,(R (R Z5355 u45 45) u90 90),Z1115,Z1115⟩,⟨Z1954,Z6306,Z1954,Z1954⟩,⟨(R (R Z3233 u61 61) u64 64),Z7069,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4587 u42 42) u127 127),(R (R Z7746 u28 28) u52 52),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5472 u42 42) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2232 107),Z6719,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3510,(R Z7173 u75 75),Z3510,Z3510⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4837 u127 127),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1582,(R (R Z5616 u42 42) u127 127),Z1582,Z1582⟩,⟨Z2605,Z6831,Z2605,Z2605⟩,⟨Z3730,Z7320,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4229,Z7514,(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R Z5269 u42 42) u45 45),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1791 u43 43),(R Z5841 u48 48),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2949 121),(R Z6957 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z296,(R Z4419 u127 127),(R Z7656 u108 108),Z296⟩,⟨(R u7 Z1141 7),(R (R Z5380 u42 42) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),Z6418,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3335,(R Z7091 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4671 u48 48) u127 127),(R Z7772 u108 108),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1391 u75 75),(R Z5513 u45 45),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2339,Z6743,Z2339,Z2339⟩,⟨Z3566,(R (R Z7211 u75 75) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z725 7),(R Z4863 u42 42),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1634,(R Z5657 u38 38),Z1634,Z1634⟩,⟨Z2646,Z6856,Z2646,Z2646⟩,⟨Z3823,(R Z7366 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4270 u38 38) u90 90),(R Z7550 u52 52),(R u65 Z62 65)⟩,⟨(R Z1047 u53 53),(R Z5312 u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1829,Z6010,Z1829,Z1829⟩,⟨(R u57 Z3020 57),Z7003,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4462,(R Z7696 u28 28),(R u71 Z326 71)⟩,⟨Z1182,Z5419,Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z6530,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3385,Z7120,Z3385,Z3385⟩⟩,⟨⟨Z555,(R Z4786 u90 90),(R (R Z7813 u52 52) u108 108),Z555⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5536 u38 38),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2451 u127 127),Z6773,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3611,(R (R Z7246 u52 52) u75 75),Z3611,Z3611⟩⟩,⟨⟨Z803,(R Z5193 u90 90),Z803,Z803⟩,⟨Z1657,(R Z5688 u48 48),Z1657,Z1657⟩,⟨Z2694,(R (R Z6879 u52 52) u108 108),Z2694,Z2694⟩,⟨Z3863,Z7405,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4307 u90 90),(R Z7590 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5333 u48 48) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1866 u108 108),Z6126,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3115,(R (R Z7043 u28 28) u75 75),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z342 7),(R Z4534 u38 38),(R Z7721 u52 52),(R u7 Z342 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5442 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2083,Z6634,Z2083,Z2083⟩,⟨Z3446,Z7147,Z3446,Z3446⟩⟩,⟨⟨(R Z598 u108 108),(R Z4812 u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 Z1530 126),(R Z5580 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),Z6801,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R (R Z7287 u75 75) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),(R Z5212 u42 42),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R (R Z5732 u38 38) u48 48),Z1712,Z1712⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6899 u52 52),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨(R Z3988 u90 90),(R Z7447 u28 28),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4194,Z7494,(R u1 Z17 1)⟩,⟨(R Z913 u84 84),Z5245,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1758,(R (R Z5782 u42 42) u127 127),Z1758,Z1758⟩,⟨(R (R Z2876 u120 120) u127 127),Z6935,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4374,(R Z7621 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R Z5361 u90 90),Z1121,Z1121⟩,⟨Z1963,Z6350,Z1963,Z1963⟩,⟨(R u126 Z3303 126),Z7075,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4631 u45 45),(R Z7751 u28 28),(R u65 Z421 65)⟩,⟨Z1358,(R Z5486 u45 45),Z1358,Z1358⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z6729 u52 52),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3519,(R Z7185 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4842 u48 48),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1600,(R Z5630 u45 45),Z1600,Z1600⟩,⟨Z2611,(R Z6835 u108 108),Z2611,Z2611⟩,⟨Z3756,Z7332,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4245,(R Z7518 u108 108),(R u65 Z33 65)⟩,⟨Z969,(R Z5275 u42 42),Z969,Z969⟩,⟨(R u107 Z1796 107),(R Z5856 u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2955 121),(R Z6969 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4427 u38 38),(R Z7676 u52 52),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R (R Z5392 u45 45) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R Z6434 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,Z7099,Z3351,Z3351⟩⟩,⟨⟨Z496,(R Z4691 u127 127),Z7782,Z496⟩,⟨Z1427,Z5519,Z1427,Z1427⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6749 u75 75),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3572,(R Z7221 u75 75),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z745 71),(R Z4877 u45 45),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1639,(R (R Z5664 u42 42) u45 45),Z1639,Z1639⟩,⟨Z2652,Z6863,Z2652,Z2652⟩,⟨Z3827,(R Z7379 u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4275 u42 42) u90 90),(R (R Z7562 u52 52) u108 108),(R u65 Z66 65)⟩,⟨Z1054,(R (R Z5316 u38 38) u90 90),Z1054,Z1054⟩,⟨(R Z1843 u52 52),Z6026,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z3033 57),(R Z7020 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4474 u42 42),Z7706,(R u71 Z330 71)⟩,⟨(R u56 Z1191 56),(R Z5424 u48 48),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2058,(R Z6546 u28 28),Z2058,Z2058⟩,⟨Z3408,(R Z7124 u108 108),Z3408,Z3408⟩⟩,⟨⟨Z564,(R (R Z4792 u48 48) u90 90),(R (R Z7828 u52 52) u108 108),Z564⟩,⟨Z1478,(R (R Z5550 u42 42) u127 127),Z1478,Z1478⟩,⟨(R (R Z2501 u108 108) u110 110),Z6780,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3616,(R (R (R Z7255 u28 28) u52 52) u75 75),Z3616,Z3616⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z5197 u38 38) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5707 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2713 u120 120),Z6887,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3875,(R Z7413 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4318,(R Z7594 u28 28),(R u20 Z155 20)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5339 u90 90) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1871,(R Z6162 u52 52),Z1871,Z1871⟩,⟨(R Z3121 u108 108),(R (R Z7051 u52 52) u75 75),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4551 u38 38) u127 127),(R Z7727 u108 108),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),(R Z5447 u48 48),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),(R Z6674 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3456,Z7155,Z3456,Z3456⟩⟩,⟨⟨(R Z625 u45 45),(R Z4816 u42 42),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1553,(R Z5590 u45 45),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6807,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3661,Z7293,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z856 65),(R Z5221 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5742 u38 38) u127 127),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6906 u75 75),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3997,(R Z7457 u108 108),Z3997,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4203,(R Z7499 u52 52),(R u65 Z21 65)⟩,⟨Z917,(R Z5251 u48 48),Z917,Z917⟩,⟨Z1762,(R (R Z5821 u45 45) u48 48),Z1762,Z1762⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6940,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4391 u45 45),(R (R Z7628 u52 52) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,(R (R (R Z5366 u38 38) u48 48) u90 90),Z1126,Z1126⟩,⟨(R Z1972 u110 110),Z6370,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3318,(R Z7080 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4648 u45 45) u127 127),(R (R Z7757 u28 28) u52 52),(R Z436 u75 75)⟩,⟨Z1369,(R (R Z5493 u48 48) u127 127),Z1369,Z1369⟩,⟨(R (R (R Z2264 u42 42) u43 43) u48 48),Z6734,(R (R (R Z2264 u42 42) u43 43) u48 48),(R (R (R Z2264 u42 42) u43 43) u48 48)⟩,⟨Z3525,(R Z7193 u75 75),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4849 u38 38) u42 42),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u127 127),(R Z5636 u48 48),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2634 u52 52),(R Z6840 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3776,(R Z7341 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4251 u127 127),(R Z7525 u28 28),(R u1 Z37 1)⟩,⟨(R u20 Z982 20),(R Z5290 u45 45),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1814,Z5970,Z1814,Z1814⟩,⟨(R u121 Z2962 121),(R Z6982 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4439 u45 45),(R Z7684 u108 108),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R Z5398 u48 48) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),(R Z6494 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3359,(R Z7103 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z518 u43 43),(R Z4768 u90 90),(R Z7789 u52 52),(R Z518 u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5524 u45 45),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2424 u43 43) u45 45) u48 48),(R (R Z6754 u28 28) u75 75),(R (R (R Z2424 u43 43) u45 45) u48 48),(R (R (R Z2424 u43 43) u45 45) u48 48)⟩,⟨Z3591,(R (R Z7234 u75 75) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z758,(R Z4883 u48 48),Z758,Z758⟩,⟨Z1644,(R Z5670 u42 42),Z1644,Z1644⟩,⟨Z2658,Z6869,Z2658,Z2658⟩,⟨Z3832,(R Z7386 u52 52),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4285 u48 48) u90 90),(R Z7578 u28 28),(R u65 Z70 65)⟩,⟨(R u117 Z1064 117),(R Z5321 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1850,Z6046,Z1850,Z1850⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7026,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z334,Z4494,Z7713,Z334⟩,⟨(R u56 Z1198 56),Z5431,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2071,Z6582,Z2071,Z2071⟩,⟨Z3424,(R Z7132 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z583,(R (R Z4798 u90 90) u127 127),(R Z7835 u52 52),Z583⟩,⟨Z1485,(R Z5564 u45 45),Z1485,Z1485⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6789 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3620,(R (R Z7263 u52 52) u75 75),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R Z5202 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5712 u38 38) u42 42),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6891 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3883,Z7428,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z178,(R Z4326 u38 38),Z7605,Z178⟩,⟨Z1105,(R (R Z5344 u45 45) u90 90),Z1105,Z1105⟩,⟨Z1902,(R Z6190 u75 75),Z1902,Z1902⟩,⟨(R u126 Z3203 126),(R Z7058 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4562 u42 42) u48 48),(R Z7735 u28 28),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z5453 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R (R Z6694 u52 52) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3472,Z7160,Z3472,Z3472⟩⟩,⟨⟨(R Z647 u78 78),Z4824,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1560,(R Z5597 u127 127),Z1560,Z1560⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6812,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3670,Z7299,Z3670,Z3670⟩⟩,⟨⟨(R u20 Z875 20),(R Z5225 u42 42),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1743,(R (R Z5762 u42 42) u45 45),Z1743,Z1743⟩,⟨(R u126 Z2816 126),Z6918,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4003,(R Z7470 u108 108),Z4003,Z4003⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4026,Z7478,(R u1 Z6 1)⟩,⟨(R u20 Z880 20),Z5235,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1751,(R (R Z5769 u42 42) u48 48),Z1751,Z1751⟩,⟨(R u56 Z2832 56),Z6925,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z190 u84 84),Z4347,Z7613,(R Z190 u84 84)⟩,⟨Z1110,(R (R Z5351 u90 90) u127 127),Z1110,Z1110⟩,⟨Z1919,Z6270,Z1919,Z1919⟩,⟨Z3230,(R Z7064 u108 108),Z3230,Z3230⟩⟩,⟨⟨Z386,(R Z4583 u42 42),(R Z7742 u28 28),Z386⟩,⟨Z1296,(R (R Z5465 u42 42) u45 45),Z1296,Z1296⟩,⟨(R Z2187 u110 110),Z6716,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3503,(R Z7167 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4831 u48 48),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1579,(R Z5611 u42 42),Z1579,Z1579⟩,⟨Z2596,Z6823,Z2596,Z2596⟩,⟨Z3725,(R Z7305 u52 52),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4223 u45 45),(R Z7510 u52 52),(R u65 Z26 65)⟩,⟨Z956,(R Z5262 u38 38),Z956,Z956⟩,⟨Z1788,(R Z5830 u45 45),Z1788,Z1788⟩,⟨(R u57 Z2946 57),Z6948,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,Z4404,(R Z7646 u28 28),Z292⟩,⟨(R u7 Z1135 7),(R (R (R Z5375 u42 42) u48 48) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z6398,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3326,(R Z7085 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z470,(R Z4666 u48 48),(R (R Z7765 u28 28) u108 108),Z470⟩,⟨(R Z1388 u75 75),Z5509,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2332,Z6740,Z2332,Z2332⟩,⟨Z3534,(R Z7204 u75 75),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4860 u42 42) u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5653 u38 38) u42 42),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,(R (R Z6846 u28 28) u52 52),Z2643,Z2643⟩,⟨Z3786,(R (R Z7358 u28 28) u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4260 u90 90),(R Z7535 u108 108),(R u1 Z43 1)⟩,⟨Z1023,Z5301,Z1023,Z1023⟩,⟨Z1823,Z5998,Z1823,Z1823⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4446,(R Z7692 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R Z5407 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z6514,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3380,(R Z7114 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z550,Z4782,(R Z7801 u52 52),Z550⟩,⟨Z1447,(R (R Z5532 u38 38) u42 42),Z1447,Z1447⟩,⟨(R u107 Z2434 107),(R (R Z6762 u52 52) u75 75),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3608,(R Z7242 u75 75),Z3608,Z3608⟩⟩,⟨⟨Z794,Z4892,Z794,Z794⟩,⟨Z1653,(R Z5685 u45 45),Z1653,Z1653⟩,⟨Z2663,(R Z6874 u108 108),Z2663,Z2663⟩,⟨Z3860,(R Z7394 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4291 u90 90),Z7587,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z5329 u38 38) u90 90),Z1079,Z1079⟩,⟨Z1860,Z6098,Z1860,Z1860⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7039 u75 75),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4524 u38 38) u45 45),Z7718,(R u7 Z339 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5437,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),(R Z6614 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3437,(R Z7141 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z4803 u42 42),(R (R Z7844 u52 52) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R Z1497 u125 125),(R (R Z5571 u48 48) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2535 121),(R Z6796 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R (R Z7279 u75 75) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),Z5209,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R (R Z5727 u38 38) u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2761 117),Z6896,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3982,Z7439,Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4189 u90 90),(R Z7488 u52 52),(R u1 Z14 1)⟩,⟨Z909,(R Z5240 u48 48),Z909,Z909⟩,⟨Z1755,(R Z5777 u42 42),Z1755,Z1755⟩,⟨(R Z2851 u53 53),(R Z6930 u52 52),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4366 u127 127),Z7618,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R (R Z5356 u48 48) u90 90),Z1116,Z1116⟩,⟨Z1957,Z6326,Z1957,Z1957⟩,⟨(R (R Z3234 u61 61) u64 64),Z7071,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4623 u45 45) u48 48),(R Z7748 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5481 u45 45) u48 48),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6720,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3512,(R Z7179 u75 75),Z3512,Z3512⟩⟩,⟨⟨(R u14 Z663 14),(R Z4838 u38 38),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1584,(R (R Z5625 u45 45) u48 48),Z1584,Z1584⟩,⟨Z2607,Z6832,Z2607,Z2607⟩,⟨Z3732,(R Z7322 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4230,Z7515,(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z5270 u42 42) u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1792,(R (R Z5842 u48 48) u127 127),Z1792,Z1792⟩,⟨(R u121 Z2951 121),(R Z6961 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4420 u127 127),(R Z7671 u52 52),(R Z297 u78 78)⟩,⟨(R u7 Z1143 7),(R (R (R Z5381 u42 42) u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6422,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3337,(R Z7093 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R Z490 u90 90),Z4686,Z7776,(R Z490 u90 90)⟩,⟨(R Z1392 u75 75),(R Z5514 u48 48),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6744 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3568,(R (R Z7213 u52 52) u75 75),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z733 71),(R Z4866 u42 42),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1635,(R Z5658 u38 38),Z1635,Z1635⟩,⟨Z2647,Z6858,Z2647,Z2647⟩,⟨Z3824,Z7367,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4271 u38 38) u90 90),(R Z7553 u108 108),(R u65 Z63 65)⟩,⟨(R Z1049 u53 53),(R Z5313 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1831,(R Z6014 u108 108),Z1831,Z1831⟩,⟨(R u57 Z3022 57),(R Z7005 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4466 u127 127),Z7699,(R u71 Z327 71)⟩,⟨(R u20 Z1183 20),(R Z5420 u38 38),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2030,(R Z6534 u28 28),Z2030,Z2030⟩,⟨Z3386,Z7121,Z3386,Z3386⟩⟩,⟨⟨Z557,(R (R Z4788 u38 38) u90 90),(R Z7821 u52 52),Z557⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5543 u42 42) u45 45),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2488,(R Z6775 u108 108),Z2488,Z2488⟩,⟨Z3613,(R Z7247 u75 75),Z3613,Z3613⟩⟩,⟨⟨Z804,(R Z5194 u90 90),Z804,Z804⟩,⟨Z1658,(R Z5691 u48 48),Z1658,Z1658⟩,⟨Z2695,(R Z6884 u75 75),Z2695,Z2695⟩,⟨Z3864,(R Z7407 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4310 u90 90) u127 127),(R Z7591 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5334 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1867,Z6134,Z1867,Z1867⟩,⟨(R Z3118 u108 108),(R Z7044 u75 75),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4535 u38 38),Z7722,(R u7 Z343 7)⟩,⟨Z1235,(R Z5443 u38 38),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6638 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3449,(R Z7148 u108 108),Z3449,Z3449⟩⟩,⟨⟨Z599,Z4813,Z599,Z599⟩,⟨(R u126 Z1535 126),(R Z5586 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6802 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3649,(R (R (R Z7288 u52 52) u75 75) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),(R Z5214 u45 45),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1715,(R (R Z5736 u38 38) u48 48),Z1715,Z1715⟩,⟨(R (R u117 Z2769 117) u125 125),Z6900,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3990,(R (R Z7449 u28 28) u108 108),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4195,Z7495,(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5246 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1759,(R (R Z5788 u42 42) u127 127),Z1759,Z1759⟩,⟨(R u56 Z2888 56),(R Z6936 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4378 u38 38),Z7622,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,(R (R Z5362 u90 90) u127 127),Z1123,Z1123⟩,⟨Z1966,Z6354,Z1966,Z1966⟩,⟨(R u126 Z3306 126),Z7076,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4643 u45 45),(R (R Z7752 u28 28) u52 52),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R (R Z5487 u45 45) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6731 u75 75),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3521,(R (R Z7186 u52 52) u75 75),Z3521,Z3521⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4844,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R Z1601 u127 127),(R (R Z5631 u45 45) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2612,(R Z6837 u52 52),Z2612,Z2612⟩,⟨Z3757,(R Z7333 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4246,(R Z7520 u52 52),(R u65 Z34 65)⟩,⟨(R u20 Z971 20),(R (R Z5276 u42 42) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u107 Z1799 107),Z5954,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2956 121),Z6976,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4429 u42 42),(R Z7680 u52 52),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R (R Z5395 u45 45) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),(R Z6442 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,Z7100,Z3352,Z3352⟩⟩,⟨⟨Z514,Z4702,(R Z7783 u108 108),Z514⟩,⟨Z1430,(R Z5520 u127 127),Z1430,Z1430⟩,⟨(R Z2347 u125 125),(R Z6750 u75 75),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3575,(R (R Z7223 u75 75) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z746 71),(R Z4878 u45 45),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,(R (R Z5665 u42 42) u48 48),Z1640,Z1640⟩,⟨Z2655,Z6864,Z2655,Z2655⟩,⟨Z3828,(R Z7381 u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4276 u42 42) u90 90),(R Z7566 u52 52),(R u65 Z67 65)⟩,⟨(R u117 Z1056 117),(R (R Z5317 u42 42) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1845,Z6030,Z1845,Z1845⟩,⟨(R u121 Z3046 121),Z7022,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4475 u42 42),Z7707,(R u71 Z331 71)⟩,⟨(R u20 Z1193 20),Z5425,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2061,(R Z6550 u28 28),Z2061,Z2061⟩,⟨Z3412,(R Z7126 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R Z569 u28 28),(R Z4793 u90 90),(R Z7830 u52 52),(R Z569 u28 28)⟩,⟨Z1479,(R (R Z5559 u45 45) u48 48),Z1479,Z1479⟩,⟨(R (R Z2502 u108 108) u110 110),Z6782,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3617,(R Z7259 u75 75),Z3617,Z3617⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5198 u42 42) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u1 Z1672 1),(R (R (R Z5709 u38 38) u42 42) u45 45),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6888,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3880,Z7417,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4319,(R (R Z7595 u28 28) u52 52),(R u20 Z160 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5340 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1897 u45 45) u53 53),Z6166,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R Z3123 u108 108),Z7054,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4557 u42 42) u45 45),(R (R Z7728 u52 52) u108 108),(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),Z5448,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6682 u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3469,(R Z7156 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z641,(R Z4818 u45 45),Z641,Z641⟩,⟨Z1554,(R Z5591 u48 48),Z1554,Z1554⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6808 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3663,Z7294,Z3663,Z3663⟩⟩,⟨⟨Z859,Z5222,Z859,Z859⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5745 u38 38),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6911 u75 75),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3999,(R Z7459 u52 52),Z3999,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4206,(R Z7502 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z924 20),Z5256,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1763,(R (R (R Z5822 u45 45) u48 48) u127 127),Z1763,Z1763⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6941,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z247,(R Z4392 u45 45),(R Z7633 u28 28),Z247⟩,⟨Z1127,(R (R Z5367 u38 38) u90 90),Z1127,Z1127⟩,⟨(R Z1974 u110 110),Z6374,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3319,Z7081,Z3319,Z3319⟩⟩,⟨⟨Z440,(R Z4650 u48 48),(R (R Z7759 u28 28) u108 108),Z440⟩,⟨Z1372,Z5494,Z1372,Z1372⟩,⟨(R (R (R Z2265 u42 42) u43 43) u48 48),Z6735,(R (R (R Z2265 u42 42) u43 43) u48 48),(R (R (R Z2265 u42 42) u43 43) u48 48)⟩,⟨Z3528,(R Z7196 u75 75),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4851 u38 38) u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1605 u127 127),(R (R Z5637 u48 48) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2635 u52 52),(R Z6841 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3778,(R Z7343 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4254 u90 90),(R Z7526 u28 28),(R u1 Z38 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5291 u45 45) u127 127),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨(R u121 Z2963 121),Z6986,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4440 u45 45),(R Z7688 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5401 u48 48) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z6498,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3372,Z7106,Z3372,Z3372⟩⟩,⟨⟨(R Z519 u43 43),Z4772,(R Z7791 u108 108),(R Z519 u43 43)⟩,⟨(R Z1443 u90 90),(R Z5525 u48 48),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2426 u43 43) u48 48),(R Z6755 u75 75),(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,⟨Z3593,(R (R Z7236 u52 52) u75 75),Z3593,Z3593⟩⟩,⟨⟨(R u14 Z770 14),(R Z4884 u48 48),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1646,(R (R Z5671 u42 42) u127 127),Z1646,Z1646⟩,⟨Z2659,(R Z6870 u108 108),Z2659,Z2659⟩,⟨Z3833,Z7387,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4286 u48 48) u90 90),Z7581,(R u65 Z71 65)⟩,⟨(R u117 Z1067 117),(R Z5322 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1851,Z6050,Z1851,Z1851⟩,⟨(R u121 Z3059 121),(R Z7031 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4496,(R Z7714 u108 108),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5432 u38 38),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2074,(R Z6586 u108 108),Z2074,Z2074⟩,⟨Z3425,(R (R Z7133 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z584,Z4799,(R Z7837 u108 108),Z584⟩,⟨Z1487,(R (R Z5565 u45 45) u127 127),Z1487,Z1487⟩,⟨Z2507,(R Z6791 u52 52),Z2507,Z2507⟩,⟨Z3632,(R Z7266 u75 75),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z817 1),(R Z5203 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R (R Z5715 u38 38) u42 42),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6892,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3884,(R Z7430 u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z182,(R Z4330 u42 42),Z7606,Z182⟩,⟨Z1106,(R (R Z5345 u48 48) u90 90),Z1106,Z1106⟩,⟨(R u117 Z1903 117),(R Z6214 u75 75),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 Z3204 126),Z7060,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4567 u42 42),(R Z7736 u28 28),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R (R Z5454 u38 38) u42 42),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R Z6698 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3475,(R Z7161 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R Z649 u78 78),(R Z4825 u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1566,(R (R Z5598 u38 38) u42 42),Z1566,Z1566⟩,⟨(R (R Z2584 u52 52) u58 58),Z6813,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3689,Z7300,Z3689,Z3689⟩⟩,⟨⟨(R u20 Z876 20),(R Z5227 u45 45),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1744,(R (R Z5763 u42 42) u45 45),Z1744,Z1744⟩,⟨(R u126 Z2818 126),Z6919,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4004,(R Z7472 u52 52),Z4004,Z4004⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40958 ok40958)
